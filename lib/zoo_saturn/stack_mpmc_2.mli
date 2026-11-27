type 'a t

[@@@zoo.experimental{|
predicate inv
  (t : val)
  (ι : namespace)
persistent inv

predicate model
  (t : val)
  (vs : option (list val))
|}]

val create :
  unit -> 'a t
[@@zoo.experimental{|
  returns
    ?t
  ensures
    inv ?t ι
  , model ?t (Some [])
|}]

val push :
  'a t -> 'a -> bool
[@@zoo.experimental{|
  arguments
    t
  , v
  atomically
    ι
  requires
    inv t ι
  arequires
    model t ?vs
  aensures
    model t (Option.map (cons v) ?vs)
  decides
    ?vs = None
|}]
[@@zoo.experimental{|
  specification
    closed
  arguments
    t
  , v
  requires
    inv t ι
  , closed t
  returns
    true
|}]

val pop :
  'a t -> 'a Optional.t
[@@zoo.experimental{|
  arguments
    t
  atomically
    ι
  requires
    inv t ι
  arequires
    model t ?vs
  aensures
    model t (Option.map tail ?vs)
  returns
    Option.value Optional.Anything (Option.map (Optional.of_option ∘ head) ?vs)
|}]
[@@zoo.experimental{|
  specification
    closed
  arguments
    t
  requires
    inv t ι
  , closed t
  returns
    Optional.Anything
|}]

val is_closed :
  'a t -> bool
[@@zoo.experimental{|
  arguments
    t
  atomically
    ι
  requires
    inv t ι
  arequires
    model t ?vs
  aensures
    model t ?vs
  decides
    ?vs = None
|}]
[@@zoo.experimental{|
  specification
    closed
  arguments
    t
  requires
    inv t ι
  , closed t
  returns
    true
|}]

val close :
  'a t -> 'a Clist.t
[@@zoo.experimental{|
  arguments
    t
  atomically
    ι
  requires
    inv t ι
  arequires
    model t ?vs
  aensures
    model t None
  returns
    Option.fold Clist.Closed Clist.of_list_open ?vs
|}]
[@@zoo.experimental{|
  specification
    closed
  arguments
    t
  requires
    inv t ι
  , closed t
  returns
    Clist.Closed
|}]
