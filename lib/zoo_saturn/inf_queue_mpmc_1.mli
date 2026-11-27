type 'a t

[@@@zoo.experimental{|
predicate inv
  (t : val)
  (ι : namespace)
persistent inv

predicate model
  (t : val)
  (vs : list val)
|}]

val create :
  unit -> 'a t
[@@zoo.experimental{|
  returns
    ?t
  ensures
    inv ?t ι
  , model ?t []
|}]

val size :
  'a t -> int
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
  returns
    length ?vs
|}]

val is_empty :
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
    ?vs = []
|}]

val is_empty_weak :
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
    if ?b then ?vs = []
  , model t ?vs
  returns
    ?b
|}]

val push :
  'a t -> 'a -> unit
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
    model t (?vs ++ [v])
|}]

val pop :
  'a t -> 'a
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
    ?vs = ?v :: ?vs'
  , model t ?vs'
  returns
    ?v
|}]

val try_pop :
  'a t -> 'a option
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
    model t (tail ?vs)
  returns
    head ?vs
|}]
