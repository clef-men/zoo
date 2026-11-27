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

val try_push :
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
    model t (if ?b then v :: ?vs else ?vs)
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
    model t (v :: ?vs)
|}]

val try_pop :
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
    match ?o with
    | Optional.Nothing ->
        ?vs = [] ∗
        model t []
    | Something v ->
        ∃ vs',
        ?vs = v :: vs' ∗
        model t vs'
    | Anything ->
        model t ?vs
    end
  returns
    ?o
|}]

val pop :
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

val snapshot :
  'a t -> 'a Glist.t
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
    ?l
  ensures
    Glist.model ?l ?vs
|}]
