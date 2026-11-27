# Zoo [[rocqdoc](https://clef-men.github.io/doc/rocq-zoo/index.html)]

## Synopsis

This project is part of the [Iris Masterplan](https://julesjacobs.com/slides/iris-masterplan.pdf).
It aims at verifying OCaml 5 programs, including [lock-free data structures](lib/zoo_saturn) from [Saturn](https://github.com/ocaml-multicore/saturn), a [lock-free multi-word compare-and-set algorithm](lib/zoo_mcas) from [Kcas](https://github.com/ocaml-multicore/kcas) and a [work-stealing scheduler](lib/zoo_parabs) based on [Domainslib](https://github.com/ocaml-multicore/domainslib).

## Building

### Rocq proofs only

First, you need to install [`opam`](https://opam.ocaml.org/) (>= 2.0).

To make sure it is up-to-date, run:

```
opam update --all --repositories
```

Then, create a new local `opam` switch and install dependencies with:

```
opam switch create . --empty --repos default,rocq-released=https://rocq-prover.github.io/opam/released,iris-dev=git+https://gitlab.mpi-sws.org/iris/opam.git --yes
eval $(opam env --switch=. --set-switch)
opam install ./rocq-zoo.opam --deps-only --yes
```

Finally, to compile Rocq proofs, run:

```
make
```

### OCaml libraries and Rocq proofs

First, you need to install [`opam`](https://opam.ocaml.org/) (>= 2.0).

To make sure it is up-to-date, run:

```
opam update --all --repositories
```

Then, you need to install [this custom version of the OCaml compiler](https://github.com/clef-men/ocaml/tree/generative_constructors) featuring generative constructors.
Hopefully, it should be merged into the OCaml compiler one day.

The following commands take care of this:

```
opam switch create . --empty --repos default,rocq-released=https://rocq-prover.github.io/opam/released,iris-dev=git+https://gitlab.mpi-sws.org/iris/opam.git --yes
eval $(opam env --switch=. --set-switch)
opam pin add ocaml-variants git+https://github.com/clef-men/ocaml#generative_constructors --yes
```

Then, install dependencies including [`ocaml2zoo`](https://github.com/clef-men/ocaml2zoo) with:

```
opam pin add ocaml2zoo git+https://github.com/clef-men/ocaml2zoo#main --no-action --yes
opam install ocaml2zoo $(find . -maxdepth 1 -name '*.opam' ! -name 'rocq-*') ./rocq-zoo.opam --with-dev-setup --deps-only --yes
opam install ocaml2zoo
```

To compile OCaml libraries (see [`lib/`](lib/)), run:

```
make lib
```

To compile benchmarks, run:

```
make bench
```

To translate OCaml libraries into [Zoo](https://github.com/clef-men/zoo) (Rocq files are generated in [`theories/`](theories/)), run:

```
make ocaml2zoo
```

Finally, to compile Rocq proofs, run:

```
make
```

### OCaml libraries only

First, you need to install [`opam`](https://opam.ocaml.org/) (>= 2.0).

To make sure it is up-to-date, run:

```
opam update --all --repositories
```

Then, you need to install [this custom version of the OCaml compiler](https://github.com/clef-men/ocaml/tree/generative_constructors) featuring generative constructors.
Hopefully, it should be merged into the OCaml compiler one day.

The following commands take care of this:

```
opam switch create . --empty --repos default,rocq-released=https://rocq-prover.github.io/opam/released,iris-dev=git+https://gitlab.mpi-sws.org/iris/opam.git --yes
eval $(opam env --switch=. --set-switch)
opam pin add ocaml-variants git+https://github.com/clef-men/ocaml#generative_constructors --yes
```

Then, install dependencies with:

```
opam install $(find . -maxdepth 1 -name '*.opam' ! -name 'rocq-*') --deps-only --yes
```

To compile benchmarks, you also need to install benchmark-only dependencies with:

```
opam install $(find . -maxdepth 1 -name '*.opam' ! -name 'rocq-*') --with-dev-setup --deps-only --yes
```

To compile OCaml libraries (see [`lib/`](lib/)), run:

```
make lib
```

To compile benchmarks, run:

```
make bench
```

## Installation

Zoo is not available on `opam` yet, but you can already use it in your Rocq developments by adding the following `opam` dependency:

```
pin-depends: [
  ["rocq-please.dev" "git+https://github.com/clef-men/rocq-please.git#main"]
  ["rocq-zoo.dev" "git+https://github.com/clef-men/zoo.git#main"]
]
depends: [
  "rocq-zoo"
]
```

To also install the standard library, add:

```
pin-depends: [
  ["rocq-please.dev" "git+https://github.com/clef-men/rocq-please.git#main"]
  ["rocq-zoo.dev" "git+https://github.com/clef-men/zoo.git#main"]
  ["rocq-zoo-std.dev" "git+https://github.com/clef-men/zoo.git#main"]
]
depends: [
  "rocq-zoo-std"
]
```

See also [this example](https://github.com/clef-men/zoo-demo).
