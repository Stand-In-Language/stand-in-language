# tel-laws and regular Telomare: functor, adjoint, and where there is none

Added 2026-12-06 by a sighted hand, after the blind build. It is the shape
of `bendbis-laws/impl/adj` (two categories, a functor each way, and the
levels between "it is a functor" and "it is an adjunction", each a law
with a proof `bend --verdict` accepts, and beside them a gate that runs
the real commands), done for tel-laws and the two regular Telomares:
`master` (Haskell) and the `bend` branch.

## The words (`Cat.bend`)

- **Laws**: tel-laws' floor, `Spec.bend`'s `F`: Same, Drop, Both, Left,
  Right, Then, If, Twice, and on this branch a ninth form, Call (a body
  together with the definitions it may call; a definition calls only
  older ones). An object is a floor function. It means `S.mean(f, _)`, a
  total function on data. This is the language the nine laws of
  `LAWS.bend` are said of. G keeps a definition as a function kept as a
  value, written once.
- **Core**: regular Telomare's runnable core, `closer/tel/Core.bend`'s
  `V` (Zero, Pair, Env, SetEnv, Defer, Gate, Left, Right, Abort), with its
  reference machine, `closer/tel/Reference.bend`. Both files are the
  `bend` branch's own, byte for byte (the same at 1624a3c7 and at
  origin/bend 1336371d); they port master's
  `IR.Core` and `Eval.Reference`. An object is a term, read as a
  function's body: it runs with its Env bound to the input. It **answers**
  w on d when the machine, given steps enough, ends with w (`C.Ans`); it
  may also abort, break, or never end.
- Both are preorders: p is below q when q answers what p answers. In Laws
  every function answers every input, so "below" is "means the same". In
  Core it is not symmetric.
- **G : Laws -> Core** (`C.g`) writes a floor function as a core term,
  form by form; `Twice{p}` is a function applied (`\f x -> f (f x)` to
  p), so p is written once and G(f) is as big as f.
- **F** (`B.back`) reads back a term G wrote; it says None of any other.

So for the `bend` branch the theorems below are about its own code. For
master they are about a model of it, and the model is held to master's
binary by the measurements at the end.

## What is proved

`adj/LAWS.bend` states 22 laws; `adj/PROOF.bend` proves each. `bash
adj/check.sh` checks every module with `--verdict`, all at once: 7 of 7
ALL PROOFS CHECK, about 1 s each (2026-12-06, olimpo, bend 2.0.39). `bash
adj/mutants.sh`: 10 mutants (G's If with its branches swapped; Twice run
once; the machine's left of a pair giving the right half; a step count one
short; bot made a term that answers; F reading Right for Left; a law left
open; a law that every core term is G of something; G's Call keeping the
first definition in sight; G's call of nothing answering the input),
each in its own copy of the tree, all at once: 10 of 10 refused (run
again 2026-12-07 at 476954c, with the 7 modules).

| level | laws | says | module |
|---|---|---|---|
| 0. the categories | `l.id`, `l.comp`, `c.id`, `c.comp` | identity and composition, each side | `Cat.bend` |
| 1. the square | `sim`, `square` | for every f and every d, the machine on G(f) with d for Env ends, within `C.fuel(f, d, 1)` steps, with what the floor says f means on d (and has counted `C.cost`) | `Square.bend` |
| 2. functor, embedding | `det`, `emb.inj`, `G.map`, `G.reflect` | the machine is a function of its state; G keeps the order and brings it back: G(p) is below G(q) exactly where p is below q | `Functor.bend` |
| 3. the way back | `back.G`, `G.inj` | F(G(f)) is f, on the nose; G is one to one on how a function is written | `Back.bend` |
| 4. the adjunction, on G's image | `FG.l`, `FG.r`, `GF.l`, `GF.r`, `tri.G`, `tri.F` | F is left adjoint to G and right adjoint to it, between Laws and the terms G writes; unit and counit are identities; both triangles, as equalities of objects | `Adj.bend`, `Back.bend` |
| 5. none on the whole | `bot.none`, `bot.least`, `no.counit`, `no.unit` | Core has a term that answers nothing and is below every term; so G has no right adjoint (its counit at that term would put a floor function below it) and no left adjoint (that term's image would mean what Same means and what Drop means) | `NoAdj.bend` |

## What the proofs do not say

1. **The adjunction is with G's image, not with regular Telomare.** Levels
   3 and 4 are about the core terms G writes. A program a person writes in
   `.tel` compiles to a different core term (closures, a Prelude, sized
   recursion), outside the image. That it means what the floor function
   closer makes of it means is measured (`closer/test/diff.sh`), not
   proved: closer's compiler (`closer/Comp.bend`, `closer/Code.bend`) has
   no proof.
2. **Level 5 is two facts, each said of one object.** Bend calls a
   hypothesis that is a function once, so "there is no functor F with ..."
   is said as what such an F would need at one term: `no.counit` (no
   G(f) is below bot) and `no.unit` (nothing is below both Same and Drop),
   with `bot.least`. The step from them to "no adjoint" is three lines of
   prose (`NoAdj.bend`'s head), not a law.
3. **Each law about the order is said at one input** (and one answer),
   for the same reason: `G.map` takes d and gives the answer of G(q) on d.
4. **F is proved to read back what G wrote, not to refuse the rest.**
   `back.G` is proved. That F says Some only of a term G writes is
   measured: `adj/test/back.bend`, 10 000 changed terms in two runs, 4 035
   read back (884 of them changed and still G of something), 5 965
   refused, 0 wrong.
5. **The machine is the reference evaluator.** Nothing here is about
   sizing, EAL, the IC runtime, or what the commands print.
6. **Master is modelled.** `Reference.bend` is the bend branch's port of
   master's evaluator; that the port answers as master's binary is what
   that branch's goldens, and the runs below, measure.

## What is measured (`adj/test/run.sh`)

`MASTER=... BEND=... bash adj/test/run.sh 1 300 40`, every case at once
(2026-12-06, olimpo; master 6e67d618 and bend 1624a3c7, built by nix;
closer run again on the 300 with the front end of 1336371d: 300).
`adj/Surface.bend` writes a floor function in regular Telomare's syntax
(one definition a form; `Twice{p}` is `\x -> p (p x)`), with a main that
shows 1 where the program, on a datum, answers what `S.mean` says. 300
random floor functions (depth 3, Twice at most two deep),
each at a random datum:

| who runs the `.tel` | shows 1 | shows 0 | neither |
|---|---|---|---|
| the bend branch, `--fast` | 300 | 0 | 0 |
| master, `--fast` | 284 | 0 | 16: not done in 120 s |
| closer (reads it back to the floor: F after G, at the surface) | 300 | 0 | 0 |
| the bend branch, sized (first 40) | 40 | 0 | 0 |
| master, sized (first 40) | 39 | 0 | 1: not done in 120 s |

Nobody showed 0. Master's 16 are its time on a nest of `if`s, not an
answer: the same 16 again, 8 at a time with 1500 s each, all showed 1
(60 to 925 s).

## Found on the way

- **The floor is where regular Telomare's sizing is trying to get.** A
  floor function runs a number of steps fixed by how it is written
  (`Twice` nests). A sized Telomare program is one whose every recursion
  has a count: the same thing, found by search (and refused when the
  search fails) where the floor has it written down. The adjunction is
  exactly on that part, and `bot` (what answers nothing) is what is
  outside it.
- **Laws has no arrows that are not isomorphisms.** Every floor function
  answers everywhere, so "below" is "equal in meaning". An adjunction
  with such a category can only see the part of Core where the same
  holds. A regular Telomare with aborts cannot be on the other side of an
  adjunction with tel-laws; one whose refinement checks are all proved
  (so nothing can abort) can.
- **Functions as values are sharing.** G's first form wrote `Twice{p}`
  with p twice, and was exponential in how deep Twice nests. Written as a
  function applied it is linear. The floor's own text has no such thing:
  a name is its definition written again.

## A program's way through the tiers, printed (`Trip.bend`)

Added 2026-12-08, for the telomare-laws deck's animations (the slides on
the tiers of the functor): `trip` prints, a part at a time, what each tier
makes of one program. It computes and prints; it proves nothing, and its
texts are the ones the deck shows.

```
bend adj/Trip.bend -o adj/bin/trip
adj/bin/trip tiers FILE.tel [LINE]   # the .tel; the front end's lambda term; Comp.bend's
                                     # expression (or why it refuses); Code.bend's floor
                                     # function; G of it; the reference machine on G(f) and
                                     # S.mean(f, d); F(G(f)); T.one, T.many, T.gpu
adj/bin/trip upto FILE.tel           # the same as far as G's term: nothing run
adj/bin/trip outside FILE.tel        # core terms G did not write, and what F says of each
adj/bin/trip bot                     # bot: the machine on it, and F
```

The datum is the session's call on LINE (default `hi`) with state 0; `-`
is the first call, on 0. `adj/trip/` holds the small programs the deck
runs (`swap.tel`, `three.tel`, `check.tel`, and two closer refuses,
`tree.tel` and `carry.tel`); the deck's `tiers/run.sh` runs them, with
`closer/test/tel/unbounded-input-recursion.tel`, `arith.tel` and
`simpleplus.tel`, against closer before the call form and master.
