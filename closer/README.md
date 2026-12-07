# closer: regular Telomare's syntax, on tel-laws

Added 2026-12-06, after the blind build, by a sighted hand (it has read
master and the `bend` branch). Nothing of `Spec.bend`, `LAWS.bend`,
`PROOF.bend` or `impl/` is changed: closer is a second front end. It reads
a program written for regular Telomare (the `.tel` of the `master` and
`bend` branches, with its `Prelude.tel`), unchanged, and writes it as a
function of the floor, which `impl/Telomare.bend` runs as before.

```
nix build .#bend            # the pinned Bend; or any bend 2.0.39 on PATH
bend closer/Main.bend -o closer/bin/telomare-closer
closer/bin/telomare-closer [one|many|gpu] FILE.tel   # a session, as master's
closer/bin/telomare-closer expr FILE.tel             # what it is read as
closer/bin/telomare-closer floor FILE.tel            # the same in tel-laws' own text
closer/bin/telomare-closer size FILE.tel             # how big each stage is
```

## How

| stage | file | what |
|---|---|---|
| read | `tel/` | the `bend` branch's own front end at 1336371d (origin/bend), byte for byte (`tel/VENDORED.md`): lex, parse, expand, bind the names, desugar, lower. What parses there parses here. |
| use up the functions | `Comp.bend` | a partial evaluator: it runs the lambda term with what is known before any input and writes down, as a first-order expression over the input (`Expr.bend`), only what depends on it. Lambdas, applications, `$n`, lets, cases and static recursion are gone after it. |
| recursion to loops | `Comp.bend`, `Expr.bend` | a `{test, step, base}` whose test depends on the input is read once more with its own name standing for "call me": calls that are last make one loop; one call that is not last makes two (down, then back up); anything else is refused. |
| write the floor | `Code.bend` | variables become walks into one datum; a loop is `if(test, step, same) ^ 32`, the shape tel-laws leaves at the first test that fails. |
| run | `Main.bend` | master's session: lines are text, an answer's left is printed, a state of 0 ends it. `T.go` (one) or `T.pgo2` (many, gpu) of `impl/Telomare.bend`. |

## What is the same as regular Telomare, and how that is known

Tested, not proved (`test/diff.sh`, 2026-12-06, olimpo), on two sets of
regular Telomare's own programs.

**As of master 281c00cb** (`test/tel/`, `test/cases.txt`): 39 cases over 29
programs (`Prelude.tel`,
`tictactoe.tel`, `test/programs/*`, `bend/dev/corpus/*` at bend 1624a3c7),
each run by closer (one core, every core) and by two oracles built with
nix, master (6e67d618, and again 281c00cb) and the `bend` branch
(1624a3c7), sized and `--fast`.

- 34 cases master answers or aborts at run time: closer prints the same
  bytes and exits the same, on one core and on every core. Three of them
  are aborts (two refinement checks that fail, one case no pattern matches):
  the same text, with the same source position.
- 1 case master refuses for a name that is not defined (`testchar`):
  closer refuses it too.
- 4 cases master refuses to size (`leak-q`, `leak-abq`, `unknown-q`,
  `unbounded`): closer runs them, and prints what master `--fast` prints.

**As of upstream master cbeda398** (`test/up/`, `test/cases-up.txt`:
Stand-In-Language's master of today, with its Prelude, `tictactoe.tel`
and `test/programs/*`): 24 cases over 15 programs, against master
cbeda398 built by nix.

- 21 cases: closer prints what master prints and exits the same, on one
  core and on every core. 14 are answers; 3 are checks that fail (two of
  them the state invariants of `state-invariant-*.tel`), with master's
  text; 2 end when the lines run out, as on master; 2 are refused by
  both (`testchar`, and `ChurchArith.tel`, which has no main).
- 3 cases master refuses to size (`leak-q`, `leak-abq`, `unknown-q`):
  closer runs them, and prints what master `--fast` prints.
- On all 24 closer's output is master `--fast`'s, byte for byte.
- The `bend` branch (1336371d, which ports master 4e970407, four commits
  older) with `--fast`: 23 the same as master `--fast`, one killed at
  the 6 GB cap (`ttt-win`). Sized, it was run on the first 9 cases (all
  9 as master) and stopped on `branch-refinement.tel` after 11 minutes.
- Seconds there, whole process, one run at a time on an idle machine
  (closer best of 5, master once): `simpleplus.tel`, `3 4`: master 92.1
  sized and 3.87 `--fast`, closer 0.048; `tictactoe.tel`, a game of 7
  moves: master 91.7 sized and 23.2 `--fast`, closer 0.222.

Whole process, one run at a time on an idle machine (`test/time.sh`):

| case | master | master `--fast` | bend | bend `--fast` | closer |
|---|---|---|---|---|---|
| `simpleplus.tel`, `3 4` | 20.6 s | 1.17 s | 145.5 s | 0.85 s | 0.036 s |
| `tictactoe.tel`, a game of 7 moves | 53.8 s | 21.9 s | 40.2 s | 29.6 s | 0.127 s |
| `arith.tel` | 61.9 s | 9.76 s | 59.5 s | 10.2 s | 0.149 s |
| `fact.tel` | 25.2 s | 2.79 s | 52.2 s | 6.63 s | 0.085 s |
| `ratarith.tel` | 20.7 s | 5.36 s | 8.44 s | 9.39 s | 0.056 s |
| `natarith.tel` | 2.23 s | 2.00 s | 1.24 s | 1.04 s | 0.027 s |

So on these six closer is 23 to 172 times faster than the faster of the
two oracles' `--fast` runs, and 46 to 573 times faster than the faster
of their sized runs. It is not always so: see 9 below.

## What is not the same, and why

1. **A recursion on the input must be a loop.** Tail calls, or one call
   that is not last and not under an `if`. Two calls (a tree: quicksort of
   an input list) are refused, with the reason. The floor has one
   repetition, `Twice`, and no stack that is not data.
2. **No function may wait for the input.** A function is a value only
   while the program is read. A program whose answer, or whose loop's
   state, holds a function chosen by the input is refused. The floor has
   no functions as values; that is what lets one program be flat code for
   one core, every core and the GPU.
3. **A loop runs at most 2^32 rounds; nothing is sized.** Master finds
   each recursion's count by unrolling it over a symbolic input, and
   refuses a program when it cannot (budget: 65536). Here a loop is
   total by its shape, so there is nothing to refuse: the four programs
   above run. Master's budget is 65536 unrollings, far under 2^32, so
   where master sizes a program the two agree (seen: 34 cases). A loop
   that needs more than 2^32 rounds stops there
   with the state it has (not seen: master `--fast` runs out of fuel at
   2^24 first).
4. **A check that fails ends the run where it is evaluated.** On master a
   failed check is a value that ends the run only if something uses it or
   it is in the answer: a failed check nothing looks at is dropped.
   Closer ends the run at the check. So closer aborts wherever master
   does, and also where master would have dropped the failure; and when
   two checks fail it may name the other one. No case of the 39 tells
   them apart. Master's rule needs every datum to say whether it is a
   failure; the floor's data is the atom and the pair.
5. **A long counted recursion is a loop.** A recursion that counts down a
   number known when the program is read, of 16 or more (`Num 255` in
   `succByte`), is read as a loop over that number, not written out; if
   that is refused the program is read again with everything written
   out. Same answers; 66 times less code for `simpleplus.tel`.
6. **`gpu` is every core.** `T.gpu`'s code is `T.many`'s. The command's
   OpenCL route is `impl/bin/telomare`'s: `telomare-closer floor FILE.tel`
   prints the program in tel-laws' own text, and that command runs it
   (seen: `simpleplus.tel` with `text`, `tictactoe.tel` with `text` and
   `gpu text`; a
   run a check ends shows `aborted` there, without the reason).
7. **Not here:** `--certificate`, `--meter`, `--compile` and `.telc`,
   `--ic`, the REPL and the language server; megaparsec's wording of a
   parse error (the position and the reason are the bend branch's
   parser's). The time and space bounds the laws prove exist for what
   closer writes (`T.time`, `T.space`), and say little: a loop is bounded
   by 2^32 rounds.
8. **The front end is a port, one step behind.** `tel/` is the `bend`
   branch's port of master's front end (origin/bend 1336371d, of master
   4e970407). Upstream master (cbeda398) has the same parser, and its 15
   programs are read (above). Not ported: the binder's warnings (master
   prints `"plus" shadows the binding at ...` on standard error for
   `simpleplus.tel`; closer prints nothing there), and megaparsec's
   wording of an error.
9. **Code is written out, not shared.** The floor has no call: a
   function used n times is n copies, and a recursion on what is known
   is written out round by round. `tictactoe.tel` is 441 thousand floor
   forms. `fftb.tel` (eight 16-point transforms, the GPU work's job) is
   106 million: closer did not answer in 300 s, where master `--fast
   --fuel 0` took 135 s (2026-12-04). Regular Telomare shares code
   through functions as values; the floor would need a ninth form (a
   call, or a `let`) for it, and that is the laws' owner's to add.
Nothing here is proved. What is proved of the floor closer writes to is in
`PROOF.bend` (the nine laws) and in `adj/` (what the floor means in
regular Telomare's core).
