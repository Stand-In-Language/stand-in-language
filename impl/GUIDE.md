# Telomare: the guide

Everything needed to write a Telomare program and run it. Nothing else
needs reading.

## 1. The idea

A datum is the atom, or a pair of two data. Nothing else exists.

A program is a function from one datum to one datum. It always answers, and
its time and space are bounded: there is no way to write a loop that does
not end.

There are eight ways to make a function. Telomare's text has one form for
each, and a little shorthand on top.

## 2. Build and run

```
impl/build.sh                         # builds impl/bin/telomare
impl/bin/telomare FILE                # run FILE on one core
impl/bin/telomare many FILE           # run FILE on every core
impl/bin/telomare gpu FILE            # run FILE on the GPU
impl/bin/telomare text FILE           # lines and answers are text (see 7)
```

The words `one` (the default), `many`, `gpu`, `text`, `data` (the default)
may come in any order before or after the file. Input is read from standard
input, a line at a time; answers go to standard output, a line each;
complaints go to standard error.

`many` uses every core the machine gives. To hold it to fewer, end the
command with `+RTS --threads 8`.

`gpu` runs the wide parts of the work on the GPU through OpenCL: on this
machine's AMD card, and on an NVIDIA card through its driver (see
impl/GPU.md). The rest of the work, and all of it on a machine without
OpenCL, runs on the cores as `many` does. The answers are the same.

The three chips always give the same answers. They differ only in time.
See section 9 for which to pick. (That `one` and `many` answer as the
language says is proved, in PROOF.bend; so is it for `T.gpu`, the GPU
function the laws name. The command's OpenCL route is C, and is tested,
not proved: impl/GPU.md.)

## 3. The eight forms

| floor | Telomare text | what it answers, given `d` |
|---|---|---|
| Same | `same` | `d` |
| Drop | `drop` | the atom |
| Left | `left` | the left of `d` (the atom, if `d` is the atom) |
| Right | `right` | the right of `d` (the atom, if `d` is the atom) |
| Both{p, q} | `(p, q)` | the pair of `p`'s answer and `q`'s answer, both given `d` |
| Then{p, q} | `p q` or `p ; q` | `q`'s answer, given `p`'s answer to `d` |
| If{t, p, q} | `if(t, p, q)` | `p`'s answer if `t`'s answer is a pair, else `q`'s; both given `d` |
| Twice{p} | `twice(p)` | `p`'s answer, given `p`'s answer to `d` |

So any floor function is written by putting these inside each other, as
the floor does. For example the floor's

    If{Left, Both{Then{Left, Left}, Both{Right, Drop}}, Same}

is

    if(left, (left left, (right, drop)), same)

Reading order: `left right` is "left, then right of that". A row of pieces
with nothing (or `;`) between them runs from left to right, each given the
answer of the one before. Round brackets group: `(p)` is `p`, `(p, q)` is
the pair. `()` is `drop`.

## 4. Shorthand

All of it stands for floor forms; nothing here adds power.

- `p ^ k` — `twice`, `k` times over: `p` run 2^k times in a row.
  `p ^ 0` is `p`, `p ^ 3` is `twice(twice(twice(p)))`.
- `p * n` — `p` run `n` times in a row (`n` below 2^32), built from
  `twice` and rows by the binary digits of `n`. `p * 0` is `same`.
  `^` and `*` apply to the one piece just before them: `a b ^ 3` repeats
  only `b`; write `(a b) ^ 3` to repeat both.
- A number is a constant: `5` answers the number five whatever it is
  given. `0` is `drop`. (Section 6 says what datum a number is.)
- `"text"` is a constant too: the list of its characters' codes.
- `[p, q, r]` is `(p, (q, (r, 0)))`: a list. `[]` is `0`.

## 5. Definitions and the program

```
# a comment runs to the end of its line
name = pieces
other = pieces that may use name
main = pieces
```

A definition is `name =` followed by a row of pieces; it ends where the
next `name =` begins. A name is letters, digits and `_`, not starting with
a digit, and not one of `same drop left right if twice`. Using a name is
the same as writing its pieces in brackets there. A name must be defined
above the place it is used, so nothing can be defined by itself: there is
no recursion. To repeat, use `twice`, `^` and `*`.

The program of a file is the definition called `main`; if there is none,
the last definition; a file with pieces and no `name =` at all is its own
program. Layout is free: spaces and line ends mean nothing.

## 6. Data, as written on lines

| written | datum |
|---|---|
| `0` | the atom |
| `3` | a number: `n + 1` is the pair `(n, 0)`, so 3 is `(((0, 0), 0), 0)` |
| `(a, b)` | the pair of `a` and `b` |
| `[a, b, c]` | the list `(a, (b, (c, 0)))` |
| `"hi"` | the list of character codes `[104, 105]` |

An input line is one datum in this notation. An empty line is `0`. A line
that is not a datum is reported on standard error and taken as `0`.

An answer is shown in the plainest of these forms: as a number if it is
one, otherwise as `(a, b)` with each half shown the same way. The same
datum can be written in several ways: `[1]` is `(1, 0)`, which is the
number `2`, and it is shown as `2`. A datum is always shown as a number
when it is one. What is shown can be read back as a line.

Numbers are written in decimal and are as large as their datum is: the
number 1000000 is a million pairs.

## 7. A session

The command runs the program as a session:

1. The program is called on `0` (the atom).
2. An answer must be a pair `(show, state)`. `show` is printed on a line.
   If `state` is `0`, the session ends.
3. Otherwise the next line is read as a datum `input`, the program is
   called on `(input, state)`, and step 2 repeats.
4. The session also ends when there are no more lines, or when an answer
   is `0`.

The program has no memory but `state`: what it wants to remember it puts
there, and gets back with the next line. Three shapes cover most uses.

Run a function `f` once on an input written in the file, show the answer,
stop (no input lines needed):

```
f = ...
main = (1000 f, 0)
```

Apply `f` to every line (`if(same, ...)` tells the first call, on `0`,
from the later ones, on a pair):

```
f = ...
main = if(same, (left f, 1), (0, 1))
```

This shows `0` first (the answer of the first call), then `f` of each line.
On a later call `left` is the input line and `right` is the state, here
always `1`.

Keep a running state (here a sum; `examples/sum.tel`):

```
step  = if(left, (left left, (right, 0)), same)   # (a, b) -> (a - 1, b + 1) while a is not 0
add   = step ^ 32 ; right                          # (a, b) -> a + b, for a below 2^32
total = (left, right left) add                     # (input, (total, 0)) -> input + total
main  = if(same, (total, (total, 0)), (0, (0, 0)))
```

The state is `(total, 0)`: a pair even when the total is 0, so the session
goes on.

With `text`, each input line is taken as text (the list of its character
codes, as `"..."` in section 6) and an answer that is a list of numbers is
printed as text; any other answer is printed as data.

## 8. Worked pieces

```
inc   = (same, 0)                      # n -> n + 1
dec   = left                           # n -> n - 1, and 0 -> 0
isnt0 = same                           # as a test: a number is a pair unless it is 0
swap  = (right, left)
fst   = left
snd   = right

# (a, b) -> a + b: move one from a to b while a is not 0, at most 2^32 times
step  = if(left, (left left, (right, 0)), same)
add   = step ^ 32 ; right

# map over a pair: f on its left, g on its right
both_sides = (left f, right g)
```

A loop is a doubling of a step that does nothing once it is done:
`if(test, change, same) ^ k` runs `change` while `test` holds, at most 2^k
times. Choose `k` large enough for the data; too large costs nothing (see
section 9).

## 9. What is fast, and which chip

Every chip gives the same answers. On time:

- A loop written `if(t, change, same) ^ k` (or `if(t, same, change) ^ k`)
  stops at the first test that fails, whatever the test
  is. Its cost is the rounds really run, not 2^k: a loop of 2^40 rounds
  that has a million to do takes the time of a million. A test that is
  a row of `left`/`right` (or `same`) is the cheapest: it only looks.
  The doubling must be of the `if` itself: `(if(t, change, same) more) ^ k`
  runs all 2^k rounds, and `* n` with n not a power of two may make up
  to n tests.
- A pair whose halves read different halves of the input,
  `(left f, right g)`, takes the input apart and gives each half its own
  part: nothing is shared. This is the cheapest pair, and the only kind
  `many` and `gpu` can run side by side without the halves waiting on each
  other. A pair whose halves both read the same thing shares it; that
  costs a little more for each use.
- `many` runs the two halves of a pair on different cores when both
  halves are heavy (each some thousands of forms' worth of work, as the
  text is written). Small pairs are run in place: starting a core costs
  more than they do. So `many` is never much slower than `one`, and is
  faster when the work is a tree of heavy pairs: about 5 to 7 times on 16
  threads for the trees in impl/MEASURED.md.
- `gpu` runs as `many` does, except where the work splits into a wide
  tree of pairs whose halves are heavy: 2048 halves or more (at the
  bottom of the tree), about 2^28 forms of work or more in all (a `^ k`
  counted as 2^k rounds of its body), and inputs to the halves much
  smaller than that work. Such a tree goes to the GPU at once, a GPU lane
  for each half. Pick `gpu` for thousands of independent loops on small
  data, like impl/examples/pingpong.tel (4096 loops of 2^16 rounds on
  small numbers: 0.73 s on `gpu` here, 1.6 s on `many`, 14 s on `one`).
  The tree must be in the program's text, as there (definitions
  `t1 = (left t0, right t0)` and so on, each doubling it): the rounds of a
  `^` loop run one after another, never side by side. Anything else runs
  on the cores, so `gpu` is then as fast as `many`.
  The GPU costs about 100 ms the first time a run hands work over, and
  about 30 ns for each pair of the answers it brings back. A half whose
  data grows past its lane's room (32768 pairs at 4096 halves) sends the
  whole tree back to the cores: same answer, time lost.
- Pick `one` for a chain of steps (a loop over a list or a number): such
  work has nothing to run side by side.

Bounds: the time and space of a program on inputs of a given size are
bounded by `T.time` and `T.space` in impl/Telomare.bend (proved in
PROOF.bend); impl/MEASURED.md gives the seconds and bytes for each unit.

## 10. When a program is refused

The command prints what is wrong and stops with status 1:

- `unknown name: x` — `x` is used above or without its definition.
- `( ) takes one part, or two for a pair`
- `if( ) takes three parts: if(test, then, else)`
- `twice( ) takes one part`
- `if and twice take brackets: ...` — `if` or `twice` not followed by `(`.
- `a bracket is not closed` / `a bracket closed that was not opened`
- `a character with no meaning here: c`

A program the command accepts always answers: there is nothing in the
language that can fail or run forever.
