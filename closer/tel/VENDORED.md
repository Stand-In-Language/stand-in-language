# closer/tel: regular Telomare's front end, as it is on the `bend` branch

These sixteen files are the `bend` branch's own (hhefesto/stand-in-language,
branch `bend`, commit 1336371d, directory `bend/`), byte for byte:
`SHA256SUMS` beside them is of that commit's files. Fourteen read a `.tel`
file as far as its lambda term: Lex, Parse, Expand, Bind (the name
binder), Desugar, Lower (to `Term.bend`'s `Term2`), with Loc, Show,
Unicode, Lexical, Syntax, Resolve and Text under them. That branch ports
master's Haskell front end (master 4e970407 at that commit; upstream
master, cbeda398, has the same parser) and is held to master's own outputs
by its goldens, so what parses here is what parses there.

`Core.bend` and `Reference.bend` are that branch's runnable core and its
reference evaluator (its port of master's `Telomare.Eval.Reference`).
closer does not run them: `adj/` proves what tel-laws' floor means against
them.

Nothing here is edited. `closer/Load.bend` drives them (it is that
branch's `Front.bend` without the two modules closer has no use for).
To take a newer `bend`: copy the same sixteen files again, write
`SHA256SUMS` again, and run `closer/test/diff.sh` on both corpora.

History: first taken at 1624a3c7 (fifteen files; master 281c00cb), then at
1336371d on 2026-12-06 for the syntax upstream master has added since (a
refinement inside an expression, the name binder). Of the fifteen first
taken, three changed (Parse, Expand, Resolve); `Core.bend` and
`Reference.bend` did not, so `adj/`'s proofs are of the same machine.
