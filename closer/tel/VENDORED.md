# closer/tel: regular Telomare's front end, as it is on the `bend` branch

These fifteen files are the `bend` branch's own (hhefesto/stand-in-language,
branch `bend`, commit 1624a3c7, directory `bend/`), byte for byte:
`SHA256SUMS` beside them is of that commit's files. They read a `.tel`
file as far as its lambda term: Lex, Parse, Expand, Resolve, Desugar,
Lower (to `Term.bend`'s `Term2`), with Loc, Show, Unicode, Lexical,
Syntax and Text under them. That branch ports master's Haskell front end
(master 281c00cb at that commit) and is held to master's own outputs by
its goldens, so what parses here is what parses there.

Nothing here is edited. `closer/Load.bend` drives them (it is that
branch's `Front.bend` without the two modules closer has no use for).
To take a newer `bend`: copy the same fifteen files again, write
`SHA256SUMS` again, and run `closer/test/diff.sh`.

`Core.bend` and `Reference.bend` are that branch's runnable core and its
reference evaluator (its port of master's `Telomare.Eval.Reference`).
closer does not run them: `adj/` proves what tel-laws' floor means against
them.
