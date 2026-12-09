import Base
import ./tel/Loc.bend as L
import ./tel/Syntax.bend as S
import ./tel/Parse.bend as P
import ./tel/Expand.bend as E
import ./tel/Resolve.bend as Rs
import ./tel/Bind.bend as Bd
import ./tel/Desugar.bend as D
import ./tel/Lower.bend as Lw
import ./tel/Term.bend as T
import ./tel/Text.bend as Tx

# Regular Telomare's front end, as far as its lambda terms: load the modules
# the entry needs, parse and expand each, resolve main, desugar, and lower it
# to a term with de Bruijn indices (T.Term2). Everything under ./tel/ is the
# `bend` branch's own front end, byte for byte (closer/tel/VENDORED.md), so
# what parses here is what parses there. This file is that branch's
# Front.bend cut down to what closer needs: no Mega (megaparsec's wording of
# a parse error) and no Split (closure conversion: the floor has no closures).

# A module's name and text.
type Src is Data:
  Src{+name: String, +text: String}

type LSt is Data:
  LQueue{+queue: List<&2, String>, +srcs: List<&2, Src>}
  LCheck{+seen: Bool, +m: String, +queue: List<&2, String>, +srcs: List<&2, Src>}
  LBeside{+m: String, +queue: List<&2, String>, +srcs: List<&2, Src>, +r: Result<&2, &2, String, String>}
  LRead{+path: String, +m: String, +queue: List<&2, String>, +srcs: List<&2, Src>, +r: Result<&2, &2, String, String>}

def import.names(items: List<&2, S.Item>) -> List<&2, String>:
  match items:
    case Nil{}:
      []
    case Con{item, rest}:
      match item:
        case S.IImport{imp}:
          match imp:
            case S.Import{loc, m, qual}:
              L.Name.text(m) <> import.names(rest)
        case S.IDef{d}:
          import.names(rest)

def imports(r: Result<&2, &2, P.PErr, List<&2, S.Item>>) -> List<&2, String>:
  match r:
    case Fail{e}:
      []
    case Done{items}:
      import.names(items)

def loaded(srcs: List<&2, Src>, +m: String) -> Bool:
  match srcs:
    case Nil{}:
      False{}
    case Con{s, rest}:
      match s:
        case Src{name, text}:
          String.eq(name, m) || loaded(rest, m)

def as.result(r: Result<&1, &1, String, String>) -> Result<&2, &2, String, String>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{s}:
      Done{s}

# Breadth first from the entry, each module once; dir is the entry's
# directory with its slash ("" for the working directory). A module is read
# from beside the entry, or failing that from the working directory.
def load(fuel: Nat, +dir: String, st: LSt) -> IO(Result<&1, &1, String, List<&2, Src>>):
  match fuel:
    case 0n:
      IO.pure(Result<&1, &1, String, List<&2, Src>>, Fail{"too many modules"})
    case 1n+f:
      match st:
        case LQueue{queue, +srcs}:
          match queue:
            case Nil{}:
              IO.pure(Result<&1, &1, String, List<&2, Src>>, Done{srcs})
            case Con{+m, rest}:
              load(f, dir, LCheck{loaded(srcs, m), m, rest, srcs})
        case LCheck{seen, +m, queue, srcs}:
          match seen:
            case True{}:
              load(f, dir, LQueue{queue, srcs})
            case False{}:
              do IO<Result<&1, &1, String, List<&2, Src>>>:
                r : Result<&1, &1, String, String> <- Tx.read_file(dir ++ m ++ ".tel")
                load(f, dir, LBeside{m, queue, srcs, as.result(r)})
        case LBeside{+m, queue, srcs, r}:
          match r:
            case Fail{e}:
              do IO<Result<&1, &1, String, List<&2, Src>>>:
                r2 : Result<&1, &1, String, String> <- Tx.read_file(m ++ ".tel")
                load(f, dir, LRead{m ++ ".tel", m, queue, srcs, as.result(r2)})
            case Done{text}:
              load(f, dir, LRead{dir ++ m ++ ".tel", m, queue, srcs, Done{text}})
        case LRead{path, +m, queue, srcs, r}:
          match r:
            case Fail{e}:
              IO.pure(Result<&1, &1, String, List<&2, Src>>, Fail{path ++ ": " ++ e})
            case Done{+text}:
              load(f, dir, LQueue{List.append(&2, String, queue, imports(P.module(m, text))), Src{m, text} <> srcs})

def dir.rev(rev: String) -> String:
  match rev:
    case SNil{}:
      SNil{}
    case SCon{Chr{47}, t}:
      String.reverse(SCon{Chr{47}, t})
    case SCon{c, t}:
      dir.rev(t)

# A file's directory with its trailing slash, "" for a bare name.
def dir.of(file: String) -> String:
  dir.rev(String.reverse(file))

def base.rev(rev: String, acc: String) -> String:
  match rev:
    case SNil{}:
      acc
    case SCon{Chr{47}, t}:
      acc
    case SCon{c, t}:
      base.rev(t, SCon{c, acc})

def drop.ext(rev: String) -> String:
  match rev:
    case SCon{Chr{108}, SCon{Chr{101}, SCon{Chr{116}, SCon{Chr{46}, t}}}}:
      String.reverse(t)
    case other:
      String.reverse(other)

# The module a file is: its name without the directory and without `.tel`.
def module.of(file: String) -> String:
  drop.ext(String.reverse(base.rev(String.reverse(file), SNil{})))

# The modules the file needs, the file's own included.
def modules(+file: String) -> IO(Result<&1, &1, String, List<&2, Src>>):
  do IO<Result<&1, &1, String, List<&2, Src>>>:
    r : Result<&1, &1, String, String> <- Tx.read_file(file)
    load(U32.to_nat(65536), dir.of(file), LRead{file, module.of(file), [], [], as.result(r)})

# Compiling, as far as the lambda term
# ------------------------------------

type Mods is Data:
  Mods{+mods: List<&2, Rs.Mod>, +errs: List<&2, String>}

def expanded(+name: String, r: Result<&2, &2, E.ExpErr, List<&2, S.EItem>>) -> Result<&2, &2, String, Rs.Mod>:
  match r:
    case Fail{e}:
      Fail{"Error in module " ++ name ++ ":\n" ++ E.render(e)}
    case Done{items}:
      Done{Rs.Mod{name, items}}

def parsed(+name: String, +text: String, r: Result<&2, &2, P.PErr, List<&2, S.Item>>) -> Result<&2, &2, String, Rs.Mod>:
  match r:
    case Fail{e}:
      Fail{"Error in module " ++ name ++ ":\n" ++ P.render(name, text, e)}
    case Done{items}:
      expanded(name, E.module(items))

def one(s: Src) -> Result<&2, &2, String, Rs.Mod>:
  match s:
    case Src{+name, +text}:
      parsed(name, text, P.module(name, text))

def all.add(r: Result<&2, &2, String, Rs.Mod>, rest: Mods) -> Mods:
  match r:
    case Fail{e}:
      match rest:
        case Mods{mods, errs}:
          Mods{mods, e <> errs}
    case Done{m}:
      match rest:
        case Mods{mods, errs}:
          Mods{m <> mods, errs}

def all(srcs: List<&2, Src>) -> Mods:
  match srcs:
    case Nil{}:
      Mods{[], []}
    case Con{s, rest}:
      all.add(one(s), all(rest))

def lines(es: List<&2, String>) -> String:
  match es:
    case Nil{}:
      ""
    case Con{e, rest}:
      e ++ "\n" ++ lines(rest)

def lowered(r: Result<&2, &2, Rs.ResErr, T.Term2()>) -> Result<&2, &2, String, T.Term2()>:
  match r:
    case Fail{e}:
      Fail{"RE (" ++ Rs.render(e) ++ ")"}
    case Done{t}:
      Done{t}

def resolved(r: Result<&2, &2, Rs.ResErr, S.Expanded()>) -> Result<&2, &2, String, T.Term2()>:
  match r:
    case Fail{e}:
      Fail{"RE (" ++ Rs.render(e) ++ ")"}
    case Done{t}:
      lowered(Lw.process(D.desugar(t)))

def term.of(m: Mods, +entry: String) -> Result<&2, &2, String, T.Term2()>:
  match m:
    case Mods{+mods, errs}:
      match errs:
        case Nil{}:
          resolved(Bd.main(mods, entry))
        case Con{e, rest}:
          Fail{lines(e <> rest)}

# From the modules' texts to main's lambda term, or the text of a refusal.
def term(srcs: List<&2, Src>, +entry: String) -> Result<&2, &2, String, T.Term2()>:
  term.of(all(srcs), entry)
