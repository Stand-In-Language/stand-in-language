# Prototype 2 of the fast evaluator: no rebuilt nodes, loops by doubling
# with early exit, borrowed code.
import Base
import ../../Spec.bend as S
import ../Telomare.bend as T

type Path is Data:
  PEnd{}
  PL{+r: Path}
  PR{+r: Path}

type Expr is Data:
  EGet{+p: Path}
  EAtom{}
  EPair{+a: Expr, +b: Expr}
  ECopy{}
  EIf{+t: Path, +b: Expr}
  EBr{+a: Expr, +b: Expr}

type Code is Data:
  X{+e: Expr}
  Same{}
  Then{+p: Code, +q: Code}
  Both{+p: Code, +q: Code}
  IfP{+t: Path, +b: Code}
  If{+t: Code, +b: Code}
  Br{+p: Code, +q: Code}
  Tw{+p: Code}
  Whl{+t: Path, +o: Code}
  Opt{+p: Code}
  TwW{+t: Path, +o: Code}
  Unl{+t: Path, +o: Code}
  TwU{+t: Path, +o: Code}

def isp(+p: Path, +d: S.D) -> Bool:
  match p d:
    case PEnd{} S.Atom{}:
      False{}
    case PEnd{} S.Pair{a, b}:
      True{}
    case PL{r} S.Pair{a, b}:
      isp(r, a)
    case PR{r} S.Pair{a, b}:
      isp(r, b)
    case PL{r} S.Atom{}:
      False{}
    case PR{r} S.Atom{}:
      False{}

def copy(+d: S.D) -> S.D:
  match d:
    case S.Atom{}:
      S.Atom{}
    case S.Pair{a, b}:
      S.Pair{a, b}

def getb(+p: Path, +d: S.D) -> S.D:
  match p d:
    case PEnd{} x:
      copy(x)
    case PL{PEnd{}} S.Pair{a, b}:
      a
    case PR{PEnd{}} S.Pair{a, b}:
      b
    case PL{r} S.Pair{a, b}:
      getb(r, a)
    case PR{r} S.Pair{a, b}:
      getb(r, b)
    case PL{r} S.Atom{}:
      S.Atom{}
    case PR{r} S.Atom{}:
      S.Atom{}

def build(+e: Expr, +d: S.D, c: Bool) -> S.D:
  match e:
    case EGet{p}:
      getb(p, d)
    case EAtom{}:
      S.Atom{}
    case EPair{a, b}:
      S.Pair{build(a, d, False{}), build(b, d, False{})}
    case ECopy{}:
      copy(d)
    case EIf{t, b}:
      build(b, d, isp(t, d))
    case EBr{a, b}:
      match c:
        case True{}:
          build(a, d, False{})
        case False{}:
          build(b, d, False{})

def pairq(d: S.D) -> Bool:
  match d:
    case S.Atom{}:
      False{}
    case S.Pair{a, b}:
      True{}

# r, once d is done with: the last reader of d, so that the builders borrow.
def fin(r: S.D, d: S.D) -> S.D:
  match d:
    case S.Atom{}:
      r
    case S.Pair{a, b}:
      r

def exec(+f: Code, +d: S.D, c: Bool) -> S.D:
  match f:
    case X{e}:
      fin(build(e, d, False{}), d)
    case Same{}:
      d
    case Then{p, q}:
      exec(q, exec(p, d, False{}), False{})
    case Both{p, q}:
      S.Pair{exec(p, d, False{}), exec(q, d, False{})}
    case IfP{t, b}:
      exec(b, d, isp(t, d))
    case If{t, b}:
      exec(b, d, pairq(exec(t, d, False{})))
    case Br{p, q}:
      match c:
        case True{}:
          exec(p, d, False{})
        case False{}:
          exec(q, d, False{})
    case Tw{p}:
      exec(p, exec(p, d, False{}), False{})
    case Whl{t, o}:
      exec(o, d, isp(t, d))
    case Opt{p}:
      match c:
        case True{}:
          exec(p, d, False{})
        case False{}:
          d
    case TwW{t, o}:
      +d1 = exec(o, d, True{})
      exec(o, d1, isp(t, d1))
    case Unl{t, o}:
      exec(o, d, Bool.not(isp(t, d)))
    case TwU{t, o}:
      +d1 = exec(o, d, True{})
      exec(o, d1, Bool.not(isp(t, d1)))

def cat(p: Path, q: Path) -> Path:
  match p:
    case PEnd{}:
      q
    case PL{r}:
      PL{cat(r, q)}
    case PR{r}:
      PR{cat(r, q)}

def mk_both(a: Code, b: Code) -> Code:
  match a b:
    case X{e1} X{e2}:
      X{EPair{e1, e2}}
    case X{e1} Same{}:
      X{EPair{e1, ECopy{}}}
    case Same{} X{e2}:
      X{EPair{ECopy{}, e2}}
    case Same{} Same{}:
      X{EPair{ECopy{}, ECopy{}}}
    case x y:
      Both{x, y}

def mk_then(a: Code, b: Code) -> Code:
  match a b:
    case Same{} y:
      y
    case x Same{}:
      x
    case X{EGet{p1}} X{EGet{p2}}:
      X{EGet{cat(p1, p2)}}
    case x y:
      Then{x, y}

def mk_if(t: Code, b: Code) -> Code:
  match t b:
    case X{EGet{p}} Br{X{e1}, X{e2}}:
      X{EIf{p, EBr{e1, e2}}}
    case Same{} Br{X{e1}, X{e2}}:
      X{EIf{PEnd{}, EBr{e1, e2}}}
    case X{EGet{p}} y:
      IfP{p, y}
    case Same{} y:
      IfP{PEnd{}, y}
    case x y:
      If{x, y}

def mk_twice(c: Code) -> Code:
  match c:
    case Whl{+t, Opt{x}}:
      Whl{t, Opt{TwW{t, Opt{x}}}}
    case Unl{+t, Opt{x}}:
      Unl{t, Opt{TwU{t, Opt{x}}}}
    case IfP{+t, Br{p, Same{}}}:
      Whl{t, Opt{TwW{t, Opt{p}}}}
    case IfP{+t, Br{Same{}, q}}:
      Unl{t, Opt{TwU{t, Opt{q}}}}
    case x:
      Tw{x}

def compile(f: T.Program) -> Code:
  match f:
    case T.Same{}:
      Same{}
    case T.Drop{}:
      X{EAtom{}}
    case T.Both{p, q}:
      mk_both(compile(p), compile(q))
    case T.Left{}:
      X{EGet{PL{PEnd{}}}}
    case T.Right{}:
      X{EGet{PR{PEnd{}}}}
    case T.Then{p, q}:
      mk_then(compile(p), compile(q))
    case T.If{t, b}:
      mk_if(compile(t), compile(b))
    case T.Br{p, q}:
      Br{compile(p), compile(q)}
    case T.Twice{p}:
      mk_twice(compile(p))

def done(r: S.D, f: Code) -> S.D:
  match f:
    case X{e}:
      r
    case Same{}:
      r
    case Then{p, q}:
      r
    case Both{p, q}:
      r
    case IfP{t, b}:
      r
    case If{t, b}:
      r
    case Br{p, q}:
      r
    case Tw{p}:
      r
    case Whl{t, o}:
      r
    case Opt{p}:
      r
    case TwW{t, o}:
      r
    case Unl{t, o}:
      r
    case TwU{t, o}:
      r

def go(+c: Code, +d: S.D) -> S.D:
  done(exec(c, d, False{}), c)

def one(+p: T.Program, +d: S.D) -> S.D:
  go(compile(p), d)
