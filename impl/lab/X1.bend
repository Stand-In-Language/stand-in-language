# Prototype of the fast evaluator (no proofs yet): measure before proving.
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
  Rep{+n: Nat, +b: Code}
  It{+p: Code}
  Whl{+n: Nat, +t: Path, +b: Code}
  Wh{+t: Path, +p: Code}
  Unl{+n: Nat, +t: Path, +b: Code}
  Un{+t: Path, +p: Code}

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

def exec(+f: Code, +k: Nat, +d: S.D, c: Bool) -> S.D:
  match f:
    case X{e}:
      build(e, d, False{})
    case Same{}:
      d
    case Then{p, q}:
      exec(q, 0n, exec(p, 0n, d, False{}), False{})
    case Both{p, q}:
      S.Pair{exec(p, 0n, d, False{}), exec(q, 0n, d, False{})}
    case IfP{t, b}:
      exec(b, 0n, d, isp(t, d))
    case If{t, b}:
      exec(b, 0n, d, pairq(exec(t, 0n, d, False{})))
    case Br{p, q}:
      match c:
        case True{}:
          exec(p, 0n, d, False{})
        case False{}:
          exec(q, 0n, d, False{})
    case Rep{n, b}:
      exec(b, n, d, False{})
    case It{p}:
      match k:
        case 0n:
          d
        case 1n+j:
          exec(It{p}, j, exec(p, 0n, d, False{}), False{})
    case Whl{n, t, b}:
      exec(b, n, d, isp(t, d))
    case Wh{t, p}:
      match k c:
        case 1n+j True{}:
          +d1 = exec(p, 0n, d, False{})
          exec(Wh{t, p}, j, d1, isp(t, d1))
        case _ _:
          d
    case Unl{n, t, b}:
      exec(b, n, d, isp(t, d))
    case Un{t, p}:
      match k c:
        case 1n+j False{}:
          +d1 = exec(p, 0n, d, False{})
          exec(Un{t, p}, j, d1, isp(t, d1))
        case _ _:
          d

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

def mk_br(a: Code, b: Code) -> Code:
  Br{a, b}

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
    case Rep{n, b}:
      Rep{Nat.add(n, n), b}
    case Whl{n, t, b}:
      Whl{Nat.add(n, n), t, b}
    case Unl{n, t, b}:
      Unl{Nat.add(n, n), t, b}
    case IfP{t, Br{p, Same{}}}:
      Whl{2n, t, Wh{t, p}}
    case IfP{t, Br{Same{}, q}}:
      Unl{2n, t, Un{t, q}}
    case x:
      Rep{2n, It{x}}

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
      mk_br(compile(p), compile(q))
    case T.Twice{p}:
      mk_twice(compile(p))

def one(+p: T.Program, +d: S.D) -> S.D:
  exec(compile(p), 0n, d, False{})
