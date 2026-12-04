# The Telomare language: its text, read into the floor (Spec.bend's F), and
# the notation of data on the lines of a session. impl/GUIDE.md is the guide.
#
#   text --chars--> classes --lex--> tokens --parse--> E --to_f--> S.F
#
# Everything here is plain structural recursion: no fuel, nothing unsafe.
import Base
import ../../Spec.bend as S

# Characters
# ----------

def b2u(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

# the class of a character: 2 digit, 3 letter, 5 space, 6 newline, 0 other
def cls(+x: U32) -> U32:
  +dig = b2u(U32.is_lt((x - 48 : U32), 10))
  +low = b2u(U32.is_lt((x - 97 : U32), 26))
  +upp = b2u(U32.is_lt((x - 65 : U32), 26))
  +und = b2u(U32.is_eq(x, 95))
  +spc = b2u(U32.is_eq(x, 32))
  +tab = b2u(U32.is_eq(x, 9))
  +ret = b2u(U32.is_eq(x, 13))
  +nln = b2u(U32.is_eq(x, 10))
  +let = (low + upp + und : U32)
  +spa = (spc + tab + ret : U32)
  (dig * 2 + let * 3 + spa * 5 + nln * 6 : U32)

type Ch is Data:
  Ch{+k: U32, +x: U32}

def chars(s: String) -> List<&2, Ch>:
  match s:
    case SNil{}:
      []
    case SCon{Chr{+x}, t}:
      Ch{cls(x), x} <> chars(t)

# Tokens
# ------

type Tok is Data:
  TId{+s: String}
  TNum{+n: Nat}
  TSym{+x: U32}
  TStr{+s: String}

# what the lexer is in the middle of (names and strings held reversed)
type LSt is Data:
  LNone{}
  LId{+s: String}
  LNum{+n: Nat}
  LCom{}
  LStr{+s: String}

def flush(st: LSt, acc: List<&2, Tok>) -> List<&2, Tok>:
  match st:
    case LNone{}:
      acc
    case LId{s}:
      TId{String.reverse(s)} <> acc
    case LNum{n}:
      TNum{n} <> acc
    case LCom{}:
      acc
    case LStr{s}:
      TStr{String.reverse(s)} <> acc

def digit(x: U32) -> Nat:
  U32.to_nat((x - 48 : U32))

# tokens, last first
def lex(cs: List<&2, Ch>, st: LSt, acc: List<&2, Tok>) -> List<&2, Tok>:
  match cs st:
    case Nil{} st:
      flush(st, acc)
    case Con{Ch{6, x}, t} LCom{}:
      lex(t, LNone{}, acc)
    case Con{Ch{k, x}, t} LCom{}:
      lex(t, LCom{}, acc)
    case Con{Ch{k, 34}, t} LStr{s}:
      lex(t, LNone{}, TStr{String.reverse(s)} <> acc)
    case Con{Ch{k, x}, t} LStr{s}:
      lex(t, LStr{SCon{Chr{x}, s}}, acc)
    case Con{Ch{3, x}, t} LId{s}:
      lex(t, LId{SCon{Chr{x}, s}}, acc)
    case Con{Ch{2, x}, t} LId{s}:
      lex(t, LId{SCon{Chr{x}, s}}, acc)
    case Con{Ch{2, x}, t} LNum{n}:
      lex(t, LNum{Nat.add(Nat.mul(n, 10n), digit(x))}, acc)
    case Con{Ch{3, x}, t} st:
      lex(t, LId{SCon{Chr{x}, SNil{}}}, flush(st, acc))
    case Con{Ch{2, x}, t} st:
      lex(t, LNum{digit(x)}, flush(st, acc))
    case Con{Ch{5, x}, t} st:
      lex(t, LNone{}, flush(st, acc))
    case Con{Ch{6, x}, t} st:
      lex(t, LNone{}, flush(st, acc))
    case Con{Ch{k, 35}, t} st:
      lex(t, LCom{}, flush(st, acc))
    case Con{Ch{k, 34}, t} st:
      lex(t, LStr{SNil{}}, flush(st, acc))
    case Con{Ch{k, x}, t} st:
      lex(t, LNone{}, TSym{x} <> flush(st, acc))

def rev_toks(xs: List<&2, Tok>, acc: List<&2, Tok>) -> List<&2, Tok>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      rev_toks(t, h <> acc)

def tokens(s: String) -> List<&2, Tok>:
  rev_toks(lex(chars(s), LNone{}, []), [])

# Expressions
# -----------

type E is Data:
  ESame{}
  EDrop{}
  ELeft{}
  ERight{}
  EBoth{+a: E, +b: E}
  EThen{+a: E, +b: E}
  EIf{+t: E, +a: E, +b: E}
  ETwice{+a: E}
  ETimes{+a: E, +n: Nat}
  EPow{+a: E, +n: Nat}
  ENum{+n: Nat}
  EStr{+s: String}

type Def is Data:
  Def{+name: String, +e: E}

# what a bracket is building: its kind (0 a definition, 1 round, 2 if,
# 3 twice, 4 square), its finished parts and the pieces of the part it is
# in, both last first
type Fr is Data:
  Fr{+k: U32, +args: List<&2, E>, +seq: List<&2, E>}

def str_eq(a: String, b: String) -> Bool:
  match a b:
    case SNil{} SNil{}:
      True{}
    case SNil{} SCon{c, u}:
      False{}
    case SCon{c, t} SNil{}:
      False{}
    case SCon{Chr{x}, t} SCon{Chr{y}, u}:
      Bool.and(U32.is_eq(x, y), str_eq(t, u))

type ME is Data:
  NoE{}
  SoE{+e: E}

def pick_e(b: Bool, e: E, m: ME) -> ME:
  match b:
    case True{}:
      SoE{e}
    case False{}:
      m

def lookup(env: List<&2, Def>, +name: String) -> ME:
  match env:
    case Nil{}:
      NoE{}
    case Con{Def{n, e}, r}:
      pick_e(str_eq(n, name), e, lookup(r, name))

def seq_go(xs: List<&2, E>, acc: E) -> E:
  match xs:
    case Nil{}:
      acc
    case Con{y, r}:
      seq_go(r, EThen{y, acc})

# pieces (last first) in a row: the first, then the next, ...
def seq_of(xs: List<&2, E>) -> E:
  match xs:
    case Nil{}:
      ESame{}
    case Con{x, r}:
      seq_go(r, x)

# the parts so far, with the part being written if it has anything in it
def args_of(fr: Fr) -> List<&2, E>:
  match fr:
    case Fr{k, args, Nil{}}:
      args
    case Fr{k, args, Con{x, r}}:
      seq_go(r, x) <> args

def list_of(xs: List<&2, E>, acc: E) -> E:
  match xs:
    case Nil{}:
      acc
    case Con{x, r}:
      list_of(r, EBoth{x, acc})

# what a closed bracket stands for (parts last first)
def node(k: U32, args: List<&2, E>) -> E:
  match k args:
    case 1 Nil{}:
      EDrop{}
    case 1 Con{a, Nil{}}:
      a
    case 1 Con{b, Con{a, Nil{}}}:
      EBoth{a, b}
    case 2 Con{q, Con{p, Con{t, Nil{}}}}:
      EIf{t, p, q}
    case 3 Con{a, Nil{}}:
      ETwice{a}
    case 4 xs:
      list_of(xs, EDrop{})
    case _ xs:
      ESame{}

def node_err(k: U32, args: List<&2, E>, errs: List<&2, String>) -> List<&2, String>:
  match k args:
    case 1 Nil{}:
      errs
    case 1 Con{a, Nil{}}:
      errs
    case 1 Con{b, Con{a, Nil{}}}:
      errs
    case 1 xs:
      "( ) takes one part, or two for a pair" <> errs
    case 2 Con{q, Con{p, Con{t, Nil{}}}}:
      errs
    case 2 xs:
      "if( ) takes three parts: if(test, then, else)" <> errs
    case 3 Con{a, Nil{}}:
      errs
    case 3 xs:
      "twice( ) takes one part" <> errs
    case 4 xs:
      errs
    case _ xs:
      "a bracket closed that was not opened" <> errs

def push(fr: Fr, e: E) -> Fr:
  match fr:
    case Fr{k, args, seq}:
      Fr{k, args, e <> seq}

def comma(+fr: Fr) -> Fr:
  match fr:
    case Fr{k, args, seq}:
      Fr{k, args_of(fr), []}

def close(+fr: Fr) -> E:
  match fr:
    case Fr{k, args, seq}:
      node(k, args_of(fr))

def close_err(+fr: Fr, errs: List<&2, String>) -> List<&2, String>:
  match fr:
    case Fr{k, args, seq}:
      node_err(k, args_of(fr), errs)

def times_1(seq: List<&2, E>, n: Nat) -> List<&2, E>:
  match seq:
    case Nil{}:
      []
    case Con{x, r}:
      ETimes{x, n} <> r

def times(fr: Fr, n: Nat) -> Fr:
  match fr:
    case Fr{k, args, seq}:
      Fr{k, args, times_1(seq, n)}

def pow_1(seq: List<&2, E>, n: Nat) -> List<&2, E>:
  match seq:
    case Nil{}:
      []
    case Con{x, r}:
      EPow{x, n} <> r

def pow(fr: Fr, n: Nat) -> Fr:
  match fr:
    case Fr{k, args, seq}:
      Fr{k, args, pow_1(seq, n)}

def ref_e(m: ME) -> E:
  match m:
    case NoE{}:
      ESame{}
    case SoE{e}:
      e

def ref_err(m: ME, name: String, errs: List<&2, String>) -> List<&2, String>:
  match m:
    case NoE{}:
      String.append("unknown name: ", name) <> errs
    case SoE{e}:
      errs

def open_err(st: List<&2, Fr>, errs: List<&2, String>) -> List<&2, String>:
  match st:
    case Nil{}:
      errs
    case Con{f, r}:
      "a bracket is not closed" <> errs

# what parsing gives: the definitions, last first, and what was wrong
type Parsed is Data:
  Parsed{+env: List<&2, Def>, +errs: List<&2, String>}

# name: the definition being read; fr: its innermost open bracket; st: the
# brackets around that one
def parse(ts: List<&2, Tok>, +name: String, +fr: Fr, +st: List<&2, Fr>,
  +env: List<&2, Def>, +errs: List<&2, String>) -> Parsed:
  match ts st:
    case Nil{} st:
      Parsed{Def{name, close(Fr{1, [], args_of(fr)})} <> env, open_err(st, errs)}
    case Con{TId{s}, Con{TSym{61}, r}} st:
      parse(r, s, Fr{0, [], []}, [],
        Def{name, close(Fr{1, [], args_of(fr)})} <> env, open_err(st, errs))
    case Con{TId{"if"}, Con{TSym{40}, r}} st:
      parse(r, name, Fr{2, [], []}, fr <> st, env, errs)
    case Con{TId{"twice"}, Con{TSym{40}, r}} st:
      parse(r, name, Fr{3, [], []}, fr <> st, env, errs)
    case Con{TId{"same"}, r} st:
      parse(r, name, push(fr, ESame{}), st, env, errs)
    case Con{TId{"drop"}, r} st:
      parse(r, name, push(fr, EDrop{}), st, env, errs)
    case Con{TId{"left"}, r} st:
      parse(r, name, push(fr, ELeft{}), st, env, errs)
    case Con{TId{"right"}, r} st:
      parse(r, name, push(fr, ERight{}), st, env, errs)
    case Con{TId{+s}, r} st:
      parse(r, name, push(fr, ref_e(lookup(env, s))), st, env,
        ref_err(lookup(env, s), s, errs))
    case Con{TNum{n}, r} st:
      parse(r, name, push(fr, ENum{n}), st, env, errs)
    case Con{TStr{s}, r} st:
      parse(r, name, push(fr, EStr{s}), st, env, errs)
    case Con{TSym{40}, r} st:
      parse(r, name, Fr{1, [], []}, fr <> st, env, errs)
    case Con{TSym{91}, r} st:
      parse(r, name, Fr{4, [], []}, fr <> st, env, errs)
    case Con{TSym{44}, r} st:
      parse(r, name, comma(fr), st, env, errs)
    case Con{TSym{59}, r} st:
      parse(r, name, fr, st, env, errs)
    case Con{TSym{41}, r} Con{up, rest}:
      parse(r, name, push(up, close(fr)), rest, env, close_err(fr, errs))
    case Con{TSym{93}, r} Con{up, rest}:
      parse(r, name, push(up, close(fr)), rest, env, close_err(fr, errs))
    case Con{TSym{41}, r} Nil{}:
      parse(r, name, fr, [], env, "a ) with no ( before it" <> errs)
    case Con{TSym{93}, r} Nil{}:
      parse(r, name, fr, [], env, "a ] with no [ before it" <> errs)
    case Con{TSym{42}, Con{TNum{n}, r}} st:
      parse(r, name, times(fr, n), st, env, errs)
    case Con{TSym{94}, Con{TNum{n}, r}} st:
      parse(r, name, pow(fr, n), st, env, errs)
    case Con{TSym{x}, r} st:
      parse(r, name, fr, st, env,
        String.append("a character with no meaning here: ", SCon{Chr{x}, SNil{}}) <> errs)

def parse_text(s: String) -> Parsed:
  parse(tokens(s), "", Fr{0, [], []}, [], [], [])

