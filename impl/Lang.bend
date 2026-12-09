# The Telomare language: its text, read into the floor (Spec.bend's F), and
# the notation of data on the lines of a session. impl/GUIDE.md is the guide.
#
#   text --chars--> classes --lex--> tokens --parse--> E --to_f--> S.Form (a body with no definitions: S.F{[], body})
#
# Everything here is plain structural recursion: no fuel, nothing unsafe.
import Base
import ../Spec.bend as S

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
  TKw{+k: U32}
  TNum{+n: Nat}
  TSym{+x: U32}
  TStr{+s: String}
  TDef{+s: String}
  TOpen{+k: U32}
  TClose{}
  TComma{}
  TTimes{+n: Nat}
  TPow{+n: Nat}

# the words of the language: 1 same, 2 drop, 3 left, 4 right, 5 if, 6 twice
def kw(s: String) -> U32:
  match s:
    case "same":
      1
    case "drop":
      2
    case "left":
      3
    case "right":
      4
    case "if":
      5
    case "twice":
      6
    case _:
      0

def word(k: U32, s: String) -> Tok:
  match k:
    case 0:
      TId{s}
    case k:
      TKw{k}

# what the lexer is in the middle of (names and strings held reversed)
type LSt is Data:
  LNone{}
  LId{+s: String}
  LNum{+n: Nat}
  LCom{}
  LStr{+s: String}

def name_tok(+s: String) -> Tok:
  word(kw(s), s)

def flush(st: LSt, acc: List<&2, Tok>) -> List<&2, Tok>:
  match st:
    case LNone{}:
      acc
    case LId{s}:
      name_tok(String.reverse(s)) <> acc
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

# a token on its own
def fuse1(a: Tok) -> Tok:
  match a:
    case TSym{40}:
      TOpen{1}
    case TSym{91}:
      TOpen{4}
    case TSym{41}:
      TClose{}
    case TSym{93}:
      TClose{}
    case TSym{44}:
      TComma{}
    case a:
      a

# `name =`, `if(`, `twice(`, `* n` and `^ n` are one token each; `;` is none
def fuse(ts: List<&2, Tok>) -> List<&2, Tok>:
  match ts:
    case Nil{}:
      []
    case Con{TId{s}, Con{TSym{61}, r}}:
      TDef{s} <> fuse(r)
    case Con{TKw{5}, Con{TSym{40}, r}}:
      TOpen{2} <> fuse(r)
    case Con{TKw{6}, Con{TSym{40}, r}}:
      TOpen{3} <> fuse(r)
    case Con{TSym{42}, Con{TNum{n}, r}}:
      TTimes{n} <> fuse(r)
    case Con{TSym{94}, Con{TNum{n}, r}}:
      TPow{n} <> fuse(r)
    case Con{TSym{59}, r}:
      fuse(r)
    case Con{a, r}:
      fuse1(a) <> fuse(r)

def rev_toks(xs: List<&2, Tok>, acc: List<&2, Tok>) -> List<&2, Tok>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      rev_toks(t, h <> acc)

def tokens(s: String) -> List<&2, Tok>:
  fuse(rev_toks(lex(chars(s), LNone{}, []), []))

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

def kw_e(k: U32) -> E:
  match k:
    case 1:
      ESame{}
    case 2:
      EDrop{}
    case 3:
      ELeft{}
    case 4:
      ERight{}
    case _:
      ESame{}

def kw_err(k: U32, errs: List<&2, String>) -> List<&2, String>:
  match k:
    case 1:
      errs
    case 2:
      errs
    case 3:
      errs
    case 4:
      errs
    case _:
      "if and twice take brackets: if(test, then, else), twice(f)" <> errs

# what parsing gives: the definitions, last first, and what was wrong
type Parsed is Data:
  Parsed{+env: List<&2, Def>, +errs: List<&2, String>}

def end_def(+name: String, +fr: Fr, env: List<&2, Def>) -> List<&2, Def>:
  Def{name, close(Fr{1, [], args_of(fr)})} <> env

# name: the definition being read; fr: its innermost open bracket; st: the
# brackets around that one
def parse(ts: List<&2, Tok>, +name: String, +fr: Fr, +st: List<&2, Fr>,
  +env: List<&2, Def>, +errs: List<&2, String>) -> Parsed:
  match ts st:
    case Nil{} st:
      Parsed{end_def(name, fr, env), open_err(st, errs)}
    case Con{TDef{s}, r} st:
      parse(r, s, Fr{0, [], []}, [], end_def(name, fr, env), open_err(st, errs))
    case Con{TOpen{k}, r} st:
      parse(r, name, Fr{k, [], []}, fr <> st, env, errs)
    case Con{TKw{+k}, r} st:
      parse(r, name, push(fr, kw_e(k)), st, env, kw_err(k, errs))
    case Con{TId{+s}, r} st:
      parse(r, name, push(fr, ref_e(lookup(env, s))), st, env,
        ref_err(lookup(env, s), s, errs))
    case Con{TNum{n}, r} st:
      parse(r, name, push(fr, ENum{n}), st, env, errs)
    case Con{TStr{s}, r} st:
      parse(r, name, push(fr, EStr{s}), st, env, errs)
    case Con{TComma{}, r} st:
      parse(r, name, comma(fr), st, env, errs)
    case Con{TClose{}, r} Con{up, rest}:
      parse(r, name, push(up, close(fr)), rest, env, close_err(fr, errs))
    case Con{TClose{}, r} Nil{}:
      parse(r, name, fr, [], env, "a bracket closed that was not opened" <> errs)
    case Con{TTimes{n}, r} st:
      parse(r, name, times(fr, n), st, env, errs)
    case Con{TPow{n}, r} st:
      parse(r, name, pow(fr, n), st, env, errs)
    case Con{TSym{x}, r} st:
      parse(r, name, fr, st, env,
        String.append("a character with no meaning here: ", SCon{Chr{x}, SNil{}}) <> errs)

def parse_text(s: String) -> Parsed:
  parse(tokens(s), "", Fr{0, [], []}, [], [], [])

# Into the floor
# --------------

def f_num(n: Nat) -> S.Form:
  match n:
    case 0n:
      S.Drop{}
    case 1n+p:
      S.Both{f_num(p), S.Drop{}}

def f_str(s: String) -> S.Form:
  match s:
    case SNil{}:
      S.Drop{}
    case SCon{Chr{x}, t}:
      S.Both{f_num(U32.to_nat(x)), f_str(t)}

def f_pow(+f: S.Form, k: Nat) -> S.Form:
  match k:
    case 0n:
      f
    case 1n+z:
      S.Twice{f_pow(f, z)}

type MF is Data:
  NoF{}
  SoF{+f: S.Form}

# one more binary digit of a count: double what there is, and add one
def f_step(acc: MF, bit: U32, f: S.Form) -> MF:
  match acc bit:
    case NoF{} 0:
      NoF{}
    case NoF{} _:
      SoF{f}
    case SoF{a} 0:
      SoF{S.Twice{a}}
    case SoF{a} _:
      SoF{S.Then{S.Twice{a}, f}}

def f_bits(+i: Nat, +n: U32, +f: S.Form, acc: MF) -> MF:
  match i:
    case 0n:
      acc
    case 1n+z:
      +sh = (n >> z : U32)
      f_bits(z, n, f, f_step(acc, (sh .&. 1 : U32), f))

def f_done(m: MF) -> S.Form:
  match m:
    case NoF{}:
      S.Same{}
    case SoF{f}:
      f

# f, n times in a row: doublings and thens, by the binary digits of n
def f_times(f: S.Form, n: Nat) -> S.Form:
  f_done(f_bits(32n, U32.from_nat(n), f, NoF{}))

def to_f(e: E) -> S.Form:
  match e:
    case ESame{}:
      S.Same{}
    case EDrop{}:
      S.Drop{}
    case ELeft{}:
      S.Left{}
    case ERight{}:
      S.Right{}
    case EBoth{a, b}:
      S.Both{to_f(a), to_f(b)}
    case EThen{a, b}:
      S.Then{to_f(a), to_f(b)}
    case EIf{t, a, b}:
      S.If{to_f(t), to_f(a), to_f(b)}
    case ETwice{a}:
      S.Twice{to_f(a)}
    case ETimes{a, n}:
      f_times(to_f(a), n)
    case EPow{a, n}:
      f_pow(to_f(a), n)
    case ENum{n}:
      f_num(n)
    case EStr{s}:
      f_str(s)

# the program of a text: `main`, or else the last definition
def main_of(found: ME, env: List<&2, Def>) -> E:
  match found env:
    case SoE{e} env:
      e
    case NoE{} Nil{}:
      ESame{}
    case NoE{} Con{Def{n, e}, r}:
      e

def program(+env: List<&2, Def>) -> S.F:
  S.F{[], to_f(main_of(lookup(env, "main"), env))}

# Data
# ----

def d_num(n: Nat, acc: S.D) -> S.D:
  match n:
    case 0n:
      acc
    case 1n+p:
      d_num(p, S.Pair{acc, S.Atom{}})

def d_str(s: String) -> S.D:
  match s:
    case SNil{}:
      S.Atom{}
    case SCon{Chr{x}, t}:
      S.Pair{d_num(U32.to_nat(x), S.Atom{}), d_str(t)}

# a datum written out: numbers, strings, pairs and lists of them
def is_lit(e: E) -> Bool:
  match e:
    case ESame{}:
      False{}
    case EDrop{}:
      True{}
    case ELeft{}:
      False{}
    case ERight{}:
      False{}
    case EBoth{a, b}:
      Bool.and(is_lit(a), is_lit(b))
    case EThen{a, b}:
      False{}
    case EIf{t, a, b}:
      False{}
    case ETwice{a}:
      False{}
    case ETimes{a, n}:
      False{}
    case EPow{a, n}:
      False{}
    case ENum{n}:
      True{}
    case EStr{s}:
      True{}

def to_d(e: E) -> S.D:
  match e:
    case ESame{}:
      S.Atom{}
    case EDrop{}:
      S.Atom{}
    case ELeft{}:
      S.Atom{}
    case ERight{}:
      S.Atom{}
    case EBoth{a, b}:
      S.Pair{to_d(a), to_d(b)}
    case EThen{a, b}:
      S.Atom{}
    case EIf{t, a, b}:
      S.Atom{}
    case ETwice{a}:
      S.Atom{}
    case ETimes{a, n}:
      S.Atom{}
    case EPow{a, n}:
      S.Atom{}
    case ENum{n}:
      d_num(n, S.Atom{})
    case EStr{s}:
      d_str(s)

# a line of a session, read: its datum, and whether the line was one
type Line is Data:
  Line{+d: S.D, +ok: Bool}

def no_errs(errs: List<&2, String>) -> Bool:
  match errs:
    case Nil{}:
      True{}
    case Con{e, r}:
      False{}

def line_of(p: Parsed) -> Line:
  match p:
    case Parsed{+env, errs}:
      +e = main_of(NoE{}, env)
      Line{to_d(e), Bool.and(no_errs(errs), is_lit(e))}

def read_line(s: String) -> Line:
  line_of(parse_text(s))

# Showing
# -------

def rep_str(n: Nat, +s: String, acc: String) -> String:
  match n:
    case 0n:
      acc
    case 1n+p:
      rep_str(p, s, String.append(s, acc))

# pieces of the text of d, last first. k counts the `(.., 0)` wrapped
# around d so far: an atom under k of them is the number k.
def show_go(d: S.D, +k: U32, acc: List<&2, String>) -> List<&2, String>:
  match d:
    case S.Atom{}:
      U32.show(k) <> acc
    case S.Pair{a, S.Atom{}}:
      show_go(a, (k + 1 : U32), acc)
    case S.Pair{a, b}:
      String.append(")", rep_str(U32.to_nat(k), ", 0)", ""))
        <> show_go(b, 0, ", " <> show_go(a, 0, rep_str(U32.to_nat(k), "(", "(") <> acc))

def cat_rev(ps: List<&2, String>, acc: String) -> String:
  match ps:
    case Nil{}:
      acc
    case Con{p, r}:
      cat_rev(r, String.append(p, acc))

def show(d: S.D) -> String:
  cat_rev(show_go(d, 0, []), "")

# as text: a list of numbers read as characters; anything else as data
type MU is Data:
  NoU{}
  SoU{+x: U32}

def num_of(d: S.D, k: U32) -> MU:
  match d:
    case S.Atom{}:
      SoU{k}
    case S.Pair{a, S.Atom{}}:
      num_of(a, (k + 1 : U32))
    case S.Pair{a, b}:
      NoU{}

type MS is Data:
  NoS{}
  SoS{+s: String}

def text_cons(h: MU, t: MS) -> MS:
  match h t:
    case SoU{x} SoS{s}:
      SoS{SCon{Chr{x}, s}}
    case SoU{x} NoS{}:
      NoS{}
    case NoU{} t:
      NoS{}

def text_of(d: S.D) -> MS:
  match d:
    case S.Atom{}:
      SoS{SNil{}}
    case S.Pair{h, t}:
      text_cons(num_of(h, 0), text_of(t))

def text_or(m: MS, +d: S.D) -> String:
  match m:
    case NoS{}:
      show(d)
    case SoS{s}:
      s

def show_text(+d: S.D) -> String:
  text_or(text_of(d), d)
