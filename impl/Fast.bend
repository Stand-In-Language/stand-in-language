# The fast evaluator means what `sem` means:
#   T.exec(T.code(T.compile(p)), d, T.pairq(c)) == T.sem(p, d, c)
# and so T.one(p, d) == T.sem(p, d, Atom).
#
# One lemma for each maker of the compiler (mk_both, mk_then, mk_if, mk_alt,
# mk_twice), then induction over the program.
import Base
import ../Spec.bend as S
import ./Telomare.bend as T
import ./Order.bend as O

# Paths
# -----

law get_atom:
  for +p: T.Path
  {S.Atom{} == T.get(p, S.Atom{}) : S.D}

def get_atom(p):
  match p:
    case T.PEnd{}:
      {==}
    case T.PL{r}:
      get_atom(r)
    case T.PR{r}:
      get_atom(r)

law get_cat:
  for +p: T.Path
  for +q: T.Path
  for +d: S.D
  {T.get(T.cat(p, q), d) == T.get(q, T.get(p, d)) : S.D}

def get_cat(p, q, d):
  match p:
    case T.PEnd{}:
      {==}
    case T.PL{r}:
      get_cat(r, q, S.left(d))
    case T.PR{r}:
      get_cat(r, q, S.right(d))

# the borrowed test sees what the walk would fetch
law isp_ok:
  for +p: T.Path
  for +d: S.D
  {T.isp(p, d) == T.pairq(T.get(p, d)) : Bool}

def isp_ok(p, d):
  match p d:
    case T.PEnd{} S.Atom{}:
      {==}
    case T.PEnd{} S.Pair{a, b}:
      {==}
    case T.PL{r} S.Atom{}:
      %get_atom(r) : {False{} == T.pairq(_) : Bool}
      {==}
    case T.PL{r} S.Pair{a, b}:
      isp_ok(r, a)
    case T.PR{r} S.Atom{}:
      %get_atom(r) : {False{} == T.pairq(_) : Bool}
      {==}
    case T.PR{r} S.Pair{a, b}:
      isp_ok(r, b)

law on_ok:
  for +r: T.Path
  for +x: T.Code
  for +d: S.D
  {T.exec(T.on(r, x), d, False{}) == T.exec(x, T.get(r, d), False{}) : S.D}

def on_ok(r, x, d):
  match r:
    case T.PEnd{}:
      {==}
    case T.PL{s}:
      {==}
    case T.PR{s}:
      {==}

# Both
# ----

# what a side stands for
def sidesem(a: T.Side, +d: S.D) -> S.D:
  match a:
    case T.SL{c}:
      T.exec(c, S.left(d), False{})
    case T.SR{c}:
      T.exec(c, S.right(d), False{})
    case T.SN{}:
      S.Atom{}
    case T.SX{c}:
      T.exec(c, d, False{})

law side_ok:
  for +s: T.Shape
  for +d: S.D
  {sidesem(T.side(s), d) == T.exec(T.code(s), d, False{}) : S.D}

def side_ok(s, d):
  match s:
    case T.HGet{p}:
      match p:
        case T.PEnd{}:
          {==}
        case T.PL{r}:
          {==}
        case T.PR{r}:
          {==}
    case T.HNil{}:
      {==}
    case T.HOn{p, x}:
      match p:
        case T.PEnd{}:
          {==}
        case T.PL{r}:
          on_ok(r, x, S.left(d))
        case T.PR{r}:
          on_ok(r, x, S.right(d))
    case T.HOptT{x}:
      {==}
    case T.HOptF{x}:
      {==}
    case T.HWhen{t, x}:
      {==}
    case T.HUnls{t, x}:
      {==}
    case T.HWhenG{t, x}:
      {==}
    case T.HUnlsG{t, x}:
      {==}
    case T.HAny{c}:
      {==}

law both_ok:
  for +a: T.Side
  for +b: T.Side
  for +d: S.D
  for +c: Bool
  {T.exec(T.code(T.both(a, b)), d, c)
    == S.Pair{sidesem(a, d), sidesem(b, d)} : S.D}

def both_ok(a, b, d, c):
  match a b:
    case T.SL{x} T.SL{y}:
      {==}
    case T.SL{x} T.SR{y}:
      match d:
        case S.Atom{}:
          {==}
        case S.Pair{u, v}:
          {==}
    case T.SL{x} T.SN{}:
      {==}
    case T.SL{x} T.SX{y}:
      {==}
    case T.SR{x} T.SL{y}:
      match d:
        case S.Atom{}:
          {==}
        case S.Pair{u, v}:
          {==}
    case T.SR{x} T.SR{y}:
      {==}
    case T.SR{x} T.SN{}:
      {==}
    case T.SR{x} T.SX{y}:
      {==}
    case T.SN{} T.SL{y}:
      {==}
    case T.SN{} T.SR{y}:
      {==}
    case T.SN{} T.SN{}:
      {==}
    case T.SN{} T.SX{y}:
      {==}
    case T.SX{x} T.SL{y}:
      {==}
    case T.SX{x} T.SR{y}:
      {==}
    case T.SX{x} T.SN{}:
      {==}
    case T.SX{x} T.SX{y}:
      {==}

law mk_both_ok:
  for +a: T.Shape
  for +b: T.Shape
  for +d: S.D
  for +c: Bool
  {T.exec(T.code(T.mk_both(a, b)), d, c)
    == S.Pair{T.exec(T.code(a), d, False{}), T.exec(T.code(b), d, False{})}
    : S.D}

def mk_both_ok(a, b, d, c):
  %side_ok(a, d) : {T.exec(T.code(T.mk_both(a, b)), d, c)
    == S.Pair{_, T.exec(T.code(b), d, False{})} : S.D}
  %side_ok(b, d) : {T.exec(T.code(T.mk_both(a, b)), d, c)
    == S.Pair{sidesem(T.side(a), d), _} : S.D}
  both_ok(T.side(a), T.side(b), d, c)

# Then
# ----

law then_get_ok:
  for +p: T.Path
  for +b: T.Shape
  for +d: S.D
  for +c: Bool
  {T.exec(T.code(T.then_get(p, b)), d, c)
    == T.exec(T.code(b), T.get(p, d), False{}) : S.D}

def then_get_ok(p, b, d, c):
  match b:
    case T.HGet{q}:
      get_cat(p, q, d)
    case T.HNil{}:
      {==}
    case T.HOn{q, y}:
      %get_cat(p, q, d) : {T.exec(y, T.get(T.cat(p, q), d), False{})
        == T.exec(y, _, False{}) : S.D}
      {==}
    case T.HOptT{x}:
      {==}
    case T.HOptF{x}:
      {==}
    case T.HWhen{t, x}:
      {==}
    case T.HUnls{t, x}:
      {==}
    case T.HWhenG{t, x}:
      {==}
    case T.HUnlsG{t, x}:
      {==}
    case T.HAny{k}:
      {==}

law mk_then_ok:
  for +a: T.Shape
  for +b: T.Shape
  for +d: S.D
  for +c: Bool
  {T.exec(T.code(T.mk_then(a, b)), d, c)
    == T.exec(T.code(b), T.exec(T.code(a), d, False{}), False{}) : S.D}

def mk_then_ok(a, b, d, c):
  match a:
    case T.HGet{p}:
      then_get_ok(p, b, d, c)
    case T.HNil{}:
      {==}
    case T.HOn{p, x}:
      {==}
    case T.HOptT{x}:
      {==}
    case T.HOptF{x}:
      {==}
    case T.HWhen{t, x}:
      {==}
    case T.HUnls{t, x}:
      {==}
    case T.HWhenG{t, x}:
      {==}
    case T.HUnlsG{t, x}:
      {==}
    case T.HAny{k}:
      {==}

# Br
# --

def pickb(c: Bool, x: S.D, y: S.D) -> S.D:
  match c:
    case True{}:
      x
    case False{}:
      y

law isid_ok:
  for +s: T.Shape
  for +d: S.D
  for +c: Bool
  for +e: {T.isid(s) == True{} : Bool}
  {d == T.exec(T.code(s), d, c) : S.D}

def isid_ok(s, d, c, e):
  match s:
    case T.HGet{p}:
      match p:
        case T.PEnd{}:
          {==}
        case T.PL{r}:
          Empty.absurd({d == T.exec(T.code(T.HGet{T.PL{r}}), d, c) : S.D},
            O.clash(e))
        case T.PR{r}:
          Empty.absurd({d == T.exec(T.code(T.HGet{T.PR{r}}), d, c) : S.D},
            O.clash(e))
    case T.HNil{}:
      Empty.absurd({d == T.exec(T.code(T.HNil{}), d, c) : S.D}, O.clash(e))
    case T.HOn{p, x}:
      Empty.absurd({d == T.exec(T.code(T.HOn{p, x}), d, c) : S.D}, O.clash(e))
    case T.HOptT{x}:
      Empty.absurd({d == T.exec(T.code(T.HOptT{x}), d, c) : S.D}, O.clash(e))
    case T.HOptF{x}:
      Empty.absurd({d == T.exec(T.code(T.HOptF{x}), d, c) : S.D}, O.clash(e))
    case T.HWhen{t, x}:
      Empty.absurd({d == T.exec(T.code(T.HWhen{t, x}), d, c) : S.D},
        O.clash(e))
    case T.HUnls{t, x}:
      Empty.absurd({d == T.exec(T.code(T.HUnls{t, x}), d, c) : S.D},
        O.clash(e))
    case T.HWhenG{t, x}:
      Empty.absurd({d == T.exec(T.code(T.HWhenG{t, x}), d, c) : S.D},
        O.clash(e))
    case T.HUnlsG{t, x}:
      Empty.absurd({d == T.exec(T.code(T.HUnlsG{t, x}), d, c) : S.D},
        O.clash(e))
    case T.HAny{k}:
      Empty.absurd({d == T.exec(T.code(T.HAny{k}), d, c) : S.D}, O.clash(e))

law alt_ok:
  for +ia: Bool
  for +ib: Bool
  for +a: T.Shape
  for +b: T.Shape
  for +d: S.D
  for +c: Bool
  for +ea: {T.isid(a) == ia : Bool}
  for +eb: {T.isid(b) == ib : Bool}
  {T.exec(T.code(T.alt(ia, ib, T.code(a), T.code(b))), d, c)
    == pickb(c, T.exec(T.code(a), d, False{}), T.exec(T.code(b), d, False{}))
    : S.D}

def alt_ok(ia, ib, a, b, d, c, ea, eb):
  match ia ib c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      isid_ok(b, d, False{}, eb)
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      isid_ok(b, d, False{}, eb)
    case True{} False{} True{}:
      isid_ok(a, d, False{}, ea)
    case True{} False{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

law mk_alt_ok:
  for +a: T.Shape
  for +b: T.Shape
  for +d: S.D
  for +c: Bool
  {T.exec(T.code(T.mk_alt(a, b)), d, c)
    == pickb(c, T.exec(T.code(a), d, False{}), T.exec(T.code(b), d, False{}))
    : S.D}

def mk_alt_ok(a, b, d, c):
  alt_ok(T.isid(a), T.isid(b), a, b, d, c, {==}, {==})

# If
# --

law if_path_ok:
  for +p: T.Path
  for +b: T.Shape
  for +d: S.D
  for +c: Bool
  {T.exec(T.code(T.if_path(p, b)), d, c)
    == T.exec(T.code(b), d, T.isp(p, d)) : S.D}

def if_path_ok(p, b, d, c):
  match b:
    case T.HGet{q}:
      {==}
    case T.HNil{}:
      {==}
    case T.HOn{q, y}:
      {==}
    case T.HOptT{x}:
      {==}
    case T.HOptF{x}:
      {==}
    case T.HWhen{t, x}:
      {==}
    case T.HUnls{t, x}:
      {==}
    case T.HWhenG{t, x}:
      {==}
    case T.HUnlsG{t, x}:
      {==}
    case T.HAny{k}:
      {==}

law if_code_ok:
  for +tc: T.Code
  for +b: T.Shape
  for +d: S.D
  for +c: Bool
  {T.exec(T.code(T.if_code(tc, b)), d, c)
    == T.exec(T.code(b), d, T.pairq(T.exec(tc, d, False{}))) : S.D}

def if_code_ok(tc, b, d, c):
  match b:
    case T.HGet{q}:
      {==}
    case T.HNil{}:
      {==}
    case T.HOn{q, y}:
      {==}
    case T.HOptT{x}:
      {==}
    case T.HOptF{x}:
      {==}
    case T.HWhen{t, x}:
      {==}
    case T.HUnls{t, x}:
      {==}
    case T.HWhenG{t, x}:
      {==}
    case T.HUnlsG{t, x}:
      {==}
    case T.HAny{k}:
      {==}

law mk_if_ok:
  for +t: T.Shape
  for +b: T.Shape
  for +d: S.D
  for +c: Bool
  {T.exec(T.code(T.mk_if(t, b)), d, c)
    == T.exec(T.code(b), d, T.pairq(T.exec(T.code(t), d, False{}))) : S.D}

def mk_if_ok(t, b, d, c):
  match t:
    case T.HGet{p}:
      %isp_ok(p, d) : {T.exec(T.code(T.if_path(p, b)), d, c)
        == T.exec(T.code(b), d, _) : S.D}
      if_path_ok(p, b, d, c)
    case T.HNil{}:
      if_code_ok(T.Zap{}, b, d, c)
    case T.HOn{p, x}:
      if_code_ok(T.On{p, x}, b, d, c)
    case T.HOptT{x}:
      if_code_ok(T.Opt{x}, b, d, c)
    case T.HOptF{x}:
      if_code_ok(T.Opn{x}, b, d, c)
    case T.HWhen{u, x}:
      if_code_ok(T.Sel{u, T.Opt{x}}, b, d, c)
    case T.HUnls{u, x}:
      if_code_ok(T.Sel{u, T.Opn{x}}, b, d, c)
    case T.HWhenG{u, x}:
      if_code_ok(T.Tst{u, T.Opt{x}}, b, d, c)
    case T.HUnlsG{u, x}:
      if_code_ok(T.Tst{u, T.Opn{x}}, b, d, c)
    case T.HAny{k}:
      if_code_ok(k, b, d, c)

# Twice
# -----

# One doubling of a guarded loop: entered knowing the test (b), it does the
# two rounds of the loop it doubles.
law when_step:
  for +t: T.Path
  for +x: T.Code
  for +d: S.D
  for +b: Bool
  for +e: {T.isp(t, d) == b : Bool}
  {T.exec(T.Opt{T.TwW{t, T.Opt{x}}}, d, b)
    == T.exec(T.Opt{x}, T.exec(T.Opt{x}, d, b),
      T.isp(t, T.exec(T.Opt{x}, d, b))) : S.D}

def when_step(t, x, d, b, e):
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, T.isp(t, d), False{}, e) :
        {d == T.exec(T.Opt{x}, d, _) : S.D}
      {==}

law unls_step:
  for +t: T.Path
  for +x: T.Code
  for +d: S.D
  for +b: Bool
  for +e: {T.isp(t, d) == b : Bool}
  {T.exec(T.Opn{T.TwU{t, T.Opn{x}}}, d, b)
    == T.exec(T.Opn{x}, T.exec(T.Opn{x}, d, b),
      T.isp(t, T.exec(T.Opn{x}, d, b))) : S.D}

def unls_step(t, x, d, b, e):
  match b:
    case True{}:
      %Equal.sym(Bool, T.isp(t, d), True{}, e) :
        {d == T.exec(T.Opn{x}, d, _) : S.D}
      {==}
    case False{}:
      {==}

# the same doubling, for a loop whose test is any code
law wheng_step:
  for +t: T.Code
  for +x: T.Code
  for +d: S.D
  for +b: Bool
  for +e: {T.pairq(T.exec(t, d, False{})) == b : Bool}
  {T.exec(T.Opt{T.TwGW{t, T.Opt{x}}}, d, b)
    == T.exec(T.Opt{x}, T.exec(T.Opt{x}, d, b),
      T.pairq(T.exec(t, T.exec(T.Opt{x}, d, b), False{}))) : S.D}

def wheng_step(t, x, d, b, e):
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, T.pairq(T.exec(t, d, False{})), False{}, e) :
        {d == T.exec(T.Opt{x}, d, _) : S.D}
      {==}

law unlsg_step:
  for +t: T.Code
  for +x: T.Code
  for +d: S.D
  for +b: Bool
  for +e: {T.pairq(T.exec(t, d, False{})) == b : Bool}
  {T.exec(T.Opn{T.TwGU{t, T.Opn{x}}}, d, b)
    == T.exec(T.Opn{x}, T.exec(T.Opn{x}, d, b),
      T.pairq(T.exec(t, T.exec(T.Opn{x}, d, b), False{}))) : S.D}

def unlsg_step(t, x, d, b, e):
  match b:
    case True{}:
      %Equal.sym(Bool, T.pairq(T.exec(t, d, False{})), True{}, e) :
        {d == T.exec(T.Opn{x}, d, _) : S.D}
      {==}
    case False{}:
      {==}

law mk_twice_ok:
  for +a: T.Shape
  for +d: S.D
  for +c: Bool
  {T.exec(T.code(T.mk_twice(a)), d, c)
    == T.exec(T.code(a), T.exec(T.code(a), d, False{}), False{}) : S.D}

def mk_twice_ok(a, d, c):
  match a:
    case T.HGet{p}:
      match p:
        case T.PEnd{}:
          {==}
        case T.PL{r}:
          {==}
        case T.PR{r}:
          {==}
    case T.HNil{}:
      {==}
    case T.HOn{p, x}:
      {==}
    case T.HOptT{x}:
      {==}
    case T.HOptF{x}:
      {==}
    case T.HWhen{t, x}:
      when_step(t, x, d, T.isp(t, d), {==})
    case T.HUnls{t, x}:
      unls_step(t, x, d, T.isp(t, d), {==})
    case T.HWhenG{t, x}:
      wheng_step(t, x, d, T.pairq(T.exec(t, d, False{})), {==})
    case T.HUnlsG{t, x}:
      unlsg_step(t, x, d, T.pairq(T.exec(t, d, False{})), {==})
    case T.HAny{k}:
      {==}

# The compiler
# ------------

law comp_ok:
  for +p: T.Program
  for +d: S.D
  for +c: S.D
  {T.exec(T.code(T.compile(p)), d, T.pairq(c)) == T.sem(p, d, c) : S.D}

def comp_ok(p, d, c):
  match p:
    case T.Same{}:
      {==}
    case T.Drop{}:
      {==}
    case T.Both{p, q}:
      %comp_ok(p, d, S.Atom{}) :
        {T.exec(T.code(T.mk_both(T.compile(p), T.compile(q))), d, T.pairq(c))
        == S.Pair{_, T.sem(q, d, S.Atom{})} : S.D}
      %comp_ok(q, d, S.Atom{}) :
        {T.exec(T.code(T.mk_both(T.compile(p), T.compile(q))), d, T.pairq(c))
        == S.Pair{T.exec(T.code(T.compile(p)), d, False{}), _} : S.D}
      mk_both_ok(T.compile(p), T.compile(q), d, T.pairq(c))
    case T.Left{}:
      {==}
    case T.Right{}:
      {==}
    case T.Then{p, q}:
      %comp_ok(p, d, S.Atom{}) :
        {T.exec(T.code(T.mk_then(T.compile(p), T.compile(q))), d, T.pairq(c))
        == T.sem(q, _, S.Atom{}) : S.D}
      %comp_ok(q, T.exec(T.code(T.compile(p)), d, False{}), S.Atom{}) :
        {T.exec(T.code(T.mk_then(T.compile(p), T.compile(q))), d, T.pairq(c))
        == _ : S.D}
      mk_then_ok(T.compile(p), T.compile(q), d, T.pairq(c))
    case T.If{t, b}:
      %comp_ok(b, d, T.sem(t, d, S.Atom{})) :
        {T.exec(T.code(T.mk_if(T.compile(t), T.compile(b))), d, T.pairq(c))
        == _ : S.D}
      %comp_ok(t, d, S.Atom{}) :
        {T.exec(T.code(T.mk_if(T.compile(t), T.compile(b))), d, T.pairq(c))
        == T.exec(T.code(T.compile(b)), d, T.pairq(_)) : S.D}
      mk_if_ok(T.compile(t), T.compile(b), d, T.pairq(c))
    case T.Br{p, q}:
      match c:
        case S.Atom{}:
          %comp_ok(q, d, S.Atom{}) :
            {T.exec(T.code(T.mk_alt(T.compile(p), T.compile(q))), d, False{})
            == _ : S.D}
          mk_alt_ok(T.compile(p), T.compile(q), d, False{})
        case S.Pair{x, y}:
          %comp_ok(p, d, S.Atom{}) :
            {T.exec(T.code(T.mk_alt(T.compile(p), T.compile(q))), d, True{})
            == _ : S.D}
          mk_alt_ok(T.compile(p), T.compile(q), d, True{})
    case T.Twice{p}:
      %comp_ok(p, d, S.Atom{}) :
        {T.exec(T.code(T.mk_twice(T.compile(p))), d, T.pairq(c))
        == T.sem(p, _, S.Atom{}) : S.D}
      %comp_ok(p, T.exec(T.code(T.compile(p)), d, False{}), S.Atom{}) :
        {T.exec(T.code(T.mk_twice(T.compile(p))), d, T.pairq(c))
        == _ : S.D}
      mk_twice_ok(T.compile(p), d, T.pairq(c))

# The later reader of the code hands the answer through.
law done_ok:
  for +r: S.D
  for +f: T.Code
  {T.done(r, f) == r : S.D}

def done_ok(r, f):
  match f:
    case T.Zap{}:
      {==}
    case T.Get{p}:
      {==}
    case T.On{p, x}:
      {==}
    case T.Seq{p, q}:
      {==}
    case T.Dup{p, q}:
      {==}
    case T.Par{p, q}:
      {==}
    case T.Swp{p, q}:
      {==}
    case T.KR{p}:
      {==}
    case T.KL{q}:
      {==}
    case T.Sel{t, b}:
      {==}
    case T.Tst{t, b}:
      {==}
    case T.Alt{p, q}:
      {==}
    case T.Opt{p}:
      {==}
    case T.Opn{q}:
      {==}
    case T.Rep{p}:
      {==}
    case T.TwW{t, o}:
      {==}
    case T.TwU{t, o}:
      {==}
    case T.TwGW{t, o}:
      {==}
    case T.TwGU{t, o}:
      {==}

law go_ok:
  for +k: T.Code
  for +d: S.D
  {T.go(k, d) == T.exec(k, d, False{}) : S.D}

def go_ok(k, d):
  done_ok(T.exec(k, d, False{}), k)

law one_sem:
  for +p: T.Program
  for +d: S.D
  {T.one(p, d) == T.sem(p, d, S.Atom{}) : S.D}

def one_sem(p, d):
  Equal.trans(S.D, T.one(p, d), T.exec(T.code(T.compile(p)), d, False{}),
    T.sem(p, d, S.Atom{}), go_ok(T.code(T.compile(p)), d),
    comp_ok(p, d, S.Atom{}))

# Every core
# ----------
# `pexec` answers what `exec` answers, whatever the plan says.

law pair_ok:
  for +p: T.Code
  for +a: T.Plan
  for +x: S.D
  for +q: T.Code
  for +b: T.Plan
  for +y: S.D
  for +ep: {T.pexec(p, a, x, False{}) == T.exec(p, x, False{}) : S.D}
  for +eq: {T.pexec(q, b, y, False{}) == T.exec(q, y, False{}) : S.D}
  {S.Pair{T.pexec(p, a, x, False{}), T.pexec(q, b, y, False{})}
    == S.Pair{T.exec(p, x, False{}), T.exec(q, y, False{})} : S.D}

def pair_ok(p, a, x, q, b, y, ep, eq):
  %ep : {S.Pair{T.pexec(p, a, x, False{}), T.pexec(q, b, y, False{})}
    == S.Pair{_, T.exec(q, y, False{})} : S.D}
  %eq : {S.Pair{T.pexec(p, a, x, False{}), T.pexec(q, b, y, False{})}
    == S.Pair{T.pexec(p, a, x, False{}), _} : S.D}
  {==}

law pexec_ok:
  for +f: T.Code
  for +m: T.Plan
  for +d: S.D
  for +c: Bool
  {T.pexec(f, m, d, c) == T.exec(f, d, c) : S.D}

def pexec_ok(f, m, d, c):
  match f m:
    case T.Zap{} T.PRun{}:
      {==}
    case T.Zap{} T.PWalk1{a}:
      {==}
    case T.Zap{} T.PWalk2{a, b}:
      {==}
    case T.Zap{} T.PFork{a, b}:
      {==}
    case T.Get{p} T.PRun{}:
      {==}
    case T.Get{p} T.PWalk1{a}:
      {==}
    case T.Get{p} T.PWalk2{a, b}:
      {==}
    case T.Get{p} T.PFork{a, b}:
      {==}
    case T.On{p, x} T.PRun{}:
      {==}
    case T.On{p, x} T.PWalk1{a}:
      pexec_ok(x, a, T.get(p, d), False{})
    case T.On{p, x} T.PWalk2{a, b}:
      {==}
    case T.On{p, x} T.PFork{a, b}:
      {==}
    case T.Seq{p, q} T.PRun{}:
      {==}
    case T.Seq{p, q} T.PWalk1{a}:
      {==}
    case T.Seq{p, q} T.PWalk2{a, b}:
      %pexec_ok(p, a, d, False{}) :
        {T.pexec(q, b, T.pexec(p, a, d, False{}), False{})
        == T.exec(q, _, False{}) : S.D}
      pexec_ok(q, b, T.pexec(p, a, d, False{}), False{})
    case T.Seq{p, q} T.PFork{a, b}:
      {==}
    case T.Dup{p, q} T.PRun{}:
      {==}
    case T.Dup{p, q} T.PWalk1{a}:
      {==}
    case T.Dup{p, q} T.PWalk2{a, b}:
      %pexec_ok(p, a, d, False{}) :
        {S.Pair{T.pexec(p, a, d, False{}), T.pexec(q, b, d, False{})}
        == S.Pair{_, T.exec(q, d, False{})} : S.D}
      %pexec_ok(q, b, d, False{}) :
        {S.Pair{T.pexec(p, a, d, False{}), T.pexec(q, b, d, False{})}
        == S.Pair{T.pexec(p, a, d, False{}), _} : S.D}
      {==}
    case T.Dup{p, q} T.PFork{a, b}:
      %pexec_ok(p, a, d, False{}) :
        {S.Pair{T.pexec(p, a, d, False{}), T.pexec(q, b, d, False{})}
        == S.Pair{_, T.exec(q, d, False{})} : S.D}
      %pexec_ok(q, b, d, False{}) :
        {S.Pair{T.pexec(p, a, d, False{}), T.pexec(q, b, d, False{})}
        == S.Pair{T.pexec(p, a, d, False{}), _} : S.D}
      {==}
    case T.Par{p, q} T.PRun{}:
      match d:
        case S.Atom{}:
          {==}
        case S.Pair{x, y}:
          {==}
    case T.Par{p, q} T.PWalk1{a}:
      match d:
        case S.Atom{}:
          {==}
        case S.Pair{x, y}:
          {==}
    case T.Par{p, q} T.PWalk2{a, b}:
      match d:
        case S.Atom{}:
          pair_ok(p, a, S.Atom{}, q, b, S.Atom{},
            pexec_ok(p, a, S.Atom{}, False{}), pexec_ok(q, b, S.Atom{}, False{}))
        case S.Pair{x, y}:
          pair_ok(p, a, x, q, b, y,
            pexec_ok(p, a, x, False{}), pexec_ok(q, b, y, False{}))
    case T.Par{p, q} T.PFork{a, b}:
      match d:
        case S.Atom{}:
          pair_ok(p, a, S.Atom{}, q, b, S.Atom{},
            pexec_ok(p, a, S.Atom{}, False{}), pexec_ok(q, b, S.Atom{}, False{}))
        case S.Pair{x, y}:
          pair_ok(p, a, x, q, b, y,
            pexec_ok(p, a, x, False{}), pexec_ok(q, b, y, False{}))
    case T.Swp{p, q} T.PRun{}:
      match d:
        case S.Atom{}:
          {==}
        case S.Pair{x, y}:
          {==}
    case T.Swp{p, q} T.PWalk1{a}:
      match d:
        case S.Atom{}:
          {==}
        case S.Pair{x, y}:
          {==}
    case T.Swp{p, q} T.PWalk2{a, b}:
      match d:
        case S.Atom{}:
          pair_ok(p, a, S.Atom{}, q, b, S.Atom{},
            pexec_ok(p, a, S.Atom{}, False{}), pexec_ok(q, b, S.Atom{}, False{}))
        case S.Pair{x, y}:
          pair_ok(p, a, y, q, b, x,
            pexec_ok(p, a, y, False{}), pexec_ok(q, b, x, False{}))
    case T.Swp{p, q} T.PFork{a, b}:
      match d:
        case S.Atom{}:
          pair_ok(p, a, S.Atom{}, q, b, S.Atom{},
            pexec_ok(p, a, S.Atom{}, False{}), pexec_ok(q, b, S.Atom{}, False{}))
        case S.Pair{x, y}:
          pair_ok(p, a, y, q, b, x,
            pexec_ok(p, a, y, False{}), pexec_ok(q, b, x, False{}))
    case T.KR{p} T.PRun{}:
      {==}
    case T.KR{p} T.PWalk1{a}:
      %pexec_ok(p, a, d, False{}) :
        {S.Pair{T.pexec(p, a, d, False{}), S.Atom{}}
        == S.Pair{_, S.Atom{}} : S.D}
      {==}
    case T.KR{p} T.PWalk2{a, b}:
      {==}
    case T.KR{p} T.PFork{a, b}:
      {==}
    case T.KL{q} T.PRun{}:
      {==}
    case T.KL{q} T.PWalk1{a}:
      %pexec_ok(q, a, d, False{}) :
        {S.Pair{S.Atom{}, T.pexec(q, a, d, False{})}
        == S.Pair{S.Atom{}, _} : S.D}
      {==}
    case T.KL{q} T.PWalk2{a, b}:
      {==}
    case T.KL{q} T.PFork{a, b}:
      {==}
    case T.Sel{t, b} T.PRun{}:
      {==}
    case T.Sel{t, b} T.PWalk1{a}:
      pexec_ok(b, a, d, T.isp(t, d))
    case T.Sel{t, b} T.PWalk2{a, e}:
      {==}
    case T.Sel{t, b} T.PFork{a, e}:
      {==}
    case T.Tst{t, b} T.PRun{}:
      {==}
    case T.Tst{t, b} T.PWalk1{a}:
      pexec_ok(b, a, d, T.pairq(T.exec(t, d, False{})))
    case T.Tst{t, b} T.PWalk2{a, e}:
      {==}
    case T.Tst{t, b} T.PFork{a, e}:
      {==}
    case T.Alt{p, q} T.PRun{}:
      match c:
        case True{}:
          {==}
        case False{}:
          {==}
    case T.Alt{p, q} T.PWalk1{a}:
      match c:
        case True{}:
          {==}
        case False{}:
          {==}
    case T.Alt{p, q} T.PWalk2{a, b}:
      match c:
        case True{}:
          pexec_ok(p, a, d, False{})
        case False{}:
          pexec_ok(q, b, d, False{})
    case T.Alt{p, q} T.PFork{a, b}:
      match c:
        case True{}:
          {==}
        case False{}:
          {==}
    case T.Opt{p} T.PRun{}:
      match c:
        case True{}:
          {==}
        case False{}:
          {==}
    case T.Opt{p} T.PWalk1{a}:
      match c:
        case True{}:
          pexec_ok(p, a, d, False{})
        case False{}:
          {==}
    case T.Opt{p} T.PWalk2{a, b}:
      match c:
        case True{}:
          {==}
        case False{}:
          {==}
    case T.Opt{p} T.PFork{a, b}:
      match c:
        case True{}:
          {==}
        case False{}:
          {==}
    case T.Opn{q} T.PRun{}:
      match c:
        case True{}:
          {==}
        case False{}:
          {==}
    case T.Opn{q} T.PWalk1{a}:
      match c:
        case True{}:
          {==}
        case False{}:
          pexec_ok(q, a, d, False{})
    case T.Opn{q} T.PWalk2{a, b}:
      match c:
        case True{}:
          {==}
        case False{}:
          {==}
    case T.Opn{q} T.PFork{a, b}:
      match c:
        case True{}:
          {==}
        case False{}:
          {==}
    case T.Rep{p} T.PRun{}:
      {==}
    case T.Rep{p} T.PWalk1{a}:
      %pexec_ok(p, a, d, False{}) :
        {T.pexec(p, a, T.pexec(p, a, d, False{}), False{})
        == T.exec(p, _, False{}) : S.D}
      pexec_ok(p, a, T.pexec(p, a, d, False{}), False{})
    case T.Rep{p} T.PWalk2{a, b}:
      {==}
    case T.Rep{p} T.PFork{a, b}:
      {==}
    case T.TwW{t, o} T.PRun{}:
      {==}
    case T.TwW{t, o} T.PWalk1{a}:
      {==}
    case T.TwW{t, o} T.PWalk2{a, b}:
      {==}
    case T.TwW{t, o} T.PFork{a, b}:
      {==}
    case T.TwU{t, o} T.PRun{}:
      {==}
    case T.TwU{t, o} T.PWalk1{a}:
      {==}
    case T.TwU{t, o} T.PWalk2{a, b}:
      {==}
    case T.TwU{t, o} T.PFork{a, b}:
      {==}
    case T.TwGW{t, o} T.PRun{}:
      {==}
    case T.TwGW{t, o} T.PWalk1{a}:
      {==}
    case T.TwGW{t, o} T.PWalk2{a, b}:
      {==}
    case T.TwGW{t, o} T.PFork{a, b}:
      {==}
    case T.TwGU{t, o} T.PRun{}:
      {==}
    case T.TwGU{t, o} T.PWalk1{a}:
      {==}
    case T.TwGU{t, o} T.PWalk2{a, b}:
      {==}
    case T.TwGU{t, o} T.PFork{a, b}:
      {==}

law done2_ok:
  for +r: S.D
  for +m: T.Plan
  {T.done2(r, m) == r : S.D}

def done2_ok(r, m):
  match m:
    case T.PRun{}:
      {==}
    case T.PWalk1{a}:
      {==}
    case T.PWalk2{a, b}:
      {==}
    case T.PFork{a, b}:
      {==}

law pgo_ok:
  for +k: T.Code
  for +d: S.D
  {T.pgo(k, d) == T.exec(k, d, False{}) : S.D}

def pgo_ok(k, d):
  Equal.trans(S.D, T.pgo(k, d),
    T.done(T.pexec(k, T.plan(k), d, False{}), k), T.exec(k, d, False{}),
    done2_ok(T.done(T.pexec(k, T.plan(k), d, False{}), k), T.plan(k)),
    Equal.trans(S.D, T.done(T.pexec(k, T.plan(k), d, False{}), k),
      T.pexec(k, T.plan(k), d, False{}), T.exec(k, d, False{}),
      done_ok(T.pexec(k, T.plan(k), d, False{}), k),
      pexec_ok(k, T.plan(k), d, False{})))

law many_sem:
  for +p: T.Program
  for +d: S.D
  {T.many(p, d) == T.sem(p, d, S.Atom{}) : S.D}

def many_sem(p, d):
  Equal.trans(S.D, T.many(p, d), T.exec(T.code(T.compile(p)), d, False{}),
    T.sem(p, d, S.Atom{}), pgo_ok(T.code(T.compile(p)), d),
    comp_ok(p, d, S.Atom{}))

law gpu_sem:
  for +p: T.Program
  for +d: S.D
  {T.gpu(p, d) == T.sem(p, d, S.Atom{}) : S.D}

def gpu_sem(p, d):
  Equal.trans(S.D, T.gpu(p, d), T.exec(T.code(T.compile(p)), d, False{}),
    T.sem(p, d, S.Atom{}), pgo_ok(T.code(T.compile(p)), d),
    comp_ok(p, d, S.Atom{}))
