#!/usr/bin/env bash
# Mutants: each is this tree with one thing wrong, and adj/PROOF.bend must
# then say SOME PROOFS FAIL. All at once on every core, each in its own
# copy of the tree. Exits 0 only when every mutant is refused.
#   gate    G writes If with its branches the other way round
#   once    G's Twice runs its function once
#   left    the machine's left of a pair is its right half (Reference.bend)
#   fuel    the step count of Then is one short
#   bot     bot is 0, which answers
#   back    F reads Right where G wrote Left
#   open    a law left with no proof (tri.F)
#   onto    a law claims every core term is G of some floor function
#   skip    G's Call{n+1} keeps the first definition in sight
#   none    G's call of nothing answers the input, not 0
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
bend="${BEND:-$(cd "$root" && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
out="$(mktemp -d)"
mut() {
  case "$1" in
    gate) sed -i 's|      Co.VSetEnv{Co.VPair{Co.VSetEnv{Co.VPair{Co.VGate{}, g(t)}}, Co.VPair{g(q), g(p)}}}|      Co.VSetEnv{Co.VPair{Co.VSetEnv{Co.VPair{Co.VGate{}, g(t)}}, Co.VPair{g(p), g(q)}}}|' adj/Cat.bend ;;
    once) sed -i 's|      Co.VSetEnv{Co.VPair{Co.VDefer{1, tw()}, Co.VPair{Co.VDefer{0, g(p)}, Co.VEnv{}}}}|      Co.VSetEnv{Co.VPair{Co.VDefer{1, Co.VSetEnv{Co.VPair{Co.VLeft{Co.VEnv{}}, Co.VRight{Co.VEnv{}}}}}, Co.VPair{Co.VDefer{0, g(p)}, Co.VEnv{}}}}|' adj/Cat.bend ;;
    left) sed -i 's|      SRet{Bool.pick(Co.V, left, a, b), ks, step(c)}|      SRet{Bool.pick(Co.V, left, b, a), ks, step(c)}|' closer/tel/Reference.bend ;;
    fuel) sed -i 's|      Nat.add(5n, fuel(ds, p, d, Nat.add(7n, fuel(ds, q, S.form(ds, p, d), m))))|      Nat.add(4n, fuel(ds, p, d, Nat.add(7n, fuel(ds, q, S.form(ds, p, d), m))))|' adj/Cat.bend ;;
    bot)  sed -i 's|^  Co.VLeft{Co.VGate{}}$|  Co.VZero{}|' adj/NoAdj.bend ;;
    back) sed -i '/^    case Co.VLeft{Co.VLeft{Co.VEnv{}}}:$/{n;s|      Some{S.Left{}}|      Some{S.Right{}}|}' adj/Back.bend ;;
    open) sed -i '/^def A\.tri\.F(f):$/,/^$/d' adj/PROOF.bend ;;
    onto) printf '\nlaw onto:\n  for x: Co.V\n  exs f: S.F\n  {C.G(f) == x : Co.V}\n' >> adj/LAWS.bend
          printf '\ndef A.onto(x):\n  (S.F{[], S.Same{}}, {==})\n' >> adj/PROOF.bend ;;
    skip) sed -i 's|      Co.VSetEnv{Co.VPair{Co.VDefer{3, gcall(k)}, later()}}|      Co.VSetEnv{Co.VPair{Co.VDefer{3, gcall(k)}, Co.VPair{Co.VLeft{Co.VEnv{}}, Co.VRight{Co.VEnv{}}}}}|' adj/Cat.bend ;;
    none) sed -i 's|    Co.VPair{Co.VZero{}, Co.VSetEnv{Co.VPair{Co.VLeft{Co.VRight{Co.VEnv{}}}, later()}}}}}|    Co.VPair{Co.VLeft{Co.VEnv{}}, Co.VSetEnv{Co.VPair{Co.VLeft{Co.VRight{Co.VEnv{}}}, later()}}}}}|' adj/Cat.bend ;;
  esac
}
one() {
  m="$1"; d="$out/$m"; mkdir -p "$d"
  (cd "$root" && tar cf - Spec.bend adj closer/tel) | (cd "$d" && tar xf -)
  cd "$d"; before="$(cat adj/*.bend closer/tel/Reference.bend | cksum)"
  mut "$m"
  [ "$before" = "$(cat adj/*.bend closer/tel/Reference.bend | cksum)" ] && { echo "$m: NOT APPLIED"; return; }
  "$here/lim.sh" 900 "$bend" adj/PROOF.bend --check-only > "$out/$m.log" 2>&1
  v="$(head -1 "$out/$m.log")"
  [ "$v" = "SOME PROOFS FAIL" ] && echo "$m: refused ($(grep -m1 '^Location' "$out/$m.log"))" || echo "$m: NOT REFUSED ($v)"
}
export -f one mut; export root here bend out
muts=(gate once left fuel bot back open onto skip none)
printf '%s\n' "${muts[@]}" | xargs -P "$(nproc)" -I{} bash -c 'one {}' | tee "$out/all"
n=$(grep -c ': refused' "$out/all")
echo "$n of ${#muts[@]} mutants refused"
rm -rf "$out"
[ "$n" = "${#muts[@]}" ]
