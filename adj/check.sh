#!/usr/bin/env bash
# The functor's proofs, checked: every module of adj/ on its own with
# `bend --verdict`, all at once on every core, PROOF.bend among them,
# which holds each law of LAWS.bend to its proof. Prints a line a module
# and exits 0 only when every one says ALL PROOFS CHECK.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
bend="${BEND:-$(cd "$here/.." && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
out="$(mktemp -d)"
one() {
  m="$1"; s=$(date +%s%N)
  TL_MEM="${TL_MEM:-8G}" "$here/lim.sh" 900 "$bend" "$here/$m.bend" --verdict > "$out/$m" 2>&1
  echo "$m: $(head -1 "$out/$m") ($(( ($(date +%s%N) - s) / 1000000 )) ms)"
}
export -f one; export here bend out
mods=(Cat Square Functor Back Adj NoAdj PROOF)
printf '%s\n' "${mods[@]}" | xargs -P "$(nproc)" -I{} bash -c 'one {}' | tee "$out/all"
n=$(grep -c ': ALL PROOFS CHECK' "$out/all")
echo "$n of ${#mods[@]} check; laws: $(grep -c '^law ' "$here/LAWS.bend"), proofs: $(grep -c '^def A\.' "$here/PROOF.bend")"
rm -rf "$out"
[ "$n" = "${#mods[@]}" ]
