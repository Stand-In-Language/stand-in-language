#!/usr/bin/env bash
# closer against regular Telomare, on regular Telomare's own programs.
#
#   MASTER=.../bin/telomare BEND=.../bin/telomare closer/test/diff.sh [OUT]
#
# Each case of cases.txt (a program of tel/, the lines it is given) is run
# by closer (one core, every core) and by the two oracles, each as it
# ships (termination proved and sized before the run) and with --fast, in
# a directory of its own. What a run prints and its exit status are
# compared with master's. This only copies, runs and compares.
#
# Light runs go on every core at once; the oracles' sized runs take up to
# minutes and gigabytes each, so they go HEAVY at a time (default 3), each
# under a memory cap (TL_MEM, default 6G). SIZED names the oracles to run
# sized (default "master bend"); one left out shows "-".
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
closer="${CLOSER:-$here/../bin/telomare-closer}"
out="${1:-$(mktemp -d)}"; mkdir -p "$out"
# the corpus: TEL (a directory of .tel files, default tel/) and CASES (default cases.txt);
# closer/test/up and cases-up.txt are upstream master's own programs (cbeda398)
tel="${TEL:-$here/tel}"; cases="${CASES:-$here/cases.txt}"
: "${MASTER:?path to master's telomare}" "${BEND:?path to the bend branch's telomare}"
lim() { t="$1"; shift
  if [ -S "${XDG_RUNTIME_DIR:-/run/user/$UID}/systemd/private" ] && command -v systemd-run >/dev/null 2>&1; then
    timeout "$t" systemd-run --user --scope -q -p MemoryMax="${TL_MEM:-6G}" -p MemorySwapMax=0 -- "$@"
  else timeout "$t" "$@"; fi; }
one() { # name program input engine
  name="$1"; prog="$2"; input="$3"; eng="$4"; d="$out/$name.$eng"
  [ -n "${KEEP:-}" ] && [ -f "$d/rc" ] && return 0   # KEEP=1: a run already in OUT is not run again
  mkdir -p "$d"; cp "$tel"/*.tel "$d/"; cd "$d"
  case "$eng" in
    closer-one)  cmd=("$closer" one "$prog") ;;
    closer-many) cmd=("$closer" many "$prog") ;;
    master)      cmd=("$MASTER" "$prog") ;;
    master-fast) cmd=("$MASTER" "$prog" --fast) ;;
    bend)        cmd=("$BEND" "$prog") ;;
    bend-fast)   cmd=("$BEND" "$prog" --fast) ;;
  esac
  s=$(date +%s%N)
  printf '%b' "$input" | lim "${TIMEOUT:-600}" "${cmd[@]}" > stdout 2> stderr; echo $? > rc
  echo $(( ($(date +%s%N) - s) / 1000000 )) > secs
}
export -f one lim; export here closer out MASTER BEND tel
grep -v "^#" "$cases" > "$out/cases"
gen() { while IFS=$'\t' read -r name prog input; do for e in "$@"; do printf '%s\0%s\0%s\0%s\0' "$name" "$prog" "$input" "$e"; done; done < "$out/cases"; }
gen closer-one closer-many master-fast bend-fast | xargs -0 -n 4 -P "$(nproc)" bash -c 'one "$@"' _
gen ${SIZED:-master bend} | xargs -0 -n 4 -P "${HEAVY:-3}" bash -c 'one "$@"' _
# the table: master's own outcome, then each engine against master
kind() { d="$1"
  if [ "$(cat "$d/rc")" = 124 ]; then echo TIMEOUT
  elif grep -q '^runtime error' "$d/stdout" 2>/dev/null; then echo ABORTS
  elif [ "$(cat "$d/rc")" != 0 ]; then echo REFUSES
  else echo answers; fi; }
ms() { t=$(cat "$1/secs" 2>/dev/null); t=${t:-0}; printf '%d.%03d' $((t / 1000)) $((t % 1000)); }
same() { [ -f "$1/rc" ] || { echo "-"; return; }; cmp -s "$1/stdout" "$2/stdout" && [ "$(cat "$1/rc")" = "$(cat "$2/rc")" ] && echo same || echo DIFFERS; }
printf '%-18s %-9s %-9s %-9s %-9s %-9s %-11s %-11s  %s\n' case master master-f bend bend-f closer-1 closer-many "closer v ok" "seconds: master, master-fast, bend, bend-fast, closer"
while IFS=$'\t' read -r name prog input; do
  m="$out/$name.master"; mk=$(kind "$m")
  mf=$(same "$out/$name.master-fast" "$m"); b=$(same "$out/$name.bend" "$m"); bf=$(same "$out/$name.bend-fast" "$m")
  c1=$(same "$out/$name.closer-one" "$m"); cm=$(same "$out/$name.closer-many" "$m")
  # where master does not answer, closer is compared with whichever oracle run does (the --fast ones run what master refuses to size)
  note=""
  if [ "$mk" != answers ]; then
    fk=$(kind "$out/$name.master-fast")
    if [ "$fk" = answers ]; then note="v master-fast: $(cmp -s "$out/$name.closer-one/stdout" "$out/$name.master-fast/stdout" && echo same-text || echo DIFFERS)"; else note="master-fast $fk"; fi
  fi
  printf '%-18s %-9s %-9s %-9s %-9s %-9s %-11s %-11s  %s %s %s %s %s\n' "$name" "$mk" "$mf" "$b" "$bf" "$c1" "$cm" "$note" \
    "$(ms "$m")" "$(ms "$out/$name.master-fast")" "$(ms "$out/$name.bend")" "$(ms "$out/$name.bend-fast")" "$(ms "$out/$name.closer-one")"
done < "$out/cases" | tee "$out/table.txt"
echo "runs kept in $out"
