#!/usr/bin/env bash
# lim.sh SECONDS CMD...: run CMD under a time limit and a memory cap (TL_MEM, default 4G, no swap).
t="$1"; shift
if [ -S "${XDG_RUNTIME_DIR:-/run/user/$UID}/systemd/private" ] && command -v systemd-run >/dev/null 2>&1; then
  exec timeout "$t" systemd-run --user --scope -q -p MemoryMax="${TL_MEM:-4G}" -p MemorySwapMax=0 -- "$@"
fi
exec timeout "$t" "$@"
