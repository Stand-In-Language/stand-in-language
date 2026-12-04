#!/toolbox/bin/bash
# own.sh file.c  — per segment: how many peeks (borrows) and takes/keeps (counts)
awk '
/^INLINE Term spin_[0-9]+\(|^DFAR Term spin_[0-9]+\(|WL_CASE\(FID_/ {
  if (name != "") printf "%-28s peek=%d take=%d keep=%d seal=%d sink=%d alloc=%d\n", name, pk, tk, kp, sl, sk, al;
  name=$0; sub(/^.*WL_CASE\(FID_/, "", name); sub(/\).*$/, "", name); sub(/^INLINE Term /, "", name); sub(/^DFAR Term /, "", name); sub(/\(.*$/, "", name);
  pk=tk=kp=sl=sk=al=0 }
/term_peek\(/ {pk++} /ctr_take\(/ {tk++} /term_keep\(/ {kp++} /rfc_seal\(/ {sl++} /term_sink\(/ {sk++} /heap_alloc\(/ {al++}
END { printf "%-28s peek=%d take=%d keep=%d seal=%d sink=%d alloc=%d\n", name, pk, tk, kp, sl, sk, al }' "$1"
