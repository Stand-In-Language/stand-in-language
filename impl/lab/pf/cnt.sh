#!/toolbox/bin/bash
# cnt.sh X.c OUT  — build X.c with call counters in the runtime (printed at exit)
awk '
/^FAR void term_drop\(Env e, Term t\) \{/ {print; print "  CNT[0]++;"; next}
/^OUTLINE void span_fade\(Env e, Term t, u64 src, u32 n\) \{/ {print; print "  CNT[1]++;"; next}
/^OUTLINE Term rfc_wrap\(Env e, Term t, u32 cnt\) \{/ {print; print "  CNT[2]++;"; next}
/^INLINE u64 heap_alloc\(Env e, u32 cls\) \{/ {print; print "  CNT[3]++;"; next}
/^INLINE void heap_free\(Env e, u32 cls, u64 loc\) \{/ {print; print "  CNT[4]++;"; next}
/^INLINE u64 ctr_take\(Env e, Term t, u32 n, THR Term\* out\) \{/ {print; print "  CNT[5]++;"; next}
/^INLINE Term term_keep\(Env e, Term t, u32 k\) \{/ {print; print "  CNT[6]++;"; next}
/^INLINE void rfc_bump\(Env e, u64 r, u32 k\) \{/ {print; print "  CNT[7]++;"; next}
/^#define RLX memory_order_relaxed/ {print; print "static unsigned long CNT[16];"; print "__attribute__((destructor)) static void cnt_dump(void){ const char* n[]={\"drop\",\"fade\",\"wrap\",\"alloc\",\"free\",\"take\",\"keep\",\"bump\"}; for(int i=0;i<8;i++) fprintf(stderr,\"%s=%lu \",n[i],CNT[i]); fprintf(stderr,\"\\n\"); }"; next}
{print}' "$1" > "$2.c" && clang -O2 -fno-pie -no-pie "$2.c" -o "$2" -lpthread -lm 2>&1 | grep error | head -5
