static u32 gx_cells(Env e, Term t) {
  if (term_tag(t) != TAG_CTR || term_aux(t) != CID(Spec.Pair)) return 0;
  u64 l = term_peek(e.mem, t);
  return 1 + gx_cells(e, e.mem[l]) + gx_cells(e, e.mem[l + 1]);
}
static u32 gx_code(Env e, Term t) {
  if (term_tag(t) != TAG_CTR) return 1;
  u64 a = term_aux(t), l = term_peek(e.mem, t);
  if (a == CID(Telomare.Par) || a == CID(Telomare.Seq) || a == CID(Telomare.Dup))
    return 1 + gx_code(e, e.mem[l]) + gx_code(e, e.mem[l + 1]);
  return 1;
}
Term gx_count_run(Env e, Term* f, IoWork* w) {
  return io_node(e, CID(Spec.Pair), (Term)gx_cells(e, f[0]), (Term)gx_code(e, f[1]));
}
static void __attribute__((constructor)) gx_count_use(void) {
  io_eff(CID(Gx.count), gx_count_run);
}
