/^static double tg_ms\(void\) \{$/ {
  print "// a reference to cell i: out cells are counted one by one (each is"
  print "// reached: pack kept no others), input cells by a walk when first reached"
  print "static void tg_ref(Src* s, uint32_t i, uint32_t* refs, V64* stk) {"
  print "  if (i > s->nin) refs[i]++; else tg_count(s, i, refs, stk);"
  print "}"
  print ""
}
/^    for \(size_t x = 0; x < nj; x\+\+\) tg_count\(&s, st\[3 \* N \+ x\], refs, &stk\);$/ {
  print "    for (size_t k = 0; k < tot; k++) {"
  print "      if (OL[k]) tg_ref(&s, OL[k], refs, &stk);"
  print "      if (OR[k]) tg_ref(&s, OR[k], refs, &stk);"
  print "    }"
  print "    for (size_t x = 0; x < nj; x++) if (st[3 * N + x]) tg_ref(&s, st[3 * N + x], refs, &stk);"
  print "    // out cells last first: pack copied a lane's cells breadth first, so a"
  print "    // cell's children are after it, but for a shared child reached first"
  print "    // from elsewhere (then it is built by a walk)"
  print "    for (size_t k = tot; k-- > 0;) {"
  print "      uint32_t i = nin + 1 + (uint32_t)k, l = OL[k], r = OR[k];"
  print "      if (made[i] != TERM_HOLE) continue;"
  print "      if ((l && made[l] == TERM_HOLE) || (r && made[r] == TERM_HOLE)) {"
  print "        tg_build(&s, i, refs, made, &stk);"
  print "        continue;"
  print "      }"
  print "      Term t = io_node(e, CID____Spec_Pair, l ? made[l] : term_pak(CID____Spec_Atom, 0),"
  print "        r ? made[r] : term_pak(CID____Spec_Atom, 0));"
  print "      if (refs[i] > 1) t = rfc_wrap(e, t, refs[i]);"
  print "      made[i] = t;"
  print "    }"
  next
}
{ print }
