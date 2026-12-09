/^    \/\/ room: K cells a half for each lane, as much as fits in a quarter of$/ {
  print "    // room: K cells a half for each lane: each of L and R holds at most a"
  print "    // quarter of the card's memory (and what one buffer may hold), and a"
  print "    // lane gets between 1024 and 1<<16 cells a half"
  getline; # skip old second comment line
  getline; # old cap line
  print "    size_t cap = tg_global / 4 / 4;"
  print "    if (tg_maxalloc && cap > tg_maxalloc / 4) cap = tg_maxalloc / 4;"
  print "    if (cap > ((size_t)1 << 28)) cap = (size_t)1 << 28;"
  print "    cap = cap / 2;"
  next
}
/^    cl_kernel k = tg_krun;$/ {
  print "    uint32_t nc = (uint32_t)C.n, np = (uint32_t)P.n;"
  print "    int loc = tg_krunl && ((size_t)nc + np) * 4 + 64 <= tg_local / 2;"
  print "    cl_kernel k = loc ? tg_krunl : tg_krun;"
  print "    GPU_CK(cl.SetKernelArg(k, 12, loc ? (size_t)nc * 4 : 4, NULL));"
  print "    GPU_CK(cl.SetKernelArg(k, 13, loc ? (size_t)np * 4 : 4, NULL));"
  print "    GPU_CK(cl.SetKernelArg(k, 14, 4, &nc));"
  print "    GPU_CK(cl.SetKernelArg(k, 15, 4, &np));"
  print "    if (tg_verbose) fprintf(stderr, \"gpu: %u jobs, %u lanes, %u cells a half, code %u+%u words%s\\n\", ujobs, N, K, nc, np, loc ? \" (local)\" : \"\");"
  next
}
{ print }
