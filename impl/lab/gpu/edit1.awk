{
  if ($0 ~ /^#define CL_PROGRAM_BUILD_LOG/) {
    print; print "#define CL_DEVICE_LOCAL_MEM_SIZE 0x1023"; print "#define CL_DEVICE_GLOBAL_MEM_SIZE 0x101F"; next
  }
  if ($0 ~ /^static cl_kernel tg_krun, tg_kpack, tg_kemit;/) {
    print "static cl_kernel tg_krun, tg_krunl, tg_kpack, tg_kemit;"
    print "static size_t tg_local = 0;     // bytes of local memory (0: no local variant)"
    print "static size_t tg_global = 0;    // bytes of global memory"
    print "static size_t tg_maxalloc = 0;  // bytes in one buffer at most"
    next
  }
  if ($0 ~ /^  tg_kemit = cl.CreateKernel/) {
    print
    print "  {"
    print "    cl_ulong lm = 0, gm = 0, ma = 0;"
    print "    cl.GetDeviceInfo(dev, CL_DEVICE_LOCAL_MEM_SIZE, sizeof lm, &lm, NULL);"
    print "    cl.GetDeviceInfo(dev, CL_DEVICE_GLOBAL_MEM_SIZE, sizeof gm, &gm, NULL);"
    print "    cl.GetDeviceInfo(dev, CL_DEVICE_MAX_MEM_ALLOC_SIZE, sizeof ma, &ma, NULL);"
    print "    tg_global = (size_t)gm; tg_maxalloc = (size_t)ma;"
    print "    cl_program pl = cl.CreateProgramWithSource(tg_ctx, 1, &tg_src, NULL, &err);"
    print "    if (!err && lm >= 8192 && !cl.BuildProgram(pl, 1, &dev, \"-DLOCAL_CODE\", NULL, NULL)) {"
    print "      tg_krunl = cl.CreateKernel(pl, \"run\", &err);"
    print "      if (!err) tg_local = (size_t)lm;"
    print "    }"
    print "  }"
    next
  }
  print
}
