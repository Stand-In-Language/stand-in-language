/^import \.\/Lang\.bend as L$/ { print; print "import ./Gpu.bend as G"; next }
/^def answer\(cfg: Cfg, \+co: T\.Code, \+pl: T\.Plan, \+d: S\.D\) -> S\.D:$/ {
  print "# gpu: the program runs as T.pexec runs it, and its wide trees of forks"
  print "# go to the GPU (impl/Gpu.bend, through OpenCL); on the cores when there"
  print "# is no GPU, or the tree is narrow. The answer is T.gpu's."
  print "def answer(+cfg: Cfg, +co: T.Code, +pl: T.Plan, +d: S.D) -> IO(S.D):"
  print "  match cfg:"
  print "    case Cfg{3, text, path}:"
  print "      G.drive(co, pl, d, False{})"
  print "    case Cfg{chip, text, path}:"
  print "      IO.pure(S.D, eval(chip, co, pl, d))"
  getline; getline; getline; next
}
/^        loop\(z, PAns\{answer\(cfg, co, pl, S\.Pair\{line_d\(x\), st\}\)\}, io, \[\], (rest|""), cfg, co, pl\)$/ {
  r = ($0 ~ /rest, cfg/) ? "rest" : "\"\""
  print "        a : S.D <- answer(cfg, co, pl, S.Pair{line_d(x), st})"
  print "        loop(z, PAns{a}, io, [], " r ", cfg, co, pl)"
  next
}
/^    opened\(r, cfg, co, pl, answer\(cfg, co, pl, S\.Atom\{\}\)\)$/ {
  print "    a : S.D <- answer(cfg, co, pl, S.Atom{})"
  print "    opened(r, cfg, co, pl, a)"
  next
}
{ print }
