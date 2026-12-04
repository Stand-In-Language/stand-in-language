#!/toolbox/bin/bash
# tb.sh NAME [chip]  — build bench_NAME from NAME.bend (module X.one/many/gpu), run the standard set
n=$1; chip=${2:-one}
sed -e "s#import ../Telomare.bend as T#import ../Telomare.bend as T\nimport ./$n.bend as X#" -e 's/      T.one(p, d)/      X.one(p, d)/' -e 's/      T.many(p, d)/      X.many(p, d)/' -e 's/      T.gpu(p, d)/      X.gpu(p, d)/' bench.bend > bench_$n.bend
bend bench_$n.bend -o bench_$n 2>&1 | head -14 | grep -v "^$"
[ -x bench_$n ] || exit 1
bend bench_$n.bend -o bench_$n.c
./own.sh bench_$n.c | grep -E "${n}_(exec|pexec|get|isp|go) "
for a in "pong 22 100" "up 22 0" "down 22 100000" "add 22 2000000" "map 8 12" "dup 8 12" "dbl 20 0"; do
  want=$(./bench one $a 2>/dev/null); got=$(./bench_$n $chip $a 2>&1 | tr '\n' ' ')
  case "$got" in *"$want"*) ok=ok;; *) ok="WRONG want $want";; esac
  echo "$a: $got $ok"
done
