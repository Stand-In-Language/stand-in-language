#!/usr/bin/env bash
# Builds Telomare's command: impl/bin/telomare (the logic is all in Bend).
#   impl/build.sh          build
#   impl/build.sh check    build, then recheck the proofs with the kernel
set -e
cd "$(dirname "$0")"
mkdir -p bin
bend Main.bend -o bin/telomare
bend Bench.bend -o bin/bench
if [ "$1" = check ]; then (cd .. && bend PROOF.bend --verdict); fi
echo "built impl/bin/telomare and impl/bin/bench"
