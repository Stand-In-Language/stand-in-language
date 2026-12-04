#!/usr/bin/env bash
# mk.sh: a command whose gpu mode sends every tree of forks to the GPU, however
# narrow (G.wide is 1, not 256): to test the GPU interpreter on everything.
# Builds lab/gpu/fz/telomare-all from copies of Main.bend and Gpu.bend.
set -e
cd "$(dirname "$0")"
sed -e 's|^import \.\./Spec\.bend as S$|import ../../../../Spec.bend as S|' \
    -e 's|^import \./Telomare\.bend as T$|import ../../../Telomare.bend as T|' \
    -e 's|^import \./Lang\.bend as L$|import ../../../Lang.bend as L|' \
    ../../../Main.bend > Main.bend
sed -e 's|^import \.\./Spec\.bend as S$|import ../../../../Spec.bend as S|' \
    -e 's|^import \./Telomare\.bend as T$|import ../../../Telomare.bend as T|' \
    -e 's|import "\./gpu\.c"|import "../../../gpu.c"|' \
    -e 's|U32.is_le(256, n)|U32.is_le(1, n)|' \
    ../../../Gpu.bend > Gpu.bend
grep -q 'U32.is_le(1, n)' Gpu.bend
bend Main.bend -o telomare-all
