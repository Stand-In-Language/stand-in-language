#!/usr/bin/env bash
# mk.sh: a command whose gpu mode sends every tree of forks to the GPU, however
# narrow or light (G.wide is True): to test the GPU interpreter on everything.
# Builds lab/gpu/fz/telomare-all from copies of Main.bend and Gpu.bend.
set -e
cd "$(dirname "$0")"
sed -e 's|^import \.\./Spec\.bend as S$|import ../../../../Spec.bend as S|' \
    -e 's|^import \./Telomare\.bend as T$|import ../../../Telomare.bend as T|' \
    -e 's|^import \./Lang\.bend as L$|import ../../../Lang.bend as L|' \
    ../../../Main.bend > Main.bend
sed -e 's|^import \.\./Spec\.bend as S$|import ../../../../Spec.bend as S|' \
    -e 's|^import \./Telomare\.bend as T$|import ../../../Telomare.bend as T|' \
    -e 's|import "\./gpu\.c"|import "./gpu.c"|' \
    -e 's|^  both(U32.is_le(256, width(t, 0)), U32.is_le(268435456, work(t, 0)))$|  True{}|' \
    -e 's|^def drive(+f: T.Code, +m: T.Plan, +d: S.D, c: Bool)|def drive(+f: T.Code, +m: T.Plan, +d: S.D, +c: Bool)|' \
    ../../../Gpu.bend > Gpu.bend
# and what drive would keep on the cores goes to the GPU too, as one job
sed -i '$s/^      IO.pure(S.D, cpu(f, m, d, c))$/      offload(True{}, JLeaf{Job{f, d, c}}, f, m, d, c)/' Gpu.bend
grep -q 'offload(True{}, JLeaf' Gpu.bend
grep -q '^  True{}$' Gpu.bend
# constructor ids are named by import path: from here, Spec is ../../../../
sed -e 's/CID____Spec_/CID_____________Spec_/g' -e 's/CID_Telomare_/CID__________Telomare_/g' \
    ../../../gpu.c > gpu.c
bend Main.bend -o telomare-all
