#!/usr/bin/env bash
# ocl.sh CMD...: run CMD where impl/gpu.c's dlopen("libOpenCL.so.1") finds
# an OpenCL loader. The command's GPU route opens OpenCL at run time; on a
# NixOS machine no loader is on the default search path, so outside the
# implementer's sandbox `telomare gpu` found none and ran on the cores.
# The loader is ocl-icd from the nixpkgs the pinned Bend builds with (the
# same C library as the binaries `bend -o` makes), or $OCL_LOADER (a
# directory holding libOpenCL.so.1); the vendors are the machine's own
# (/run/opengl-driver: Mesa's rusticl here, NVIDIA's on an NVIDIA machine).
#   closer/ocl.sh impl/bin/telomare gpu impl/examples/pingpong.tel
#   closer/ocl.sh bash impl/lab/gpu/measure.sh
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
dir="${OCL_LOADER:-$(cd "$root" && nix build --impure --no-link --print-out-paths --expr '(builtins.getFlake (toString ./.)).inputs.bend.inputs.nixpkgs.legacyPackages.x86_64-linux.ocl-icd')/lib}"
[ -e "$dir/libOpenCL.so.1" ] || { echo "ocl.sh: no libOpenCL.so.1 in $dir" >&2; exit 1; }
export LD_LIBRARY_PATH="$dir${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export OCL_ICD_VENDORS="${OCL_ICD_VENDORS:-/run/opengl-driver/etc/OpenCL/vendors}"
exec "$@"
