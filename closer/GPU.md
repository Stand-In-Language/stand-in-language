# The command's GPU route, measured again outside the sandbox

2026-12-06, olimpo (Ryzen 7 3700X, 16 threads; Radeon RX 580, Mesa's
rusticl, OpenCL 3.1). `impl/bin/telomare gpu` and `impl/bin/bench cl` open
OpenCL at run time with `dlopen("libOpenCL.so.1")`. On this machine
(NixOS) no loader is on the default search path: the implementer had one
in its sandbox (`/toolbox/lib`), and outside it the command printed `gpu:
no OpenCL` and ran on the cores. That is why the first review of 12-06
could not reproduce the GPU's lead.

`closer/ocl.sh CMD...` runs CMD with a loader on the path: ocl-icd from
the nixpkgs the pinned Bend builds with, and the machine's own vendors
(`/run/opengl-driver/etc/OpenCL/vendors`). Nothing of `impl/` is changed.

    closer/ocl.sh bash impl/lab/gpu/measure.sh     # the implementer's own script

Its whole output is `closer/gpu-2026-12-06.txt`. Evaluation, ms, best of
three (`one`: one run); `gpu` is `bench cl`, start-up included. Beside
each, what the implementer measured in its sandbox on 12-04
(impl/MEASURED.md, section 5).

| job | leaves | one | many | gpu | gpu against many | 12-04: many, gpu |
|---|---|---|---|---|---|---|
| `spin 10 12` | 1024 | 245 | 31 | 34 (stays on the cores) | | 29, 29 |
| `spin 10 16` | 1024 | 3663 | 463 | 462 (stays) | | 420, 439 |
| `spin 12 10` | 4096 | 235 | 42 | 38 (stays) | | 33, 34 |
| `spin 12 12` | 4096 | 942 | 125 | 121 (stays) | | 109, 108 |
| `spin 12 14` | 4096 | 3651 | 458 | 270 | 1.7 times faster | 410, 267 |
| `spin 12 16` | 4096 | 14683 | 1672 | 693 | 2.4 times faster | 1629, 695 |
| `spin 13 12` | 8192 | - | 231 | 170 | 1.4 times faster | 224, 171 |
| `spin 14 10` | 16384 | - | 136 | 153 (stays) | | 127, 128 |
| `spin 14 12` | 16384 | - | 463 | 206 | 2.2 times faster | 427, 213 |
| `spin 14 14` | 16384 | - | 1735 | 357 | 4.9 times faster | 1586, 356 |
| `spin 16 8` | 65536 | - | 197 | 222 (stays) | | 194, 212 |
| `spin 16 10` | 65536 | - | 532 | 395 | 1.3 times faster | 509, 389 |
| `spin 16 12` | 65536 | - | 1826 | 541 | 3.4 times faster | 1760, 552 |

Through the command, the whole process, seconds, one run each:

| program | one | many | gpu |
|---|---|---|---|
| `impl/examples/pingpong.tel`, input 20 | 14.5 | 1.65 | 0.74 |
| `impl/lab/gpu/cmd/wide.tel`, input 20000 | 7.5 | 2.29 | 2.34 (stays on the cores) |

The answers are the same on `many` and on the GPU: `spin 14 14` and
`spin 12 16` print the same digest on both, and `pingpong.tel` the same
lines on `one`, `many` and `gpu`. With `TELOMARE_GPU_VERBOSE=1` the command
names the device (AMD Radeon RX 580 Series, radeonsi) and the jobs it
sent: 16384 for `spin 14 14` (167 ms on the card, in 2 launches), 4096 for
`spin 12 16` (570 ms, 4 launches).

So the implementer's numbers stand, measured here by another hand: where
the work is thousands of independent heavy loops on small data, the GPU
is 1.3 to 4.9 times faster than sixteen threads; elsewhere the command
keeps the work on the cores. What stays as it was: the route is 808 lines
of C, tested and not proved; `T.gpu`, the function the laws name, has
still never run on a GPU (it needs CUDA); and on the FFT of the deck's
slide 15 this route is slower than the cores.
