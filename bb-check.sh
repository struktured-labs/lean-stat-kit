#!/bin/bash
# Headless single-file check of a module against the MAIN tree prebuilt Mathlib oleans (read-only). nice 10, -j1.
set -euo pipefail
W=$(cd "$(dirname "$0")" && pwd)
MAIN=${MAIN:-$HOME/scratch/lean-stat-kit}
L=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}
PKG=${MATHLIB_PACKAGES:-$MAIN/.lake/packages}
MP=$(ls -d "$PKG"/*/.lake/build/lib/lean | tr "\n" ":")
export LEAN_PATH=$W/.bbout:$MP$("$L" --print-libdir)
cd "$W"; mkdir -p .bbout/StatKit
nice -n 10 "$L" -j1 -o .bbout/${1%.lean}.olean "$1"
