#!/bin/bash
# Headless direct-lean compile of one module against the MAIN tree prebuilt Mathlib + StatKit oleans (read-only use).
# Usage: ./perm-build.sh StatKit/PermValidity   (single-job, nice 10)
set -o pipefail
W=$(cd "$(dirname "$0")" && pwd)
MAIN=${MAIN:-$HOME/scratch/lean-stat-kit}
L=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
MP=$(ls -d $MAIN/.lake/packages/*/.lake/build/lib/lean | tr "\n" ":")
export LEAN_PATH=$MAIN/.lake/build/lib/lean:$MP$($L --print-libdir)
cd $W; mkdir -p .out
nice -n 10 $L -j1 -o .out/$(echo $1 | tr / _).olean $1.lean
