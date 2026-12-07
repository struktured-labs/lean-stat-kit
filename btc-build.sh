#!/bin/bash
# Headless direct-lean compile of one module against the MAIN tree's prebuilt Mathlib oleans (read-only use).
# Usage: ./btc-build.sh ChainProb/BtcMining
set -o pipefail
W=$(cd "$(dirname "$0")" && pwd)
MAIN=${MAIN:-$HOME/scratch/lean-stat-kit}
L=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
MP=$(ls -d $MAIN/.lake/packages/*/.lake/build/lib/lean | tr "\n" ":")
export LEAN_PATH=$W/.out:$MP$($L --print-libdir)
cd $W; mkdir -p .out/$(dirname $1)
$L -o .out/$1.olean $1.lean
