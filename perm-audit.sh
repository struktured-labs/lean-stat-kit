#!/bin/bash
# Build PermValidity, audit axioms (fail-closed via tools/check_axioms.py), run negative probe (must fail).
set -o pipefail
W=$(cd "$(dirname "$0")" && pwd); MAIN=${MAIN:-$HOME/scratch/lean-stat-kit}
L=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
MP=$(ls -d $MAIN/.lake/packages/*/.lake/build/lib/lean | tr "\n" ":")
mkdir -p $W/.out
./perm-build.sh StatKit/PermValidity || { echo BUILD FAIL; exit 1; }
# make the new module importable as StatKit.PermValidity from a private root
mkdir -p $W/.out/priv/StatKit; cp $MAIN/.lake/build/lib/lean/StatKit/*.olean $W/.out/priv/StatKit/; cp $W/.out/StatKit_PermValidity.olean $W/.out/priv/StatKit/PermValidity.olean
export LEAN_PATH=$W/.out/priv:$MAIN/.lake/build/lib/lean:$MP$($L --print-libdir)
nice -n 10 $L -j1 PermAudit.lean > .out/audit.txt 2>&1; echo "audit lean exit $?"
python3 tools/check_axioms.py .out/audit.txt 17 || exit 1
echo "== negative probe (must fail)"
nice -n 10 $L -j1 tools/probe/PermSorryProbe.lean > .out/probe.txt 2>&1; pe=$?
cat .out/probe.txt
python3 tools/check_axioms.py .out/probe.txt 1 && { echo "PROBE DID NOT FAIL: BAD"; exit 1; }
grep -q "sorryAx" .out/probe.txt || { echo "probe lacks sorryAx"; exit 1; }
echo "probe correctly rejected (lean exit $pe)"
echo "== negative probe 2: wrong exact p-value must be rejected"
nice -n 10 $L -j1 tools/probe/PermWrongPValueProbe.lean > .out/probe2.txt 2>&1; pe2=$?
head -3 .out/probe2.txt
[ $pe2 -ne 0 ] || { echo "WRONG-PVALUE PROBE COMPILED: BAD"; exit 1; }
echo "probe2 correctly rejected (lean exit $pe2)"
