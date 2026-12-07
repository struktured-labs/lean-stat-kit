#!/bin/bash
# Clean private-out rebuild of the StatKit umbrella, fail-closed axiom audit, negative probes
# (PermSorryProbe and PermWrongPValueProbe must fail).
set -euo pipefail
W=$(cd "$(dirname "$0")" && pwd)
MAIN=${MAIN:-$HOME/scratch/lean-stat-kit}
L=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}
PKG=${MATHLIB_PACKAGES:-$MAIN/.lake/packages}
MP=$(ls -d "$PKG"/*/.lake/build/lib/lean | tr "\n" ":")
cd "$W"
./perm-build.sh || { echo BUILD FAIL; exit 1; }
export LEAN_PATH=$W/.out:$MP$("$L" --print-libdir)
nice -n 10 "$L" -j1 PermAudit.lean > .out/audit.txt 2>&1; echo "audit lean exit $?"
python3 tools/check_axioms.py .out/audit.txt 17 || exit 1
echo "== negative probe (must fail)"
set +e
nice -n 10 "$L" -j1 tools/probe/PermSorryProbe.lean > .out/probe.txt 2>&1
pe=$?
set -e
cat .out/probe.txt
if python3 tools/check_axioms.py .out/probe.txt 1; then
  echo "PROBE DID NOT FAIL: BAD"; exit 1
fi
grep -q "sorryAx" .out/probe.txt || { echo "probe lacks sorryAx"; exit 1; }
echo "probe correctly rejected (lean exit $pe)"
echo "== negative probe 2: wrong exact p-value must be rejected"
set +e
nice -n 10 "$L" -j1 tools/probe/PermWrongPValueProbe.lean > .out/probe2.txt 2>&1
pe2=$?
set -e
head -5 .out/probe2.txt
[ "$pe2" -ne 0 ] || { echo "WRONG-PVALUE PROBE COMPILED: BAD"; exit 1; }
echo "probe2 correctly rejected (lean exit $pe2)"
echo "PERM-AUDIT PASS"
