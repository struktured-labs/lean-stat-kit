#!/usr/bin/env bash
# Fail-closed clean rebuild + audit of lean-stat-kit (headless). Any failing step => nonzero exit.
#   MATHLIB_ENV=<dir with Mathlib v4.35.0 built (lake exe cache get)>  tools/rebuild.sh
#   default MATHLIB_ENV = mathlib-env/ (run `lake exe cache get` there once).
#   MATHLIB_PACKAGES=<dir of built lake packages> overrides $MATHLIB_ENV/.lake/packages
#     (use the main tree's .lake/packages read-only when this worktree's mathlib-env has no oleans).
#   LAKE_BUILD=1 additionally runs `lake build` of the package (step 10).
set -euo pipefail
K=$(cd "$(dirname "$0")/.." && pwd); cd "$K"
M=$(realpath "${MATHLIB_ENV:-$K/mathlib-env}")
L=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}
OUT=$K/.build; LOG=$K/logs/rebuild-$(date +%Y%m%d-%H%M%S).log
mkdir -p logs; exec > >(tee "$LOG") 2>&1
die() { echo "REBUILD FAIL: $*"; exit 1; }
T0=$(date +%s)
MODULES=(StatKit/Csv StatKit/Descriptive StatKit/Gaussian StatKit/DistFree StatKit/Split StatKit/Bridge
  StatKit/Permutation StatKit/PermValidity StatKit/BetaBernoulli StatKit/GammaPoisson StatKit/NormalNormal StatKit/NormalInvGamma StatKit/DirichletMultinomial StatKit/MCUncertainty StatKit/MCResampling StatKit/FPPValue StatKit/MultipleTesting StatKit/EValues StatKit/ImportanceSampling StatKit/ConfidenceIntervals StatKit/DecisionTheory StatKit/ConformalPrediction StatKit/LinearRegression StatKit/CramerRao StatKit/CausalInference StatKit/HypothesisTesting StatKit/KalmanFilter StatKit/Concentration StatKit/FinancialStats StatKit/Sufficiency StatKit/InformationTheory StatKit/MCMC StatKit/EMAlgorithm StatKit/Bandits StatKit/EmpiricalCDF StatKit/Bootstrap StatKit/SurvivalAnalysis StatKit/ExponentialFamilies StatKit/Shrinkage StatKit/ExtremeValues StatKit/Martingales StatKit/RankTests StatKit/ANOVA StatKit/ContingencyTables StatKit/TimeSeries StatKit/StochasticApproximation StatKit/KernelMethods StatKit/OptimalTransport StatKit/DifferentialPrivacy StatKit/SequentialTesting StatKit/StatisticalLearning StatKit/OnlineLearning StatKit/ScoringRules StatKit/GraphicalModels StatKit/VariationalInference StatKit/PCAAndLowRank StatKit/HighDimStats StatKit/NonparametricEstimation StatKit/RandomMatrix StatKit/ConvexOptimization StatKit/RobustStatistics StatKit/CopulasAndDependence StatKit/EmpiricalBayes StatKit/PointProcesses StatKit/BayesianNonparametrics StatKit/AsymptoticsAndDeltaMethod StatKit/ExtremeValueTheory StatKit/QueueingTheory StatKit/SpatialStatistics StatKit/StateSpaceAndKalman StatKit/ExperimentalDesign StatKit/SurveySampling StatKit/ReliabilityAndLifeTesting StatKit/SequentialAndSPRT StatKit/MetaAnalysis StatKit Examples/Synthetic/Data Examples/Synthetic/Claims Examples/Synthetic/Permutation
  Examples/Btc/Data Examples/Btc/Clustering Examples/Btc/OutOfSample Examples/Btc/Permutation Examples)

echo "== 1. pins"
"$L" --version | tee /dev/stderr | grep -q "4.35.0, .*commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc" || die "lean pin"
grep -q '"rev": "56a005855ea17e0b0958f73ec801ae140b0a1679"' "$M/lake-manifest.json" 2>/dev/null \
  || grep -q 'rev = "v4.35.0"' "$M/lakefile.toml" || die "mathlib env pin"
cmp -s "$M/lake-manifest.json" mathlib-env/lake-manifest.json || die "mathlib env manifest differs from mathlib-env/"
echo "pins OK"

echo "== 2. SHA256SUMS"
sha256sum --quiet -c SHA256SUMS || die "checksum mismatch"
echo "checksums OK ($(wc -l < SHA256SUMS) files)"

echo "== 3. regenerate data modules and compare"
TMP=$(mktemp -d); trap 'rm -rf "$TMP"' EXIT
python3 tools/emit_csv_module.py --input examples-data/synthetic.csv --cols day,price --scale 0,2 --embed \
  --module Examples.Synthetic.Data --lean-out "$TMP/SynData.lean" --canon-out "$TMP/syn.csv"
python3 tools/emit_csv_module.py --input examples-data/btc_ohlc.csv --no-header --cols 0,4 --names date,close \
  --module Examples.Btc.Data --lean-out "$TMP/BtcData.lean" --canon-out "$TMP/btc.csv"
sed -i 's#canonical [^ ]*syn.csv#canonical data/synthetic_canon.csv#' "$TMP/SynData.lean"
sed -i 's#canonical [^ ]*btc.csv#canonical data/btc_date_close.csv#' "$TMP/BtcData.lean"
cmp "$TMP/SynData.lean" Examples/Synthetic/Data.lean || die "synthetic module not reproducible"
cmp "$TMP/syn.csv" data/synthetic_canon.csv || die "synthetic canonical not reproducible"
cmp "$TMP/BtcData.lean" Examples/Btc/Data.lean || die "btc module not reproducible"
cmp "$TMP/btc.csv" data/btc_date_close.csv || die "btc canonical not reproducible"
echo "data modules reproducible"

echo "== 4. forbidden-construct scan"
if grep -nE '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|implemented_by|@\[extern|\bunsafe\b|ofReduceBool|debug\.skipKernelTC' \
   StatKit.lean StatKit/*.lean Examples.lean Examples/*/*.lean; then die "forbidden construct"; fi
echo "scan clean"

echo "== 5. compile (fresh $OUT)"
rm -rf "$OUT"; mkdir -p "$OUT"
PKG=${MATHLIB_PACKAGES:-$M/.lake/packages}
MP=$(ls -d "$PKG"/*/.lake/build/lib/lean | tr "\n" ":")
export LEAN_PATH=$OUT:$MP$("$L" --print-libdir)
for m in "${MODULES[@]}"; do
  mkdir -p "$OUT/$(dirname "$m")"; s=$(date +%s)
  nice -n 10 "$L" -j1 -o "$OUT/$m.olean" "$m.lean" || die "compile $m"
  echo "  ok $m ($(( $(date +%s) - s ))s)"
done

echo "== 6. runtime byte check (proved parser on the on-disk canonical file)"
nice -n 10 "$L" -j1 --run Examples/Btc/DataCheck.lean data/btc_date_close.csv || die "btc data check"

echo "== 7. axiom audit (every theorem)"
N=$(python3 tools/gen_audit.py Audit.lean $(printf '%s.lean ' "${MODULES[@]}" | sed 's/^StatKit\.lean //; s/ StatKit\.lean / /; s/ Examples\.lean / /'))
nice -n 10 "$L" -j1 Audit.lean > "$TMP/audit.txt" || die "audit compile"
cp "$TMP/audit.txt" logs/axioms.txt
python3 tools/check_axioms.py "$TMP/audit.txt" "$N" || die "axiom audit"

echo "== 8. sorry probe (negative control: the audit MUST reject it)"
nice -n 10 "$L" -j1 tools/probe/SorryProbe.lean > "$TMP/probe.txt" 2>&1 || true
if python3 tools/check_axioms.py "$TMP/probe.txt" 1 >/dev/null; then die "audit accepted sorry"; fi
grep -q sorryAx "$TMP/probe.txt" || die "probe did not report sorryAx"
echo "probe correctly rejected (sorryAx)"

echo "== 9. planted-sorry probe in StatKit/Permutation (hole in a lemma must surface in the headline)"
PL=$TMP/PermPlanted.lean
sed 's/^  rw \[cnt_eq, (c_eq_g n k m).1, (c_eq_g n k m).2, g_add\]$/  sorry/' StatKit/Permutation.lean > "$PL"
cmp -s "$PL" StatKit/Permutation.lean && die "planted-sorry mutation did not apply"
printf '\n#print axioms StatKit.Permutation.permPValue_adj\n' >> "$PL"
if ! grep -nE '\bsorry\b' "$PL" >/dev/null; then die "planted file lacks sorry"; fi
echo "  forbidden-construct scan flags the planted file: OK"
nice -n 10 "$L" -j1 "$PL" > "$TMP/planted.txt" 2>&1 || true
tr '\n' ' ' < "$TMP/planted.txt" | grep -q "permPValue_adj' depends on axioms: \[[^]]*sorryAx" \
  || die "planted sorry did not reach permPValue_adj's axioms"
if python3 tools/check_axioms.py "$TMP/planted.txt" 1 >/dev/null; then die "audit accepted planted sorry"; fi
echo "planted sorry correctly rejected (permPValue_adj depends on sorryAx)"

echo "== 9b. wrong-posterior probe (Beta-Bernoulli: wrong parameter / mean / predictive must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/BetaBernWrongPosteriorProbe.lean > "$TMP/bbprobe.txt" 2>&1
BE=$?
set -e
[ "$BE" -ne 0 ] || die "wrong-posterior probe compiled"
NE=$(grep -c ": error" "$TMP/bbprobe.txt" || true)
[ "$NE" -ge 3 ] || { cat "$TMP/bbprobe.txt"; die "wrong-posterior probe: expected 3 errors, got $NE"; }
echo "wrong-posterior probe correctly rejected ($NE errors, lean exit $BE)"

echo "== 9c. wrong-posterior probe (Gamma-Poisson + Normal-Normal: wrong parameter / mean must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/GammaPoisWrongPosteriorProbe.lean > "$TMP/gpprobe.txt" 2>&1
GE=$?
set -e
[ "$GE" -ne 0 ] || die "gamma-poisson wrong-posterior probe compiled"
NG=$(grep -c ": error" "$TMP/gpprobe.txt" || true)
[ "$NG" -ge 4 ] || { cat "$TMP/gpprobe.txt"; die "gamma-poisson probe: expected 4 errors, got $NG"; }
echo "gamma-poisson/normal-normal wrong-posterior probe correctly rejected ($NG errors, lean exit $GE)"

echo "== 9d. wrong-posterior probe (Normal-Inverse-Gamma: wrong beta_n must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/NIGWrongPosteriorProbe.lean > "$TMP/nigprobe.txt" 2>&1
IE=$?
set -e
[ "$IE" -ne 0 ] || die "normal-invgamma wrong-posterior probe compiled"
NI=$(grep -c ": error" "$TMP/nigprobe.txt" || true)
[ "$NI" -ge 3 ] || { cat "$TMP/nigprobe.txt"; die "normal-invgamma probe: expected 3 errors, got $NI"; }
echo "normal-invgamma wrong-posterior probe correctly rejected ($NI errors, lean exit $IE)"

echo "== 9e. wrong-posterior probe (Dirichlet-multinomial: wrong parameter / mean / evidence / measure must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/DirMultWrongPosteriorProbe.lean > "$TMP/dmprobe.txt" 2>&1
DE=$?
set -e
[ "$DE" -ne 0 ] || die "dirichlet-multinomial wrong-posterior probe compiled"
ND=$(grep -c ": error" "$TMP/dmprobe.txt" || true)
[ "$ND" -ge 4 ] || { cat "$TMP/dmprobe.txt"; die "dirichlet-multinomial probe: expected 4 errors, got $ND"; }
echo "dirichlet-multinomial wrong-posterior probe correctly rejected ($ND errors, lean exit $DE)"

echo "== 9f. MC/FP negative probes (wrong variance constant / wrong sample size / wrong resampling mean / summation-within-u MUST fail)"
for pr in MCWrongVarianceProbe MCWrongSampleSizeProbe MCResampWrongMeanProbe FPSumWithinUProbe; do
  set +e; nice -n 10 "$L" -j1 tools/probe/$pr.lean > "$TMP/$pr.txt" 2>&1; pe=$?; set -e
  [ "$pe" -ne 0 ] || die "$pr compiled (should fail)"
  grep -q "error" "$TMP/$pr.txt" || die "$pr: no error reported"
  echo "  $pr correctly rejected (lean exit $pe): $(grep -m1 error "$TMP/$pr.txt" | cut -c1-120)"
done

echo "== 9g. Dirichlet integral probe (K=3 hypothesis-free: wrong integral / posterior / mean must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/DirKWrongIntegralProbe.lean > "$TMP/dkprobe.txt" 2>&1
KE=$?
set -e
[ "$KE" -ne 0 ] || die "dirichlet-K wrong-integral probe compiled"
NK=$(grep -c ": error" "$TMP/dkprobe.txt" || true)
[ "$NK" -ge 3 ] || { cat "$TMP/dkprobe.txt"; die "dirichlet-K probe: expected 3 errors, got $NK"; }
echo "dirichlet-K wrong-integral probe correctly rejected ($NK errors, lean exit $KE)"

echo "== 9h. Student-t probe (NIG: wrong df / predictive scale / location must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/NIGStudentTWrongProbe.lean > "$TMP/stprobe.txt" 2>&1
TE=$?
set -e
[ "$TE" -ne 0 ] || die "student-t wrong probe compiled"
NT=$(grep -c ": error" "$TMP/stprobe.txt" || true)
[ "$NT" -ge 3 ] || { cat "$TMP/stprobe.txt"; die "student-t probe: expected 3 errors, got $NT"; }
echo "student-t wrong probe correctly rejected ($NT errors, lean exit $TE)"


echo "== 9i. multiple-testing probe (wrong Bonferroni / Holm / Sidak must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/MultipleTestingWrongProbe.lean > "$TMP/mtprobe.txt" 2>&1
ME=$?
set -e
[ "$ME" -ne 0 ] || die "multiple-testing wrong probe compiled"
NM=$(grep -c ": error" "$TMP/mtprobe.txt" || true)
[ "$NM" -ge 2 ] || { cat "$TMP/mtprobe.txt"; die "multiple-testing probe: expected >=2 errors, got $NM"; }
echo "multiple-testing wrong probe correctly rejected ($NM errors, lean exit $ME)"

echo "== 9j. e-values probe (wrong wealth / threshold / alpha must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/EValuesWrongProbe.lean > "$TMP/evprobe.txt" 2>&1
EE=$?
set -e
[ "$EE" -ne 0 ] || die "e-values wrong probe compiled"
NE=$(grep -c ": error" "$TMP/evprobe.txt" || true)
[ "$NE" -ge 2 ] || { cat "$TMP/evprobe.txt"; die "e-values probe: expected >=2 errors, got $NE"; }
echo "e-values wrong probe correctly rejected ($NE errors, lean exit $EE)"

echo "== 9k. sharp-Ville / e-to-p probe (wrong calibration / factor must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/EValuesVilleWrongProbe.lean > "$TMP/vlprobe.txt" 2>&1
VE=$?
set -e
[ "$VE" -ne 0 ] || die "sharp-Ville wrong probe compiled"
NV=$(grep -c ": error" "$TMP/vlprobe.txt" || true)
[ "$NV" -ge 4 ] || { cat "$TMP/vlprobe.txt"; die "sharp-Ville probe: expected >=4 errors, got $NV"; }
echo "sharp-Ville / e-to-p wrong probe correctly rejected ($NV errors, lean exit $VE)"

echo "== 9l. importance-sampling probe (wrong ESS value / bounds / SNIS sign must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ImportanceSamplingWrongProbe.lean > "$TMP/isprobe.txt" 2>&1
SE=$?
set -e
[ "$SE" -ne 0 ] || die "importance-sampling wrong probe compiled"
NS=$(grep -c ": error" "$TMP/isprobe.txt" || true)
[ "$NS" -ge 4 ] || { cat "$TMP/isprobe.txt"; die "importance-sampling probe: expected >=4 errors, got $NS"; }
echo "importance-sampling wrong probe correctly rejected ($NS errors, lean exit $SE)"

echo "== 9m. confidence-interval probe (wrong FP widening direction / Chebyshev / Hoeffding radius must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ConfidenceIntervalsWrongProbe.lean > "$TMP/ciprobe.txt" 2>&1
CE=$?
set -e
[ "$CE" -ne 0 ] || die "confidence-interval wrong probe compiled"
NC=$(grep -c ": error" "$TMP/ciprobe.txt" || true)
[ "$NC" -ge 4 ] || { cat "$TMP/ciprobe.txt"; die "confidence-interval probe: expected >=4 errors, got $NC"; }
echo "confidence-interval wrong probe correctly rejected ($NC errors, lean exit $CE)"

echo "== 9n. decision-theory probe (wrong Bayes action / threshold / negative Brier excess / negative KL must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/DecisionTheoryWrongProbe.lean > "$TMP/dtprobe.txt" 2>&1
TE2=$?
set -e
[ "$TE2" -ne 0 ] || die "decision-theory wrong probe compiled"
NDT=$(grep -c ": error" "$TMP/dtprobe.txt" || true)
[ "$NDT" -ge 4 ] || { cat "$TMP/dtprobe.txt"; die "decision-theory probe: expected >=4 errors, got $NDT"; }
echo "decision-theory wrong probe correctly rejected ($NDT errors, lean exit $TE2)"

echo "== 9o. conformal-prediction probe (wrong quantile index / FP inflation / no-ties coverage / order statistic must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ConformalPredictionWrongProbe.lean > "$TMP/cpprobe.txt" 2>&1
CPE=$?
set -e
[ "$CPE" -ne 0 ] || die "conformal-prediction wrong probe compiled"
NCP=$(grep -c ": error" "$TMP/cpprobe.txt" || true)
[ "$NCP" -ge 4 ] || { cat "$TMP/cpprobe.txt"; die "conformal-prediction probe: expected >=4 errors, got $NCP"; }
echo "conformal-prediction wrong probe correctly rejected ($NCP errors, lean exit $CPE)"

echo "== 9p. linear-regression probe (wrong OLS slope / intercept / Gauss-Markov direction / ridge shrinkage direction / R2 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/LinearRegressionWrongProbe.lean > "$TMP/lrprobe.txt" 2>&1
LRE=$?
set -e
[ "$LRE" -ne 0 ] || die "linear-regression wrong probe compiled"
NLR=$(grep -c ": error" "$TMP/lrprobe.txt" || true)
[ "$NLR" -ge 4 ] || { cat "$TMP/lrprobe.txt"; die "linear-regression probe: expected >=4 errors, got $NLR"; }
echo "linear-regression wrong probe correctly rejected ($NLR errors, lean exit $LRE)"

echo "== 9q. cramer-rao probe (wrong CRLB direction / Bernoulli Fisher info / CRLB value / Normal Fisher info must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/CramerRaoWrongProbe.lean > "$TMP/crprobe.txt" 2>&1
CRE=$?
set -e
[ "$CRE" -ne 0 ] || die "cramer-rao wrong probe compiled"
NCR=$(grep -c ": error" "$TMP/crprobe.txt" || true)
[ "$NCR" -ge 4 ] || { cat "$TMP/crprobe.txt"; die "cramer-rao probe: expected >=4 errors, got $NCR"; }
echo "cramer-rao wrong probe correctly rejected ($NCR errors, lean exit $CRE)"

echo "== 9r. causal-inference probe (wrong Neyman variance sign / wrong ATE / AIPW unbiased with both models wrong must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/CausalInferenceWrongProbe.lean > "$TMP/ciprobe.txt" 2>&1
CIE=$?
set -e
[ "$CIE" -ne 0 ] || die "causal-inference wrong probe compiled"
NCI=$(grep -c ": error" "$TMP/ciprobe.txt" || true)
[ "$NCI" -ge 5 ] || { cat "$TMP/ciprobe.txt"; die "causal-inference probe: expected >=5 errors, got $NCI"; }
echo "causal-inference wrong probe correctly rejected ($NCI errors, lean exit $CIE)"

echo "== 9s. hypothesis-testing probe (wrong NP direction / wrong example power / wrong MLR sign / wrong size must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/HypothesisTestingWrongProbe.lean > "$TMP/htprobe.txt" 2>&1
HTE=$?
set -e
[ "$HTE" -ne 0 ] || die "HypothesisTestingWrongProbe compiled"
NHT=$(grep -c ": error" "$TMP/htprobe.txt" || true)
[ "$NHT" -ge 4 ] || { cat "$TMP/htprobe.txt"; die "HypothesisTestingWrongProbe: expected >=4 errors, got $NHT"; }
echo "HypothesisTestingWrongProbe correctly rejected ($NHT errors, lean exit $HTE)"

echo "== 9t. kalman-filter probe (wrong gain / smaller MSE for G != K / wrong MSE direction / wrong Riccati fixed points must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/KalmanFilterWrongProbe.lean > "$TMP/kfprobe.txt" 2>&1
KFE=$?
set -e
[ "$KFE" -ne 0 ] || die "KalmanFilterWrongProbe compiled"
NKF=$(grep -c ": error" "$TMP/kfprobe.txt" || true)
[ "$NKF" -ge 5 ] || { cat "$TMP/kfprobe.txt"; die "KalmanFilterWrongProbe: expected >=5 errors, got $NKF"; }
echo "KalmanFilterWrongProbe correctly rejected ($NKF errors, lean exit $KFE)"

echo "== 9u. concentration probe (wrong Cantelli/Bernstein denominators, Cantelli >= Chebyshev, Bernstein weaker than Hoeffding must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ConcentrationWrongProbe.lean > "$TMP/ccprobe.txt" 2>&1
CCE=$?
set -e
[ "$CCE" -ne 0 ] || die "concentration wrong probe compiled"
NCC=$(grep -c ": error" "$TMP/ccprobe.txt" || true)
[ "$NCC" -ge 4 ] || { cat "$TMP/ccprobe.txt"; die "concentration probe: expected >=4 errors, got $NCC"; }
echo "concentration wrong probe correctly rejected ($NCC errors, lean exit $CCE)"

echo "== 9v. financial-stats probe (wrong Kelly fraction / 2/5 beats 1/5, VaR subadditive on bond example, CVaR superadditive must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/FinancialStatsWrongProbe.lean > "$TMP/fsprobe.txt" 2>&1
FSE=$?
set -e
[ "$FSE" -ne 0 ] || die "financial-stats wrong probe compiled"
NFS=$(grep -c ": error" "$TMP/fsprobe.txt" || true)
[ "$NFS" -ge 4 ] || { cat "$TMP/fsprobe.txt"; die "financial-stats probe: expected >=4 errors, got $NFS"; }
echo "financial-stats wrong probe correctly rejected ($NFS errors, lean exit $FSE)"

echo "== 9w. sufficiency probe (wrong Rao-Blackwell direction / single-beats-mean / x0 factorization / Poisson factor / UMVUE variance must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/SufficiencyWrongProbe.lean > "$TMP/swprobe.txt" 2>&1
SWE=$?
set -e
[ "$SWE" -ne 0 ] || die "sufficiency wrong probe compiled"
NSW=$(grep -c ": error" "$TMP/swprobe.txt" || true)
[ "$NSW" -ge 4 ] || { cat "$TMP/swprobe.txt"; die "sufficiency probe: expected >=4 errors, got $NSW"; }
echo "sufficiency wrong probe correctly rejected ($NSW errors, lean exit $SWE)"

echo "== 9x. information-theory probe (wrong Pinsker constant 4 / reversed TV DPI / negative KL / TV > 1 / n^2 KL tensorization must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/InformationTheoryWrongProbe.lean > "$TMP/itprobe.txt" 2>&1
ITE=$?
set -e
[ "$ITE" -ne 0 ] || die "information-theory wrong probe compiled"
NIT=$(grep -c ": error" "$TMP/itprobe.txt" || true)
[ "$NIT" -ge 4 ] || { cat "$TMP/itprobe.txt"; die "information-theory probe: expected >=4 errors, got $NIT"; }
echo "information-theory wrong probe correctly rejected ($NIT errors, lean exit $ITE)"

echo "== 9y. mcmc probe (uniform stationary / acceptance > 1 / TV expansion / Dobrushin 1/4 / rate 1/4 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/MCMCWrongProbe.lean > "$TMP/mcmcprobe.txt" 2>&1
MCMCE=$?
set -e
[ "$MCMCE" -ne 0 ] || die "mcmc wrong probe compiled"
NMCMC=$(grep -c ": error" "$TMP/mcmcprobe.txt" || true)
[ "$NMCMC" -ge 4 ] || { cat "$TMP/mcmcprobe.txt"; die "mcmc probe: expected >=4 errors, got $NMCMC"; }
echo "mcmc wrong probe correctly rejected ($NMCMC errors, lean exit $MCMCE)"

echo "== 9z. em-algorithm probe (ELBO > log L / EM decreases L / stay at 1/2 / ELBO tight at uniform / max-responsibility M-step must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/EMAlgorithmWrongProbe.lean > "$TMP/emprobe.txt" 2>&1
EME=$?
set -e
[ "$EME" -ne 0 ] || die "em-algorithm wrong probe compiled"
NEM=$(grep -c ": error" "$TMP/emprobe.txt" || true)
[ "$NEM" -ge 4 ] || { cat "$TMP/emprobe.txt"; die "em-algorithm probe: expected >=4 errors, got $NEM"; }
echo "em-algorithm wrong probe correctly rejected ($NEM errors, lean exit $EME)"

echo "== 10a. bandits probe (negative regret / Hoeffding s^2/16 / UCB cap c/D^2 / Hedge zero regret / tuned bound < 1 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/BanditsWrongProbe.lean > "$TMP/bdprobe.txt" 2>&1
BDE=$?
set -e
[ "$BDE" -ne 0 ] || die "bandits wrong probe compiled"
NBD=$(grep -c ": error" "$TMP/bdprobe.txt" || true)
[ "$NBD" -ge 4 ] || { cat "$TMP/bdprobe.txt"; die "bandits probe: expected >=4 errors, got $NBD"; }
echo "bandits wrong probe correctly rejected ($NBD errors, lean exit $BDE)"

echo "== 10b. empirical-cdf probe (KS <= 1/4 on (0,1,2) / antitone ECDF / KS > 1 / variance > 1/(4n) at F=1/2 / left limit = right value must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/EmpiricalCDFWrongProbe.lean > "$TMP/ecprobe.txt" 2>&1
ECE=$?
set -e
[ "$ECE" -ne 0 ] || die "empirical-cdf wrong probe compiled"
NEC=$(grep -c ": error" "$TMP/ecprobe.txt" || true)
[ "$NEC" -ge 4 ] || { cat "$TMP/ecprobe.txt"; die "empirical-cdf probe: expected >=4 errors, got $NEC"; }
echo "empirical-cdf wrong probe correctly rejected ($NEC errors, lean exit $ECE)"

echo "== 10c. bootstrap probe (bootVar = sampleVar / jackknife var = bootVar/n / E bootVar = sigma^2 / jackknife correction = bootVar / bootstrap var of mean = s^2/n must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/BootstrapWrongProbe.lean > "$TMP/bsprobe.txt" 2>&1
BSE=$?
set -e
[ "$BSE" -ne 0 ] || die "bootstrap wrong probe compiled"
NBS=$(grep -c ": error" "$TMP/bsprobe.txt" || true)
[ "$NBS" -ge 4 ] || { cat "$TMP/bsprobe.txt"; die "bootstrap probe: expected >=4 errors, got $NBS"; }
echo "bootstrap wrong probe correctly rejected ($NBS errors, lean exit $BSE)"

echo "== 10d. survival-analysis probe (FH <= KM on cohort / Greenwood = 1/10 / log-rank O-E swap-invariant / hypergeometric var > d/4 / KM increasing must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/SurvivalAnalysisWrongProbe.lean > "$TMP/svprobe.txt" 2>&1
SVE=$?
set -e
[ "$SVE" -ne 0 ] || die "survival-analysis wrong probe compiled"
NSV=$(grep -c ": error" "$TMP/svprobe.txt" || true)
[ "$NSV" -ge 4 ] || { cat "$TMP/svprobe.txt"; die "survival-analysis probe: expected >=4 errors, got $NSV"; }
echo "survival-analysis wrong probe correctly rejected ($NSV errors, lean exit $SVE)"

echo "== 10e. exponential-families probe (wrong var 1/2 / logPart 0 / KL symmetry / mean decreasing / mean 1/3 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ExponentialFamiliesWrongProbe.lean > "$TMP/efprobe.txt" 2>&1
EFE=$?
set -e
[ "$EFE" -ne 0 ] || die "ExponentialFamiliesWrongProbe compiled"
NEF=$(grep -c ": error" "$TMP/efprobe.txt" || true)
[ "$NEF" -ge 4 ] || { cat "$TMP/efprobe.txt"; die "ExponentialFamiliesWrongProbe: expected >=4 errors, got $NEF"; }
echo "ExponentialFamiliesWrongProbe correctly rejected ($NEF errors, lean exit $EFE)"

echo "== 10f. shrinkage probe (JS beats MLE at p=2 / strict dominance at c=2(p-2)sigma2 / divergence 1 / optimal linear >= MLE / ridge >= OLS must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ShrinkageWrongProbe.lean > "$TMP/shprobe.txt" 2>&1
SHE=$?
set -e
[ "$SHE" -ne 0 ] || die "ShrinkageWrongProbe compiled"
NSH=$(grep -c ": error" "$TMP/shprobe.txt" || true)
[ "$NSH" -ge 4 ] || { cat "$TMP/shprobe.txt"; die "ShrinkageWrongProbe: expected >=4 errors, got $NSH"; }
echo "ShrinkageWrongProbe correctly rejected ($NSH errors, lean exit $SHE)"

echo "== 10g. extreme-values probe (gumbelCDF 0 = 1/2 / GPD excess keeps old scale / union bound violated / Hill not scale invariant / 1/log 2 beats Pareto MLE must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ExtremeValuesWrongProbe.lean > "$TMP/evtprobe.txt" 2>&1
EVTE=$?
set -e
[ "$EVTE" -ne 0 ] || die "ExtremeValuesWrongProbe compiled"
NEVT=$(grep -c ": error" "$TMP/evtprobe.txt" || true)
[ "$NEVT" -ge 5 ] || { cat "$TMP/evtprobe.txt"; die "ExtremeValuesWrongProbe: expected >=5 errors, got $NEVT"; }
echo "ExtremeValuesWrongProbe correctly rejected ($NEVT errors, lean exit $EVTE)"

echo "== 10h. martingales probe (ruin win prob 1/2 / expected duration 30 / cosh 1 > exp(1/2) / Azuma bound >= 1/3 / 1/5 <= 1/6 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/MartingalesWrongProbe.lean > "$TMP/martprobe.txt" 2>&1
MARTE=$?
set -e
[ "$MARTE" -ne 0 ] || die "MartingalesWrongProbe compiled"
NMART=$(grep -c ": error" "$TMP/martprobe.txt" || true)
[ "$NMART" -ge 5 ] || { cat "$TMP/martprobe.txt"; die "MartingalesWrongProbe: expected >=5 errors, got $NMART"; }
echo "MartingalesWrongProbe correctly rejected ($NMART errors, lean exit $MARTE)"

echo "== 10i. rank-tests probe (mwU 4 / Spearman 0 / Kendall 1/2 / rank sq-dev 3 / mwUTies complement 3 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/RankTestsWrongProbe.lean > "$TMP/rankprobe.txt" 2>&1
RANKE=$?
set -e
[ "$RANKE" -ne 0 ] || die "RankTestsWrongProbe compiled"
NRANK=$(grep -c ": error" "$TMP/rankprobe.txt" || true)
[ "$NRANK" -ge 5 ] || { cat "$TMP/rankprobe.txt"; die "RankTestsWrongProbe: expected >=5 errors, got $NRANK"; }
echo "RankTestsWrongProbe correctly rejected ($NRANK errors, lean exit $RANKE)"

echo "== 10j. anova probe (F = 5 / SSInter > 0 on additive table / SSInter = 0 on interaction table / interaction table additive / eta^2 > 1 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ANOVAWrongProbe.lean > "$TMP/anovaprobe.txt" 2>&1
ANOVAE=$?
set -e
[ "$ANOVAE" -ne 0 ] || die "ANOVAWrongProbe compiled"
NANOVA=$(grep -c ": error" "$TMP/anovaprobe.txt" || true)
[ "$NANOVA" -ge 5 ] || { cat "$TMP/anovaprobe.txt"; die "ANOVAWrongProbe: expected >=5 errors, got $NANOVA"; }
echo "ANOVAWrongProbe correctly rejected ($NANOVA errors, lean exit $ANOVAE)"

echo "== 10k. contingency-tables probe (chi^2 = 10 / OR <= RR / V^2 > 1 / no Simpson / OR not row-scale invariant must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ContingencyTablesWrongProbe.lean > "$TMP/ctabprobe.txt" 2>&1
CTABE=$?
set -e
[ "$CTABE" -ne 0 ] || die "ContingencyTablesWrongProbe compiled"
NCTAB=$(grep -c ": error" "$TMP/ctabprobe.txt" || true)
[ "$NCTAB" -ge 5 ] || { cat "$TMP/ctabprobe.txt"; die "ContingencyTablesWrongProbe: expected >=5 errors, got $NCTAB"; }
echo "ContingencyTablesWrongProbe correctly rejected ($NCTAB errors, lean exit $CTABE)"

echo "== 10l. time-series probe (MA(1) rho_1 > 1/2 / AR(1) var = 3 / MA(1) duality fails / AR(1) spectrum peaks at pi / long-run var <= var must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/TimeSeriesWrongProbe.lean > "$TMP/tsprobe.txt" 2>&1
TSE=$?
set -e
[ "$TSE" -ne 0 ] || die "TimeSeriesWrongProbe compiled"
NTS=$(grep -c ": error" "$TMP/tsprobe.txt" || true)
[ "$NTS" -ge 5 ] || { cat "$TMP/tsprobe.txt"; die "TimeSeriesWrongProbe: expected >=5 errors, got $NTS"; }
echo "TimeSeriesWrongProbe correctly rejected ($NTS errors, lean exit $TSE)"

echo "== 10m. stochastic-approximation probe (rmStep summable / rmStep^2 not summable / noise floor 0 / sqrt bound < 3/2 / 1/4 > 1/2 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/StochasticApproximationWrongProbe.lean > "$TMP/saprobe.txt" 2>&1
SAE=$?
set -e
[ "$SAE" -ne 0 ] || die "StochasticApproximationWrongProbe compiled"
NSA=$(grep -c ": error" "$TMP/saprobe.txt" || true)
[ "$NSA" -ge 5 ] || { cat "$TMP/saprobe.txt"; die "StochasticApproximationWrongProbe: expected >=5 errors, got $NSA"; }
echo "StochasticApproximationWrongProbe correctly rejected ($NSA errors, lean exit $SAE)"

echo "== 10n. kernel-methods probe (mmdSq = 4 / mmdSq < 0 / kernelDistSq < 0 / krrObj decreases with w_perp / 3^2 > 25 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/KernelMethodsWrongProbe.lean > "$TMP/kmprobe.txt" 2>&1
KME=$?
set -e
[ "$KME" -ne 0 ] || die "KernelMethodsWrongProbe compiled"
NKM=$(grep -c ": error" "$TMP/kmprobe.txt" || true)
[ "$NKM" -ge 5 ] || { cat "$TMP/kmprobe.txt"; die "KernelMethodsWrongProbe: expected >=5 errors, got $NKM"; }
echo "KernelMethodsWrongProbe correctly rejected ($NKM errors, lean exit $KME)"

echo "== 10o. optimal-transport probe (tvDist = 1/4 / maxCoupling cost < TV / TV > 1 / reversed rearrangement / W1 < CDF L1 bound must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/OptimalTransportWrongProbe.lean > "$TMP/otprobe.txt" 2>&1
OTE=$?
set -e
[ "$OTE" -ne 0 ] || die "OptimalTransportWrongProbe compiled"
NOT=$(grep -c ": error" "$TMP/otprobe.txt" || true)
[ "$NOT" -ge 5 ] || { cat "$TMP/otprobe.txt"; die "OptimalTransportWrongProbe: expected >=5 errors, got $NOT"; }
echo "OptimalTransportWrongProbe correctly rejected ($NOT errors, lean exit $OTE)"

echo "== 10p. differential-privacy probe (rrMech 3/4 log 2-DP / rr TV > 1/2 / KOV alpha = beta = 0 / rr variance 1/4 / subsampling factor < 1 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/DifferentialPrivacyWrongProbe.lean > "$TMP/dpprobe.txt" 2>&1
DPE=$?
set -e
[ "$DPE" -ne 0 ] || die "DifferentialPrivacyWrongProbe compiled"
NDP=$(grep -c ": error" "$TMP/dpprobe.txt" || true)
[ "$NDP" -ge 5 ] || { cat "$TMP/dpprobe.txt"; die "DifferentialPrivacyWrongProbe: expected >=5 errors, got $NDP"; }
echo "DifferentialPrivacyWrongProbe correctly rejected ($NDP errors, lean exit $DPE)"

echo "== 10q. sequential-testing probe (KL < 0 / Bhattacharyya > 1 / Wald 18*1/5 + 1/5 <= 1 / geometric spending > 1 at T = 3 / Hellinger = 0 for distinct coins must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/SequentialTestingWrongProbe.lean > "$TMP/sqprobe.txt" 2>&1
SQE=$?
set -e
[ "$SQE" -ne 0 ] || die "SequentialTestingWrongProbe compiled"
NSQ=$(grep -c ": error" "$TMP/sqprobe.txt" || true)
[ "$NSQ" -ge 5 ] || { cat "$TMP/sqprobe.txt"; die "SequentialTestingWrongProbe: expected >=5 errors, got $NSQ"; }
echo "SequentialTestingWrongProbe correctly rejected ($NSQ errors, lean exit $SQE)"

echo "== 10r. statistical-learning probe (Rad of {(1,1),(-1,-1)} = 0 / singleton Rad = 1 / sum_{k<3} C(4,k) = 10 / VC-2 family on Fin 4 with >= 12 sets / cosh 1 > exp(1/2) must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/StatisticalLearningWrongProbe.lean > "$TMP/slprobe.txt" 2>&1
SLE=$?
set -e
[ "$SLE" -ne 0 ] || die "StatisticalLearningWrongProbe compiled"
NSL=$(grep -c ": error" "$TMP/slprobe.txt" || true)
[ "$NSL" -ge 5 ] || { cat "$TMP/slprobe.txt"; die "StatisticalLearningWrongProbe: expected >=5 errors, got $NSL"; }
echo "StatisticalLearningWrongProbe correctly rejected ($NSL errors, lean exit $SLE)"

echo "== 10s. online-learning probe (strongly convex bound 25/6 < 4 / tuned Hedge bound sqrt(2 log 2) < 0 / harmonic H_4 <= 2 / tuned OGD bound D G sqrt 4 = 1 / 1 - exp(-1) > 1 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/OnlineLearningWrongProbe.lean > "$TMP/olprobe.txt" 2>&1
OLE=$?
set -e
[ "$OLE" -ne 0 ] || die "OnlineLearningWrongProbe compiled"
NOL=$(grep -c ": error" "$TMP/olprobe.txt" || true)
[ "$NOL" -ge 5 ] || { cat "$TMP/olprobe.txt"; die "OnlineLearningWrongProbe: expected >=5 errors, got $NOL"; }
echo "OnlineLearningWrongProbe correctly rejected ($NOL errors, lean exit $OLE)"

echo "== 10t. scoring-rules probe (q = 1/2 beats truth 3/4 under binary Brier / ece^2 > reliability on 4-sample example / Murphy decomposition fails on example / KL(p, b) < 0 / spherical prefers (1/2, 1/2) over p must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ScoringRulesWrongProbe.lean > "$TMP/srprobe.txt" 2>&1
SRE=$?
set -e
[ "$SRE" -ne 0 ] || die "ScoringRulesWrongProbe compiled"
NSR=$(grep -c ": error" "$TMP/srprobe.txt" || true)
[ "$NSR" -ge 5 ] || { cat "$TMP/srprobe.txt"; die "ScoringRulesWrongProbe: expected >=5 errors, got $NSR"; }
echo "ScoringRulesWrongProbe correctly rejected ($NSR errors, lean exit $SRE)"

echo "== 10u. graphical-models probe (XOR collider X ⊥ Y | Z / condMutInfo < 0 on independent bits / chain partition 124 / 2-node BN sums to 2 / node 2 in Markov blanket of node 0 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/GraphicalModelsWrongProbe.lean > "$TMP/gmprobe.txt" 2>&1
GME=$?
set -e
[ "$GME" -ne 0 ] || die "GraphicalModelsWrongProbe compiled"
NGM=$(grep -c ": error" "$TMP/gmprobe.txt" || true)
[ "$NGM" -ge 5 ] || { cat "$TMP/gmprobe.txt"; die "GraphicalModelsWrongProbe: expected >=5 errors, got $NGM"; }
echo "GraphicalModelsWrongProbe correctly rejected ($NGM errors, lean exit $GME)"

echo "== 10v. variational-inference probe (ELBO > log evidence / CUBO < log evidence / IWAE_2 < ELBO / mean-field entropy not additive / KL(q || posterior) < 0 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/VariationalInferenceWrongProbe.lean > "$TMP/viprobe.txt" 2>&1
VIE=$?
set -e
[ "$VIE" -ne 0 ] || die "VariationalInferenceWrongProbe compiled"
NVI=$(grep -c ": error" "$TMP/viprobe.txt" || true)
[ "$NVI" -ge 5 ] || { cat "$TMP/viprobe.txt"; die "VariationalInferenceWrongProbe: expected >=5 errors, got $NVI"; }
echo "VariationalInferenceWrongProbe correctly rejected ($NVI errors, lean exit $VIE)"

echo "== 10w. pca-low-rank probe (quadForm Sigma e0 = 1 / pve 1 = 1/2 / power iteration lowers Rayleigh quotient / quadForm Sigma e1 > 4 / Procrustes cross-term sign flipped must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/PCAAndLowRankWrongProbe.lean > "$TMP/pcaprobe.txt" 2>&1
PCAE=$?
set -e
[ "$PCAE" -ne 0 ] || die "PCAAndLowRankWrongProbe compiled"
NPCA=$(grep -c ": error" "$TMP/pcaprobe.txt" || true)
[ "$NPCA" -ge 5 ] || { cat "$TMP/pcaprobe.txt"; die "PCAAndLowRankWrongProbe: expected >=5 errors, got $NPCA"; }
echo "PCAAndLowRankWrongProbe correctly rejected ($NPCA errors, lean exit $PCAE)"

echo "== 10x. high-dim-stats probe (softThresh 1 3 = 3 / 3/2 in dead zone / elastic net minimizer 2 / hardThresh 1 (1/2) = 1/2 / null solution at lam = 1/2 / reversed RE bound / cone factor 1/2 / strong-convexity constant 1 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/HighDimStatsWrongProbe.lean > "$TMP/hdprobe.txt" 2>&1
HDE=$?
set -e
[ "$HDE" -ne 0 ] || die "HighDimStatsWrongProbe compiled"
NHD=$(grep -c ": error" "$TMP/hdprobe.txt" || true)
[ "$NHD" -ge 5 ] || { cat "$TMP/hdprobe.txt"; die "HighDimStatsWrongProbe: expected >=5 errors, got $NHD"; }
echo "HighDimStatsWrongProbe correctly rejected ($NHD errors, lean exit $HDE)"

echo "== 10y. nonparametric-estimation probe (boxcar beats Epanechnikov / Epanechnikov mu2 = 1/3 / AMISE beats hStar / NW reproduces the line at the boundary / local linear intercept 3 / quartic roughness 3/5 / KDE hOpt 2 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/NonparametricEstimationWrongProbe.lean > "$TMP/npprobe.txt" 2>&1
NPE=$?
set -e
[ "$NPE" -ne 0 ] || die "NonparametricEstimationWrongProbe compiled"
NNP=$(grep -c ": error" "$TMP/npprobe.txt" || true)
[ "$NNP" -ge 5 ] || { cat "$TMP/npprobe.txt"; die "NonparametricEstimationWrongProbe: expected >=5 errors, got $NNP"; }
echo "NonparametricEstimationWrongProbe correctly rejected ($NNP errors, lean exit $NPE)"

echo "== 10z. random-matrix probe (Gershgorin radius 1/2 / eigenvalue outside every disc / reversed Hoffman-Wielandt / semicircle m4 = 3 / MP edge 2 at gamma 1/4 / [[1,2],[2,1]] PSD / C_4 = 16 / MP m3 = 2 at gamma 1/4 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/RandomMatrixWrongProbe.lean > "$TMP/rmtprobe.txt" 2>&1
RMTE=$?
set -e
[ "$RMTE" -ne 0 ] || die "RandomMatrixWrongProbe compiled"
NRMT=$(grep -c ": error" "$TMP/rmtprobe.txt" || true)
[ "$NRMT" -ge 5 ] || { cat "$TMP/rmtprobe.txt"; die "RandomMatrixWrongProbe: expected >=5 errors, got $NRMT"; }
echo "RandomMatrixWrongProbe correctly rejected ($NRMT errors, lean exit $RMTE)"

echo "== 11a. convex-optimization probe (L = 2 smoothness / mu = 2 strong convexity / GD contraction 8/25 beats sharp 9/25 / reversed Fenchel-Young / orthant projection (0,0) / exp conj(1) = 0 / subgradient bound 1/2 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ConvexOptimizationWrongProbe.lean > "$TMP/optprobe.txt" 2>&1
OPTE=$?
set -e
[ "$OPTE" -ne 0 ] || die "ConvexOptimizationWrongProbe compiled"
NOPT=$(grep -c ": error" "$TMP/optprobe.txt" || true)
[ "$NOPT" -ge 5 ] || { cat "$TMP/optprobe.txt"; die "ConvexOptimizationWrongProbe: expected >=5 errors, got $NOPT"; }
echo "ConvexOptimizationWrongProbe correctly rejected ($NOPT errors, lean exit $OPTE)"

echo "== 11b. robust-statistics probe (huberLoss 1 3 = 3 / unclipped huberPsi 1 3 = 3 / tukeyPsi 1 2 = 1 / corrupted median above 5 / trimmed mean 200002 / Gaussian ARE above 1 / halved Tukey score bound / reversed MoM tail exp(-1) <= (sqrt 3/2)^8 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/RobustStatisticsWrongProbe.lean > "$TMP/robprobe.txt" 2>&1
ROBE=$?
set -e
[ "$ROBE" -ne 0 ] || die "RobustStatisticsWrongProbe compiled"
NROB=$(grep -c ": error" "$TMP/robprobe.txt" || true)
[ "$NROB" -ge 5 ] || { cat "$TMP/robprobe.txt"; die "RobustStatisticsWrongProbe: expected >=5 errors, got $NROB"; }
echo "RobustStatisticsWrongProbe correctly rejected ($NROB errors, lean exit $ROBE)"

echo "== 11c. copulas-dependence probe (reversed Frechet order M <= W / rho(M) = 0 / rho(FGM_1) = 1/2 / Clayton_1(1/2,1/2) = 1/4 / Clayton_1 lower tail 0 / FGM tau(1) = 1/3 / W(1/2,1/3) = 1/6 / mixture rho 1 / FGM upper tail 1/2 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/CopulasAndDependenceWrongProbe.lean > "$TMP/copprobe.txt" 2>&1
COPE=$?
set -e
[ "$COPE" -ne 0 ] || die "CopulasAndDependenceWrongProbe compiled"
NCOP=$(grep -c ": error" "$TMP/copprobe.txt" || true)
[ "$NCOP" -ge 5 ] || { cat "$TMP/copprobe.txt"; die "CopulasAndDependenceWrongProbe: expected >=5 errors, got $NCOP"; }
echo "CopulasAndDependenceWrongProbe correctly rejected ($NCOP errors, lean exit $COPE)"

echo "== 11d. empirical-bayes probe (nnPostMean 0 1 1 4 = 3 / two-component Tweedie mean 2 / Gamma-Poisson Robbins value 3 / RSL at b = 1/4 equals 1/2 / SURE minimizer 1/2 / Beta-Binomial overdispersion 2 / James-Stein RSL 1/10 / nnPostVar 1 1 = 1 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/EmpiricalBayesWrongProbe.lean > "$TMP/embprobe.txt" 2>&1
EMBE=$?
set -e
[ "$EMBE" -ne 0 ] || die "EmpiricalBayesWrongProbe compiled"
NEMB=$(grep -c ": error" "$TMP/embprobe.txt" || true)
[ "$NEMB" -ge 5 ] || { cat "$TMP/embprobe.txt"; die "EmpiricalBayesWrongProbe: expected >=5 errors, got $NEMB"; }
echo "EmpiricalBayesWrongProbe correctly rejected ($NEMB errors, lean exit $EMBE)"

echo "== 11e. point-processes probe (void prob exp(-5) / superposition rate 6 / thinning mean 3 / spread 2 / Exp(2) residual 1/4 / Hawkes rate 3/2 / Hawkes Fano 2 / MLE beaten by 3 / Fisher info 5/4 / Erlang-2 Fano 1 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/PointProcessesWrongProbe.lean > "$TMP/ppprobe.txt" 2>&1
PPE=$?
set -e
[ "$PPE" -ne 0 ] || die "PointProcessesWrongProbe compiled"
NPP=$(grep -c ": error" "$TMP/ppprobe.txt" || true)
[ "$NPP" -ge 5 ] || { cat "$TMP/ppprobe.txt"; die "PointProcessesWrongProbe: expected >=5 errors, got $NPP"; }
echo "PointProcessesWrongProbe correctly rejected ($NPP errors, lean exit $PPE)"

echo "== 11f. bayesian-nonparametrics probe (posterior base 3/4 / posterior var 7/100 / DP var 1/8 at alpha 2 / E[K_3] = 2 / tie 1/2 at alpha 2 / Ewens {2,1} = 1/3 / GEM remainder 1/4 / Herfindahl 1/2 at alpha 2 / PY tie 1/2 / PY new-table 1/4 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/BayesianNonparametricsWrongProbe.lean > "$TMP/bnpprobe.txt" 2>&1
BNPE=$?
set -e
[ "$BNPE" -ne 0 ] || die "BayesianNonparametricsWrongProbe compiled"
NBNP=$(grep -c ": error" "$TMP/bnpprobe.txt" || true)
[ "$NBNP" -ge 5 ] || { cat "$TMP/bnpprobe.txt"; die "BayesianNonparametricsWrongProbe: expected >=5 errors, got $NBNP"; }
echo "BayesianNonparametricsWrongProbe correctly rejected ($NBNP errors, lean exit $BNPE)"

echo "== 11g. asymptotics-delta probe (deltaVar 2 3 = 6 / Poisson VST var 1/2 at mu 4 / Binomial VST var 2 at p 1/2 / Fisher z derivative 2/3 at 1/2 / LR < S at R2 1/2 / median beats mean under Normal / Wilcoxon beats t under Normal / sandwich 1/2 at A 2 B 8 / CF median shift +1/6 / He_4(2) = 5 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/AsymptoticsAndDeltaMethodWrongProbe.lean > "$TMP/asymprobe.txt" 2>&1
ASYME=$?
set -e
[ "$ASYME" -ne 0 ] || die "AsymptoticsAndDeltaMethodWrongProbe compiled"
NASYM=$(grep -c ": error" "$TMP/asymprobe.txt" || true)
[ "$NASYM" -ge 5 ] || { cat "$TMP/asymprobe.txt"; die "AsymptoticsAndDeltaMethodWrongProbe: expected >=5 errors, got $NASYM"; }
echo "AsymptoticsAndDeltaMethodWrongProbe correctly rejected ($NASYM errors, lean exit $ASYME)"

echo "== 11h. extreme-value-theory probe (Gumbel max-stability exp(-1) / GEV quantile 3 at exp(-1/4) / GPD mean 2 / GPD var 9 / MEF slope 1/3 / memoryless GPD excess scale 2 / ES = VaR = 18 / ES over VaR limit 3/2 / Hill scale equivariance / cluster size 3/4 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ExtremeValueTheoryWrongProbe.lean > "$TMP/evthprobe.txt" 2>&1
EVTHE=$?
set -e
[ "$EVTHE" -ne 0 ] || die "ExtremeValueTheoryWrongProbe compiled"
NEVTH=$(grep -c ": error" "$TMP/evthprobe.txt" || true)
[ "$NEVTH" -ge 5 ] || { cat "$TMP/evthprobe.txt"; die "ExtremeValueTheoryWrongProbe: expected >=5 errors, got $NEVTH"; }
echo "ExtremeValueTheoryWrongProbe correctly rejected ($NEVTH errors, lean exit $EVTHE)"

echo "== 11i. queueing-theory probe (M/M/1 L 2 / L_q 1 / Var(N) 1 / mean tsum 2 at rho 1/2 / M/M/1/2 blocking 1/4 / Erlang B(2,1) 1/4 / Erlang C(2,1) 1/2 / C <= B / M/D/1 = M/M/1 / P-K L_q 1/4 / feedback rate 3/2 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/QueueingTheoryWrongProbe.lean > "$TMP/queueprobe.txt" 2>&1
QUEUEE=$?
set -e
[ "$QUEUEE" -ne 0 ] || die "QueueingTheoryWrongProbe compiled"
NQUEUE=$(grep -c ": error" "$TMP/queueprobe.txt" || true)
[ "$NQUEUE" -ge 5 ] || { cat "$TMP/queueprobe.txt"; die "QueueingTheoryWrongProbe: expected >=5 errors, got $NQUEUE"; }
echo "QueueingTheoryWrongProbe correctly rejected ($NQUEUE errors, lean exit $QUEUEE)"

echo "== 11j. spatial-statistics probe (sph(1/2) = 3/4 / CND contrast positive / SK no variance reduction / OK < SK / two-site OK 2/3 / K4 Moran I 0 / K4 Geary C 0 / alternating 4-cycle I = 1 / 4-cycle C = 1/2 / CSR K(2) = 2 pi / CSR L(2) = 4 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/SpatialStatisticsWrongProbe.lean > "$TMP/spatialprobe.txt" 2>&1
SPATIALE=$?
set -e
[ "$SPATIALE" -ne 0 ] || die "SpatialStatisticsWrongProbe compiled"
NSPATIAL=$(grep -c ": error" "$TMP/spatialprobe.txt" || true)
[ "$NSPATIAL" -ge 5 ] || { cat "$TMP/spatialprobe.txt"; die "SpatialStatisticsWrongProbe: expected >=5 errors, got $NSPATIAL"; }
echo "SpatialStatisticsWrongProbe correctly rejected ($NSPATIAL errors, lean exit $SPATIALE)"

echo "== 11k. state-space-kalman probe (gain 1/3 / K = 1 beats Kalman / Joseph(K = 1) = 2 / no precision gain / filtered mean 6 / DARE root 2 / K_inf 1/4 / contraction rate 1/4 / RTS increases variance / MLE beaten by S = 1 / RW 3-step forecast 2 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/StateSpaceAndKalmanWrongProbe.lean > "$TMP/kalmanprobe.txt" 2>&1
KALMANE=$?
set -e
[ "$KALMANE" -ne 0 ] || die "StateSpaceAndKalmanWrongProbe compiled"
NKALMAN=$(grep -c ": error" "$TMP/kalmanprobe.txt" || true)
[ "$NKALMAN" -ge 5 ] || { cat "$TMP/kalmanprobe.txt"; die "StateSpaceAndKalmanWrongProbe: expected >=5 errors, got $NKALMAN"; }
echo "StateSpaceAndKalmanWrongProbe correctly rejected ($NKALMAN errors, lean exit $KALMANE)"

echo "== 11l. experimental-design probe (SST = SSB + SSW + 1 / F 4 / SSE 2 / RE 3 / RE < 1 / A orthogonal to itself / A aliased with AB under I = ABC / half fraction 8 runs / linear tr 1 / linear d(1) = 1 / quadratic det(1/2) = 4/27 / quadratic traces 11 and 12 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ExperimentalDesignWrongProbe.lean > "$TMP/doeprobe.txt" 2>&1
DOEE=$?
set -e
[ "$DOEE" -ne 0 ] || die "ExperimentalDesignWrongProbe compiled"
NDOE=$(grep -c ": error" "$TMP/doeprobe.txt" || true)
[ "$NDOE" -ge 12 ] || { cat "$TMP/doeprobe.txt"; die "ExperimentalDesignWrongProbe: expected >=12 errors, got $NDOE"; }
echo "ExperimentalDesignWrongProbe correctly rejected ($NDOE errors, lean exit $DOEE)"

echo "== 11m. survey-sampling probe (FPC 2/5 / SRSWOR ratio 1 / no-FPC variance 5/4 / independent pi_ij 4/25 / HT biased / PPS-proportional HT variance 1 / proportional beats Neyman / Neyman n_1 = 4 / Kish deff 1 / deff_w < 1 / regression factor 9/25 / ratio loses to SRSWOR must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/SurveySamplingWrongProbe.lean > "$TMP/svyprobe.txt" 2>&1
SVYE=$?
set -e
[ "$SVYE" -ne 0 ] || die "SurveySamplingWrongProbe compiled"
NSVY=$(grep -c ": error" "$TMP/svyprobe.txt" || true)
[ "$NSVY" -ge 12 ] || { cat "$TMP/svyprobe.txt"; die "SurveySamplingWrongProbe: expected >=12 errors, got $NSVY"; }
echo "SurveySamplingWrongProbe correctly rejected ($NSVY errors, lean exit $SVYE)"

echo "== 11n. reliability-life-testing probe (series 1/2 / parallel 1/2 / TMR(3/4) = 3/4 / TMR helps at 1/4 / system beats component redundancy / weakest series link least important / weaker parallel unit more important / exponential strictly NBU / Weibull(2,1) hazard 1 / lambda 1/4 beats MLE 1/5 / Fisher info 20 / parallel MTTF 3/lambda / availability 9 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/ReliabilityAndLifeTestingWrongProbe.lean > "$TMP/relprobe.txt" 2>&1
RELE=$?
set -e
[ "$RELE" -ne 0 ] || die "ReliabilityAndLifeTestingWrongProbe compiled"
NREL=$(grep -c ": error" "$TMP/relprobe.txt" || true)
[ "$NREL" -ge 13 ] || { cat "$TMP/relprobe.txt"; die "ReliabilityAndLifeTestingWrongProbe: expected >=13 errors, got $NREL"; }
echo "ReliabilityAndLifeTestingWrongProbe correctly rejected ($NREL errors, lean exit $RELE)"

echo "== 11o. sequential-SPRT probe (Wald A = 19 / B = beta / A(0.01) = 100 / OC(1) = alpha / OC(-1) = 1 - beta / Bernoulli slope 3/4 / Gaussian KL 1 / CUSUM without reset / SR R_4 = 3 / Kim-DeMets first increment alpha/4 / OBF(1/4) = C/2 / e-to-p(20) = 1/10 / Poisson slope < 2 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/SequentialAndSPRTWrongProbe.lean > "$TMP/sprtprobe.txt" 2>&1
SPRTE=$?
set -e
[ "$SPRTE" -ne 0 ] || die "SequentialAndSPRTWrongProbe compiled"
NSPRT=$(grep -c ": error" "$TMP/sprtprobe.txt" || true)
[ "$NSPRT" -ge 13 ] || { cat "$TMP/sprtprobe.txt"; die "SequentialAndSPRTWrongProbe: expected >=13 errors, got $NSPRT"; }
echo "SequentialAndSPRTWrongProbe correctly rejected ($NSPRT errors, lean exit $SPRTE)"

echo "== 11p. meta-analysis probe (theta_FE 2 / Var_FE > v_1 / Q < 0 / c = 7 / tau2_DL 8 / I2 >= 1 / Var_RE < Var_FE / RE weight ratio > 4 / MH = crude 4/9 / Bucher var 2 / no net precision gain / inconsistency chi2 1 / fail-safe N 25 must NOT compile)"
set +e
nice -n 10 "$L" -j1 tools/probe/MetaAnalysisWrongProbe.lean > "$TMP/metaprobe.txt" 2>&1
METAE=$?
set -e
[ "$METAE" -ne 0 ] || die "MetaAnalysisWrongProbe compiled"
NMETA=$(grep -c ": error" "$TMP/metaprobe.txt" || true)
[ "$NMETA" -ge 13 ] || { cat "$TMP/metaprobe.txt"; die "MetaAnalysisWrongProbe: expected >=13 errors, got $NMETA"; }
echo "MetaAnalysisWrongProbe correctly rejected ($NMETA errors, lean exit $METAE)"

if [ "${LAKE_BUILD:-0}" = 1 ]; then
  echo "== 10. lake build (package)"
  s=$(date +%s)
  lake build > "$TMP/lake.txt" 2>&1 || { tail -30 "$TMP/lake.txt"; die "lake build"; }
  tail -2 "$TMP/lake.txt"
  echo "lake build OK ($(( $(date +%s) - s ))s)"
fi

echo "REBUILD PASS: ${#MODULES[@]} modules, $N theorems audited, $(( $(date +%s) - T0 ))s total; log $LOG"
