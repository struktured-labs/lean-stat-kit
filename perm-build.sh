#!/bin/bash
# Headless direct-lean compile against the MAIN tree's prebuilt Mathlib oleans (read-only).
# Never uses the main tree's StatKit oleans (those would shadow worktree sources).
#   ./perm-build.sh            wipe .out and rebuild StatKit modules + umbrella in dep order
#   ./perm-build.sh Mod/Path   compile one module into .out (deps must already be present)
# Single-job, nice 10.
set -euo pipefail
W=$(cd "$(dirname "$0")" && pwd)
MAIN=${MAIN:-$HOME/scratch/lean-stat-kit}
L=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}
PKG=${MATHLIB_PACKAGES:-$MAIN/.lake/packages}
MP=$(ls -d "$PKG"/*/.lake/build/lib/lean | tr "\n" ":")
export LEAN_PATH=$W/.out:$MP$("$L" --print-libdir)
cd "$W"
MODULES=(StatKit/Csv StatKit/Descriptive StatKit/Gaussian StatKit/DistFree StatKit/Split StatKit/Bridge
  StatKit/Permutation StatKit/PermValidity StatKit/BetaBernoulli StatKit/GammaPoisson StatKit/NormalNormal StatKit/NormalInvGamma StatKit/DirichletMultinomial StatKit/MCUncertainty StatKit/MCResampling StatKit/FPPValue StatKit/MultipleTesting StatKit/EValues StatKit/ImportanceSampling StatKit/ConfidenceIntervals StatKit/DecisionTheory StatKit/ConformalPrediction StatKit/LinearRegression StatKit/CramerRao StatKit/CausalInference StatKit/HypothesisTesting StatKit/KalmanFilter StatKit/Concentration StatKit/FinancialStats StatKit/Sufficiency StatKit/InformationTheory StatKit/MCMC StatKit/EMAlgorithm StatKit/Bandits StatKit/EmpiricalCDF StatKit/Bootstrap StatKit/SurvivalAnalysis StatKit/ExponentialFamilies StatKit/Shrinkage StatKit/ExtremeValues StatKit/Martingales StatKit/RankTests StatKit/ANOVA StatKit/ContingencyTables StatKit/TimeSeries StatKit/StochasticApproximation StatKit/KernelMethods StatKit/OptimalTransport StatKit/DifferentialPrivacy StatKit/SequentialTesting StatKit/StatisticalLearning StatKit/OnlineLearning StatKit/ScoringRules StatKit/GraphicalModels StatKit/VariationalInference StatKit/PCAAndLowRank StatKit/HighDimStats StatKit/NonparametricEstimation StatKit/RandomMatrix StatKit/ConvexOptimization StatKit/RobustStatistics StatKit/CopulasAndDependence StatKit/EmpiricalBayes StatKit/PointProcesses StatKit/BayesianNonparametrics StatKit/AsymptoticsAndDeltaMethod StatKit/ExtremeValueTheory StatKit/QueueingTheory StatKit/SpatialStatistics StatKit/StateSpaceAndKalman StatKit/ExperimentalDesign StatKit/SurveySampling StatKit/ReliabilityAndLifeTesting StatKit/SequentialAndSPRT StatKit/MetaAnalysis StatKit)

build_one() {
  mkdir -p ".out/$(dirname "$1")"
  nice -n 10 "$L" -j1 -o ".out/$1.olean" "$1.lean"
}

if [ $# -eq 0 ]; then
  rm -rf .out
  mkdir -p .out
  for m in "${MODULES[@]}"; do
    s=$(date +%s)
    build_one "$m" || { echo "BUILD FAIL: $m"; exit 1; }
    echo "  ok $m ($(( $(date +%s) - s ))s)"
  done
  echo "UMBRELLA BUILD PASS"
else
  mkdir -p .out
  build_one "$1"
fi
