/- NEGATIVE PROBE (must FAIL to compile): wrong meta-analysis claims.
   True values: the 3-study example (y = 1, 2, 4; v = 1, 1/2, 1/4) has theta_FE = 3, Var_FE = 1/7,
   Q = 10, c = 4, tau^2_DL = 2, I^2 = 4/5, Var_RE(2) = 45/53 > Var_FE, and RE weight ratio 4/3 < 4;
   the Mantel-Haenszel Simpson example has OR_MH = 2 (crude 4/9); the Bucher indirect variance
   for v_AB = 1, v_AC = 2 is 3; the combined variance netVar 1 3 is 3/4; the inconsistency
   chi-square for the triangle is 1/4; the fail-safe N for (10, 2, 5) is 20. Each claim below is
   intentionally false. -/
import StatKit.MetaAnalysis
open StatKit.MetaAnalysis

/-- Wrong fixed-effect estimate (true 3). -/
theorem wrong_thetaFE : thetaFE Finset.univ ex3y ex3v = 2 := by
  rw [ex3_thetaFE]
  norm_num

/-- Pooling inflates the variance above a single study (true 1/7 < 1). -/
theorem wrong_varFE_gt : 1 < varFE Finset.univ ex3v := by
  rw [ex3_varFE]
  norm_num

/-- Negative Cochran Q (true 10). -/
theorem wrong_Q_neg : cochranQ Finset.univ ex3y ex3v < 0 := by
  rw [ex3_Q]
  norm_num

/-- Scaling constant without the sum w^2 / sum w correction (true 4). -/
theorem wrong_c : cConst Finset.univ (ivw ex3v) = 7 := by
  rw [ex3_c]
  norm_num

/-- DerSimonian-Laird without dividing by c (true 2). -/
theorem wrong_tauDL : tauDLdata Finset.univ ex3y ex3v = 8 := by
  rw [ex3_tauDL]
  norm_num

/-- I^2 at least one (true 4/5). -/
theorem wrong_I2 : 1 ≤ I2data Finset.univ ex3y ex3v := by
  rw [ex3_I2]
  norm_num

/-- Random-effects variance below fixed-effect variance (true 45/53 > 1/7). -/
theorem wrong_varRE_lt : varRE Finset.univ ex3v 2 < varFE Finset.univ ex3v := by
  rw [ex3_varRE, ex3_varFE]
  norm_num

/-- Weight ratio increasing in tau^2 (true 4/3 < 4). -/
theorem wrong_ratio_up : 4 < wRE ex3v 2 2 / wRE ex3v 2 0 := by
  rw [ex3_weight_ratio.1]
  norm_num

/-- Mantel-Haenszel equal to the crude odds ratio (true 2). -/
theorem wrong_MH : orMH Finset.univ ![(8 : ℝ), 20] ![2, 40] ![40, 2] ![20, 8] ![70, 70] = 4 / 9 := by
  rw [ex_MH_simpson.1]
  norm_num

/-- Bucher variance as the larger component (true 3). -/
theorem wrong_bucherVar : bucherVar 1 2 = 2 := by
  norm_num [bucherVar]

/-- No precision gain from combining direct and indirect evidence (true 3/4). -/
theorem wrong_netVar : netVar 1 3 = 1 := by
  norm_num [netVar]

/-- Inconsistency chi-square without the variance denominator (true 1/4). -/
theorem wrong_incons : inconsZ2 1 1 2 3 = 1 := by
  norm_num [inconsZ2]

/-- Wrong fail-safe N (true 20). -/
theorem wrong_failSafe : failSafeN 10 2 5 = 25 := by
  norm_num [failSafeN]

