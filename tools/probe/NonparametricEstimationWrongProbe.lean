/- NEGATIVE PROBE (must FAIL to compile): wrong nonparametric-estimation claims.
   True: the Epanechnikov kernel has mu2 = 1/5 and efficiency 9/125 (strictly below boxcar 1/12),
   the quartic roughness is 5/7, the histogram example (A = 1, B = 2, n = 1) has AMISE 3 at the optimum
   h = 1 and 17/4 at h = 1/2, the KDE example has optimal bandwidth 1, Nadaraya-Watson at the boundary
   point 0 of the line 1 + 2 X returns 3 (bias 2), and the local linear intercept is exactly 1.
   Each claim below is intentionally false. -/
import StatKit.NonparametricEstimation
open StatKit.NonparametricEstimation

/-- Boxcar beats Epanechnikov (false: 1/12 > 9/125). -/
theorem wrong_boxcar_beats : kerEff boxcarKernel < kerEff epanechnikovKernel := by
  rw [boxcar_eff, epanechnikov_eff]; norm_num

/-- Epanechnikov second moment is 1/3 (false: it is 1/5). -/
theorem wrong_epan_mu2 : kerMu2 epanechnikovKernel = 1 / 3 := by
  rw [epanechnikov_mu2]; norm_num

/-- A worse bandwidth beats the optimum: AMISE at h = 1/2 is below AMISE at h* = 1 (false). -/
theorem wrong_amise_beats_hstar : amise2 1 2 1 (1 / 2) < amise2 1 2 1 1 := by
  unfold amise2; norm_num

/-- Nadaraya-Watson reproduces the line at the boundary x0 = 0 (false: it returns 3, not 1). -/
theorem wrong_nw_reproduces : nwEst exW exY = 1 + 2 * 0 := by
  rw [ex_nw]; norm_num

/-- Local linear intercept has bias 2 on linear data (false: it is exactly 1). -/
theorem wrong_ll_bias : llIntercept exW exX exY 0 = 3 := by
  rw [ex_ll_intercept]; norm_num

/-- Quartic roughness is 3/5 (false: it is 5/7). -/
theorem wrong_quartic_rough : kerRough quarticKernel = 3 / 5 := by
  rw [quartic_rough]; norm_num

/-- Optimal KDE bandwidth for A = 1, B = 4, n = 1 is 2 (false: it is 1). -/
theorem wrong_kde_hopt : hOpt4 1 4 1 = 2 := by
  rw [kde_example_hOpt]; norm_num

