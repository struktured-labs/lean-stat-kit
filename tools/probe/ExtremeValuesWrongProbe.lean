/- NEGATIVE PROBE (must FAIL to compile): wrong extreme-value claims.
   True: `gumbelCDF 0 = exp (-1)`, the GPD excess over `u = 2` has scale `β + ξ u = 2` (ratio `1/4`,
   not `gpdSurv (1/2) 1 4 = 1/9`), `1 - (1 - 1/2)^2 = 3/4 ≤ 1` (union bound), the Hill estimator is
   scale invariant, and the Pareto MLE on `(2, 4, 8)` over `u = 1` is `1 / (2 log 2)`.
   Each claim below is intentionally false. -/
import StatKit.ExtremeValues
open StatKit.ExtremeValues

/-- Gumbel median at zero (false: `gumbelCDF 0 = exp (-1) ≈ 0.368`). -/
theorem wrong_gumbel_zero : gumbelCDF 0 = 1 / 2 := by
  rw [gumbelCDF_zero]
  norm_num

/-- Threshold excess keeps the old scale (false: `1/4 ≠ 1/9`). -/
theorem wrong_gpd_scale : gpdSurv (1 / 2) 1 6 / gpdSurv (1 / 2) 1 2 = gpdSurv (1 / 2) 1 4 := by
  rw [gpd_threshold_ex.1, gpdSurv_half_one_four]
  norm_num

/-- Union bound violated at `p = 1/2`, `n = 2` (false: `3/4 ≤ 1`). -/
theorem wrong_union : 1 - (1 - (1 / 2 : ℝ)) ^ 2 > 2 * (1 / 2) := by
  norm_num

/-- Hill estimator not scale invariant (false). -/
theorem wrong_hill_scale : hillEst 2 ![(4 : ℝ), 8, 16] ≠ hillEst 1 ![(2 : ℝ), 4, 8] := by
  rw [hillEst_ex_scaled]
  norm_num

/-- `1 / log 2` beats the MLE `1 / (2 log 2)` (false: strictly worse). -/
theorem wrong_mle : paretoLogLik 1 ![(2 : ℝ), 4, 8] (1 / Real.log 2)
    ≥ paretoLogLik 1 ![(2 : ℝ), 4, 8] (1 / (2 * Real.log 2)) := by
  have := paretoLogLik_ex_lt
  norm_num
