/- NEGATIVE PROBE (must FAIL to compile): wrong high-dimensional / sparse-estimation claims.
   True: softThresh 1 3 = 2, softThresh 1 (3/2) = 1/2 (outside the dead zone), the elastic net
   closed form gives elasticNetThresh 1 1 3 = 1, hardThresh 1 (1/2) = 0, the null solution is a
   LASSO minimizer for the example only when lam ≥ 3/2, the example error has squared l2 norm 1/4
   (below the RE bound 36), its l1 error 1/2 exceeds half its on-support error 1/2, and the scalar
   soft-threshold excess at θ = 0 is exactly 2 = (1/2)(0 - 2)^2.
   Each claim below is intentionally false. -/
import StatKit.HighDimStats
open StatKit.HighDimStats

/-- Soft thresholding leaves 3 unchanged (false: it is 2). -/
theorem wrong_soft_value : softThresh 1 3 = 3 := by
  rw [softThresh_ex_three]; norm_num

/-- 3/2 lies in the dead zone at lam = 1 (false: softThresh 1 (3/2) = 1/2). -/
theorem wrong_dead_zone : softThresh 1 (3 / 2) = 0 := by
  rw [softThresh_of_gt (by norm_num)]; norm_num

/-- The elastic net minimizer is 2 (false: it is 1). -/
theorem wrong_enet_minimizer : elasticNetThresh 1 1 3 = 2 := by
  rw [elasticNet_ex]; norm_num

/-- Hard thresholding keeps 1/2 at lam = 1 (false: it is 0). -/
theorem wrong_hard_value : hardThresh 1 (1 / 2) = 1 / 2 := by
  rw [hardThresh_ex_half]; norm_num

/-- The null solution is a minimizer at lam = 1/2 (false: needs lam ≥ 3/2). -/
theorem wrong_null_threshold : IsLassoMin exX exY (1 / 2) 0 := by
  rw [isLassoMin_zero_iff (by norm_num), exX_corr]
  intro j; fin_cases j <;> norm_num [exY, abs_le]

/-- Reversed RE oracle bound (false: 1/4 ≤ 36, not 36 ≤ 1/4). -/
theorem wrong_reversed_oracle :
    9 * (1 / 2 : ℝ) ^ 2 * (exS.card : ℝ) / (1 / 2 : ℝ) ^ 4 ≤ l2NormSq (exBetaHat - exBetaStar) := by
  rw [ex_l2_value, ex_l2_bound_value]; norm_num

/-- Wrong cone factor: total l1 error at most half the on-support error (false: 1/2 > 1/4). -/
theorem wrong_cone_factor :
    l1Norm (exBetaHat - exBetaStar) ≤ 1 / 2 * l1NormOn exS (exBetaHat - exBetaStar) := by
  have h := l1NormOn_le exS (exBetaHat - exBetaStar)
  rw [ex_l1_value] at *
  simp [l1NormOn, exS, exBetaHat, exBetaStar]; norm_num [abs_of_neg]

/-- Strong-convexity constant 1 instead of 1/2 (false: the excess at θ = 0 is 2 < 4). -/
theorem wrong_excess_constant : (0 - 2 : ℝ) ^ 2 ≤ softObj 1 3 0 - softObj 1 3 2 := by
  unfold softObj; norm_num
