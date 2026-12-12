/- NEGATIVE PROBE (must FAIL to compile): wrong online-learning claims.
   True: the strongly convex OGD harmonic bound at T = 4, μ = 1, G = 2 is exactly 25 / 6 > 4;
   the tuned Hedge bound sqrt (2 log 2) for K = 2, T = 4 is positive; the harmonic sum at T = 4 is
   25 / 12 > 2; the tuned OGD bound D G sqrt 4 at D = G = 1 is 2; and 1 - exp (-1) < 1.
   Each claim below is intentionally false. -/
import StatKit.OnlineLearning
open StatKit.OnlineLearning

/-- The strongly convex harmonic bound is below 4 (false: it is 25 / 6). -/
theorem wrong_strongly_convex_lt_four : (25 : ℝ) / 6 < 4 := by
  norm_num

/-- The tuned two-expert Hedge bound is negative (false: it is positive). -/
theorem wrong_hedge_bound_neg : Real.sqrt (2 * Real.log 2) < 0 := by
  have := Real.sqrt_nonneg (2 * Real.log 2)
  linarith

/-- The harmonic sum at T = 4 is at most 2 (false: it is 25 / 12). -/
theorem wrong_harmonic_four_le_two : ∑ t : Fin 4, (1 : ℝ) / ((t : ℝ) + 1) ≤ 2 := by
  rw [ex_harmonic_four]
  norm_num

/-- The tuned OGD bound at D = G = 1, T = 4 equals 1 (false: it is 2). -/
theorem wrong_ogd_bound_one : (1 : ℝ) * 1 * Real.sqrt ((4 : ℕ) : ℝ) = 1 := by
  rw [ex_ogd_bound_value]
  norm_num

/-- 1 - exp (-1) exceeds 1 (false: exp (-1) > 0). -/
theorem wrong_one_sub_exp_gt_one : 1 - Real.exp (-1) > 1 := by
  have := Real.exp_pos (-1)
  linarith
