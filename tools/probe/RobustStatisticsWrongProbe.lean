/- NEGATIVE PROBE (must FAIL to compile): wrong robust-statistics claims.
   True: huberLoss 1 3 = 3 - 1/2 = 5/2 and huberPsi 1 3 = 1 (clipped); Tukey's score vanishes beyond c,
   so tukeyPsi 1 2 = 0; every median of ![1, 2, 3, 4, 1000000] lies in [1, 4] (3 is one); the 1-trimmed
   mean of the corrupted sample is 3, not the corrupted mean 200002; the Gaussian ARE 2/pi is below 1;
   the Tukey score bound 16 c/(25 sqrt 5) is attained at c/sqrt 5; and (sqrt 3/2)^8 = 81/256 <= exp(-1),
   not the reverse. Each claim below is intentionally false. -/
import StatKit.RobustStatistics
open StatKit.RobustStatistics

/-- Wrong Huber loss at r = 3 (true: 5/2). -/
theorem wrong_huber_three : huberLoss 1 3 = 3 := by
  rw [huberLoss_of_ge (by norm_num) (by norm_num)]
  norm_num

/-- Unclipped Huber score (true: huberPsi 1 3 = 1). -/
theorem wrong_huber_psi : huberPsi 1 3 = 3 := by
  rw [huberPsi_of_ge (by norm_num) (by norm_num)]
  norm_num

/-- Tukey score nonzero at r = 2 > c = 1 (true: 0). -/
theorem wrong_tukey_psi : tukeyPsi 1 2 = 1 := by
  rw [tukeyPsi_eq_zero_of_le (by norm_num) (by norm_num)]
  norm_num

/-- Corrupted median escapes [1, 5] (true: every median lies in [1, 4]). -/
theorem wrong_median_far {m : ℝ} (hm : IsMedian exCorrupt m) : 5 < m := by
  have := ex_median_corrupt_bounded hm
  linarith

/-- Trimmed mean follows the outlier (true: 3). -/
theorem wrong_trimmed : trimmedMean 1 exCorrupt = 200002 := by
  rw [ex_trimmed_corrupt]
  norm_num

/-- Gaussian ARE above 1 (true: 2/pi < 2/3). -/
theorem wrong_are_gaussian : 1 < areMedianGaussian := by
  have := Real.pi_gt_three
  rw [areMedianGaussian, lt_div_iff₀ Real.pi_pos]
  linarith

/-- Tukey score bound halved (true: the bound 16/(25 sqrt 5) is attained). -/
theorem wrong_tukey_bound : tukeyPsi 1 (1 / Real.sqrt 5) ≤ 1 / 2 * (1 / Real.sqrt 5) := by
  rw [tukeyPsi_at_optimum (by norm_num)]
  have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ this]
  field_simp
  norm_num

/-- Reversed median-of-means tail at K = 8 (true: 81/256 <= exp(-1)). -/
theorem wrong_mom_reversed : Real.exp (-1) ≤ (Real.sqrt 3 / 2) ^ 8 := by
  rw [ex_sqrt3_half_pow_eight]
  have := Real.add_one_le_exp (-1)
  norm_num at this ⊢
  linarith
