/- NEGATIVE PROBE (must FAIL to compile): wrong differential-privacy claims.
   True: randomized response with p = 3/4 is exactly log 3-pure DP (not log 2); the TV distance
   between its two output distributions is exactly 1/2, attaining the sharp bound (3 - 1)/(3 + 1);
   the Kairouz-Oh-Viswanath region excludes alpha = beta = 0 at del = 0; the debiased estimator has
   variance p (1 - p) / (2 p - 1)^2 = 3/4 at p = 3/4; the subsampling factor 1 + q (e^eps - 1) is at
   least 1 for eps at least 0.
   Each claim below is intentionally false. -/
import StatKit.DifferentialPrivacy
open StatKit.DifferentialPrivacy

/-- rrMech (3/4) is log 2-pure DP (false: the exact level is log 3). -/
theorem wrong_rr_log2 : IsPureDP (fun _ _ => True) (Real.log 2) (rrMech (3 / 4)) := by
  rw [isPureDP_iff_pointwise]
  intro x y _ o
  rw [Real.exp_log (by norm_num)]
  cases x <;> cases y <;> cases o <;> norm_num [rrMech]

/-- TV distance of rrMech (3/4) above 1/2 (false: it is exactly 1/2). -/
theorem wrong_rr_tv :
    (∑ b : Bool, |rrMech (3 / 4) true b - rrMech (3 / 4) false b|) / 2 > 1 / 2 := by
  rw [rr34_tv]; norm_num

/-- A test with alpha = 0 and beta = 0 against rrMech (3/4) (false: KOV forbids it at del = 0). -/
theorem wrong_kov_zero :
    ∃ S : Finset Bool, ∑ o ∈ S, rrMech (3 / 4) true o = 0 ∧
      1 - ∑ o ∈ S, rrMech (3 / 4) false o = 0 :=
  ⟨{false}, by norm_num [rrMech], by norm_num [rrMech]⟩

/-- Debiased estimator variance 1/4 at p = 3/4 (false: it is 3/4). -/
theorem wrong_rr_var :
    ∑ b : Bool, rrMech (3 / 4) true b * (rrEst (3 / 4) b - (if true then 1 else 0)) ^ 2 = 1 / 4 := by
  rw [rr34_variance]; norm_num

/-- Subsampling factor below 1 for q = 1/2, eps = 1 (false: it is at least 1). -/
theorem wrong_subsample_factor : 1 + (1 / 2 : ℝ) * (Real.exp 1 - 1) < 1 := by
  nlinarith [Real.add_one_le_exp (1 : ℝ)]
