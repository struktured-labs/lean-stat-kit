/- NEGATIVE PROBE (must FAIL to compile): wrong asymptotic-statistics claims.
   True values: deltaVar 2 3 = 12; the Poisson VST 2 sqrt x has asymptotic variance 1 at every mu
   (at mu = 4: deltaVar (1/2) 4 = 1); the Binomial VST at p = 1/2 has variance deltaVar 2 (1/4) = 1;
   the Fisher z-transform has derivative 4/3 at rho = 1/2; at R^2 = 1/2 the linear-model LR
   statistic n log 2 exceeds the score statistic n/2; the median-vs-mean ARE under the Normal is
   2/pi < 1; the Wilcoxon-vs-t ARE under the Normal is 3/pi < 1; the sandwich variance with A = 2,
   B = 8 is 2 (not the model-based 1/2); the Cornish-Fisher median shift at skewness 1, n = 1 is
   -1/6; He_4(2) = -5. Each claim below is intentionally false. -/
import StatKit.AsymptoticsAndDeltaMethod
open StatKit.AsymptoticsAndDeltaMethod

/-- Wrong delta variance (true value 12). -/
theorem wrong_deltaVar : deltaVar 2 3 = 6 := by
  unfold deltaVar
  norm_num

/-- Wrong Poisson VST variance (true value 1). -/
theorem wrong_poissonVST : deltaVar (1 / Real.sqrt 4) 4 = 1 / 2 := by
  rw [deltaVar_inv_sqrt (by norm_num)]
  norm_num

/-- Wrong Binomial VST variance at p = 1/2 (true value 1). -/
theorem wrong_binomVST : deltaVar 2 (1 / 4) = 2 := by
  unfold deltaVar
  norm_num

/-- Wrong Fisher z derivative at rho = 1/2 (true value 4/3). -/
theorem wrong_fisherZ_deriv : HasDerivAt fisherZ (2 / 3) (1 / 2) := by
  refine (hasDerivAt_fisherZ abs_half_lt_one).congr_deriv ?_
  norm_num

/-- Wrong ordering LR < S at R^2 = 1/2 (true: n/2 < n log 2). -/
theorem wrong_lr_lt_score : lrLM 1 (1 / 2) < scoreLM 1 (1 / 2) := by
  rw [(example_triad_half 1).2.1, (example_triad_half 1).2.2]
  have h := Real.log_two_gt_d9
  norm_num
  linarith

/-- Wrong: median beats mean under the Normal (true ARE 2/pi < 1). -/
theorem wrong_median_normal : 1 < pitmanARE (Real.pi / 2) 1 := by
  unfold pitmanARE
  rw [one_lt_div (by linarith [Real.pi_pos])]
  linarith [Real.pi_gt_three]

/-- Wrong: Wilcoxon beats t under the Normal (true ARE 3/pi < 1). -/
theorem wrong_wilcoxon_normal : 1 < 3 / Real.pi := by
  rw [one_lt_div Real.pi_pos]
  linarith [Real.pi_gt_three]

/-- Wrong sandwich variance: claims the model-based 1/2 (true value 2). -/
theorem wrong_sandwich : sandwichVar 2 8 = 1 / 2 := by
  unfold sandwichVar
  norm_num

/-- Wrong Cornish-Fisher median shift sign (true value -1/6). -/
theorem wrong_cf_median : cfQuantile 1 0 1 0 = 1 / 6 := by
  rw [cfQuantile_zero, Real.sqrt_one]
  norm_num

/-- Wrong Hermite value (true He_4(2) = -5). -/
theorem wrong_hermite : hermite 4 2 = 5 := by
  rw [hermite_four]
  norm_num
