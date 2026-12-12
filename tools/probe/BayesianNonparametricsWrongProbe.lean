/- NEGATIVE PROBE (must FAIL to compile): wrong Bayesian nonparametric claims.
   True values: under DP(1, G0) with G0(A) = 1/2 and 3 of 4 observations in A the posterior base mass is
   7/10 and the posterior variance of G(A) is 7/200; the DP(2) prior variance at p = 1/2 is 1/12; the
   expected number of CRP clusters E[K_3] at alpha = 1 is 11/6; the tie probability at alpha = 2 is 1/3;
   the Ewens probability of the size profile {2, 1} at alpha = 1 is 1/6; the GEM(1) expected truncation
   remainder after 3 breaks is 1/8; the GEM(2) Herfindahl index is 1/3; the PY(1/2, 1) tie probability is
   1/4; the PY(1/2, 1) new-table probability with 2 tables and 3 customers is 1/2. Each claim below is
   intentionally false. -/
import StatKit.BayesianNonparametrics
open StatKit.BayesianNonparametrics

/-- Wrong posterior base mass (true value 7/10). -/
theorem wrong_postBase : postBase 1 4 (1 / 2) 3 = 3 / 4 := by
  unfold postBase
  norm_num

/-- Wrong posterior variance (true value 7/200). -/
theorem wrong_postVar : postVar 1 4 (1 / 2) 3 = 7 / 100 := by
  rw [postVar_eq (by norm_num)]
  unfold postBase
  norm_num

/-- Wrong DP prior variance (true value 1/12). -/
theorem wrong_dpVar : dpVar 2 (1 / 2) = 1 / 8 := by
  rw [dpVar_eq (by norm_num)]
  norm_num

/-- Wrong expected cluster count (true value 11/6). -/
theorem wrong_crpMean : crpMean 1 3 = 2 := by
  simp [crpMean, Finset.sum_range_succ]
  norm_num

/-- Wrong tie probability (true value 1/3). -/
theorem wrong_tie : tieProb 2 = 1 / 2 := by
  rw [tieProb_eq]
  norm_num

/-- Wrong Ewens probability (true value 1/6). -/
theorem wrong_eppf : eppfDP 1 ![2, 1] = 1 / 3 := by
  simp [eppfDP, risingFac, Finset.prod_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
  norm_num

/-- Wrong GEM truncation remainder (true value 1/8). -/
theorem wrong_gemR : gemMeanR 1 3 = 1 / 4 := by
  rw [gemMeanR_eq one_pos]
  norm_num

/-- Wrong GEM Herfindahl index (true value 1/3). -/
theorem wrong_herfindahl : ∑' k, gemMeanW2 2 k = 1 / 2 := by
  rw [gemMeanW2_tsum (by norm_num)]
  norm_num

/-- Wrong Pitman-Yor tie probability (true value 1/4, below the DP value 1/2). -/
theorem wrong_pyTie : pyTie (1 / 2) 1 = 1 / 2 := by
  rw [pyTie_eq]
  norm_num

/-- Wrong Pitman-Yor new-table probability (true value 1/2). -/
theorem wrong_pyNew : pyNew (1 / 2) 1 2 3 = 1 / 4 := by
  unfold pyNew
  norm_num
