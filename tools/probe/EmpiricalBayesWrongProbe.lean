/- NEGATIVE PROBE (must FAIL to compile): wrong empirical Bayes claims.
   True values: Normal-Normal (sigma = tau = 1, mu0 = 0) posterior mean at x = 4 is 2; the mixture
   (1/2) N(0, 1) + (1/2) N(2, 1) has Tweedie posterior mean 1 at x = 1; the Gamma-Poisson (2, 1)
   Robbins ratio at x = 3 is 5/2; the relative savings loss at b = 1/4 is 1/4; the SURE minimizer at
   (p, sigma2, S) = (4, 1, 16) is 1/4; the Beta-Binomial (M, m) = (3, 9) overdispersion factor is 3;
   the James-Stein RSL at p = 10 is 1/5; the posterior variance of the Normal-Normal model at
   sigma = tau = 1 is 1/2. Each claim below is intentionally false. -/
import StatKit.EmpiricalBayes
open StatKit.EmpiricalBayes

/-- Wrong shrinkage: the posterior mean at x = 4 is 2, not 3. -/
theorem wrong_nn_postMean : nnPostMean 0 1 1 4 = 3 := by
  unfold nnPostMean nnShrink
  norm_num

/-- Wrong Tweedie mean of the two-component mixture at x = 1 (true value 1). -/
theorem wrong_mix_postMean : normMixPostMean 1 exW exθ 1 = 2 := by
  rw [ex_mix_postMean]
  norm_num

/-- Wrong Gamma-Poisson Robbins value at x = 3 (true value 5/2). -/
theorem wrong_gp_robbins : ((3 + 1 : ℕ) : ℝ) * nbPmf 2 1 (3 + 1) / nbPmf 2 1 3 = 3 := by
  rw [nbPmf_ratio (by norm_num) (by norm_num)]
  norm_num

/-- Wrong RSL at b = 1/4 (true value 1/4). -/
theorem wrong_rsl : emRSL 1 1 (1 / 4) = 1 / 2 := by
  unfold emRSL emBayesRisk nnShrink
  norm_num

/-- Wrong SURE minimizer (true value 1/4). -/
theorem wrong_sure_bStar : bStar 4 1 16 = 1 / 2 := by
  unfold bStar
  norm_num

/-- Wrong Beta-Binomial overdispersion factor (true value 3). -/
theorem wrong_bb_overdisp : bbOverdisp 3 9 = 2 := by
  unfold bbOverdisp
  norm_num

/-- Wrong James-Stein RSL at p = 10 (true value 1/5). -/
theorem wrong_js_rsl : jsRSL 10 1 1 (10 * (1 ^ 2 + 1 ^ 2)) (1 / (((10 : ℕ) - 2) * (1 ^ 2 + 1 ^ 2))) =
    1 / 10 := by
  have h := jsRSL_eq (σ := 1) (τ := 1) one_ne_zero one_ne_zero (p := 10) (by norm_num)
    (eS := 10 * (1 ^ 2 + 1 ^ 2)) (eInvS := 1 / (((10 : ℕ) - 2) * (1 ^ 2 + 1 ^ 2)))
    (by norm_num) rfl
  rw [h]
  norm_num

/-- Wrong posterior variance at sigma = tau = 1 (true value 1/2). -/
theorem wrong_nn_postVar : nnPostVar 1 1 = 1 := by
  unfold nnPostVar nnShrink
  norm_num
