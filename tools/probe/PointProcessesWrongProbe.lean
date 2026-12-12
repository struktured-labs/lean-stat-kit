/- NEGATIVE PROBE (must FAIL to compile): wrong point-process claims.
   True values: the rate-2 Poisson void probability on a window of length 3 is exp (-6); superposing
   rates 2 and 3 gives rate 5 (void probability exp (-5) on a unit window); thinning Poisson(6) with
   retention 1/3 keeps a Poisson(2) count (mean 2); the two-point law {1, 3} has inspected-interval mean
   5/2; Exp(2) inter-arrivals have mean residual life 1/2; the Hawkes process with mu = 1, alpha = 1/2,
   beta = 1 has stationary rate 2 and Fano factor 4; the constant-rate MLE for 10 events on [0, 5] is 2
   (strictly better than 3); the Fisher information at lam = 2, T = 5 is 5/2; the Erlang-2 renewal
   Fano factor is 1/2. Each claim below is intentionally false. -/
import StatKit.PointProcesses
open StatKit.PointProcesses

/-- Wrong void probability (true value exp (-6)). -/
theorem wrong_void : poisPMF 2 3 0 = Real.exp (-5) := by
  rw [poisPMF_void]
  norm_num

/-- Wrong superposition: rates 2 + 3 superpose to rate 5, not 6. -/
theorem wrong_superpose : pconv (poisPMF 2 1) (poisPMF 3 1) 0 = poisPMF 6 1 0 := by
  rw [poisPMF_superpose, poisPMF_void, poisPMF_void]
  norm_num

/-- Wrong thinning: the kept count of Poisson(6) at p = 1/3 has mean 2, not 3. -/
theorem wrong_thin : ∑' k : ℕ, (k : ℝ) * (∑' d, thinJoint 6 (1 / 3) k d) = 3 := by
  rw [thin_kept_mean]
  norm_num

/-- Wrong inspection paradox: the inspected interval of the {1, 3} law has mean 5/2, not 2. -/
theorem wrong_spread : spread 2 5 = 2 := by
  unfold spread
  norm_num

/-- Wrong residual life of Exp(2) inter-arrivals (true value 1/2, the mean). -/
theorem wrong_exp_resMean : resMean (1 / 2) (2 / 2 ^ 2) = 1 / 4 := by
  unfold resMean
  norm_num

/-- Wrong Hawkes stationary rate (true value 2). -/
theorem wrong_hawkes_rate : hawkesRate 1 (1 / 2) = 3 / 2 := by
  unfold hawkesRate
  norm_num

/-- Wrong Hawkes Fano factor (true value 4). -/
theorem wrong_hawkes_fano : hawkesFano 1 (1 / 2) = 2 := by
  rw [hawkesFano_eq one_ne_zero (by norm_num)]
  norm_num

/-- Wrong MLE: lam = 3 does not beat the MLE lam = 10 / 5 = 2. -/
theorem wrong_mle : hppLogLik 10 5 2 ≤ hppLogLik 10 5 3 := by
  have := hpp_mle_strict (n := 10) (T := 5) (lam := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at this ⊢
  linarith

/-- Wrong Fisher information at lam = 2, T = 5 (true value 5/2). -/
theorem wrong_fisher : HasSum (fun k : ℕ => (k : ℝ) / 2 ^ 2 * pmf (2 * 5) k) (5 / 4) := by
  have := hpp_fisher (lam := 2) (T := 5) (by norm_num)
  convert this using 1
  norm_num

/-- Wrong Erlang-2 renewal Fano factor (true value 1/2: sub-Poisson). -/
theorem wrong_erlang_fano : renewalFano (2 / 1 ^ 2) (2 / 1) = 1 := by
  rw [renewalFano_eq (by norm_num)]
  norm_num
