/- NEGATIVE PROBE (must FAIL to compile): wrong stochastic-approximation claims.
   True: harmonic Robbins-Monro steps are NOT summable but ARE square summable; the noise floor
   c / alpha at alpha = 1 / 2, c = 1 is 2 (not 0); the optimal O(1 / sqrt T) bound at d0 = 4,
   G2 = 9, T = 16 is exactly 3 / 2; doubling the mini-batch halves the variance (1 / 4 < 1 / 2).
   Each claim below is intentionally false. -/
import StatKit.StochasticApproximation
open StatKit.StochasticApproximation

/-- Harmonic steps are summable (false: harmonic divergence). -/
theorem wrong_rm_summable : Summable (rmStep 1) :=
  (robbins_monro_sq_summable 1).congr (fun t => by simp [rmStep])

/-- Harmonic steps are not square summable (false: p = 2 series converges). -/
theorem wrong_rm_sq_not_summable : ¬ Summable (fun t => (rmStep 1 t) ^ 2) := by
  intro h
  exact robbins_monro_not_summable one_pos h

/-- Zero noise floor at alpha = 1 / 2, c = 1 (false: it is 2). -/
theorem wrong_noise_floor : (1 : ℝ) / (1 / 2) = 0 := by
  rw [ex_noise_floor]

/-- Optimal bound strictly below 3 / 2 (false: it equals 3 / 2). -/
theorem wrong_sqrt_bound : Real.sqrt ((4 : ℝ) * 9 / 16) < 3 / 2 := by
  rw [ex_sqrt_bound]
  norm_num

/-- Doubling the mini-batch from 2 to 4 increases the variance (false: 1 / 4 < 1 / 2). -/
theorem wrong_minibatch_double : (1 : ℝ) / 4 > (1 : ℝ) / 2 := by
  norm_num
