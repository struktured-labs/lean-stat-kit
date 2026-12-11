/- NEGATIVE PROBE (must FAIL to compile): wrong time-series claims.
   True: |ma1Rho1 θ| ≤ 1 / 2 for every θ; for AR(1) with φ = 1 / 2, σ2 = 3 the stationary variance
   is 4 (not 3), the spectral density peaks at ω = 0 (6 / π > 2 / (3π)), and the long-run variance
   12 exceeds the marginal variance 4; the MA(1) invertibility duality gives
   ma1Rho1 (1 / 2) = ma1Rho1 2 = 2 / 5. Each claim below is intentionally false. -/
import StatKit.TimeSeries
open StatKit.TimeSeries

/-- Some MA(1) has lag-one autocorrelation above 1 / 2 (false: sharp bound 1 / 2). -/
theorem wrong_ma1_rho_gt_half : ∃ θ : ℝ, |ma1Rho1 θ| > 1 / 2 :=
  ⟨1, by norm_num [ma1Rho1]⟩

/-- AR(1) variance equals the innovation variance at φ = 1 / 2 (false: it is 4). -/
theorem wrong_ar1_var : ar1Var (1 / 2) 3 = 3 := by
  rw [ex_ar1Var]; norm_num

/-- MA(1) invertibility duality fails at θ = 2 (false: both are 2 / 5). -/
theorem wrong_ma1_dual : ma1Rho1 (1 / 2) ≠ ma1Rho1 2 := by
  rw [ex_ma1Rho1_half, ex_ma1Rho1_two]; norm_num

/-- Positive-φ AR(1) spectrum peaks at π (false: 6 / π > 2 / (3π)). -/
theorem wrong_ar1_spec_peak : ar1Spec (1 / 2) 3 0 ≤ ar1Spec (1 / 2) 3 Real.pi := by
  rw [ex_ar1Spec_zero, ex_ar1Spec_pi]
  rw [div_le_div_iff₀ Real.pi_pos (by positivity)]
  nlinarith [Real.pi_pos]

/-- Long-run variance below marginal variance for φ = 1 / 2 (false: 12 > 4). -/
theorem wrong_ar1_lrv : ar1LongRunVar (1 / 2) 3 ≤ ar1Var (1 / 2) 3 := by
  rw [ex_ar1LongRunVar, ex_ar1Var]; norm_num
