/- NEGATIVE PROBE (must FAIL to compile): wrong reliability / life-testing claims.
   True values: two units of reliability 1/2 have series reliability 1/4 and parallel 3/4; TMR
   2-of-3 gives 27/32 at p = 3/4 and 5/32 < 1/4 at p = 1/4; 2 x 2 component redundancy at 1/2 is
   9/16 versus 7/16 for system redundancy; at (1/2, 3/4) the series Birnbaum importances are
   (3/4, 1/2) and the parallel ones (1/4, 1/2); the exponential law is exactly memoryless
   (S(s + t) = S(s) S(t), not strictly NBU); the Weibull(2, 1) hazard at t = 1 is 2; the censored
   MLE for r = 4, T = 20 is 1/5 with Fisher information 100; three parallel exponential units have
   MTTF 11 / (6 lambda); MTTF = 9, MTTR = 1 gives A = 9/10. Each claim below is intentionally
   false. -/
import StatKit.ReliabilityAndLifeTesting
open StatKit.ReliabilityAndLifeTesting

/-- Wrong: series of two 1/2 units is 1/2 (true 1/4). -/
theorem wrong_series_half : seriesRel (fun _ : Fin 2 => (1 / 2 : ℝ)) = 1 / 2 := by
  rw [seriesRel_const]
  norm_num

/-- Wrong: parallel of two 1/2 units is 1/2 (true 3/4). -/
theorem wrong_parallel_half : parallelRel (fun _ : Fin 2 => (1 / 2 : ℝ)) = 1 / 2 := by
  rw [parallelRel_const]
  norm_num

/-- Wrong TMR value at 3/4 (true 27/32). -/
theorem wrong_tmr_value : kOfNRel 3 2 (3 / 4) = 3 / 4 := by
  rw [ex_tmr_three_quarters]
  norm_num

/-- Wrong: TMR helps at p = 1/4 (true 5/32 < 1/4). -/
theorem wrong_tmr_crossover : (1 / 4 : ℝ) < kOfNRel 3 2 (1 / 4) := by
  rw [ex_tmr_quarter]
  norm_num

/-- Wrong: system-level redundancy beats component-level (true 7/16 < 9/16). -/
theorem wrong_redundancy_order :
    seriesRel (fun _ : Fin 2 => parallelRel (fun _ : Fin 2 => (1 / 2 : ℝ))) <
      parallelRel (fun _ : Fin 2 => seriesRel (fun _ : Fin 2 => (1 / 2 : ℝ))) := by
  rw [ex_component_redundancy, ex_system_redundancy]
  norm_num

/-- Wrong: the weakest series link is the least important (true 3/4 > 1/2). -/
theorem wrong_birnbaum_series :
    birnbaum (seriesStruct 2) ![1 / 2, 3 / 4] 0 < birnbaum (seriesStruct 2) ![1 / 2, 3 / 4] 1 := by
  rw [ex_birnbaum_series_zero, ex_birnbaum_series_one]
  norm_num

/-- Wrong: the weaker parallel unit is the more important one (true 1/4 < 1/2). -/
theorem wrong_birnbaum_parallel :
    birnbaum (parallelStruct 2) ![1 / 2, 3 / 4] 1 < birnbaum (parallelStruct 2) ![1 / 2, 3 / 4] 0 := by
  rw [ex_birnbaum_parallel_zero, ex_birnbaum_parallel_one]
  norm_num

/-- Wrong: the exponential law is strictly NBU (it is exactly memoryless). -/
theorem wrong_exp_strict_nbu : expSurv 1 (1 + 1) < expSurv 1 1 * expSurv 1 1 := by
  rw [expSurv_add]
  norm_num

/-- Wrong Weibull(2, 1) hazard at t = 1 (true 2). -/
theorem wrong_weibull_hazard : weibullHaz 2 1 1 = 1 := by
  norm_num [weibullHaz]

/-- Wrong: lambda = 1/4 beats the MLE 1/5 for r = 4, T = 20. -/
theorem wrong_mle : censExpLogLik 4 20 (1 / 5) < censExpLogLik 4 20 (1 / 4) := by
  have := censExpLogLik_le (r := 4) (T := 20) (lam := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

/-- Wrong Fisher information at the MLE (true 100). -/
theorem wrong_fisher : fisherInfo 4 (1 / 5) = 20 := by
  norm_num [fisherInfo]

/-- Wrong parallel MTTF: n / lambda instead of H_n / lambda (true 11 / (6 lambda)). -/
theorem wrong_parallel_mttf {lam : ℝ} (hl : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), parallelRel (fun _ : Fin 3 => Real.exp (-(lam * t))) = 3 / lam := by
  rw [ex_parallel3_mttf hl]
  field_simp
  norm_num

/-- Wrong availability: MTTF / MTTR = 9 (true 9/10). -/
theorem wrong_avail : avail 9 1 = 9 := by
  norm_num [avail]
