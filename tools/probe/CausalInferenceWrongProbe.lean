/- NEGATIVE PROBE (must FAIL to compile): wrong causal-inference claims.
   True: Neyman variance is `S1²/m + S0²/(N-m) - Sτ²/N` (= 29/3 in the N = 4 example, ATE = 3);
   AIPW is unbiased if EITHER the propensity or the outcome models are right, not when both
   are wrong (stratum bias `aipwBias (1/2) (1/4) 0 1 0 0 = 1`).
   Each claim below is intentionally false. -/
import StatKit.CausalInference
open MeasureTheory ProbabilityTheory StatKit.CausalInference

/-- Wrong sign of the `Sτ²/N` term (general statement). -/
theorem wrong_sign_general {N m : ℕ} (Y0 Y1 : Fin N → ℝ) (hN : 2 ≤ N) (hm : 0 < m) (hmN : m < N) :
    creVar N m (diffInMeans m Y0 Y1) =
      popVar Y1 / m + popVar Y0 / ((N : ℝ) - m) + popVar (unitEffect Y0 Y1) / N :=
  neyman_variance Y0 Y1 hN hm hmN

/-- Wrong sign in the worked example (would give 31/3). -/
theorem wrong_sign_example :
    creVar 4 2 (diffInMeans 2 exY0 exY1) =
      popVar exY1 / 2 + popVar exY0 / ((4 : ℝ) - 2) + popVar (unitEffect exY0 exY1) / 4 := by
  rw [ex_creVar, ex_S1sq, ex_S0sq, ex_Stausq]; norm_num

/-- Wrong ATE in the worked example. -/
theorem wrong_ate : ate exY0 exY1 = 4 := by
  rw [ex_ate]; norm_num

/-- Both models wrong: the stratum bias is NOT zero. -/
theorem wrong_both_misspecified : aipwBias (1 / 2) (1 / 4) 0 1 0 0 = 0 := by
  unfold aipwBias; norm_num

/-- Both models wrong (general): AIPW with arbitrary `ê` and arbitrary `m0, m1` is NOT unbiased. -/
theorem wrong_aipw_any {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℕ} {X : Ω → Fin K} {W Y0 Y1 : Ω → ℝ} (hX : Measurable X)
    (hW : AEStronglyMeasurable W μ) (hbin : ∀ ω, W ω = 0 ∨ W ω = 1) (hY0 : Integrable Y0 μ)
    (hY1 : Integrable Y1 μ) {e : Fin K → ℝ} (hU : StrataUnconfounded μ X W Y0 Y1 e)
    (he : ∀ x, 0 < e x ∧ e x < 1) (m0 m1 ehat : Fin K → ℝ) :
    ∫ ω, aipw (m0 (X ω)) (m1 (X ω)) (ehat (X ω)) (W ω) (yObs W Y0 Y1 ω) ∂μ =
      ∫ ω, (Y1 ω - Y0 ω) ∂μ :=
  aipw_unbiased_of_propensity hX hW hbin hY0 hY1 hU he m0 m1
