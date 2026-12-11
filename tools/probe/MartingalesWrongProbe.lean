/- NEGATIVE PROBE (must FAIL to compile): wrong martingale claims.
   True: gambler's ruin with `a = 3`, `b = 10` wins with probability `3 / 10` and lasts `21`
   steps on average, `cosh 1 ≤ exp (1 / 2)`, the Azuma bound `exp (-5 / 4) < 1 / 3`, and
   `1 / 5 > 1 / 6`. Each claim below is intentionally false. -/
import StatKit.Martingales
open MeasureTheory StatKit.Martingales

/-- Win probability `1 / 2` (false: it is `3 / 10`). -/
theorem wrong_win {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hval : ∀ ω, X ω = 0 ∨ X ω = 10) (hmeas : MeasurableSet {ω | X ω = 10})
    (hmean : ∫ ω, X ω ∂μ = 3) : μ.real {ω | X ω = 10} = 1 / 2 := by
  rw [gamblers_ruin_ex_win hval hmeas hmean]
  norm_num

/-- Expected duration `30` (false: it is `21`). -/
theorem wrong_time {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {τ : Ω → ℕ} (hval : ∀ ω, X ω = 0 ∨ X ω = 10) (hX : Integrable X μ)
    (hτ : Integrable (fun ω => (τ ω : ℝ)) μ) (hmean : ∫ ω, X ω ∂μ = 3)
    (hquad : ∫ ω, ((X ω) ^ 2 - (τ ω : ℝ)) ∂μ = 3 ^ 2) :
    ∫ ω, (τ ω : ℝ) ∂μ = 30 := by
  rw [gamblers_ruin_ex_time hval hX hτ hmean hquad]
  norm_num

/-- `cosh 1 > exp (1 / 2)` (false). -/
theorem wrong_cosh : (Real.exp 1 + Real.exp (-1)) / 2 > Real.exp (1 / 2) := by
  have := cosh_le_exp_half_sq 1
  norm_num at this ⊢
  linarith

/-- Azuma bound at least `1 / 3` (false: `exp (-5 / 4) < 1 / 3`). -/
theorem wrong_azuma : Real.exp (-(5 : ℝ) ^ 2 / (2 * 10)) ≥ 1 / 3 := by
  have := exp_neg_five_fourths_lt
  norm_num at this ⊢
  linarith

/-- `1 / 5 ≤ 1 / 6` (false). -/
theorem wrong_frac : 1 / (5 : ℝ) ≤ 1 / 6 := by
  norm_num
