/- NEGATIVE PROBE (must FAIL to compile): wrong sufficiency / Rao-Blackwell / UMVUE claims.
   True: Rao-Blackwellization never increases variance; for n = 4, p = 1/2 the sample mean S/4
   has variance 1/16 < 1/4 = Var(x 0); the first coordinate x 0 is NOT sufficient for two
   Bernoulli draws; the Poisson sample factor is exp(-n lam). Each claim below is false. -/
import StatKit.Sufficiency
open StatKit.Sufficiency MeasureTheory ProbabilityTheory

/-- Wrong direction: Rao-Blackwellization strictly INCREASES variance (false: `δ` constant). -/
theorem wrong_rb_increases {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m₀) {δ : Ω → ℝ} (hδ : MemLp δ 2 μ) :
    Var[δ; μ] < Var[rbEst m μ δ; μ] := by
  have h := rb_variance_le hm hδ
  have g := rb_variance_gap hm hδ
  linarith [sq_integral_nonneg (μ := μ) (fun ω => δ ω - rbEst m μ δ ω)]

/-- Wrong: the single observation beats the sample mean for `n = 4`, `p = 1/2`
(true values `1/4` vs `1/16`). -/
theorem wrong_single_beats_mean :
    wvar (bernPMF (1 / 2)) (fun x : Fin 4 → Bool => ind (x 0)) <
      wvar (bernPMF (1 / 2)) (fun x : Fin 4 → Bool => (succCount x : ℝ) / ((4 : ℕ) : ℝ)) := by
  rw [bern_var_single, bern_var_prop]; norm_num

/-- Wrong: the first coordinate factorizes the two-draw Bernoulli pmf (it does not). -/
theorem wrong_first_factorizes :
    HasFactorization (bernFam 2) (fun x : Fin 2 → Bool => x 0) := by
  refine ⟨fun θ b => if b = true then θ.1 else 1 - θ.1, fun _ => 1, fun θ b => ?_,
    fun _ => zero_le_one, fun θ x => ?_⟩
  · obtain ⟨p, hp0, hp1⟩ := θ
    cases b <;> simp <;> linarith
  · obtain ⟨p, hp0, hp1⟩ := θ
    simp only [bernFam, bernPMF, Fin.prod_univ_two, mul_one]
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp

/-- Wrong Poisson factor `exp(-lam)` instead of `exp(-n lam)` (false at `n = 2`, `lam = 1`). -/
theorem wrong_poisson_factor (x : Fin 2 → ℕ) :
    ∏ i, (Real.exp (-1) * (1 : ℝ) ^ (x i) / (x i).factorial) =
      (Real.exp (-1) * (1 : ℝ) ^ (∑ i, x i)) * ∏ i, (1 / ((x i).factorial : ℝ)) := by
  rw [poisson_factor]; norm_num

/-- Wrong UMVUE variance: `Var(S/n) = p(1-p)` (true `p(1-p)/n`) at `n = 4`, `p = 1/2`. -/
theorem wrong_umvue_var :
    wvar (bernPMF (1 / 2)) (fun x : Fin 4 → Bool => (succCount x : ℝ) / ((4 : ℕ) : ℝ)) =
      1 / 2 * (1 - 1 / 2) := by
  rw [bern_var_prop]; norm_num
