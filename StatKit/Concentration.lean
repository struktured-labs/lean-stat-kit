import Mathlib

/-!
# StatKit.Concentration: variance-sensitive concentration inequalities

* Generic Chernoff bound `chernoff_mgf`: `μ {t ≤ X} ≤ e^{-λt} E[e^{λX}]` (`λ > 0`).
* Cantelli (one-sided Chebyshev) `cantelli`: `μ {t ≤ X - E X} ≤ Var / (Var + t²)`, via
  `cantelli_aux` (shift `c ≥ 0` + Markov, then `c = Var / t`); strict improvement over Chebyshev
  `cantelli_lt_chebyshev` when `Var > 0`.
* Bernstein: scalar series bound `exp_le_bernstein` / `exp_mul_le_bernstein`
  (`e^{λx} ≤ 1 + λx + λ²x² / (2 (1 - λM/3))`, from `(k+2)! ≥ 2·3^k` and a geometric series),
  single-variable MGF bounds `bernstein_mgf`, `bernstein_mgf_exp`, and the multi-variable
  `bernstein`: `μ {t ≤ Σ Xᵢ} ≤ exp(-t² / (2 (v + M t / 3)))` for independent, zero-mean,
  `|Xᵢ| ≤ M` summands with `Σ Var Xᵢ ≤ v` (the degenerate `v = 0` case is a limit of `v' ↓ v`),
  plus `bernstein_two_sided`.
* Multiplicative Chernoff for independent `{0,1}` sums with mean `m`: exact MGF
  `mgf_zero_one` (`1 + p (e^λ - 1)`), `chernoff_upper_exact` (KL exponent
  `m (δ - (1+δ) log(1+δ))`, equal to `(e^δ / (1+δ)^(1+δ))^m` by `chernoff_kl_form`),
  `chernoff_upper` (`exp(-δ² m / (2 + δ))`), `chernoff_upper_le_one` (`exp(-δ² m / 3)`,
  `δ ≤ 1`), `chernoff_lower` (`P(S ≤ (1-δ) m) ≤ exp(-δ² m / 2)`, any `δ ≥ 0`).
* Examples: Cantelli `1/2` vs Chebyshev `1` at `Var = t = 1`; rare-event Bernstein exponent
  `15/4` vs Hoeffding `1/5` for `n = 1000, p = 1/100, v = 10, M = 1, t = 10` (over 18x).

Not covered: Bennett's inequality, martingale (Freedman) versions, empirical-Bernstein.
-/

open MeasureTheory ProbabilityTheory Real Finset Filter Topology

namespace StatKit.Concentration

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bridge from a real-valued measure bound to an `ENNReal` bound (finite measures). -/
theorem measure_le_ofReal_of_real_le {μ : Measure Ω} [IsFiniteMeasure μ] {s : Set Ω} {b : ℝ}
    (h : μ.real s ≤ b) : μ s ≤ ENNReal.ofReal b := by
  rw [← ofReal_measureReal (measure_ne_top μ s)]
  exact ENNReal.ofReal_le_ofReal h

/-! ## 1. Generic Chernoff bound -/

theorem chernoff_mgf (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ) {lam : ℝ} (t : ℝ)
    (hlam : 0 < lam) (hint : Integrable (fun ω => Real.exp (lam * X ω)) μ) :
    μ {ω | t ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-lam * t) * ∫ ω, Real.exp (lam * X ω) ∂μ) :=
  measure_le_ofReal_of_real_le (measure_ge_le_exp_mul_mgf t hlam.le hint)

/-! ## 2. Cantelli -/

theorem cantelli_aux (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    μ.real {ω | t ≤ X ω - ∫ x, X x ∂μ} ≤ (variance X μ + c ^ 2) / (t + c) ^ 2 := by
  set m := ∫ x, X x ∂μ with hm
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hsq : Integrable (fun ω => (X ω - m) ^ 2) μ := (hX.sub (memLp_const m)).integrable_sq
  have hlin : Integrable (fun ω => 2 * c * (X ω - m)) μ :=
    (hXi.sub (integrable_const m)).const_mul _
  have hY : Integrable (fun ω => (X ω - m + c) ^ 2) μ :=
    ((hX.sub (memLp_const m)).add (memLp_const c)).integrable_sq
  have h0 : ∫ ω, (X ω - m) ∂μ = 0 := by
    rw [integral_sub hXi (integrable_const m)]; simp [m]
  have hint : ∫ ω, (X ω - m + c) ^ 2 ∂μ = variance X μ + c ^ 2 := by
    have h1 : (fun ω => (X ω - m + c) ^ 2) =
        fun ω => (X ω - m) ^ 2 + (2 * c * (X ω - m) + c ^ 2) := by
      funext ω; ring
    have hlc : Integrable (fun ω => 2 * c * (X ω - m) + c ^ 2) μ := hlin.add (integrable_const _)
    rw [h1, integral_add hsq hlc,
      integral_add hlin (integrable_const _), integral_const_mul, h0,
      ← variance_eq_integral hX.aemeasurable]
    simp
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => sq_nonneg (X ω - m + c)) hY ((t + c) ^ 2)
  have hsub : {ω | t ≤ X ω - m} ⊆ {ω | (t + c) ^ 2 ≤ (X ω - m + c) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hpos : 0 < (t + c) ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  calc μ.real {ω | t ≤ X ω - m} * (t + c) ^ 2
      ≤ μ.real {ω | (t + c) ^ 2 ≤ (X ω - m + c) ^ 2} * (t + c) ^ 2 :=
        mul_le_mul_of_nonneg_right (measureReal_mono hsub) hpos.le
    _ = (t + c) ^ 2 * μ.real {ω | (t + c) ^ 2 ≤ (X ω - m + c) ^ 2} := mul_comm _ _
    _ ≤ _ := hmk
    _ = _ := hint

/-- **Cantelli's one-sided Chebyshev inequality**. -/
theorem cantelli (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {t : ℝ} (ht : 0 < t) :
    μ {ω | t ≤ X ω - ∫ x, X x ∂μ} ≤
      ENNReal.ofReal (variance X μ / (variance X μ + t ^ 2)) := by
  apply measure_le_ofReal_of_real_le
  have hV := variance_nonneg X μ
  have h := cantelli_aux μ hX ht (c := variance X μ / t) (div_nonneg hV ht.le)
  have e : (variance X μ + (variance X μ / t) ^ 2) / (t + variance X μ / t) ^ 2 =
      variance X μ / (variance X μ + t ^ 2) := by
    have h1 : variance X μ + t ^ 2 ≠ 0 := by positivity
    have h2 : t ≠ 0 := ht.ne'
    field_simp
    ring
  rw [e] at h; exact h

theorem cantelli_lt_chebyshev {V t : ℝ} (hV : 0 < V) (ht : 0 < t) :
    V / (V + t ^ 2) < V / t ^ 2 := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hV hV, sq_pos_of_pos ht]

/-! ## 3. Bernstein -/

theorem two_mul_three_pow_le_factorial (n : ℕ) : 2 * 3 ^ n ≤ (n + 2).factorial := by
  induction n with
  | zero => simp [Nat.factorial]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.factorial_succ]
    calc 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ (k + 2 + 1) * (k + 2).factorial := Nat.mul_le_mul (by omega) ih

/-- Scalar Bernstein bound in the variable `y = λ x`, `|y| ≤ a < 3`. -/
theorem exp_le_bernstein {y a : ℝ} (hy : |y| ≤ a) (ha : a < 3) :
    Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - a / 3)) := by
  have hexp : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
  have h2 : HasSum (fun n : ℕ => y ^ (n + 2) / ((n + 2).factorial : ℝ)) (Real.exp y - (1 + y)) := by
    have := (hasSum_nat_add_iff' 2).mpr hexp
    simpa [Finset.sum_range_succ] using this
  have ha0 : 0 ≤ a := (abs_nonneg y).trans hy
  have hr0 : 0 ≤ a / 3 := by positivity
  have hr1 : a / 3 < 1 := by linarith
  have hg : HasSum (fun n : ℕ => y ^ 2 / 2 * (a / 3) ^ n) (y ^ 2 / 2 * (1 - a / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hle : ∀ n : ℕ, y ^ (n + 2) / ((n + 2).factorial : ℝ) ≤ y ^ 2 / 2 * (a / 3) ^ n := by
    intro n
    have hf : (0 : ℝ) < (n + 2).factorial := by exact_mod_cast Nat.factorial_pos _
    have hf2 : (2 : ℝ) * 3 ^ n ≤ (n + 2).factorial := by
      exact_mod_cast two_mul_three_pow_le_factorial n
    have h1 : y ^ (n + 2) ≤ y ^ 2 * a ^ n := by
      calc y ^ (n + 2) ≤ |y ^ (n + 2)| := le_abs_self _
        _ = y ^ 2 * |y| ^ n := by rw [abs_pow, pow_add, sq_abs, mul_comm]
        _ ≤ y ^ 2 * a ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy n) (sq_nonneg y)
    have e : (a / 3) ^ n * 3 ^ n = a ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    rw [div_le_iff₀ hf]
    calc y ^ (n + 2) ≤ y ^ 2 * a ^ n := h1
      _ = y ^ 2 / 2 * (a / 3) ^ n * (2 * 3 ^ n) := by
        rw [show y ^ 2 / 2 * (a / 3) ^ n * (2 * 3 ^ n) = y ^ 2 * ((a / 3) ^ n * 3 ^ n) by ring, e]
      _ ≤ y ^ 2 / 2 * (a / 3) ^ n * (n + 2).factorial :=
        mul_le_mul_of_nonneg_left hf2 (by positivity)
  have hs := hasSum_le hle h2 hg
  have e2 : y ^ 2 / 2 * (1 - a / 3)⁻¹ = y ^ 2 / (2 * (1 - a / 3)) := by
    have : (1 - a / 3) ≠ 0 := by linarith
    field_simp
  linarith

theorem exp_mul_le_bernstein {x M lam : ℝ} (hx : |x| ≤ M) (hM : 0 < M) (hlam0 : 0 ≤ lam)
    (hlam : lam < 3 / M) :
    Real.exp (lam * x) ≤ 1 + lam * x + (lam ^ 2 * x ^ 2) / (2 * (1 - lam * M / 3)) := by
  have h := exp_le_bernstein (y := lam * x) (a := lam * M)
    (by rw [abs_mul, abs_of_nonneg hlam0]; exact mul_le_mul_of_nonneg_left hx hlam0)
    ((lt_div_iff₀ hM).mp hlam)
  rw [mul_pow] at h; exact h

/-- Single-variable Bernstein MGF bound (polynomial form). -/
theorem bernstein_mgf (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} {M σ2 lam : ℝ}
    (hXm : Measurable X) (hmean : ∫ ω, X ω ∂μ = 0) (hb : ∀ ω, |X ω| ≤ M) (hM : 0 < M)
    (hvar : variance X μ ≤ σ2) (hlam0 : 0 ≤ lam) (hlam : lam < 3 / M) :
    ∫ ω, Real.exp (lam * X ω) ∂μ ≤ 1 + lam ^ 2 * σ2 / (2 * (1 - lam * M / 3)) := by
  have hXi : Integrable X μ := Integrable.of_bound hXm.aestronglyMeasurable M
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hb ω)
  have hX2 : Integrable (fun ω => X ω ^ 2) μ := Integrable.of_bound
    (hXm.pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2)
  have hE : Integrable (fun ω => Real.exp (lam * X ω)) μ := Integrable.of_bound
    (hXm.const_mul lam).exp.aestronglyMeasurable (Real.exp (lam * M)) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb ω)) hlam0))
  have hlM : lam * M < 3 := (lt_div_iff₀ hM).mp hlam
  have hD : 0 < 2 * (1 - lam * M / 3) := by linarith
  have hvarX : variance X μ = ∫ ω, X ω ^ 2 ∂μ := by
    rw [variance_eq_integral hXm.aemeasurable, hmean]; simp
  have hA : Integrable (fun ω => 1 + lam * X ω) μ := (integrable_const 1).add (hXi.const_mul lam)
  have hB : Integrable (fun ω => lam ^ 2 * X ω ^ 2 / (2 * (1 - lam * M / 3))) μ :=
    (hX2.const_mul (lam ^ 2)).div_const _
  calc ∫ ω, Real.exp (lam * X ω) ∂μ
      ≤ ∫ ω, (1 + lam * X ω + lam ^ 2 * X ω ^ 2 / (2 * (1 - lam * M / 3))) ∂μ :=
        integral_mono hE (hA.add hB) (fun ω => exp_mul_le_bernstein (hb ω) hM hlam0 hlam)
    _ = 1 + lam ^ 2 * variance X μ / (2 * (1 - lam * M / 3)) := by
        rw [integral_add hA hB, integral_add (integrable_const 1) (hXi.const_mul lam),
          integral_const_mul, hmean, integral_div, integral_const_mul, hvarX]
        simp
    _ ≤ 1 + lam ^ 2 * σ2 / (2 * (1 - lam * M / 3)) := by
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvar (sq_nonneg lam)) hD.le
        linarith

/-- Single-variable Bernstein MGF bound (exponential form, via `1 + u ≤ exp u`). -/
theorem bernstein_mgf_exp (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} {M σ2 lam : ℝ}
    (hXm : Measurable X) (hmean : ∫ ω, X ω ∂μ = 0) (hb : ∀ ω, |X ω| ≤ M) (hM : 0 < M)
    (hvar : variance X μ ≤ σ2) (hlam0 : 0 ≤ lam) (hlam : lam < 3 / M) :
    ∫ ω, Real.exp (lam * X ω) ∂μ ≤ Real.exp (lam ^ 2 * σ2 / (2 * (1 - lam * M / 3))) := by
  have h1 := bernstein_mgf μ hXm hmean hb hM hvar hlam0 hlam
  have h2 := Real.add_one_le_exp (lam ^ 2 * σ2 / (2 * (1 - lam * M / 3)))
  linarith

theorem bernstein_sum_real_aux (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} {M v lam : ℝ} (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hb : ∀ i ω, |X i ω| ≤ M) (hM : 0 < M)
    (hv : ∑ i, variance (X i) μ ≤ v) (hlam0 : 0 ≤ lam) (hlam : lam < 3 / M) (t : ℝ) :
    μ.real {ω | t ≤ ∑ i, X i ω} ≤
      Real.exp (-lam * t) * Real.exp (lam ^ 2 * v / (2 * (1 - lam * M / 3))) := by
  have hlM : lam * M < 3 := (lt_div_iff₀ hM).mp hlam
  have hD : 0 < 2 * (1 - lam * M / 3) := by linarith
  have hEi : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω => Real.exp (lam * X i ω)) μ := fun i _ => Integrable.of_bound
    ((hmeas i).const_mul lam).exp.aestronglyMeasurable (Real.exp (lam * M)) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb i ω)) hlam0))
  have hint := hind.integrable_exp_mul_sum hmeas hEi
  have hch := measure_ge_le_exp_mul_mgf (X := ∑ i, X i) t hlam0 hint
  rw [hind.mgf_sum hmeas] at hch
  have hset : {ω | t ≤ ∑ i, X i ω} = {ω | t ≤ (∑ i, X i) ω} := by
    ext ω; simp [Finset.sum_apply]
  rw [hset]
  refine hch.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  calc ∏ i, mgf (X i) μ lam
      ≤ ∏ i, Real.exp (lam ^ 2 * variance (X i) μ / (2 * (1 - lam * M / 3))) :=
        Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) (fun i _ =>
          bernstein_mgf_exp μ (hmeas i) (hmean i) (hb i) hM le_rfl hlam0 hlam)
    _ = Real.exp (∑ i, lam ^ 2 * variance (X i) μ / (2 * (1 - lam * M / 3))) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (lam ^ 2 * v / (2 * (1 - lam * M / 3))) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.sum_div, ← Finset.mul_sum]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) hD.le

/-- Bernstein at a strictly positive variance proxy `w`, real-valued. -/
theorem bernstein_real_pos (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} {M w t : ℝ} (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hb : ∀ i ω, |X i ω| ≤ M) (hM : 0 < M)
    (hv : ∑ i, variance (X i) μ ≤ w) (hw : 0 < w) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, X i ω} ≤ Real.exp (-t ^ 2 / (2 * (w + M * t / 3))) := by
  have hDp : 0 < w + M * t / 3 := by positivity
  set lam := t / (w + M * t / 3) with hlamdef
  have hlam0 : 0 ≤ lam := div_nonneg ht hDp.le
  have hlam : lam < 3 / M := by
    rw [hlamdef, div_lt_div_iff₀ hDp hM]; nlinarith
  have h := bernstein_sum_real_aux μ hmeas hind hmean hb hM hv hlam0 hlam t
  have h1 : 1 - lam * M / 3 = w / (w + M * t / 3) := by
    rw [hlamdef]; field_simp; ring
  refine h.trans (le_of_eq ?_)
  rw [← Real.exp_add, h1]
  congr 1
  rw [hlamdef]
  field_simp
  ring

/-- **Bernstein's inequality** for independent, bounded, zero-mean summands. -/
theorem bernstein (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} {M v t : ℝ} (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hb : ∀ i ω, |X i ω| ≤ M) (hM : 0 < M)
    (hv : ∑ i, variance (X i) μ ≤ v) (ht : 0 ≤ t) (hD : 0 < v + M * t / 3) :
    μ {ω | t ≤ ∑ i, X i ω} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * (v + M * t / 3)))) := by
  apply measure_le_ofReal_of_real_le
  have hv0 : 0 ≤ v := (Finset.sum_nonneg fun i _ => variance_nonneg (X i) μ).trans hv
  have hc : ContinuousAt (fun w : ℝ => Real.exp (-t ^ 2 / (2 * (w + M * t / 3)))) v := by
    apply Real.continuous_exp.continuousAt.comp
    exact continuousAt_const.div (continuousAt_const.mul (continuousAt_id.add continuousAt_const))
      (by positivity)
  have hT := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi v))
  refine ge_of_tendsto hT (eventually_nhdsWithin_of_forall fun w hw => ?_)
  have hw' : v < w := hw
  exact bernstein_real_pos μ hmeas hind hmean hb hM (hv.trans hw'.le) (by linarith) ht

/-- Two-sided Bernstein. -/
theorem bernstein_two_sided (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} {M v t : ℝ} (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hb : ∀ i ω, |X i ω| ≤ M) (hM : 0 < M)
    (hv : ∑ i, variance (X i) μ ≤ v) (ht : 0 ≤ t) (hD : 0 < v + M * t / 3) :
    μ {ω | t ≤ |∑ i, X i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (v + M * t / 3)))) := by
  have h1 := bernstein μ hmeas hind hmean hb hM hv ht hD
  have h2 := bernstein μ (X := fun i ω => -X i ω) (fun i => (hmeas i).neg)
    (hind.comp (fun _ x => -x) (fun _ => measurable_neg))
    (fun i => by rw [integral_neg, hmean i, neg_zero]) (fun i ω => by rw [abs_neg]; exact hb i ω)
    hM (by simpa [variance_fun_neg] using hv) ht hD
  set e := Real.exp (-t ^ 2 / (2 * (v + M * t / 3)))
  calc μ {ω | t ≤ |∑ i, X i ω|}
      ≤ μ ({ω | t ≤ ∑ i, X i ω} ∪ {ω | t ≤ ∑ i, -X i ω}) := by
        apply measure_mono
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib] at hω ⊢
        exact le_abs.mp hω
    _ ≤ μ {ω | t ≤ ∑ i, X i ω} + μ {ω | t ≤ ∑ i, -X i ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal e + ENNReal.ofReal e := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * e) := by
        rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]

/-! ## 4. Multiplicative Chernoff bounds for independent Bernoulli sums -/

theorem exp_mul_zero_one {x lam : ℝ} (hx : x = 0 ∨ x = 1) :
    Real.exp (lam * x) = 1 + x * (Real.exp lam - 1) := by
  rcases hx with rfl | rfl <;> simp

theorem integrable_of_zero_one (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hXm : Measurable X) (h01 : ∀ ω, X ω = 0 ∨ X ω = 1) : Integrable X μ :=
  Integrable.of_bound hXm.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rcases h01 ω with h | h <;> simp [h])

/-- Exact Bernoulli MGF: `E[exp(λX)] = 1 + p (e^λ - 1)`. -/
theorem mgf_zero_one (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hXm : Measurable X) (h01 : ∀ ω, X ω = 0 ∨ X ω = 1) (lam : ℝ) :
    mgf X μ lam = 1 + (∫ ω, X ω ∂μ) * (Real.exp lam - 1) := by
  have hXi := integrable_of_zero_one μ hXm h01
  rw [mgf, show (fun ω => Real.exp (lam * X ω)) = fun ω => 1 + X ω * (Real.exp lam - 1) from
    funext fun ω => exp_mul_zero_one (h01 ω), integral_add (integrable_const _) (hXi.mul_const _),
    integral_mul_const]
  simp

theorem mgf_zero_one_le (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hXm : Measurable X) (h01 : ∀ ω, X ω = 0 ∨ X ω = 1) (lam : ℝ) :
    mgf X μ lam ≤ Real.exp ((∫ ω, X ω ∂μ) * (Real.exp lam - 1)) := by
  rw [mgf_zero_one μ hXm h01]
  linarith [Real.add_one_le_exp ((∫ ω, X ω ∂μ) * (Real.exp lam - 1))]

theorem mgf_sum_zero_one_le (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (lam : ℝ) :
    mgf (∑ i, X i) μ lam ≤ Real.exp ((∑ i, ∫ ω, X i ω ∂μ) * (Real.exp lam - 1)) := by
  rw [hind.mgf_sum hmeas, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => mgf_nonneg)
    (fun i _ => mgf_zero_one_le μ (hmeas i) (h01 i) lam)

theorem integrable_exp_sum_zero_one (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (lam : ℝ) :
    Integrable (fun ω => Real.exp (lam * (∑ i, X i) ω)) μ := by
  refine hind.integrable_exp_mul_sum hmeas (fun i _ => Integrable.of_bound
    ((hmeas i).const_mul lam).exp.aestronglyMeasurable (Real.exp |lam|) (ae_of_all _ fun ω => ?_))
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  rcases h01 i ω with h | h <;> simp [h, le_abs_self]

/-- Exact Chernoff/KL form of the upper tail: exponent `m (δ - (1+δ) log(1+δ))`. -/
theorem chernoff_upper_exact (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1) {m δ : ℝ} (hm : m = ∑ i, ∫ ω, X i ω ∂μ)
    (hδ : 0 ≤ δ) :
    μ {ω | (1 + δ) * m ≤ ∑ i, X i ω} ≤
      ENNReal.ofReal (Real.exp (m * (δ - (1 + δ) * Real.log (1 + δ)))) := by
  apply measure_le_ofReal_of_real_le
  have h1d : 0 < 1 + δ := by linarith
  have hl0 : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have hch := measure_ge_le_exp_mul_mgf (X := ∑ i, X i) ((1 + δ) * m) hl0
    (integrable_exp_sum_zero_one μ hmeas hind h01 _)
  have hset : {ω | (1 + δ) * m ≤ ∑ i, X i ω} = {ω | (1 + δ) * m ≤ (∑ i, X i) ω} := by
    ext ω; simp [Finset.sum_apply]
  rw [hset]
  refine hch.trans ?_
  have hmg := mgf_sum_zero_one_le μ hmeas hind h01 (Real.log (1 + δ))
  rw [← hm, Real.exp_log h1d] at hmg
  calc Real.exp (-Real.log (1 + δ) * ((1 + δ) * m)) * mgf (∑ i, X i) μ (Real.log (1 + δ))
      ≤ Real.exp (-Real.log (1 + δ) * ((1 + δ) * m)) * Real.exp (m * (1 + δ - 1)) :=
        mul_le_mul_of_nonneg_left hmg (Real.exp_pos _).le
    _ = Real.exp (m * (δ - (1 + δ) * Real.log (1 + δ))) := by
        rw [← Real.exp_add]; congr 1; ring

/-- The KL exponent equals the classical `(e^δ / (1+δ)^(1+δ))^m` form. -/
theorem chernoff_kl_form {δ m : ℝ} (hδ : 0 ≤ δ) :
    (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ m = Real.exp (m * (δ - (1 + δ) * Real.log (1 + δ))) := by
  have h1d : 0 < 1 + δ := by linarith
  have hp : 0 < (1 + δ) ^ (1 + δ) := Real.rpow_pos_of_pos h1d _
  rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos _) hp), Real.log_div (Real.exp_pos _).ne' hp.ne',
    Real.log_exp, Real.log_rpow h1d, mul_comm]

theorem kl_exponent_le {δ m : ℝ} (hδ : 0 ≤ δ) (hm0 : 0 ≤ m) :
    m * (δ - (1 + δ) * Real.log (1 + δ)) ≤ -δ ^ 2 * m / (2 + δ) := by
  have hl := Real.le_log_one_add_of_nonneg hδ
  have h2 : (1 + δ) * (2 * δ / (δ + 2)) ≤ (1 + δ) * Real.log (1 + δ) :=
    mul_le_mul_of_nonneg_left hl (by linarith)
  have hne : δ + 2 ≠ 0 := by linarith
  have hne' : 2 + δ ≠ 0 := by linarith
  have e : δ - (1 + δ) * (2 * δ / (δ + 2)) = -δ ^ 2 / (2 + δ) := by
    field_simp; ring
  calc m * (δ - (1 + δ) * Real.log (1 + δ)) ≤ m * (δ - (1 + δ) * (2 * δ / (δ + 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) hm0
    _ = -δ ^ 2 * m / (2 + δ) := by rw [e]; ring

/-- **Multiplicative Chernoff, upper tail**: `P(S ≥ (1+δ) m) ≤ exp(-δ² m / (2 + δ))`. -/
theorem chernoff_upper (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1) {m δ : ℝ} (hm : m = ∑ i, ∫ ω, X i ω ∂μ)
    (hm0 : 0 < m) (hδ : 0 ≤ δ) :
    μ {ω | (1 + δ) * m ≤ ∑ i, X i ω} ≤ ENNReal.ofReal (Real.exp (-δ ^ 2 * m / (2 + δ))) :=
  (chernoff_upper_exact μ hmeas hind h01 hm hδ).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (kl_exponent_le hδ hm0.le)))

/-- Upper tail, `0 ≤ δ ≤ 1`: `exp(-δ² m / 3)`. -/
theorem chernoff_upper_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1) {m δ : ℝ} (hm : m = ∑ i, ∫ ω, X i ω ∂μ)
    (hm0 : 0 < m) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ {ω | (1 + δ) * m ≤ ∑ i, X i ω} ≤ ENNReal.ofReal (Real.exp (-δ ^ 2 * m / 3)) := by
  refine (chernoff_upper μ hmeas hind h01 hm hm0 hδ).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have : δ ^ 2 * m / 3 ≤ δ ^ 2 * m / (2 + δ) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  rw [neg_mul, neg_div, neg_div]; linarith

/-- `e^{-s} ≤ 1 - s + s²/2` for `s ≥ 0`. -/
theorem exp_neg_le_quadratic {s : ℝ} (hs : 0 ≤ s) : Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x))
      (-1 + x + Real.exp (-x)) x := by
    intro x
    have := (((hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub
      ((hasDerivAt_neg x).exp)
    convert this using 1
    · funext y; simp only [Pi.add_apply, Pi.sub_apply, id]
    · norm_num
  have hmono : Monotone (fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)) :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
      (fun x => by rw [(hd x).deriv]; linarith [Real.add_one_le_exp (-x)])
  have := hmono hs
  simp only [neg_zero, Real.exp_zero] at this
  linarith

/-- **Multiplicative Chernoff, lower tail**: `P(S ≤ (1-δ) m) ≤ exp(-δ² m / 2)` (any `δ ≥ 0`). -/
theorem chernoff_lower (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1) {m δ : ℝ} (hm : m = ∑ i, ∫ ω, X i ω ∂μ)
    (hm0 : 0 < m) (hδ : 0 ≤ δ) :
    μ {ω | ∑ i, X i ω ≤ (1 - δ) * m} ≤ ENNReal.ofReal (Real.exp (-δ ^ 2 * m / 2)) := by
  apply measure_le_ofReal_of_real_le
  have hch := measure_le_le_exp_mul_mgf (X := ∑ i, X i) ((1 - δ) * m) (t := -δ) (by linarith)
    (integrable_exp_sum_zero_one μ hmeas hind h01 _)
  have hset : {ω | ∑ i, X i ω ≤ (1 - δ) * m} = {ω | (∑ i, X i) ω ≤ (1 - δ) * m} := by
    ext ω; simp [Finset.sum_apply]
  rw [hset]
  refine hch.trans ?_
  have hmg := mgf_sum_zero_one_le μ hmeas hind h01 (-δ)
  rw [← hm] at hmg
  have hE := exp_neg_le_quadratic hδ
  calc Real.exp (-(-δ) * ((1 - δ) * m)) * mgf (∑ i, X i) μ (-δ)
      ≤ Real.exp (-(-δ) * ((1 - δ) * m)) * Real.exp (m * (Real.exp (-δ) - 1)) :=
        mul_le_mul_of_nonneg_left hmg (Real.exp_pos _).le
    _ = Real.exp (-(-δ) * ((1 - δ) * m) + m * (Real.exp (-δ) - 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-δ ^ 2 * m / 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hE hm0.le]

/-! ## 5. Numerical examples -/

/-- Cantelli bound `V / (V + t²)`. -/
noncomputable def cantelliBound (V t : ℝ) : ℝ := V / (V + t ^ 2)
/-- Chebyshev bound `V / t²`. -/
noncomputable def chebyshevBound (V t : ℝ) : ℝ := V / t ^ 2
/-- Bernstein exponent `t² / (2 (v + M t / 3))`. -/
noncomputable def bernsteinExponent (v M t : ℝ) : ℝ := t ^ 2 / (2 * (v + M * t / 3))
/-- Hoeffding exponent `2 t² / n` for `n` summands with range 1. -/
noncomputable def hoeffdingExponent (n t : ℝ) : ℝ := 2 * t ^ 2 / n

theorem cantelli_eq_bound (V t : ℝ) : V / (V + t ^ 2) = cantelliBound V t := rfl
theorem bernstein_eq_bound (v M t : ℝ) :
    Real.exp (-t ^ 2 / (2 * (v + M * t / 3))) = Real.exp (-bernsteinExponent v M t) := by
  rw [bernsteinExponent, neg_div]

theorem ex_cantelli : cantelliBound 1 1 = 1 / 2 := by norm_num [cantelliBound]
theorem ex_chebyshev : chebyshevBound 1 1 = 1 := by norm_num [chebyshevBound]
theorem ex_cantelli_lt_chebyshev : cantelliBound 1 1 < chebyshevBound 1 1 :=
  cantelli_lt_chebyshev one_pos one_pos

/-- `n = 1000`, `p = 1/100`: total variance `n p (1-p) = 9.9 ≤ v = 10`. -/
theorem ex_rare_variance : (1000 : ℝ) * ((1 / 100) * (1 - 1 / 100)) ≤ 10 := by norm_num
theorem ex_bernstein_exponent : bernsteinExponent 10 1 10 = 15 / 4 := by
  norm_num [bernsteinExponent]
theorem ex_hoeffding_exponent : hoeffdingExponent 1000 10 = 1 / 5 := by
  norm_num [hoeffdingExponent]
theorem ex_bernstein_18x_sharper : 18 * hoeffdingExponent 1000 10 < bernsteinExponent 10 1 10 := by
  rw [ex_bernstein_exponent, ex_hoeffding_exponent]; norm_num
theorem ex_bernstein_bound :
    Real.exp (-(10 : ℝ) ^ 2 / (2 * (10 + 1 * 10 / 3))) = Real.exp (-(15 / 4)) := by
  rw [bernstein_eq_bound, ex_bernstein_exponent]

end StatKit.Concentration
