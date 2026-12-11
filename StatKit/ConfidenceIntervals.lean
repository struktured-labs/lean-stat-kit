import Mathlib
import StatKit.EValues

/-!
# StatKit.ConfidenceIntervals: finite-sample CIs and anytime-valid confidence sequences

* `NonCoverage μ θ L U α` (`μ {¬(L ≤ θ ≤ U)} ≤ α`) and `IsConfidenceInterval μ θ L U α`
  (`μ {L ≤ θ ≤ U} ≥ 1 - α`); equivalent for a probability measure, measurable endpoints and
  `0 ≤ α` (`isConfidenceInterval_iff_nonCoverage`).
* `IsConfidenceSequence μ θ L U α N`: simultaneous coverage at every `1 ≤ k ≤ N`.
* **Hoeffding CI** (`hoeffding_ci`): bounded independent `X i ∈ [a, b]` with mean `θ`,
  radius `(b - a) √(log(2/α) / (2n))`.
* **Chebyshev CI** (`chebyshev_ci`, `chebyshev_ci_indep`, `chebyshev_ci_bernoulli`): radius
  `σ / √(n α)`; Bernoulli / `[0, 1]` worst case `1 / (2 √(n α))` via Popoviciu.
* **Anytime-valid CS** (`anytime_cs`): the exponential e-values
  `exp(± λ (Xᵢ - θ) - λ² (b - a)² / 8)` are e-values (`hasSubgaussianMGF_of_mem_Icc`);
  `StatKit.EValues.anytime_valid_wealth` at level `α / 2` on each side and a union bound give
  simultaneous non-coverage `≤ α` over `1 ≤ k ≤ N` for radius
  `λ (b - a)² / 8 + log(2/α) / (k λ)`, with no `N + 1` loss.
* **FP-safe widening** (`fp_widen`): if computed endpoints are within `ε` of exact ones, the
  interval `[L̂ - ε, Û + ε]` keeps the guarantee.
* Concrete radii and monotonicity in `n` and `α`.

Not covered: optimal (e.g. Bernstein / empirical-Bernstein) radii, mixture / stitched
boundaries, and CS radii that shrink at the LIL rate.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal

namespace StatKit.ConfidenceIntervals

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## 1. Definitions -/

/-- Non-coverage probability of `[L, U]` for `θ` is at most `α`. -/
def NonCoverage (μ : Measure Ω) (θ : ℝ) (L U : Ω → ℝ) (α : ℝ) : Prop :=
  μ {ω | ¬(L ω ≤ θ ∧ θ ≤ U ω)} ≤ ENNReal.ofReal α

/-- `[L, U]` is a `1 - α` confidence interval for `θ`. -/
def IsConfidenceInterval (μ : Measure Ω) (θ : ℝ) (L U : Ω → ℝ) (α : ℝ) : Prop :=
  ENNReal.ofReal (1 - α) ≤ μ {ω | L ω ≤ θ ∧ θ ≤ U ω}

/-- `([L k, U k])_{1 ≤ k ≤ N}` is a finite-horizon `1 - α` confidence sequence for `θ`:
simultaneous coverage at every time `1 ≤ k ≤ N`. -/
def IsConfidenceSequence (μ : Measure Ω) (θ : ℝ) (L U : ℕ → Ω → ℝ) (α : ℝ) (N : ℕ) : Prop :=
  μ {ω | ∃ k ∈ Finset.Icc 1 N, ¬(L k ω ≤ θ ∧ θ ≤ U k ω)} ≤ ENNReal.ofReal α

theorem measurableSet_cover {L U : Ω → ℝ} (hL : Measurable L) (hU : Measurable U) (θ : ℝ) :
    MeasurableSet {ω | L ω ≤ θ ∧ θ ≤ U ω} :=
  (measurableSet_le hL measurable_const).inter (measurableSet_le measurable_const hU)

/-- The two formulations agree for a probability measure, measurable endpoints and `0 ≤ α`. -/
theorem isConfidenceInterval_iff_nonCoverage {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ℝ} {L U : Ω → ℝ} (hL : Measurable L) (hU : Measurable U) {α : ℝ} (hα : 0 ≤ α) :
    IsConfidenceInterval μ θ L U α ↔ NonCoverage μ θ L U α := by
  have hS := measurableSet_cover hL hU θ
  have hc : {ω | ¬(L ω ≤ θ ∧ θ ≤ U ω)} = {ω | L ω ≤ θ ∧ θ ≤ U ω}ᶜ := rfl
  unfold IsConfidenceInterval NonCoverage
  rw [hc, prob_compl_eq_one_sub hS, ENNReal.ofReal_sub _ hα, ENNReal.ofReal_one,
    tsub_le_iff_right, tsub_le_iff_right, add_comm]

/-- Non-coverage is monotone in the level. -/
theorem NonCoverage.mono {μ : Measure Ω} {θ : ℝ} {L U : Ω → ℝ} {α β : ℝ}
    (h : NonCoverage μ θ L U α) (hαβ : α ≤ β) : NonCoverage μ θ L U β :=
  h.trans (ENNReal.ofReal_le_ofReal hαβ)

/-- A confidence sequence gives a confidence interval at each fixed time `1 ≤ k ≤ N`. -/
theorem IsConfidenceSequence.nonCoverage {μ : Measure Ω} {θ : ℝ} {L U : ℕ → Ω → ℝ} {α : ℝ}
    {N : ℕ} (h : IsConfidenceSequence μ θ L U α N) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    NonCoverage μ θ (L k) (U k) α :=
  le_trans (measure_mono fun ω (hω : ω ∈ {ω | ¬(L k ω ≤ θ ∧ θ ≤ U k ω)}) =>
    (⟨k, Finset.mem_Icc.2 ⟨hk1, hkN⟩, hω⟩ : ∃ j ∈ Finset.Icc 1 N, ¬(L j ω ≤ θ ∧ θ ≤ U j ω))) h

/-! ## 2. Symmetric intervals around an estimate -/

omit [MeasurableSpace Ω] in
/-- Missing `[m - r, m + r]` forces `r ≤ |m - θ|`. -/
theorem noncover_subset (m : Ω → ℝ) (r θ : ℝ) :
    {ω | ¬(m ω - r ≤ θ ∧ θ ≤ m ω + r)} ⊆ {ω | r ≤ |m ω - θ|} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hc
  push Not at hc
  exact hω ⟨by linarith [(abs_lt.1 hc).2], by linarith [(abs_lt.1 hc).1]⟩

/-- Sample mean `(∑ Xᵢ) / n`. -/
noncomputable def sampleMean {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ := (∑ i, X i ω) / n

theorem sampleMean_measurable {n : ℕ} {X : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (X i)) :
    Measurable (sampleMean X) :=
  (Finset.measurable_sum univ (fun i _ => hm i)).div_const _

/-! ## 3. Hoeffding confidence interval -/

/-- Hoeffding radius `(b - a) √(log(2/α) / (2n))`. -/
noncomputable def hoeffdingRadius (a b : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  (b - a) * Real.sqrt (Real.log (2 / α) / (2 * n))

theorem log_two_div_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) : 0 ≤ Real.log (2 / α) :=
  Real.log_nonneg ((one_le_div hα0).2 (by linarith))

theorem hoeffdingRadius_nonneg {a b : ℝ} (hab : a ≤ b) (n : ℕ) {α : ℝ} :
    0 ≤ hoeffdingRadius a b n α :=
  mul_nonneg (sub_nonneg.2 hab) (Real.sqrt_nonneg _)

theorem hoeffdingRadius_sq {a b : ℝ} (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    hoeffdingRadius a b n α ^ 2 = (b - a) ^ 2 * (Real.log (2 / α) / (2 * n)) := by
  rw [hoeffdingRadius, mul_pow, Real.sq_sqrt (div_nonneg (log_two_div_nonneg hα0 hα1)
    (by positivity))]

/-- The Hoeffding tail at the Hoeffding radius is exactly `α`. -/
theorem two_exp_hoeffdingRadius {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    2 * Real.exp (-2 * n * hoeffdingRadius a b n α ^ 2 / (b - a) ^ 2) = α := by
  have hba : (b - a) ≠ 0 := (sub_pos.2 hab).ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : -2 * n * hoeffdingRadius a b n α ^ 2 / (b - a) ^ 2 = -Real.log (2 / α) := by
    rw [hoeffdingRadius_sq n hα0 hα1]
    field_simp
  rw [h, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

omit [MeasurableSpace Ω] in
theorem sum_sub_eq {n : ℕ} (X : Fin n → Ω → ℝ) (θ : ℝ) (hn : 0 < n) (ω : Ω) :
    ∑ i, (X i ω - θ) = n * (sampleMean X ω - θ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sampleMean]
  field_simp

/-- Sub-Gaussian upper tail with range `b - a`. -/
theorem tail_sum {μ : Measure Ω} {n : ℕ} (hn : 0 < n) (Y : Fin n → Ω → ℝ)
    (hind : iIndepFun Y μ) {a b : ℝ} (hab : a < b)
    (hsub : ∀ i, HasSubgaussianMGF (Y i) ((‖b - a‖₊ / 2) ^ 2) μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | n * ε ≤ ∑ i, Y i ω} ≤ Real.exp (-2 * n * ε ^ 2 / (b - a) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := univ)
    (fun i _ => hsub i) (mul_nonneg hn'.le hε)
  refine h.trans (le_of_eq ?_)
  congr 1
  have hba : 0 < b - a := sub_pos.mpr hab
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs,
    abs_of_pos hba, NNReal.coe_ofNat]
  field_simp

/-- Two-sided Hoeffding for the sample mean of bounded independent variables. -/
theorem hoeffding_mean {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    {a b θ : ℝ} (hab : a < b) (hbd : ∀ i ω, X i ω ∈ Set.Icc a b) (hmean : ∀ i, μ[X i] = θ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |sampleMean X ω - θ|} ≤ 2 * Real.exp (-2 * n * ε ^ 2 / (b - a) ^ 2) := by
  have hsubU : ∀ i, HasSubgaussianMGF (fun ω => X i ω - θ) ((‖b - a‖₊ / 2) ^ 2) μ := by
    intro i
    have := hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (ae_of_all μ (hbd i))
    rwa [hmean i] at this
  have hsubL : ∀ i, HasSubgaussianMGF (fun ω => -(X i ω - θ)) ((‖b - a‖₊ / 2) ^ 2) μ :=
    fun i => (hsubU i).neg
  have hindU : iIndepFun (fun i ω => X i ω - θ) μ :=
    hind.comp (fun _ x => x - θ) (fun _ => measurable_id.sub_const θ)
  have hindL : iIndepFun (fun i ω => -(X i ω - θ)) μ :=
    hind.comp (fun _ x => -(x - θ)) (fun _ => (measurable_id.sub_const θ).neg)
  have hU := tail_sum hn _ hindU hab hsubU hε
  have hLo := tail_sum hn _ hindL hab hsubL hε
  have hsub : {ω | ε ≤ |sampleMean X ω - θ|} ⊆
      {ω | (n : ℝ) * ε ≤ ∑ i, (X i ω - θ)} ∪ {ω | (n : ℝ) * ε ≤ ∑ i, -(X i ω - θ)} := by
    intro ω hω
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, sum_neg_distrib, sum_sub_eq X θ hn ω]
    rcases le_abs'.1 hω with h | h
    · right; nlinarith
    · left; nlinarith
  calc μ.real {ω | ε ≤ |sampleMean X ω - θ|}
      ≤ μ.real ({ω | (n : ℝ) * ε ≤ ∑ i, (X i ω - θ)} ∪
          {ω | (n : ℝ) * ε ≤ ∑ i, -(X i ω - θ)}) := measureReal_mono hsub
    _ ≤ μ.real {ω | (n : ℝ) * ε ≤ ∑ i, (X i ω - θ)} +
          μ.real {ω | (n : ℝ) * ε ≤ ∑ i, -(X i ω - θ)} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * n * ε ^ 2 / (b - a) ^ 2) := by linarith

/-- **Hoeffding finite-sample CI**: `[X̄ - r, X̄ + r]` with `r = (b - a) √(log(2/α)/(2n))`
has non-coverage at most `α`. -/
theorem hoeffding_ci {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    {a b θ : ℝ} (hab : a < b) (hbd : ∀ i ω, X i ω ∈ Set.Icc a b) (hmean : ∀ i, μ[X i] = θ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    NonCoverage μ θ (fun ω => sampleMean X ω - hoeffdingRadius a b n α)
      (fun ω => sampleMean X ω + hoeffdingRadius a b n α) α := by
  set r := hoeffdingRadius a b n α
  have h := hoeffding_mean hn hm hind hab hbd hmean (hoeffdingRadius_nonneg hab.le n (α := α))
  rw [two_exp_hoeffdingRadius hab hn hα0 hα1] at h
  unfold NonCoverage
  refine (measure_mono (noncover_subset _ r θ)).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h

/-! ## 4. Chebyshev confidence interval -/

/-- Chebyshev radius `σ / √(n α)`. -/
noncomputable def chebyshevRadius (σ : ℝ) (n : ℕ) (α : ℝ) : ℝ := σ / Real.sqrt (n * α)

theorem chebyshevRadius_pos {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) :
    0 < chebyshevRadius σ n α := by
  unfold chebyshevRadius
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

theorem chebyshevRadius_sq {σ : ℝ} {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) :
    chebyshevRadius σ n α ^ 2 = σ ^ 2 / (n * α) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [chebyshevRadius, div_pow, Real.sq_sqrt (by positivity)]

/-- **Chebyshev CI** for any square-integrable estimator `Y` with mean `θ` and
`Var Y ≤ σ² / n`. -/
theorem chebyshev_ci {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    {θ σ : ℝ} (hmean : μ[Y] = θ) (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (hvar : variance Y μ ≤ σ ^ 2 / n) {α : ℝ} (hα0 : 0 < α) :
    NonCoverage μ θ (fun ω => Y ω - chebyshevRadius σ n α)
      (fun ω => Y ω + chebyshevRadius σ n α) α := by
  have hr := chebyshevRadius_pos hσ hn hα0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold NonCoverage
  refine (measure_mono (noncover_subset _ _ θ)).trans ?_
  have h := meas_ge_le_variance_div_sq hY hr
  rw [hmean] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [chebyshevRadius_sq hn hα0, div_le_iff₀ (by positivity)]
  calc variance Y μ ≤ σ ^ 2 / n := hvar
    _ = α * (σ ^ 2 / (n * α)) := by field_simp

theorem integral_sampleMean {μ : Measure Ω} {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hint : ∀ i, Integrable (X i) μ) {θ : ℝ} (hmean : ∀ i, μ[X i] = θ) :
    μ[sampleMean X] = θ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold sampleMean
  rw [integral_div, integral_finsetSum _ (fun i _ => hint i)]
  simp [hmean, hn']

omit [MeasurableSpace Ω] in
theorem sampleMean_eq {n : ℕ} (X : Fin n → Ω → ℝ) :
    sampleMean X = fun ω => (n : ℝ)⁻¹ * (∑ i, X i) ω := by
  funext ω; simp [sampleMean, Finset.sum_apply, div_eq_inv_mul]

theorem memLp_sampleMean {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hL : ∀ i, MemLp (X i) 2 μ) : MemLp (sampleMean X) 2 μ := by
  rw [sampleMean_eq]
  exact (memLp_finsetSum' _ (fun i _ => hL i)).const_mul _

/-- `Var X̄ ≤ σ² / n` for independent `X i` with `Var Xᵢ ≤ σ²`. -/
theorem variance_sampleMean_le {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hL : ∀ i, MemLp (X i) 2 μ) (hind : iIndepFun X μ) {σ : ℝ}
    (hvar : ∀ i, variance (X i) μ ≤ σ ^ 2) : variance (sampleMean X) μ ≤ σ ^ 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sampleMean_eq, variance_const_mul,
    IndepFun.variance_sum (fun i _ => hL i) (fun i _ j _ hij => hind.indepFun hij)]
  have hs : ∑ i, variance (X i) μ ≤ n * σ ^ 2 := by
    calc ∑ i, variance (X i) μ ≤ ∑ _i : Fin n, σ ^ 2 := Finset.sum_le_sum fun i _ => hvar i
      _ = n * σ ^ 2 := by simp
  calc (n : ℝ)⁻¹ ^ 2 * ∑ i, variance (X i) μ ≤ (n : ℝ)⁻¹ ^ 2 * (n * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = σ ^ 2 / n := by field_simp

/-- **Chebyshev finite-sample CI** for the mean of independent `X i` with `Var Xᵢ ≤ σ²`. -/
theorem chebyshev_ci_indep {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hL : ∀ i, MemLp (X i) 2 μ) (hind : iIndepFun X μ) {θ σ : ℝ}
    (hmean : ∀ i, μ[X i] = θ) (hσ : 0 < σ) (hvar : ∀ i, variance (X i) μ ≤ σ ^ 2)
    {α : ℝ} (hα0 : 0 < α) :
    NonCoverage μ θ (fun ω => sampleMean X ω - chebyshevRadius σ n α)
      (fun ω => sampleMean X ω + chebyshevRadius σ n α) α :=
  chebyshev_ci (memLp_sampleMean hL)
    (integral_sampleMean hn (fun i => (hL i).integrable one_le_two) hmean) hσ hn
    (variance_sampleMean_le hn hL hind hvar) hα0

/-- Bernoulli worst-case radius: `σ = 1/2` gives `1 / (2 √(n α))`. -/
theorem chebyshevRadius_half (n : ℕ) (α : ℝ) :
    chebyshevRadius (1 / 2) n α = 1 / (2 * Real.sqrt (n * α)) := by
  unfold chebyshevRadius; ring

/-- **Bernoulli / `[0,1]` Chebyshev CI**: radius `1 / (2 √(n α))` (Popoviciu: `Var ≤ 1/4`). -/
theorem chebyshev_ci_bernoulli {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {θ : ℝ}
    (hbd : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i, μ[X i] = θ)
    {α : ℝ} (hα0 : 0 < α) :
    NonCoverage μ θ (fun ω => sampleMean X ω - 1 / (2 * Real.sqrt (n * α)))
      (fun ω => sampleMean X ω + 1 / (2 * Real.sqrt (n * α))) α := by
  have hL : ∀ i, MemLp (X i) 2 μ := fun i =>
    memLp_of_bounded (ae_of_all μ (hbd i)) (hm i).aestronglyMeasurable 2
  have hvar : ∀ i, variance (X i) μ ≤ (1 / 2) ^ 2 := fun i => by
    have := variance_le_sq_of_bounded (ae_of_all μ (hbd i)) (hm i).aemeasurable
    norm_num at this ⊢; linarith
  have h := chebyshev_ci_indep hn hL hind hmean (by norm_num : (0 : ℝ) < 1 / 2) hvar hα0
  simpa only [chebyshevRadius_half] using h

/-! ## 5. Anytime-valid confidence sequence from exponential e-values -/

open StatKit.EValues

/-- Exponential supermartingale factor of a sub-Gaussian variable is an e-value. -/
theorem expFactor_isEValue {μ : Measure Ω} {Y : Ω → ℝ} (hYm : Measurable Y) {c : ℝ≥0}
    (hY : HasSubgaussianMGF Y c μ) (t : ℝ) :
    IsEValue μ (fun ω => ENNReal.ofReal (Real.exp (t * Y ω - (c : ℝ) * t ^ 2 / 2))) := by
  refine ⟨by fun_prop, ?_⟩
  have hint : Integrable (fun ω => Real.exp (t * Y ω - (c : ℝ) * t ^ 2 / 2)) μ := by
    have := (hY.integrable_exp_mul t).div_const (Real.exp ((c : ℝ) * t ^ 2 / 2))
    refine this.congr (ae_of_all μ fun ω => ?_)
    simp only [Real.exp_sub]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ fun ω => (Real.exp_pos _).le)]
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have heq : (fun ω => Real.exp (t * Y ω - (c : ℝ) * t ^ 2 / 2)) =
      fun ω => Real.exp (t * Y ω) / Real.exp ((c : ℝ) * t ^ 2 / 2) := by
    funext ω; rw [Real.exp_sub]
  rw [heq, integral_div, div_le_one (Real.exp_pos _)]
  exact hY.mgf_le t

/-- Upper exponential e-value `exp(λ (Xᵢ - θ) - λ² (b - a)² / 8)`. -/
noncomputable def ePos (X : ℕ → Ω → ℝ) (θ a b l : ℝ) (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (l * (X i ω - θ) - l ^ 2 * (b - a) ^ 2 / 8))

/-- Lower exponential e-value `exp(-λ (Xᵢ - θ) - λ² (b - a)² / 8)`. -/
noncomputable def eNeg (X : ℕ → Ω → ℝ) (θ a b l : ℝ) (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-l * (X i ω - θ) - l ^ 2 * (b - a) ^ 2 / 8))

theorem coe_range_sq {a b : ℝ} (hab : a ≤ b) :
    (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (b - a) ^ 2 / 4 := by
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 hab), NNReal.coe_ofNat]
  ring

theorem subG_centered {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) {a b θ : ℝ} (hbd : ∀ i ω, X i ω ∈ Set.Icc a b)
    (hmean : ∀ i, μ[X i] = θ) (i : ℕ) :
    HasSubgaussianMGF (fun ω => X i ω - θ) ((‖b - a‖₊ / 2) ^ 2) μ := by
  have := hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (ae_of_all μ (hbd i))
  rwa [hmean i] at this

theorem ePos_isEValue {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) {a b θ : ℝ} (hab : a ≤ b) (hbd : ∀ i ω, X i ω ∈ Set.Icc a b)
    (hmean : ∀ i, μ[X i] = θ) (l : ℝ) (i : ℕ) : IsEValue μ (ePos X θ a b l i) := by
  have h := expFactor_isEValue ((hm i).sub_const θ) (subG_centered hm hbd hmean i) l
  rw [coe_range_sq hab] at h
  have he : ePos X θ a b l i =
      fun ω => ENNReal.ofReal (Real.exp (l * (X i ω - θ) - (b - a) ^ 2 / 4 * l ^ 2 / 2)) := by
    funext ω; unfold ePos; congr 2; ring
  rw [he]; exact h

theorem eNeg_isEValue {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) {a b θ : ℝ} (hab : a ≤ b) (hbd : ∀ i ω, X i ω ∈ Set.Icc a b)
    (hmean : ∀ i, μ[X i] = θ) (l : ℝ) (i : ℕ) : IsEValue μ (eNeg X θ a b l i) := by
  have h := expFactor_isEValue ((hm i).sub_const θ).neg (subG_centered hm hbd hmean i).neg l
  rw [coe_range_sq hab] at h
  have he : eNeg X θ a b l i =
      fun ω => ENNReal.ofReal (Real.exp (l * -(X i ω - θ) - (b - a) ^ 2 / 4 * l ^ 2 / 2)) := by
    funext ω; unfold eNeg; congr 2; ring
  rw [he]; exact h

theorem ePos_indep {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (θ a b l : ℝ) :
    iIndepFun (ePos X θ a b l) μ :=
  hind.comp (fun _ x => ENNReal.ofReal (Real.exp (l * (x - θ) - l ^ 2 * (b - a) ^ 2 / 8)))
    (fun _ => by fun_prop)

theorem eNeg_indep {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (θ a b l : ℝ) :
    iIndepFun (eNeg X θ a b l) μ :=
  hind.comp (fun _ x => ENNReal.ofReal (Real.exp (-l * (x - θ) - l ^ 2 * (b - a) ^ 2 / 8)))
    (fun _ => by fun_prop)

/-- Running mean `(∑_{i<k} Xᵢ) / k`. -/
noncomputable def runMean (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ := (∑ i ∈ range k, X i ω) / k

/-- Anytime-valid radius `λ (b - a)² / 8 + log(2/α) / (k λ)`. -/
noncomputable def csRadius (a b l α : ℝ) (k : ℕ) : ℝ :=
  l * (b - a) ^ 2 / 8 + Real.log (2 / α) / (k * l)

omit [MeasurableSpace Ω] in
theorem wealth_exp (E : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    wealth (fun i ω => ENNReal.ofReal (Real.exp (E i ω))) k ω =
      ENNReal.ofReal (Real.exp (∑ i ∈ range k, E i ω)) := by
  rw [wealth_eq_prod, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]

omit [MeasurableSpace Ω] in
/-- If the running mean overshoots `θ` by more than the radius, the exponential wealth with
step `d i = s (Xᵢ - θ)` crosses `2/α`. -/
theorem cross_of_far {X : ℕ → Ω → ℝ} {θ a b l α : ℝ} (hl : 0 < l) (hα0 : 0 < α)
    {k : ℕ} (hk : 1 ≤ k) {ω : Ω} (s : ℝ)
    (hfar : csRadius a b l α k < s * (runMean X k ω - θ)) :
    ENNReal.ofReal (1 / (α / 2)) ≤
      wealth (fun i ω => ENNReal.ofReal (Real.exp (s * l * (X i ω - θ) -
        l ^ 2 * (b - a) ^ 2 / 8))) k ω := by
  rw [wealth_exp]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← Real.log_le_iff_le_exp (by positivity)]
  have hsum : ∑ i ∈ range k, (s * l * (X i ω - θ) - l ^ 2 * (b - a) ^ 2 / 8) =
      k * l * (s * (runMean X k ω - θ)) - k * (l ^ 2 * (b - a) ^ 2 / 8) := by
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul, runMean]
    field_simp
  rw [hsum]
  have h1 : 1 / (α / 2) = 2 / α := by field_simp
  rw [h1]
  unfold csRadius at hfar
  have hkl : 0 < k * l := mul_pos hk' hl
  have := mul_lt_mul_of_pos_left hfar hkl
  rw [mul_add, mul_div_cancel₀ _ hkl.ne'] at this
  nlinarith

/-- **Two-sided anytime-valid confidence sequence**: for independent `Xᵢ ∈ [a, b]` with mean
`θ` and any `λ > 0`, the intervals `runMean k ± (λ (b - a)²/8 + log(2/α)/(k λ))` cover `θ`
simultaneously for all `1 ≤ k ≤ N` with probability `≥ 1 - α` (no `N + 1` loss). -/
theorem anytime_cs {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {a b θ : ℝ} (hab : a ≤ b)
    (hbd : ∀ i ω, X i ω ∈ Set.Icc a b) (hmean : ∀ i, μ[X i] = θ) {l : ℝ} (hl : 0 < l)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (N : ℕ) :
    IsConfidenceSequence μ θ (fun k ω => runMean X k ω - csRadius a b l α k)
      (fun k ω => runMean X k ω + csRadius a b l α k) α N := by
  have hα2 : 0 < α / 2 := by linarith
  have hα21 : α / 2 ≤ 1 := by linarith
  have hP := anytime_valid_wealth (ePos_isEValue hm hab hbd hmean l) (ePos_indep hind θ a b l)
    N hα2 hα21
  have hN := anytime_valid_wealth (eNeg_isEValue hm hab hbd hmean l) (eNeg_indep hind θ a b l)
    N hα2 hα21
  have hPe : ePos X θ a b l = fun i ω => ENNReal.ofReal (Real.exp (1 * l * (X i ω - θ) -
      l ^ 2 * (b - a) ^ 2 / 8)) := by
    funext i ω; unfold ePos; congr 3; ring
  have hNe : eNeg X θ a b l = fun i ω => ENNReal.ofReal (Real.exp (-1 * l * (X i ω - θ) -
      l ^ 2 * (b - a) ^ 2 / 8)) := by
    funext i ω; unfold eNeg; congr 3; ring
  rw [hPe] at hP
  rw [hNe] at hN
  unfold IsConfidenceSequence
  have hsub : {ω | ∃ k ∈ Finset.Icc 1 N, ¬(runMean X k ω - csRadius a b l α k ≤ θ ∧
      θ ≤ runMean X k ω + csRadius a b l α k)} ⊆
      {ω | ∃ k ≤ N, ENNReal.ofReal (1 / (α / 2)) ≤ wealth (fun i ω => ENNReal.ofReal
        (Real.exp (1 * l * (X i ω - θ) - l ^ 2 * (b - a) ^ 2 / 8))) k ω} ∪
      {ω | ∃ k ≤ N, ENNReal.ofReal (1 / (α / 2)) ≤ wealth (fun i ω => ENNReal.ofReal
        (Real.exp (-1 * l * (X i ω - θ) - l ^ 2 * (b - a) ^ 2 / 8))) k ω} := by
    intro ω hω
    obtain ⟨k, hk, hnc⟩ := hω
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.1 hk
    rw [not_and_or, not_le, not_le] at hnc
    rcases hnc with h | h
    · left
      exact ⟨k, hkN, cross_of_far hl hα0 hk1 1 (by linarith)⟩
    · right
      exact ⟨k, hkN, cross_of_far hl hα0 hk1 (-1) (by linarith)⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := add_le_add hP hN
    _ = ENNReal.ofReal α := by rw [← ENNReal.ofReal_add hα2.le hα2.le]; ring_nf

/-! ## 6. Floating-point-safe widening -/

/-- **FP widening**: if `[L, U]` has non-coverage `≤ α` and the computed endpoints are within
`ε`, then `[L̂ - ε, Û + ε]` has non-coverage `≤ α`. -/
theorem fp_widen {μ : Measure Ω} {θ : ℝ} {L U Lh Uh : Ω → ℝ} {α ε : ℝ}
    (h : NonCoverage μ θ L U α) (hL : ∀ ω, |Lh ω - L ω| ≤ ε) (hU : ∀ ω, |Uh ω - U ω| ≤ ε) :
    NonCoverage μ θ (fun ω => Lh ω - ε) (fun ω => Uh ω + ε) α := by
  refine (measure_mono ?_).trans h
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hc
  apply hω
  have h1 := (abs_le.1 (hL ω)).2
  have h2 := (abs_le.1 (hU ω)).1
  exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- FP widening for confidence sequences. -/
theorem fp_widen_cs {μ : Measure Ω} {θ : ℝ} {L U Lh Uh : ℕ → Ω → ℝ} {α ε : ℝ} {N : ℕ}
    (h : IsConfidenceSequence μ θ L U α N) (hL : ∀ k ω, |Lh k ω - L k ω| ≤ ε)
    (hU : ∀ k ω, |Uh k ω - U k ω| ≤ ε) :
    IsConfidenceSequence μ θ (fun k ω => Lh k ω - ε) (fun k ω => Uh k ω + ε) α N := by
  refine (measure_mono ?_).trans h
  intro ω hω
  obtain ⟨k, hk, hnc⟩ := hω
  refine ⟨k, hk, fun hc => hnc ?_⟩
  have h1 := (abs_le.1 (hL k ω)).2
  have h2 := (abs_le.1 (hU k ω)).1
  exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-! ## 7. Concrete radii and monotonicity -/

/-- Bernoulli, `n = 10000`, `α = 1/20`: Chebyshev radius `1 / (2 √500)`. -/
theorem example_chebyshev_bernoulli :
    chebyshevRadius (1 / 2) 10000 (1 / 20) = 1 / (2 * Real.sqrt 500) := by
  rw [chebyshevRadius_half]; norm_num

/-- `1 / (2 √500) < 1/40`: about `0.0224`. -/
theorem example_chebyshev_bernoulli_lt :
    chebyshevRadius (1 / 2) 10000 (1 / 20) < 1 / 40 := by
  rw [example_chebyshev_bernoulli, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have : (20 : ℝ) < Real.sqrt 500 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- Hoeffding `[0,1]`, `n = 10000`, `α = 1/20`: `r² = log 40 / 20000`. -/
theorem example_hoeffding_sq :
    hoeffdingRadius 0 1 10000 (1 / 20) ^ 2 = Real.log 40 / 20000 := by
  rw [hoeffdingRadius_sq _ (by norm_num) (by norm_num)]; norm_num

theorem chebyshevRadius_anti_n {σ : ℝ} (hσ : 0 ≤ σ) {α : ℝ} (hα0 : 0 < α) {n m : ℕ}
    (hn : 0 < n) (hnm : n ≤ m) : chebyshevRadius σ m α ≤ chebyshevRadius σ n α := by
  unfold chebyshevRadius
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  exact div_le_div_of_nonneg_left hσ (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hnm' hα0.le))

theorem chebyshevRadius_anti_alpha {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (hn : 0 < n) {α β : ℝ}
    (hα0 : 0 < α) (hαβ : α ≤ β) : chebyshevRadius σ n β ≤ chebyshevRadius σ n α := by
  unfold chebyshevRadius
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left hσ (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hαβ hn'.le))

theorem hoeffdingRadius_anti_n {a b : ℝ} (hab : a ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) : hoeffdingRadius a b m α ≤ hoeffdingRadius a b n α := by
  unfold hoeffdingRadius
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (sub_nonneg.2 hab)
  exact div_le_div_of_nonneg_left (log_two_div_nonneg hα0 hα1) (by positivity) (by linarith)

theorem hoeffdingRadius_anti_alpha {a b : ℝ} (hab : a ≤ b) (n : ℕ) {α β : ℝ} (hα0 : 0 < α)
    (hαβ : α ≤ β) : hoeffdingRadius a b n β ≤ hoeffdingRadius a b n α := by
  unfold hoeffdingRadius
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (sub_nonneg.2 hab)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Real.log_le_log (div_pos two_pos (hα0.trans_le hαβ)) (div_le_div_of_nonneg_left (by norm_num) hα0 hαβ)

/-- The CS radius shrinks in `k`. -/
theorem csRadius_anti_k {a b l α : ℝ} (hl : 0 < l) (hα0 : 0 < α) (hα1 : α ≤ 1) {k j : ℕ}
    (hk : 0 < k) (hkj : k ≤ j) : csRadius a b l α j ≤ csRadius a b l α k := by
  unfold csRadius
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
  have := div_le_div_of_nonneg_left (log_two_div_nonneg hα0 hα1) (mul_pos hk' hl)
    (mul_le_mul_of_nonneg_right hkj' hl.le)
  linarith

end StatKit.ConfidenceIntervals
