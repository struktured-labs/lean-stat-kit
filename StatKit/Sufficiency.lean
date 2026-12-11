import Mathlib

/-!
# StatKit.Sufficiency: Rao-Blackwell, Fisher-Neyman factorization, Lehmann-Scheffé

* Rao-Blackwell (general `L²` / conditional-expectation form): for a sub-σ-algebra `m ≤ m₀`
  (e.g. `MeasurableSpace.comap T _`) and `δ ∈ L²(μ)`, `rbEst m μ δ = μ[δ | m]`.
  `rb_integral` (unbiasedness preserved), `rb_orth` (residual `δ - δ*` orthogonal to every
  `m`-measurable `L²` function), exact Pythagorean identity `rb_mse`
  (`E(δ - c)² = E(δ* - c)² + E(δ - δ*)²` for every target `c`), `rb_mse_le`, exact variance gap
  `rb_variance_gap` (`Var δ - Var δ* = E(δ - δ*)²`), `rb_variance_le`, equality case
  `rb_variance_eq_iff` (`Var δ* = Var δ ↔ δ = δ*` a.s.), `rb_statistic` (conditioning on `T`).
* Lehmann-Scheffé (general family `P : Θ → Measure Ω`): `IsCompleteStat`, `IsSufficientStat`
  (θ-free version `φ ∘ T` of every conditional expectation), `complete_unique`, `ls_eq_rb`,
  `lehmann_scheffe` (variance), `lehmann_scheffe_mse`, `lehmann_scheffe_eq_iff`,
  `lehmann_scheffe_lt` (strict unless `δ = f ∘ T` a.s.).
* Discrete Rao-Blackwell on finite spaces, conditioning on level sets `{x | T x = t}`:
  `fiberMass`, `fiberSum`, `condExpFin`, `wmean`, `wvar`, `IsFiberAvg`; `fiber_orth`,
  `fiber_mean`, `fiber_mse`, `fiber_mse_le`, `fiber_var_gap`, `fiber_var_le`,
  `fiber_var_eq_iff`, `condExpFin_var_le`.
* Fisher-Neyman factorization (finite-support pmfs, nonnegativity only, no common-support
  assumption): `IsSufficientPMF`, `HasFactorization`, `factorization_iff`.
* Discrete Lehmann-Scheffé: `IsCompletePMF`, `completePMF_unique`, `lehmann_scheffe_pmf`
  (variance, MSE, equality iff `δ = f ∘ T` on the support), `lehmann_scheffe_pmf_lt`.
* Concrete: `binomial_complete` (polynomial vanishing in `t = p/(1-p)`); Bernoulli sample on
  `Fin n → Bool`: `bernPMF_factor` (`p^S (1-p)^(n-S) · 1`), `bern_sufficient`, `bern_complete`,
  `bern_mean_prop`, `bern_var_prop` (`p(1-p)/n`), `bern_var_single`, `bern_var_gap`
  (`p(1-p)(1 - 1/n)`), `bern_umvue` (unique UMVUE `S/n`), `bern_mean_beats_single`;
  `first_not_factorization` (`x 0` is NOT sufficient for `n = 2`); `poisson_factor`.

Not covered: measure-theoretic factorization (Halmos-Savage), minimal sufficiency,
Basu's theorem, completeness of general exponential families.
-/

namespace StatKit.Sufficiency
open MeasureTheory ProbabilityTheory

/-- Rao-Blackwellized estimator `δ* = μ[δ | m]`. -/
noncomputable def rbEst {Ω : Type*} {m₀ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (μ : @Measure Ω m₀) (δ : Ω → ℝ) : Ω → ℝ := condExp m μ δ

section RaoBlackwell
variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem rbEst_def (δ : Ω → ℝ) : rbEst m μ δ = μ[δ | m] := rfl

omit [IsProbabilityMeasure μ] in
theorem sq_integral_nonneg (g : Ω → ℝ) : 0 ≤ ∫ ω, g ω ^ 2 ∂μ :=
  integral_nonneg (f := fun ω => g ω ^ 2) (fun ω => sq_nonneg (g ω))

theorem rb_integral (hm : m ≤ m₀) (δ : Ω → ℝ) : ∫ ω, rbEst m μ δ ω ∂μ = ∫ ω, δ ω ∂μ :=
  integral_condExp hm

omit [IsProbabilityMeasure μ] in
theorem rb_memLp {δ : Ω → ℝ} (hδ : MemLp δ 2 μ) : MemLp (rbEst m μ δ) 2 μ :=
  hδ.condExp (by norm_num)

omit [IsProbabilityMeasure μ] in
theorem rb_stronglyMeasurable (δ : Ω → ℝ) : StronglyMeasurable[m] (rbEst m μ δ) :=
  stronglyMeasurable_condExp

/-- Orthogonality: the residual `δ - δ*` is orthogonal to every `m`-measurable `L²` function. -/
theorem rb_orth (hm : m ≤ m₀) {δ : Ω → ℝ} (hδ : MemLp δ 2 μ) {g : Ω → ℝ}
    (hg : StronglyMeasurable[m] g) (hg2 : MemLp g 2 μ) :
    ∫ ω, (δ ω - rbEst m μ δ ω) * g ω ∂μ = 0 := by
  have hgδ : Integrable (g * δ) μ := hg2.integrable_mul hδ
  have h1 : ∫ ω, (g * δ) ω ∂μ = ∫ ω, (g * μ[δ | m]) ω ∂μ := by
    rw [← integral_condExp hm (f := g * δ)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hg hgδ (hδ.integrable (by norm_num)))
  have hi1 : Integrable (fun ω => δ ω * g ω) μ := hδ.integrable_mul hg2
  have hi2 : Integrable (fun ω => rbEst m μ δ ω * g ω) μ := (rb_memLp hδ).integrable_mul hg2
  simp only [Pi.mul_apply] at h1
  simp_rw [sub_mul]
  rw [integral_sub hi1 hi2]
  simp_rw [mul_comm (δ _), mul_comm (rbEst m μ δ _)]
  rw [h1]; simp [rbEst]

/-- Exact Pythagorean MSE identity: `E(δ - c)² = E(δ* - c)² + E(δ - δ*)²` for every target `c`. -/
theorem rb_mse (hm : m ≤ m₀) {δ : Ω → ℝ} (hδ : MemLp δ 2 μ) (c : ℝ) :
    ∫ ω, (δ ω - c) ^ 2 ∂μ =
      ∫ ω, (rbEst m μ δ ω - c) ^ 2 ∂μ + ∫ ω, (δ ω - rbEst m μ δ ω) ^ 2 ∂μ := by
  have hA2 : MemLp (fun ω => rbEst m μ δ ω - c) 2 μ := (rb_memLp hδ).sub (memLp_const c)
  have hB2 : MemLp (fun ω => δ ω - rbEst m μ δ ω) 2 μ := hδ.sub (rb_memLp hδ)
  have hA : Integrable (fun ω => (rbEst m μ δ ω - c) ^ 2) μ := hA2.integrable_sq
  have hB : Integrable (fun ω => (δ ω - rbEst m μ δ ω) ^ 2) μ := hB2.integrable_sq
  have hC : Integrable (fun ω => (δ ω - rbEst m μ δ ω) * (rbEst m μ δ ω - c)) μ :=
    hB2.integrable_mul hA2
  have horth := rb_orth hm hδ (g := fun ω => rbEst m μ δ ω - c)
    ((rb_stronglyMeasurable δ).sub stronglyMeasurable_const) hA2
  have e : ∀ ω, (δ ω - c) ^ 2 = ((rbEst m μ δ ω - c) ^ 2 + (δ ω - rbEst m μ δ ω) ^ 2) +
      2 * ((δ ω - rbEst m μ δ ω) * (rbEst m μ δ ω - c)) := fun ω => by ring
  simp_rw [e]
  rw [integral_add (f := fun ω => (rbEst m μ δ ω - c) ^ 2 + (δ ω - rbEst m μ δ ω) ^ 2)
    (hA.add hB) (hC.const_mul 2), integral_add hA hB, integral_const_mul, horth,
    mul_zero, add_zero]

/-- Rao-Blackwell (MSE form): `MSE(δ*) ≤ MSE(δ)` for every target `c`. -/
theorem rb_mse_le (hm : m ≤ m₀) {δ : Ω → ℝ} (hδ : MemLp δ 2 μ) (c : ℝ) :
    ∫ ω, (rbEst m μ δ ω - c) ^ 2 ∂μ ≤ ∫ ω, (δ ω - c) ^ 2 ∂μ := by
  rw [rb_mse hm hδ c]
  linarith [sq_integral_nonneg (μ := μ) (fun ω => δ ω - rbEst m μ δ ω)]

/-- Exact variance gap: `Var δ - Var δ* = E(δ - δ*)²`. -/
theorem rb_variance_gap (hm : m ≤ m₀) {δ : Ω → ℝ} (hδ : MemLp δ 2 μ) :
    Var[δ; μ] - Var[rbEst m μ δ; μ] = ∫ ω, (δ ω - rbEst m μ δ ω) ^ 2 ∂μ := by
  rw [variance_eq_integral hδ.aemeasurable, variance_eq_integral (rb_memLp hδ).aemeasurable,
    rb_integral hm, rb_mse hm hδ]
  ring

theorem rb_variance_le (hm : m ≤ m₀) {δ : Ω → ℝ} (hδ : MemLp δ 2 μ) :
    Var[rbEst m μ δ; μ] ≤ Var[δ; μ] := by
  have := rb_variance_gap hm hδ
  linarith [sq_integral_nonneg (μ := μ) (fun ω => δ ω - rbEst m μ δ ω)]

/-- Equality case: `Var δ* = Var δ ↔ δ = δ*` a.s. -/
theorem rb_variance_eq_iff (hm : m ≤ m₀) {δ : Ω → ℝ} (hδ : MemLp δ 2 μ) :
    Var[rbEst m μ δ; μ] = Var[δ; μ] ↔ δ =ᵐ[μ] rbEst m μ δ := by
  have hgap := rb_variance_gap hm hδ
  have hB : Integrable (fun ω => (δ ω - rbEst m μ δ ω) ^ 2) μ := (hδ.sub (rb_memLp hδ)).integrable_sq
  have key : ∫ ω, (δ ω - rbEst m μ δ ω) ^ 2 ∂μ = 0 ↔ δ =ᵐ[μ] rbEst m μ δ := by
    rw [integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hB]
    constructor
    · intro h; filter_upwards [h] with ω hω
      simpa [sub_eq_zero] using hω
    · intro h; filter_upwards [h] with ω hω
      simp [hω]
  rw [← key]; constructor <;> intro h <;> linarith

/-- Unbiasedness and variance reduction when conditioning on a statistic `T`. -/
theorem rb_statistic {β : Type*} [mβ : MeasurableSpace β] {T : Ω → β} (hT : Measurable T)
    {δ : Ω → ℝ} (hδ : MemLp δ 2 μ) :
    ∫ ω, rbEst (MeasurableSpace.comap T mβ) μ δ ω ∂μ = ∫ ω, δ ω ∂μ ∧
      Var[rbEst (MeasurableSpace.comap T mβ) μ δ; μ] ≤ Var[δ; μ] :=
  ⟨rb_integral hT.comap_le δ, rb_variance_le hT.comap_le hδ⟩

end RaoBlackwell

section LehmannScheffe
variable {Ω Θ β : Type*} [MeasurableSpace Ω] [mβ : MeasurableSpace β]

/-- Completeness of a statistic `T` for a family `P`. -/
def IsCompleteStat (P : Θ → Measure Ω) (T : Ω → β) : Prop :=
  ∀ f : β → ℝ, Measurable f → (∀ θ, Integrable (f ∘ T) (P θ)) →
    (∀ θ, ∫ ω, f (T ω) ∂(P θ) = 0) → ∀ θ, f ∘ T =ᵐ[P θ] 0

/-- Sufficiency: every integrable estimator has a `θ`-free version `φ ∘ T` of its conditional
expectation given `T`. -/
def IsSufficientStat (P : Θ → Measure Ω) (T : Ω → β) : Prop :=
  ∀ δ : Ω → ℝ, (∀ θ, Integrable δ (P θ)) → ∃ φ : β → ℝ, Measurable φ ∧
    ∀ θ, rbEst (MeasurableSpace.comap T mβ) (P θ) δ =ᵐ[P θ] φ ∘ T

/-- Uniqueness of unbiased functions of a complete statistic. -/
theorem complete_unique {P : Θ → Measure Ω} {T : Ω → β} (hC : IsCompleteStat P T)
    {f₁ f₂ : β → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hi₁ : ∀ θ, Integrable (f₁ ∘ T) (P θ)) (hi₂ : ∀ θ, Integrable (f₂ ∘ T) (P θ))
    (heq : ∀ θ, ∫ ω, f₁ (T ω) ∂(P θ) = ∫ ω, f₂ (T ω) ∂(P θ)) (θ : Θ) :
    f₁ ∘ T =ᵐ[P θ] f₂ ∘ T := by
  have h := hC (f₁ - f₂) (hf₁.sub hf₂) (fun θ => (hi₁ θ).sub (hi₂ θ)) (fun θ => by
    have e := integral_sub (hi₁ θ) (hi₂ θ)
    simp only [Function.comp_apply] at e
    simp only [Pi.sub_apply]
    rw [e]; exact sub_eq_zero.2 (heq θ)) θ
  filter_upwards [h] with ω hω
  simpa [sub_eq_zero] using hω

variable {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)] {T : Ω → β}

/-- Lehmann-Scheffé, key step: an unbiased function `f ∘ T` of a complete sufficient statistic
coincides a.s. with the Rao-Blackwellization of ANY unbiased estimator. -/
theorem ls_eq_rb (hT : Measurable T) (hC : IsCompleteStat P T) (hS : IsSufficientStat P T)
    {τ : Θ → ℝ} {f : β → ℝ} (hf : Measurable f) (hfi : ∀ θ, Integrable (f ∘ T) (P θ))
    (hfu : ∀ θ, ∫ ω, f (T ω) ∂(P θ) = τ θ) {δ : Ω → ℝ} (hδi : ∀ θ, Integrable δ (P θ))
    (hδu : ∀ θ, ∫ ω, δ ω ∂(P θ) = τ θ) (θ : Θ) :
    f ∘ T =ᵐ[P θ] rbEst (MeasurableSpace.comap T mβ) (P θ) δ := by
  obtain ⟨φ, hφm, hφ⟩ := hS δ hδi
  have hφi : ∀ θ, Integrable (φ ∘ T) (P θ) := fun θ => integrable_condExp.congr (hφ θ)
  have hφu : ∀ θ, ∫ ω, φ (T ω) ∂(P θ) = τ θ := fun θ => by
    rw [← hδu θ, ← rb_integral hT.comap_le δ]
    exact (integral_congr_ae (hφ θ)).symm
  have hu := complete_unique hC hf hφm hfi hφi (fun θ => by rw [hfu, hφu]) θ
  exact hu.trans (hφ θ).symm

/-- **Lehmann-Scheffé**: `f ∘ T` has the smallest variance among all unbiased `L²` estimators. -/
theorem lehmann_scheffe (hT : Measurable T) (hC : IsCompleteStat P T) (hS : IsSufficientStat P T)
    {τ : Θ → ℝ} {f : β → ℝ} (hf : Measurable f) (hfi : ∀ θ, Integrable (f ∘ T) (P θ))
    (hfu : ∀ θ, ∫ ω, f (T ω) ∂(P θ) = τ θ) {δ : Ω → ℝ} (hδ2 : ∀ θ, MemLp δ 2 (P θ))
    (hδu : ∀ θ, ∫ ω, δ ω ∂(P θ) = τ θ) (θ : Θ) :
    Var[f ∘ T; P θ] ≤ Var[δ; P θ] := by
  have h := ls_eq_rb hT hC hS hf hfi hfu (fun θ => (hδ2 θ).integrable (by norm_num)) hδu θ
  rw [variance_congr h]; exact rb_variance_le hT.comap_le (hδ2 θ)

/-- Lehmann-Scheffé (MSE form). -/
theorem lehmann_scheffe_mse (hT : Measurable T) (hC : IsCompleteStat P T)
    (hS : IsSufficientStat P T) {τ : Θ → ℝ} {f : β → ℝ} (hf : Measurable f)
    (hfi : ∀ θ, Integrable (f ∘ T) (P θ)) (hfu : ∀ θ, ∫ ω, f (T ω) ∂(P θ) = τ θ) {δ : Ω → ℝ}
    (hδ2 : ∀ θ, MemLp δ 2 (P θ)) (hδu : ∀ θ, ∫ ω, δ ω ∂(P θ) = τ θ) (θ : Θ) :
    ∫ ω, (f (T ω) - τ θ) ^ 2 ∂(P θ) ≤ ∫ ω, (δ ω - τ θ) ^ 2 ∂(P θ) := by
  have h := ls_eq_rb hT hC hS hf hfi hfu (fun θ => (hδ2 θ).integrable (by norm_num)) hδu θ
  have e : ∫ ω, (f (T ω) - τ θ) ^ 2 ∂(P θ) =
      ∫ ω, (rbEst (MeasurableSpace.comap T mβ) (P θ) δ ω - τ θ) ^ 2 ∂(P θ) :=
    integral_congr_ae (h.mono fun ω hω => by simp only [Function.comp_apply] at hω; simp only [hω])
  rw [e]; exact rb_mse_le hT.comap_le (hδ2 θ) (τ θ)

/-- Lehmann-Scheffé, equality case: equal variance iff `δ = f ∘ T` a.s.; hence strict inequality
for every other unbiased estimator (uniqueness of the UMVUE). -/
theorem lehmann_scheffe_eq_iff (hT : Measurable T) (hC : IsCompleteStat P T)
    (hS : IsSufficientStat P T) {τ : Θ → ℝ} {f : β → ℝ} (hf : Measurable f)
    (hfi : ∀ θ, Integrable (f ∘ T) (P θ)) (hfu : ∀ θ, ∫ ω, f (T ω) ∂(P θ) = τ θ) {δ : Ω → ℝ}
    (hδ2 : ∀ θ, MemLp δ 2 (P θ)) (hδu : ∀ θ, ∫ ω, δ ω ∂(P θ) = τ θ) (θ : Θ) :
    Var[f ∘ T; P θ] = Var[δ; P θ] ↔ δ =ᵐ[P θ] f ∘ T := by
  have h := ls_eq_rb hT hC hS hf hfi hfu (fun θ => (hδ2 θ).integrable (by norm_num)) hδu θ
  rw [variance_congr h, rb_variance_eq_iff hT.comap_le (hδ2 θ)]
  exact ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩

theorem lehmann_scheffe_lt (hT : Measurable T) (hC : IsCompleteStat P T)
    (hS : IsSufficientStat P T) {τ : Θ → ℝ} {f : β → ℝ} (hf : Measurable f)
    (hfi : ∀ θ, Integrable (f ∘ T) (P θ)) (hfu : ∀ θ, ∫ ω, f (T ω) ∂(P θ) = τ θ) {δ : Ω → ℝ}
    (hδ2 : ∀ θ, MemLp δ 2 (P θ)) (hδu : ∀ θ, ∫ ω, δ ω ∂(P θ) = τ θ) (θ : Θ)
    (hne : ¬ δ =ᵐ[P θ] f ∘ T) :
    Var[f ∘ T; P θ] < Var[δ; P θ] :=
  lt_of_le_of_ne (lehmann_scheffe hT hC hS hf hfi hfu hδ2 hδu θ)
    (fun h => hne ((lehmann_scheffe_eq_iff hT hC hS hf hfi hfu hδ2 hδu θ).1 h))

end LehmannScheffe
open Finset

section Discrete
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- Fiber mass `W(t) = ∑_{T x = t} w x`. -/
def fiberMass (w : α → ℝ) (T : α → β) (t : β) : ℝ := ∑ x with T x = t, w x

/-- Fiber moment `S(t) = ∑_{T x = t} w x δ x`. -/
def fiberSum (w : α → ℝ) (T : α → β) (δ : α → ℝ) (t : β) : ℝ := ∑ x with T x = t, w x * δ x

/-- Discrete conditional expectation `E[δ | T = t]` (`0` on null fibers). -/
noncomputable def condExpFin (w : α → ℝ) (T : α → β) (δ : α → ℝ) (t : β) : ℝ :=
  fiberSum w T δ t / fiberMass w T t

/-- Weighted mean `∑ w x f x`. -/
def wmean (w : α → ℝ) (f : α → ℝ) : ℝ := ∑ x, w x * f x

/-- Weighted variance `∑ w x (f x - mean)²`. -/
def wvar (w : α → ℝ) (f : α → ℝ) : ℝ := ∑ x, w x * (f x - wmean w f) ^ 2

/-- `φ` is a version of `E[δ | T]` under weights `w`: `W(t) φ(t) = S(t)` on every fiber. -/
def IsFiberAvg (w : α → ℝ) (T : α → β) (δ : α → ℝ) (φ : β → ℝ) : Prop :=
  ∀ t, fiberMass w T t * φ t = fiberSum w T δ t

omit [Fintype β] in
theorem fiber_zero {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {T : α → β} {t : β}
    (h : fiberMass w T t = 0) {x : α} (hx : T x = t) : w x = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun y _ => hw y)).1 h x (mem_filter.2 ⟨mem_univ x, hx⟩)

omit [Fintype β] in
theorem fiberSum_eq_zero {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {T : α → β} {t : β}
    (h : fiberMass w T t = 0) (δ : α → ℝ) : fiberSum w T δ t = 0 :=
  sum_eq_zero fun x hx => by rw [fiber_zero hw h (mem_filter.1 hx).2, zero_mul]

omit [Fintype β] in
theorem fiberMass_nonneg {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (T : α → β) (t : β) :
    0 ≤ fiberMass w T t := sum_nonneg fun x _ => hw x

omit [Fintype β] in
theorem condExpFin_isFiberAvg {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (T : α → β) (δ : α → ℝ) :
    IsFiberAvg w T δ (condExpFin w T δ) := by
  intro t
  by_cases h : fiberMass w T t = 0
  · rw [h, zero_mul, fiberSum_eq_zero hw h]
  · unfold condExpFin; field_simp

/-- Discrete orthogonality: `∑ w (δ - φ∘T) (g∘T) = 0` for every `g : β → ℝ`. -/
theorem fiber_orth {w : α → ℝ} {T : α → β} {δ : α → ℝ} {φ : β → ℝ} (h : IsFiberAvg w T δ φ)
    (g : β → ℝ) : ∑ x, w x * (δ x - φ (T x)) * g (T x) = 0 := by
  rw [← sum_fiberwise univ T]
  refine sum_eq_zero fun t _ => ?_
  have e : ∑ x with T x = t, w x * (δ x - φ (T x)) * g (T x) =
      (fiberSum w T δ t - fiberMass w T t * φ t) * g t := by
    unfold fiberSum fiberMass
    rw [sum_mul, sub_mul, sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.1 hx).2]; ring
  rw [e, h t, sub_self, zero_mul]

/-- The fiber average preserves the mean (unbiasedness). -/
theorem fiber_mean {w : α → ℝ} {T : α → β} {δ : α → ℝ} {φ : β → ℝ} (h : IsFiberAvg w T δ φ) :
    wmean w (fun x => φ (T x)) = wmean w δ := by
  have := fiber_orth h (fun _ => 1)
  unfold wmean
  simp only [mul_one, mul_sub, sum_sub_distrib] at this
  linarith

/-- Discrete Pythagorean MSE identity. -/
theorem fiber_mse {w : α → ℝ} {T : α → β} {δ : α → ℝ} {φ : β → ℝ} (h : IsFiberAvg w T δ φ)
    (c : ℝ) : ∑ x, w x * (δ x - c) ^ 2 =
      ∑ x, w x * (φ (T x) - c) ^ 2 + ∑ x, w x * (δ x - φ (T x)) ^ 2 := by
  have ho := fiber_orth h (fun t => φ t - c)
  have e : ∀ x, w x * (δ x - c) ^ 2 = (w x * (φ (T x) - c) ^ 2 + w x * (δ x - φ (T x)) ^ 2) +
      2 * (w x * (δ x - φ (T x)) * (φ (T x) - c)) := fun x => by ring
  simp_rw [e]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ho, mul_zero, add_zero]

theorem fiber_mse_le {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {T : α → β} {δ : α → ℝ} {φ : β → ℝ}
    (h : IsFiberAvg w T δ φ) (c : ℝ) :
    ∑ x, w x * (φ (T x) - c) ^ 2 ≤ ∑ x, w x * (δ x - c) ^ 2 := by
  rw [fiber_mse h c]
  linarith [sum_nonneg fun x (_ : x ∈ univ) => mul_nonneg (hw x) (sq_nonneg (δ x - φ (T x)))]

/-- Discrete exact variance gap. -/
theorem fiber_var_gap {w : α → ℝ} {T : α → β} {δ : α → ℝ} {φ : β → ℝ} (h : IsFiberAvg w T δ φ) :
    wvar w δ - wvar w (fun x => φ (T x)) = ∑ x, w x * (δ x - φ (T x)) ^ 2 := by
  unfold wvar; rw [fiber_mean h, fiber_mse h]; ring

/-- Discrete Rao-Blackwell. -/
theorem fiber_var_le {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {T : α → β} {δ : α → ℝ} {φ : β → ℝ}
    (h : IsFiberAvg w T δ φ) : wvar w (fun x => φ (T x)) ≤ wvar w δ := by
  have := fiber_var_gap h
  linarith [sum_nonneg fun x (_ : x ∈ univ) => mul_nonneg (hw x) (sq_nonneg (δ x - φ (T x)))]

theorem fiber_var_eq_iff {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {T : α → β} {δ : α → ℝ} {φ : β → ℝ}
    (h : IsFiberAvg w T δ φ) :
    wvar w (fun x => φ (T x)) = wvar w δ ↔ ∀ x, w x ≠ 0 → δ x = φ (T x) := by
  have hg := fiber_var_gap h
  have key : ∑ x, w x * (δ x - φ (T x)) ^ 2 = 0 ↔ ∀ x, w x ≠ 0 → δ x = φ (T x) := by
    rw [sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)]
    constructor
    · intro H x hx
      have := H x (mem_univ x)
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hx
      · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)
    · intro H x _
      by_cases hx : w x = 0
      · rw [hx, zero_mul]
      · rw [H x hx, sub_self]; ring
  rw [← key]; constructor <;> intro h' <;> linarith

/-- Discrete Rao-Blackwell for the canonical `condExpFin`. -/
theorem condExpFin_var_le {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (T : α → β) (δ : α → ℝ) :
    wmean w (fun x => condExpFin w T δ (T x)) = wmean w δ ∧
      wvar w (fun x => condExpFin w T δ (T x)) ≤ wvar w δ :=
  ⟨fiber_mean (condExpFin_isFiberAvg hw T δ), fiber_var_le hw (condExpFin_isFiberAvg hw T δ)⟩

omit [Fintype β] [DecidableEq β] in
theorem wmean_congr {w f g : α → ℝ} (h : ∀ x, w x ≠ 0 → f x = g x) : wmean w f = wmean w g := by
  unfold wmean
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : w x = 0
  · simp [hx]
  · rw [h x hx]

omit [Fintype β] [DecidableEq β] in
theorem wvar_congr {w f g : α → ℝ} (h : ∀ x, w x ≠ 0 → f x = g x) : wvar w f = wvar w g := by
  unfold wvar; rw [wmean_congr h]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : w x = 0
  · simp [hx]
  · rw [h x hx]

/-! ### Fisher-Neyman factorization (discrete) -/
variable {Θ : Type*}

/-- Sufficiency: the conditional pmf `p θ x / W_θ(T x)` does not depend on `θ`
(whenever both denominators are positive). -/
def IsSufficientPMF (p : Θ → α → ℝ) (T : α → β) : Prop :=
  ∀ θ θ' x, 0 < fiberMass (p θ) T (T x) → 0 < fiberMass (p θ') T (T x) →
    p θ x / fiberMass (p θ) T (T x) = p θ' x / fiberMass (p θ') T (T x)

/-- Factorization `p θ x = g θ (T x) * h x` with nonnegative factors. -/
def HasFactorization (p : Θ → α → ℝ) (T : α → β) : Prop :=
  ∃ (g : Θ → β → ℝ) (h : α → ℝ), (∀ θ t, 0 ≤ g θ t) ∧ (∀ x, 0 ≤ h x) ∧
    ∀ θ x, p θ x = g θ (T x) * h x

omit [Fintype β] in
theorem fiberMass_factor {g : β → ℝ} {h : α → ℝ} {w : α → ℝ} {T : α → β}
    (hw : ∀ x, w x = g (T x) * h x) (t : β) : fiberMass w T t = g t * fiberMass h T t := by
  unfold fiberMass; rw [mul_sum]
  exact sum_congr rfl fun x hx => by rw [hw, (mem_filter.1 hx).2]

omit [Fintype β] in
theorem fiberSum_factor {g : β → ℝ} {h : α → ℝ} {w : α → ℝ} {T : α → β}
    (hw : ∀ x, w x = g (T x) * h x) (δ : α → ℝ) (t : β) :
    fiberSum w T δ t = g t * fiberSum h T δ t := by
  unfold fiberSum; rw [mul_sum]
  exact sum_congr rfl fun x hx => by rw [hw, (mem_filter.1 hx).2]; ring

omit [Fintype β] in
theorem factorization_sufficient {p : Θ → α → ℝ} {T : α → β} (hF : HasFactorization p T) :
    IsSufficientPMF p T := by
  obtain ⟨g, h, -, -, hgh⟩ := hF
  have key : ∀ θ x, 0 < fiberMass (p θ) T (T x) →
      p θ x / fiberMass (p θ) T (T x) = h x / fiberMass h T (T x) := by
    intro θ x hpos
    rw [fiberMass_factor (hgh θ) (T x)] at hpos ⊢
    have hg : g θ (T x) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpos; exact lt_irrefl _ hpos
    rw [hgh θ x, mul_div_mul_left _ _ hg]
  intro θ θ' x h1 h2
  rw [key θ x h1, key θ' x h2]

omit [Fintype β] in
theorem sufficient_factorization {p : Θ → α → ℝ} (hp : ∀ θ x, 0 ≤ p θ x) {T : α → β}
    (hS : IsSufficientPMF p T) : HasFactorization p T := by
  classical
  let q : α → ℝ := fun x => if hx : ∃ θ, 0 < fiberMass (p θ) T (T x) then
    p hx.choose x / fiberMass (p hx.choose) T (T x) else 0
  refine ⟨fun θ t => fiberMass (p θ) T t, q, fun θ t => fiberMass_nonneg (hp θ) T t,
    fun x => ?_, fun θ x => ?_⟩
  · simp only [q]; split_ifs with hx
    · exact div_nonneg (hp _ x) (fiberMass_nonneg (hp _) T _)
    · exact le_rfl
  · rcases (fiberMass_nonneg (hp θ) T (T x)).lt_or_eq with hpos | h0
    · have hx : ∃ θ, 0 < fiberMass (p θ) T (T x) := ⟨θ, hpos⟩
      simp only [q, hx, dite_true]
      rw [← hS θ hx.choose x hpos hx.choose_spec]
      field_simp
    · show p θ x = fiberMass (p θ) T (T x) * q x
      rw [← h0, zero_mul]; exact fiber_zero (hp θ) h0.symm rfl

omit [Fintype β] in
/-- **Fisher-Neyman factorization criterion** (discrete pmfs, nonnegativity only). -/
theorem factorization_iff {p : Θ → α → ℝ} (hp : ∀ θ x, 0 ≤ p θ x) (T : α → β) :
    HasFactorization p T ↔ IsSufficientPMF p T :=
  ⟨factorization_sufficient, sufficient_factorization hp⟩

omit [Fintype β] in
/-- Under a factorization, the `h`-conditional expectation is a `θ`-free version of every
`E_θ[δ | T]`. -/
theorem factor_isFiberAvg {p : Θ → α → ℝ} {T : α → β} {g : Θ → β → ℝ} {h : α → ℝ}
    (hh : ∀ x, 0 ≤ h x) (hgh : ∀ θ x, p θ x = g θ (T x) * h x) (δ : α → ℝ) (θ : Θ) :
    IsFiberAvg (p θ) T δ (condExpFin h T δ) := by
  intro t
  rw [fiberMass_factor (hgh θ) t, fiberSum_factor (hgh θ) δ t, mul_assoc,
    condExpFin_isFiberAvg hh T δ t]

/-! ### Completeness and Lehmann-Scheffé (discrete) -/

/-- Completeness: a function of `T` with zero mean under every `θ` vanishes on every support. -/
def IsCompletePMF (p : Θ → α → ℝ) (T : α → β) : Prop :=
  ∀ f : β → ℝ, (∀ θ, ∑ x, p θ x * f (T x) = 0) → ∀ θ x, p θ x ≠ 0 → f (T x) = 0

omit [Fintype β] [DecidableEq β] in
theorem completePMF_unique {p : Θ → α → ℝ} {T : α → β} (hC : IsCompletePMF p T)
    {f₁ f₂ : β → ℝ} (heq : ∀ θ, wmean (p θ) (fun x => f₁ (T x)) = wmean (p θ) (fun x => f₂ (T x)))
    (θ : Θ) (x : α) (hx : p θ x ≠ 0) : f₁ (T x) = f₂ (T x) := by
  have := hC (f₁ - f₂) (fun θ => by
    have e := heq θ; unfold wmean at e
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]; rw [e, sub_self]) θ x hx
  simpa [sub_eq_zero] using this

/-- **Lehmann-Scheffé (discrete)**: `f ∘ T` unbiased, `T` complete with a factorization;
then `f ∘ T` agrees on the support with the Rao-Blackwellization of any unbiased `δ`. -/
theorem lsPMF_eq {p : Θ → α → ℝ} {T : α → β} (hF : HasFactorization p T)
    (hC : IsCompletePMF p T) {τ : Θ → ℝ} {f : β → ℝ}
    (hfu : ∀ θ, wmean (p θ) (fun x => f (T x)) = τ θ) {δ : α → ℝ}
    (hδu : ∀ θ, wmean (p θ) δ = τ θ) :
    ∃ φ : β → ℝ, (∀ θ, IsFiberAvg (p θ) T δ φ) ∧ ∀ θ x, p θ x ≠ 0 → f (T x) = φ (T x) := by
  obtain ⟨g, h, -, hh, hgh⟩ := hF
  refine ⟨condExpFin h T δ, factor_isFiberAvg hh hgh δ, ?_⟩
  exact completePMF_unique hC fun θ => by
    rw [hfu, fiber_mean (factor_isFiberAvg hh hgh δ θ), hδu]

theorem lehmann_scheffe_pmf {p : Θ → α → ℝ} (hp : ∀ θ x, 0 ≤ p θ x) {T : α → β}
    (hF : HasFactorization p T) (hC : IsCompletePMF p T) {τ : Θ → ℝ} {f : β → ℝ}
    (hfu : ∀ θ, wmean (p θ) (fun x => f (T x)) = τ θ) {δ : α → ℝ}
    (hδu : ∀ θ, wmean (p θ) δ = τ θ) (θ : Θ) :
    wvar (p θ) (fun x => f (T x)) ≤ wvar (p θ) δ ∧
      ∑ x, p θ x * (f (T x) - τ θ) ^ 2 ≤ ∑ x, p θ x * (δ x - τ θ) ^ 2 ∧
      (wvar (p θ) (fun x => f (T x)) = wvar (p θ) δ ↔ ∀ x, p θ x ≠ 0 → δ x = f (T x)) := by
  obtain ⟨φ, hφ, hag⟩ := lsPMF_eq hF hC hfu hδu
  have hv : wvar (p θ) (fun x => f (T x)) = wvar (p θ) (fun x => φ (T x)) := wvar_congr (hag θ)
  have hm : ∑ x, p θ x * (f (T x) - τ θ) ^ 2 = ∑ x, p θ x * (φ (T x) - τ θ) ^ 2 :=
    sum_congr rfl fun x _ => by
      by_cases hx : p θ x = 0
      · simp [hx]
      · rw [hag θ x hx]
  refine ⟨hv ▸ fiber_var_le (hp θ) (hφ θ), hm ▸ fiber_mse_le (hp θ) (hφ θ) (τ θ), ?_⟩
  rw [hv, fiber_var_eq_iff (hp θ) (hφ θ)]
  exact ⟨fun H x hx => (H x hx).trans (hag θ x hx).symm,
    fun H x hx => (H x hx).trans (hag θ x hx)⟩

/-- Strict improvement for every unbiased estimator that differs from `f ∘ T` on the support. -/
theorem lehmann_scheffe_pmf_lt {p : Θ → α → ℝ} (hp : ∀ θ x, 0 ≤ p θ x) {T : α → β}
    (hF : HasFactorization p T) (hC : IsCompletePMF p T) {τ : Θ → ℝ} {f : β → ℝ}
    (hfu : ∀ θ, wmean (p θ) (fun x => f (T x)) = τ θ) {δ : α → ℝ}
    (hδu : ∀ θ, wmean (p θ) δ = τ θ) (θ : Θ) {x₀ : α} (hx₀ : p θ x₀ ≠ 0)
    (hne : δ x₀ ≠ f (T x₀)) : wvar (p θ) (fun x => f (T x)) < wvar (p θ) δ := by
  obtain ⟨hle, -, hiff⟩ := lehmann_scheffe_pmf hp hF hC hfu hδu θ
  exact lt_of_le_of_ne hle fun h => hne (hiff.1 h x₀ hx₀)


end Discrete

/-! ### Concrete instantiations -/
section Concrete
open Polynomial

/-- Binomial completeness: a polynomial-in-`p` identity on `(0,1)` forces `f = 0`. -/
theorem binomial_complete {n : ℕ} (f : Fin (n + 1) → ℝ)
    (h : ∀ p : ℝ, 0 < p → p < 1 →
      ∑ k : Fin (n + 1), (n.choose k : ℝ) * p ^ (k : ℕ) * (1 - p) ^ (n - k) * f k = 0) :
    f = 0 := by
  let Q : ℝ[X] := ∑ k : Fin (n + 1), C ((n.choose k : ℝ) * f k) * X ^ (k : ℕ)
  have key : ∀ t : ℝ, 0 < t → Q.eval t = 0 := by
    intro t ht
    have h1 := h (t / (1 + t)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
    have e1 : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp; ring
    rw [e1] at h1
    have e2 : Q.eval t = (1 + t) ^ n * ∑ k : Fin (n + 1),
        (n.choose k : ℝ) * (t / (1 + t)) ^ (k : ℕ) * (1 / (1 + t)) ^ (n - k) * f k := by
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
      have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.2
      have e3 : (1 + t) ^ n = (1 + t) ^ (k : ℕ) * (1 + t) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hk]
      rw [e3, div_pow, div_pow, one_pow]; field_simp
    rw [e2, h1, mul_zero]
  have hQ : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q
    ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht => key t ht)
  funext k
  have hc : Q.coeff k = (n.choose k : ℝ) * f k := by
    simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [if_neg (fun e => hj (Fin.ext e).symm)])
      (fun hk => absurd (mem_univ k) hk), if_pos rfl]
  rw [hQ, coeff_zero] at hc
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.2
  have hpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  simp only [Pi.zero_apply]
  exact (mul_eq_zero.1 hc.symm).resolve_left hpos.ne'

variable {n : ℕ}

/-- Indicator of success. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- i.i.d. Bernoulli(p) sample pmf on `Fin n → Bool`. -/
def bernPMF (p : ℝ) (x : Fin n → Bool) : ℝ := ∏ i, if x i then p else 1 - p

/-- Number of successes `S(x)`. -/
def succCount (x : Fin n → Bool) : ℕ := #{i | x i = true}

theorem succCount_eq_sum (x : Fin n → Bool) :
    succCount x = ∑ i, if x i = true then 1 else 0 := card_filter _ _

theorem succCount_cast (x : Fin n → Bool) : (succCount x : ℝ) = ∑ i, ind (x i) := by
  rw [succCount_eq_sum]; push_cast; simp [ind]

theorem succCount_le (x : Fin n → Bool) : succCount x ≤ n := by
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- `S` as a statistic with values in `Fin (n+1)`. -/
def sstat (x : Fin n → Bool) : Fin (n + 1) := ⟨succCount x, Nat.lt_succ_of_le (succCount_le x)⟩

/-- Fisher-Neyman factorization of the Bernoulli sample: `p^S (1-p)^(n-S) · 1`. -/
theorem bernPMF_factor (p : ℝ) (x : Fin n → Bool) :
    bernPMF p x = p ^ succCount x * (1 - p) ^ (n - succCount x) * 1 := by
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = true)
  rw [card_univ, Fintype.card_fin] at hc
  have hc' : #{i | ¬ x i = true} = n - #{i | x i = true} := by omega
  unfold bernPMF succCount
  rw [prod_ite, prod_const, prod_const, mul_one, hc']

theorem bernPMF_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (x : Fin n → Bool) : 0 < bernPMF p x :=
  prod_pos fun i _ => by split_ifs <;> linarith

theorem bernPMF_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : Fin n → Bool) : 0 ≤ bernPMF p x :=
  prod_nonneg fun i _ => by split_ifs <;> linarith

/-- Expectation of a product of coordinate functions under the i.i.d. Bernoulli sample. -/
theorem bern_expect_prod (p : ℝ) (a : Fin n → Bool → ℝ) :
    ∑ x, bernPMF p x * ∏ i, a i (x i) = ∏ i, (p * a i true + (1 - p) * a i false) := by
  simp_rw [bernPMF, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if b then p else 1 - p) * a i b)]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]; simp

theorem bern_total (p : ℝ) : ∑ x : Fin n → Bool, bernPMF p x = 1 := by
  have := bern_expect_prod (n := n) p (fun _ _ => 1)
  simpa using this

theorem bern_mean_ind (p : ℝ) (i : Fin n) : ∑ x, bernPMF p x * ind (x i) = p := by
  have := bern_expect_prod p (fun k b => if k = i then ind b else 1)
  simp only [Fintype.prod_ite_eq'] at this
  rw [this]
  have e : ∀ k : Fin n, p * (if k = i then ind true else 1) + (1 - p) * (if k = i then ind false else 1)
      = if k = i then p else 1 := fun k => by split_ifs <;> simp [ind]
  simp_rw [e]; simp

theorem bern_mean_ind2 (p : ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∑ x, bernPMF p x * (ind (x i) * ind (x j)) = p ^ 2 := by
  have := bern_expect_prod p (fun k b => (if k = i then ind b else 1) * (if k = j then ind b else 1))
  simp only [prod_mul_distrib, Fintype.prod_ite_eq'] at this
  rw [this]
  have e : ∀ k : Fin n, p * ((if k = i then ind true else 1) * (if k = j then ind true else 1)) +
      (1 - p) * ((if k = i then ind false else 1) * (if k = j then ind false else 1))
      = (if k = i then p else 1) * (if k = j then p else 1) := fun k => by
    by_cases hi : k = i
    · subst hi; simp [ind, hij]
    · by_cases hj : k = j
      · subst hj; simp [ind, hi]
      · simp [hi, hj]
  simp_rw [e, prod_mul_distrib]; simp; ring

theorem bern_mean_sq_ind (p : ℝ) (i : Fin n) : ∑ x, bernPMF p x * (ind (x i) * ind (x i)) = p := by
  refine (sum_congr rfl fun x _ => ?_).trans (bern_mean_ind p i)
  unfold ind; split_ifs <;> simp

theorem wvar_eq {α : Type*} [Fintype α] {w f : α → ℝ} (hw : ∑ x, w x = 1) :
    wvar w f = wmean w (fun x => f x ^ 2) - wmean w f ^ 2 := by
  unfold wvar wmean
  have e : ∀ x, w x * (f x - ∑ y, w y * f y) ^ 2 =
      w x * f x ^ 2 - 2 * (∑ y, w y * f y) * (w x * f x) + (∑ y, w y * f y) ^ 2 * w x :=
    fun x => by ring
  simp_rw [e]; rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hw]; ring

/-- Mean of the sample proportion. -/
theorem bern_mean_prop [NeZero n] (p : ℝ) :
    wmean (bernPMF p) (fun x : Fin n → Bool => (succCount x : ℝ) / n) = p := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  unfold wmean
  simp_rw [succCount_cast, mul_div_assoc', mul_sum, ← sum_div]
  rw [sum_comm]; simp_rw [bern_mean_ind]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- Second moment of `S`: `E S² = n p + n (n-1) p²`. -/
theorem bern_second_moment (p : ℝ) :
    ∑ x : Fin n → Bool, bernPMF p x * (succCount x : ℝ) ^ 2 = n * p + n * (n - 1) * p ^ 2 := by
  have inner : ∀ i : Fin n, ∑ j : Fin n, ∑ x : Fin n → Bool, bernPMF p x * (ind (x i) * ind (x j)) =
      n * p ^ 2 + (p - p ^ 2) := by
    intro i
    have e : ∀ j : Fin n, ∑ x : Fin n → Bool, bernPMF p x * (ind (x i) * ind (x j)) = p ^ 2 + if j = i then p - p ^ 2 else 0 :=
      fun j => by
        by_cases hj : j = i
        · subst hj; rw [bern_mean_sq_ind]; simp
        · rw [bern_mean_ind2 p (Ne.symm hj), if_neg hj, add_zero]
    simp_rw [e]; rw [sum_add_distrib]; simp
  calc ∑ x : Fin n → Bool, bernPMF p x * (succCount x : ℝ) ^ 2
      = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin n → Bool, bernPMF p x * (ind (x i) * ind (x j)) := by
        simp_rw [succCount_cast, sq, sum_mul_sum, mul_sum]
        rw [sum_comm]; refine sum_congr rfl fun i _ => ?_; rw [sum_comm]
    _ = n * p + n * (n - 1) * p ^ 2 := by
        simp_rw [inner]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Variance of the sample proportion: `p (1-p) / n`. -/
theorem bern_var_prop [NeZero n] (p : ℝ) :
    wvar (bernPMF p) (fun x : Fin n → Bool => (succCount x : ℝ) / n) = p * (1 - p) / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [wvar_eq (bern_total p), bern_mean_prop]
  unfold wmean
  simp_rw [div_pow, mul_div_assoc', ← sum_div, bern_second_moment]
  field_simp; ring

/-- Variance of a single observation: `p (1-p)`. -/
theorem bern_var_single (p : ℝ) (i : Fin n) :
    wvar (bernPMF p) (fun x => ind (x i)) = p * (1 - p) := by
  rw [wvar_eq (bern_total p)]
  unfold wmean
  rw [bern_mean_ind]; simp_rw [sq]; rw [bern_mean_sq_ind]; ring

/-- Exact variance gap between the single observation `x 0` and the mean `S/n`. -/
theorem bern_var_gap [NeZero n] (p : ℝ) :
    wvar (bernPMF p) (fun x : Fin n → Bool => ind (x 0)) -
      wvar (bernPMF p) (fun x : Fin n → Bool => (succCount x : ℝ) / n) =
      p * (1 - p) * (1 - 1 / n) := by
  rw [bern_var_single, bern_var_prop]; ring

/-- Parameter space `(0,1)`. -/
abbrev BernParam := {p : ℝ // 0 < p ∧ p < 1}

/-- The i.i.d. Bernoulli family indexed by `(0,1)`. -/
def bernFam (n : ℕ) (θ : BernParam) : (Fin n → Bool) → ℝ := bernPMF θ.1

theorem bernFam_nonneg (θ : BernParam) (x : Fin n → Bool) : 0 ≤ bernFam n θ x :=
  bernPMF_nonneg θ.2.1.le θ.2.2.le x

/-- `S` is sufficient (factorization with `h = 1`). -/
theorem bern_hasFactorization : HasFactorization (bernFam n) sstat :=
  ⟨fun θ t => θ.1 ^ (t : ℕ) * (1 - θ.1) ^ (n - t), fun _ => 1,
    fun θ t => mul_nonneg (pow_nonneg θ.2.1.le _) (pow_nonneg (by linarith [θ.2.2]) _),
    fun _ => zero_le_one, fun θ x => bernPMF_factor θ.1 x⟩

theorem bern_sufficient : IsSufficientPMF (bernFam n) sstat :=
  factorization_sufficient bern_hasFactorization

theorem card_sstat (k : Fin (n + 1)) :
    #{x : Fin n → Bool | sstat x = k} = n.choose k := by
  have e : #(powersetCard k (univ : Finset (Fin n))) = n.choose k := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← e]
  refine card_nbij' (fun x => univ.filter fun i => x i = true) (fun s i => decide (i ∈ s))
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, sstat, Fin.ext_iff] at hx
    simpa [mem_powersetCard, succCount] using hx
  · intro s hs
    simp only [mem_coe, mem_powersetCard, subset_univ, true_and] at hs
    simpa [sstat, Fin.ext_iff, succCount] using hs
  · intro x _; funext i; simp
  · intro s _; ext i; simp

theorem bern_sum_stat (p : ℝ) (F : Fin (n + 1) → ℝ) :
    ∑ x, bernPMF p x * F (sstat x) =
      ∑ k : Fin (n + 1), (n.choose k : ℝ) * p ^ (k : ℕ) * (1 - p) ^ (n - k) * F k := by
  rw [← sum_fiberwise univ sstat]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl (g := fun _ => p ^ (k : ℕ) * (1 - p) ^ (n - k) * F k) (fun x hx => by
    rw [bernPMF_factor, mul_one, ← (mem_filter.1 hx).2]; rfl)]
  rw [sum_const, nsmul_eq_mul, card_sstat]; ring

/-- `S` is complete for the Bernoulli family on `(0,1)`. -/
theorem bern_complete : IsCompletePMF (bernFam n) sstat := by
  intro f hf θ x _
  have h0 := binomial_complete f fun p hp0 hp1 => by
    rw [← bern_sum_stat]; exact hf ⟨p, hp0, hp1⟩
  rw [h0]; rfl

/-- **Bernoulli UMVUE** (Lehmann-Scheffé): `S/n` has the smallest variance among all unbiased
estimators of `p`, and every other unbiased estimator is strictly worse. -/
theorem bern_umvue [NeZero n] {δ : (Fin n → Bool) → ℝ}
    (hδu : ∀ θ : BernParam, wmean (bernPMF θ.1) δ = θ.1) (θ : BernParam) :
    wvar (bernPMF θ.1) (fun x : Fin n → Bool => (succCount x : ℝ) / n) ≤ wvar (bernPMF θ.1) δ ∧
      (wvar (bernPMF θ.1) (fun x : Fin n → Bool => (succCount x : ℝ) / n) = wvar (bernPMF θ.1) δ ↔
        δ = fun x : Fin n → Bool => (succCount x : ℝ) / n) := by
  have hfu : ∀ θ : BernParam, wmean (bernFam n θ) (fun x => ((sstat x : ℕ) : ℝ) / n) = θ.1 :=
    fun θ => bern_mean_prop θ.1
  obtain ⟨hle, -, hiff⟩ := lehmann_scheffe_pmf (f := fun k : Fin (n + 1) => ((k : ℕ) : ℝ) / n)
    bernFam_nonneg bern_hasFactorization bern_complete hfu hδu θ
  refine ⟨hle, ?_⟩
  refine hiff.trans ⟨fun H => funext fun x => H x (bernPMF_pos θ.2.1 θ.2.2 x).ne', ?_⟩
  intro H x _; rw [H]; rfl

/-- The single-observation estimator `x 0` is unbiased but strictly worse than `S/n` (`n ≥ 2`),
with exact gap `p (1-p) (1 - 1/n)`. -/
theorem bern_mean_beats_single {n : ℕ} [NeZero n] (hn : 2 ≤ n) (θ : BernParam) :
    wmean (bernPMF θ.1) (fun x : Fin n → Bool => ind (x 0)) = θ.1 ∧
      wvar (bernPMF θ.1) (fun x : Fin n → Bool => (succCount x : ℝ) / n) <
        wvar (bernPMF θ.1) (fun x : Fin n → Bool => ind (x 0)) := by
  refine ⟨bern_mean_ind θ.1 0, ?_⟩
  have g := bern_var_gap (n := n) θ.1
  have h1 : (0 : ℝ) < 1 - 1 / n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have := mul_pos (mul_pos θ.2.1 (sub_pos.2 θ.2.2)) h1
  linarith

/-- The first coordinate is NOT a sufficient statistic for two Bernoulli draws. -/
theorem first_not_factorization :
    ¬ HasFactorization (bernFam 2) (fun x : Fin 2 → Bool => x 0) := by
  rintro ⟨g, h, -, -, hgh⟩
  have hA := hgh ⟨1 / 2, by norm_num, by norm_num⟩ ![false, true]
  have hB := hgh ⟨1 / 2, by norm_num, by norm_num⟩ ![false, false]
  have hC := hgh ⟨1 / 3, by norm_num, by norm_num⟩ ![false, true]
  have hD := hgh ⟨1 / 3, by norm_num, by norm_num⟩ ![false, false]
  simp only [bernFam, bernPMF, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.false_eq_true, if_false, if_true] at hA hB hC hD
  set a := g ⟨1 / 2, by norm_num, by norm_num⟩ false
  set b := g ⟨1 / 3, by norm_num, by norm_num⟩ false
  have ha : a ≠ 0 := fun h0 => by rw [h0, zero_mul] at hA; norm_num at hA
  have he : h ![false, true] = h ![false, false] :=
    mul_left_cancel₀ ha (by rw [← hA, ← hB]; norm_num)
  rw [he] at hC; rw [← hC] at hD; norm_num at hD

/-- Poisson sample factorization:
`∏ e^{-λ} λ^{x_i}/x_i! = (e^{-nλ} λ^{Σ x_i}) · ∏ 1/x_i!`. -/
theorem poisson_factor (lam : ℝ) (x : Fin n → ℕ) :
    ∏ i, (Real.exp (-lam) * lam ^ (x i) / (x i).factorial) =
      (Real.exp (-(n * lam)) * lam ^ (∑ i, x i)) * ∏ i, (1 / ((x i).factorial : ℝ)) := by
  simp_rw [div_eq_mul_one_div (Real.exp _ * _)]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_pow_eq_pow_sum, ← Real.exp_nat_mul, mul_neg]

end Concrete

end StatKit.Sufficiency
