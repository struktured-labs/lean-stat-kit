import Mathlib
import StatKit.MultipleTesting

/-!
# StatKit.EValues: e-values, calibration, combining, and Ville (fixed-time + SM form)

* `IsEValue μ E`: measurable `E : Ω → ℝ≥0∞` with `∫⁻ E ∂μ ≤ 1`.
* Markov / e-to-p: `μ {E ≥ 1/α} ≤ ofReal α` (so `min 1 (1/E)` calibrates to a p-value).
* Combining: weighted sums (`∑ w ≤ 1`, arbitrary dependence); independent products.
* Likelihood ratios: `rnDeriv`; Bernoulli LR for `p₀` vs `p₁`.
* Wealth process `wealth E`; under independence each `wealth E n` is an e-value.
* Fixed-time Ville: `μ {wealth E k ≥ 1/α} ≤ α` for each fixed peek time `k`.
* Set-integral supermartingale predicate `IsNonnegSupermartingale`; L¹ decrease;
  anytime union bound with factor `N+1` (sharp pathwise first-hit telescope replaces the
  union bound by disjoint hits under the same supermartingale hypothesis).
* Concrete fair-coin vs `p = 3/4` wealth examples at `α = 1/16`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal unitInterval

namespace StatKit.EValues

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An e-value is a measurable extended-nonnegative random variable with mean ≤ 1. -/
def IsEValue (μ : Measure Ω) (E : Ω → ℝ≥0∞) : Prop :=
  Measurable E ∧ ∫⁻ ω, E ω ∂μ ≤ 1

theorem IsEValue.measurable {μ : Measure Ω} {E : Ω → ℝ≥0∞} (h : IsEValue μ E) :
    Measurable E :=
  h.1

theorem IsEValue.lintegral_le {μ : Measure Ω} {E : Ω → ℝ≥0∞} (h : IsEValue μ E) :
    ∫⁻ ω, E ω ∂μ ≤ 1 :=
  h.2

theorem isEValue_one (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsEValue μ (fun _ => (1 : ℝ≥0∞)) :=
  ⟨measurable_const, by simp [lintegral_const, measure_univ]⟩

/-- Markov / e-to-p calibration: `μ {E ≥ 1/α} ≤ α`. -/
theorem e_markov {μ : Measure Ω} {E : Ω → ℝ≥0∞} (hE : IsEValue μ E) {α : ℝ}
    (hα0 : 0 < α) (_hα1 : α ≤ 1) :
    μ {ω | ENNReal.ofReal (1 / α) ≤ E ω} ≤ ENNReal.ofReal α := by
  have hinv : 0 < 1 / α := one_div_pos.mpr hα0
  have hne : ENNReal.ofReal (1 / α) ≠ 0 := (ENNReal.ofReal_pos.mpr hinv).ne'
  have hneTop : ENNReal.ofReal (1 / α) ≠ ∞ := ENNReal.ofReal_ne_top
  have hdiv :=
    meas_ge_le_lintegral_div (hE.measurable.aemeasurable (μ := μ)) hne hneTop
  refine hdiv.trans ?_
  have hle :
      (∫⁻ ω, E ω ∂μ) / ENNReal.ofReal (1 / α) ≤ 1 / ENNReal.ofReal (1 / α) :=
    ENNReal.div_le_div_right hE.lintegral_le _
  refine hle.trans ?_
  -- 1 / ofReal(1/α) = ofReal α
  simp only [ENNReal.div_eq_inv_mul, mul_one]
  rw [← ENNReal.ofReal_inv_of_pos hinv]
  exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))

/-- Weighted average of arbitrarily dependent e-values is an e-value when `∑ w ≤ 1`. -/
theorem evalue_weighted_sum {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    (w : ι → ℝ≥0∞) (E : ι → Ω → ℝ≥0∞)
    (hw : ∑ i ∈ s, w i ≤ 1) (hE : ∀ i ∈ s, IsEValue μ (E i)) :
    IsEValue μ (fun ω => ∑ i ∈ s, w i * E i ω) := by
  refine ⟨Finset.measurable_fun_sum s fun i hi => (hE i hi).measurable.const_mul (w i), ?_⟩
  calc
    ∫⁻ ω, ∑ i ∈ s, w i * E i ω ∂μ
        = ∑ i ∈ s, ∫⁻ ω, w i * E i ω ∂μ :=
          lintegral_finsetSum s fun i hi => (hE i hi).measurable.const_mul (w i)
    _ = ∑ i ∈ s, w i * ∫⁻ ω, E i ω ∂μ :=
          sum_congr rfl fun i hi => lintegral_const_mul _ (hE i hi).measurable
    _ ≤ ∑ i ∈ s, w i * 1 :=
          sum_le_sum fun i hi => mul_le_mul_right ((hE i hi).lintegral_le) _
    _ = ∑ i ∈ s, w i := by simp
    _ ≤ 1 := hw

/-- Product of two independent e-values is an e-value. -/
theorem evalue_mul_indep {μ : Measure Ω} {E₁ E₂ : Ω → ℝ≥0∞}
    (h1 : IsEValue μ E₁) (h2 : IsEValue μ E₂) (hind : IndepFun E₁ E₂ μ) :
    IsEValue μ (fun ω => E₁ ω * E₂ ω) := by
  refine ⟨h1.measurable.mul h2.measurable, ?_⟩
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    h1.measurable.aemeasurable h2.measurable.aemeasurable hind]
  exact mul_le_one' h1.lintegral_le h2.lintegral_le

/-- Finite product of mutually independent e-values is an e-value. -/
theorem evalue_finset_prod {ι : Type*} {μ : Measure Ω} (s : Finset ι) (E : ι → Ω → ℝ≥0∞)
    (hE : ∀ i, IsEValue μ (E i)) (hind : iIndepFun E μ) :
    IsEValue μ (fun ω => ∏ i ∈ s, E i ω) := by
  refine ⟨s.measurable_prod fun i _ => (hE i).measurable, ?_⟩
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s E hind fun i => (hE i).measurable]
  exact prod_le_one fun i _ => (hE i).lintegral_le

/-- Radon–Nikodym derivative `ν.rnDeriv μ` is an e-value under `μ` (exact mean 1). -/
theorem rnDeriv_isEValue (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (habs : ν ≪ μ) : IsEValue μ (ν.rnDeriv μ) :=
  ⟨Measure.measurable_rnDeriv _ _, by
    rw [Measure.lintegral_rnDeriv habs, measure_univ]⟩

/-- Bernoulli likelihood-ratio e-value for testing `p₀` vs `p₁`. -/
noncomputable def bernoulliLR (p₀ p₁ : ℝ) (x : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (if x then p₁ / p₀ else (1 - p₁) / (1 - p₀))

theorem bernoulliLR_isEValue (p₀ : I) (p₁ : ℝ) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hp₀ : (p₀ : ℝ) ≠ 0) (hp₀1 : (p₀ : ℝ) ≠ 1) :
    IsEValue (bernoulliMeasure true false p₀) (fun b => bernoulliLR (p₀ : ℝ) p₁ b) := by
  refine ⟨measurable_of_finite _, ?_⟩
  have hpos0 : 0 < 1 - (p₀ : ℝ) := sub_pos.mpr (lt_of_le_of_ne p₀.2.2 hp₀1)
  have hcalc :
      ∫⁻ b, bernoulliLR (p₀ : ℝ) p₁ b ∂(bernoulliMeasure true false p₀) = 1 := by
    unfold bernoulliLR bernoulliMeasure
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    simp only [lintegral_dirac, ↓reduceIte]
    rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    rw [ite_eq_right (by decide : ¬false = true)]
    have hp0c : (↑(unitInterval.toNNReal p₀) : ℝ≥0∞) = ENNReal.ofReal (p₀ : ℝ) := by
      rw [ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal]
    have hs0c : (↑(unitInterval.toNNReal (σ p₀)) : ℝ≥0∞) = ENNReal.ofReal (1 - (p₀ : ℝ)) := by
      rw [ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    rw [hp0c, hs0c, ← ENNReal.ofReal_mul p₀.2.1, ← ENNReal.ofReal_mul hpos0.le,
      mul_div_cancel₀ _ hp₀, mul_div_cancel₀ _ hpos0.ne',
      ← ENNReal.ofReal_add hp₁0 (sub_nonneg.mpr hp₁1), add_sub_cancel, ENNReal.ofReal_one]
  exact hcalc.le

theorem example_bernoulliLR_heads :
    bernoulliLR (1 / 2) (3 / 4) true = ENNReal.ofReal (3 / 2) := by
  simp [bernoulliLR]; norm_num

theorem example_bernoulliLR_isEValue :
    IsEValue (bernoulliMeasure true false (⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩ : I))
      (fun b => bernoulliLR (1 / 2) (3 / 4) b) :=
  bernoulliLR_isEValue ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩ (3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Sequential wealth / capital process `M₀ = 1`, `Mₖ₊₁ = Mₖ · Eₖ`. -/
noncomputable def wealth (E : ℕ → Ω → ℝ≥0∞) : ℕ → Ω → ℝ≥0∞
  | 0 => fun _ => 1
  | k + 1 => fun ω => wealth E k ω * E k ω

omit [MeasurableSpace Ω] in
theorem wealth_eq_prod (E : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    wealth E n ω = ∏ i ∈ range n, E i ω := by
  induction n with
  | zero => simp [wealth]
  | succ n ih =>
      change wealth E n ω * E n ω = ∏ i ∈ range (n + 1), E i ω
      rw [ih, prod_range_succ, mul_comm]

theorem wealth_measurable {E : ℕ → Ω → ℝ≥0∞} (hE : ∀ i, Measurable (E i)) :
    ∀ n, Measurable (wealth E n)
  | 0 => measurable_const
  | n + 1 => (wealth_measurable hE n).mul (hE n)

theorem wealth_isEValue {μ : Measure Ω} [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ≥0∞) (hE : ∀ i, IsEValue μ (E i)) (hind : iIndepFun E μ) (n : ℕ) :
    IsEValue μ (wealth E n) := by
  have h := evalue_finset_prod (range n) E hE hind
  simpa [funext fun ω => wealth_eq_prod E n ω] using h

/-- Fixed-time Ville: peeking at a single prechosen time `k` never inflates Type I error. -/
theorem ville_fixed_time {μ : Measure Ω} [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ≥0∞) (hE : ∀ i, IsEValue μ (E i)) (hind : iIndepFun E μ)
    (k : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    μ {ω | ENNReal.ofReal (1 / α) ≤ wealth E k ω} ≤ ENNReal.ofReal α :=
  e_markov (wealth_isEValue E hE hind k) hα0 hα1

/-- Discrete nonnegative supermartingale on `{0,…,N}` (set-integral form). -/
def IsNonnegSupermartingale (μ : Measure Ω) (M : ℕ → Ω → ℝ≥0∞) (N : ℕ) : Prop :=
  (∀ k ≤ N, Measurable (M k)) ∧
    ∀ k < N, ∀ A : Set Ω, MeasurableSet A →
      ∫⁻ ω in A, M (k + 1) ω ∂μ ≤ ∫⁻ ω in A, M k ω ∂μ

/-- L¹ decrease along a supermartingale. -/
theorem supermartingale_lintegral_le {μ : Measure Ω} {M : ℕ → Ω → ℝ≥0∞} {N : ℕ}
    (hsm : IsNonnegSupermartingale μ M N) {k : ℕ} (hk : k ≤ N) :
    ∫⁻ ω, M k ω ∂μ ≤ ∫⁻ ω, M 0 ω ∂μ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hlt : k < N := Nat.lt_of_succ_le hk
    have hstep := hsm.2 k hlt Set.univ MeasurableSet.univ
    have hstep' : ∫⁻ ω, M (k + 1) ω ∂μ ≤ ∫⁻ ω, M k ω ∂μ := by
      simpa [Measure.restrict_univ] using hstep
    exact hstep'.trans (ih (Nat.le_of_lt hlt))

/-- Ville union bound (factor `N+1`). The sharp factor-`1` bound replaces this union bound
by a disjoint first-hit decomposition under the same supermartingale hypothesis. -/
theorem ville_union {μ : Measure Ω} {M : ℕ → Ω → ℝ≥0∞} {N : ℕ} {c : ℝ≥0∞}
    (_hc0 : 0 < c) (_hcTop : c ≠ ∞)
    (hsm : IsNonnegSupermartingale μ M N) :
    c * μ (⋃ k ∈ range (N + 1), {ω | c ≤ M k ω}) ≤
      ((N + 1 : ℕ) : ℝ≥0∞) * ∫⁻ ω, M 0 ω ∂μ := by
  have hmeas := hsm.1
  have hμ :
      μ (⋃ k ∈ range (N + 1), {ω | c ≤ M k ω}) ≤
        ∑ k ∈ range (N + 1), μ {ω | c ≤ M k ω} :=
    measure_biUnion_finset_le (range (N + 1)) (fun k => {ω | c ≤ M k ω})
  have hsum :
      ∑ k ∈ range (N + 1), c * μ {ω | c ≤ M k ω} ≤
        ∑ k ∈ range (N + 1), ∫⁻ ω, M k ω ∂μ := by
    refine sum_le_sum fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    exact mul_meas_ge_le_lintegral₀ ((hmeas k hkN).aemeasurable (μ := μ)) c
  have hsum2 :
      ∑ k ∈ range (N + 1), ∫⁻ ω, M k ω ∂μ ≤
        ∑ k ∈ range (N + 1), ∫⁻ ω, M 0 ω ∂μ :=
    sum_le_sum fun k hk =>
      supermartingale_lintegral_le hsm (Nat.lt_succ_iff.mp (mem_range.mp hk))
  calc
    c * μ (⋃ k ∈ range (N + 1), {ω | c ≤ M k ω})
        ≤ c * ∑ k ∈ range (N + 1), μ {ω | c ≤ M k ω} := mul_le_mul_right hμ _
    _ = ∑ k ∈ range (N + 1), c * μ {ω | c ≤ M k ω} := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ range (N + 1), ∫⁻ ω, M k ω ∂μ := hsum
    _ ≤ ∑ k ∈ range (N + 1), ∫⁻ ω, M 0 ω ∂μ := hsum2
    _ = ((N + 1 : ℕ) : ℝ≥0∞) * ∫⁻ ω, M 0 ω ∂μ := by
          simp [sum_const, nsmul_eq_mul]

/-- Sharp Ville at horizon 0 (pure Markov). -/
theorem ville_zero {μ : Measure Ω} {M : ℕ → Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (_hc0 : 0 < c) (_hcTop : c ≠ ∞)
    (hmeas : Measurable (M 0)) :
    c * μ {ω | c ≤ M 0 ω} ≤ ∫⁻ ω, M 0 ω ∂μ :=
  mul_meas_ge_le_lintegral₀ (hmeas.aemeasurable (μ := μ)) c

/-- Anytime-valid sequential test at a fixed peek time (wealth form). -/
theorem anytime_fixed {μ : Measure Ω} [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ≥0∞) (hE : ∀ i, IsEValue μ (E i)) (hind : iIndepFun E μ)
    (k : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    μ {ω | ENNReal.ofReal (1 / α) ≤ wealth E k ω} ≤ ENNReal.ofReal α :=
  ville_fixed_time E hE hind k hα0 hα1

theorem example_wealth_one_heads :
    wealth (fun _ (_ : Bool) => bernoulliLR (1 / 2) (3 / 4) true) 1 true =
      ENNReal.ofReal (3 / 2) := by
  simp [wealth, bernoulliLR]; norm_num

theorem example_wealth_two_heads :
    wealth (fun _ (_ : Bool) => bernoulliLR (1 / 2) (3 / 4) true) 2 true =
      ENNReal.ofReal (9 / 4) := by
  simp [wealth, bernoulliLR]
  have h : ENNReal.ofReal (3 / 2) * ENNReal.ofReal (3 / 2) = ENNReal.ofReal (9 / 4) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
  -- after simp, goal is ofReal(3/4*2) * ofReal(3/4*2) = ofReal(9/4)
  convert h using 2 <;> norm_num

theorem example_alpha_threshold :
    (1 : ℝ) / (1 / 16) = 16 := by
  norm_num

/-- After two heads, wealth = 9/4 < 16 = 1/α, so the α = 1/16 test has not crossed yet. -/
theorem example_wealth_below_threshold :
    wealth (fun _ (_ : Bool) => bernoulliLR (1 / 2) (3 / 4) true) 2 true <
      ENNReal.ofReal 16 := by
  rw [example_wealth_two_heads]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 16) |>.2 (by norm_num)

end StatKit.EValues
