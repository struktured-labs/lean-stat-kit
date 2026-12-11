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
* **Sharp factor-1 finite-horizon Ville** for adapted supermartingales
  (`IsAdaptedSupermartingale`): disjoint first-hit telescope
  `∑_{k≤N} ∫_{firstHit k} M k + ∫_{notHitUpTo N} M N ≤ ∫ M 0`, hence
  `c · μ(∃ k ≤ N, M k ≥ c) ≤ ∫ M 0` and the anytime-valid test `μ(∃ k ≤ N, M k ≥ 1/α) ≤ α`.
* Wealth of mutually independent e-values is an adapted supermartingale for its natural
  filtration, so `μ(∃ k ≤ N, wealth E k ≥ 1/α) ≤ α` with no `N + 1` loss.
* Exact e-to-p bridge `eToP` (valid p-value) with Bonferroni / Holm FWER control under
  arbitrary dependence via `StatKit.MultipleTesting`.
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


/-! ## Sharp factor-1 finite-horizon Ville inequality (first-hit telescope) -/

section SharpVille

omit [MeasurableSpace Ω] in
/-- Times-`k` hitting set `{c ≤ M k}`. -/
def hitSet (M : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0∞) (k : ℕ) : Set Ω := {ω | c ≤ M k ω}

omit [MeasurableSpace Ω] in
/-- First hit at time `k`: hit at `k`, not at any earlier time. -/
def firstHit (M : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0∞) (k : ℕ) : Set Ω :=
  hitSet M c k \ ⋃ j < k, hitSet M c j

omit [MeasurableSpace Ω] in
/-- Not hit at any time `≤ k`. -/
def notHitUpTo (M : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0∞) (k : ℕ) : Set Ω :=
  (⋃ j ≤ k, hitSet M c j)ᶜ

omit [MeasurableSpace Ω] in
theorem firstHit_zero (M : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0∞) : firstHit M c 0 = hitSet M c 0 := by
  ext ω; simp [firstHit]

omit [MeasurableSpace Ω] in
theorem notHitUpTo_zero (M : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0∞) :
    notHitUpTo M c 0 = (hitSet M c 0)ᶜ := by
  ext ω; simp [notHitUpTo]

omit [MeasurableSpace Ω] in
theorem firstHit_succ (M : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0∞) (N : ℕ) :
    firstHit M c (N + 1) = notHitUpTo M c N ∩ hitSet M c (N + 1) := by
  ext ω
  simp only [firstHit, notHitUpTo, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff,
    Set.mem_iUnion, exists_prop, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun j hj => h2 j (by omega), h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨h1, fun j hj => h2 j (by omega)⟩

omit [MeasurableSpace Ω] in
theorem notHitUpTo_succ (M : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0∞) (N : ℕ) :
    notHitUpTo M c (N + 1) = notHitUpTo M c N \ hitSet M c (N + 1) := by
  ext ω
  simp only [notHitUpTo, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_iUnion, exists_prop,
    not_exists, not_and]
  constructor
  · intro h; exact ⟨fun j hj => h j (by omega), h (N + 1) le_rfl⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_or_ge j (N + 1) with hlt | hge
    · exact h1 j (by omega)
    · have hj' : j = N + 1 := by omega
      subst hj'; exact h2

omit [MeasurableSpace Ω] in
/-- Every path that hits by time `N` has a (unique) first hit at some `k ≤ N`. -/
theorem iUnion_hitSet_subset_firstHit (M : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0∞) (N : ℕ) :
    (⋃ k ≤ N, hitSet M c k) ⊆ ⋃ k ∈ range (N + 1), firstHit M c k := by
  classical
  intro ω hω
  simp only [Set.mem_iUnion, exists_prop] at hω
  obtain ⟨k, hk, hωk⟩ := hω
  have hex : ∃ j, ω ∈ hitSet M c j := ⟨k, hωk⟩
  have hjk : Nat.find hex ≤ k := Nat.find_min' hex hωk
  simp only [Set.mem_iUnion, exists_prop, mem_range]
  refine ⟨Nat.find hex, by omega, ?_⟩
  simp only [firstHit, Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]
  exact ⟨Nat.find_spec hex, fun j hj hωj => Nat.find_min hex hj hωj⟩

omit [MeasurableSpace Ω] in
theorem firstHit_pairwiseDisjoint (M : ℕ → Ω → ℝ≥0∞) (c : ℝ≥0∞) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (firstHit M c j) (firstHit M c k) := by
  rw [Set.disjoint_left]
  intro ω hj hk
  rcases Nat.lt_or_gt_of_ne hjk with h | h
  · exact hk.2 (Set.mem_biUnion h hj.1)
  · exact hj.2 (Set.mem_biUnion h hk.1)

/-- Adapted nonnegative supermartingale w.r.t. a filtration `ℱ` (set-integral form). -/
structure IsAdaptedSupermartingale (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω)
    (M : ℕ → Ω → ℝ≥0∞) : Prop where
  le : ∀ k, ℱ k ≤ ‹MeasurableSpace Ω›
  mono : Monotone ℱ
  adapted : ∀ k, Measurable[ℱ k] (M k)
  step : ∀ k (B : Set Ω), MeasurableSet[ℱ k] B →
    ∫⁻ ω in B, M (k + 1) ω ∂μ ≤ ∫⁻ ω in B, M k ω ∂μ

namespace IsAdaptedSupermartingale

variable {μ : Measure Ω} {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → ℝ≥0∞}

theorem measurable (h : IsAdaptedSupermartingale μ ℱ M) (k : ℕ) : Measurable (M k) :=
  (h.adapted k).mono (h.le k) le_rfl

theorem hitSet_measurableSet_filtration (h : IsAdaptedSupermartingale μ ℱ M) (c : ℝ≥0∞)
    {j k : ℕ} (hjk : j ≤ k) : MeasurableSet[ℱ k] (hitSet M c j) :=
  h.mono hjk _ (h.adapted j measurableSet_Ici)

theorem notHitUpTo_measurableSet_filtration (h : IsAdaptedSupermartingale μ ℱ M) (c : ℝ≥0∞)
    (k : ℕ) : MeasurableSet[ℱ k] (notHitUpTo M c k) := by
  unfold notHitUpTo
  exact (MeasurableSet.iUnion fun (j : ℕ) => MeasurableSet.iUnion fun (hj : j ≤ k) =>
    h.hitSet_measurableSet_filtration c hj).compl

theorem hitSet_measurableSet (h : IsAdaptedSupermartingale μ ℱ M) (c : ℝ≥0∞) (k : ℕ) :
    MeasurableSet (hitSet M c k) :=
  h.le k _ (h.hitSet_measurableSet_filtration c le_rfl)

/-- First-hit telescope: for every horizon `N`,
`∑_{k≤N} ∫_{firstHit k} M k + ∫_{notHitUpTo N} M N ≤ ∫ M 0`. -/
theorem telescope (h : IsAdaptedSupermartingale μ ℱ M) (c : ℝ≥0∞) (N : ℕ) :
    ∑ k ∈ range (N + 1), ∫⁻ ω in firstHit M c k, M k ω ∂μ +
        ∫⁻ ω in notHitUpTo M c N, M N ω ∂μ ≤ ∫⁻ ω, M 0 ω ∂μ := by
  induction N with
  | zero =>
    rw [sum_range_one, firstHit_zero, notHitUpTo_zero,
      lintegral_add_compl _ (h.hitSet_measurableSet c 0)]
  | succ N ih =>
    have hsplit :
        ∫⁻ ω in firstHit M c (N + 1), M (N + 1) ω ∂μ +
            ∫⁻ ω in notHitUpTo M c (N + 1), M (N + 1) ω ∂μ =
          ∫⁻ ω in notHitUpTo M c N, M (N + 1) ω ∂μ := by
      rw [firstHit_succ, notHitUpTo_succ]
      exact lintegral_inter_add_sdiff _ _ (h.hitSet_measurableSet c (N + 1))
    have hstep := h.step N _ (h.notHitUpTo_measurableSet_filtration c N)
    calc
      ∑ k ∈ range (N + 1 + 1), ∫⁻ ω in firstHit M c k, M k ω ∂μ +
            ∫⁻ ω in notHitUpTo M c (N + 1), M (N + 1) ω ∂μ
          = ∑ k ∈ range (N + 1), ∫⁻ ω in firstHit M c k, M k ω ∂μ +
              ∫⁻ ω in notHitUpTo M c N, M (N + 1) ω ∂μ := by
            rw [sum_range_succ, add_assoc, hsplit]
      _ ≤ ∑ k ∈ range (N + 1), ∫⁻ ω in firstHit M c k, M k ω ∂μ +
              ∫⁻ ω in notHitUpTo M c N, M N ω ∂μ := by gcongr
      _ ≤ ∫⁻ ω, M 0 ω ∂μ := ih

/-- **Sharp (factor-1) finite-horizon Ville inequality**:
`c · μ(∃ k ≤ N, M k ≥ c) ≤ ∫ M 0`. No `N + 1` union-bound loss. -/
theorem ville_sharp (h : IsAdaptedSupermartingale μ ℱ M) (c : ℝ≥0∞) (N : ℕ) :
    c * μ (⋃ k ≤ N, {ω | c ≤ M k ω}) ≤ ∫⁻ ω, M 0 ω ∂μ := by
  have hfirst : ∀ k, c * μ (firstHit M c k) ≤ ∫⁻ ω in firstHit M c k, M k ω ∂μ := by
    intro k
    rw [← setLIntegral_const]
    exact setLIntegral_mono (h.measurable k) fun ω hω => hω.1
  calc
    c * μ (⋃ k ≤ N, {ω | c ≤ M k ω})
        = c * μ (⋃ k ≤ N, hitSet M c k) := rfl
    _ ≤ c * μ (⋃ k ∈ range (N + 1), firstHit M c k) :=
          mul_le_mul_right (measure_mono (iUnion_hitSet_subset_firstHit M c N)) _
    _ ≤ c * ∑ k ∈ range (N + 1), μ (firstHit M c k) :=
          mul_le_mul_right (measure_biUnion_finset_le _ _) _
    _ = ∑ k ∈ range (N + 1), c * μ (firstHit M c k) := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ range (N + 1), ∫⁻ ω in firstHit M c k, M k ω ∂μ :=
          sum_le_sum fun k _ => hfirst k
    _ ≤ ∑ k ∈ range (N + 1), ∫⁻ ω in firstHit M c k, M k ω ∂μ +
          ∫⁻ ω in notHitUpTo M c N, M N ω ∂μ := le_self_add
    _ ≤ ∫⁻ ω, M 0 ω ∂μ := h.telescope c N

/-- **Anytime-valid sequential test** (factor 1): if `∫ M 0 ≤ 1`, then
`μ(∃ k ≤ N, M k ≥ 1/α) ≤ α`. -/
theorem anytime_valid (h : IsAdaptedSupermartingale μ ℱ M) (h0 : ∫⁻ ω, M 0 ω ∂μ ≤ 1)
    (N : ℕ) {α : ℝ} (hα0 : 0 < α) (_hα1 : α ≤ 1) :
    μ {ω | ∃ k ≤ N, ENNReal.ofReal (1 / α) ≤ M k ω} ≤ ENNReal.ofReal α := by
  set c := ENNReal.ofReal (1 / α) with hc
  have hset : {ω | ∃ k ≤ N, c ≤ M k ω} = ⋃ k ≤ N, {ω | c ≤ M k ω} := by
    ext ω; simp
  have hmain : c * μ {ω | ∃ k ≤ N, c ≤ M k ω} ≤ 1 := by
    rw [hset]; exact (h.ville_sharp c N).trans h0
  have hinv : c⁻¹ = ENNReal.ofReal α := by
    rw [hc, ← ENNReal.ofReal_inv_of_pos (one_div_pos.mpr hα0), one_div, inv_inv]
  rw [← hinv]
  exact ENNReal.le_inv_iff_mul_le.mpr (by rw [mul_comm]; exact hmain)

end IsAdaptedSupermartingale

/-! ### Wealth of independent e-values is an adapted supermartingale -/

/-- Natural filtration of the first `n` e-values. -/
@[instance_reducible]
def wealthFiltration (E : ℕ → Ω → ℝ≥0∞) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ range n, MeasurableSpace.comap (E i) inferInstance

theorem wealthFiltration_le {E : ℕ → Ω → ℝ≥0∞} (hE : ∀ i, Measurable (E i)) (n : ℕ) :
    wealthFiltration E n ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun i _ => (hE i).comap_le

omit [MeasurableSpace Ω] in
theorem wealthFiltration_mono (E : ℕ → Ω → ℝ≥0∞) :
    Monotone (wealthFiltration E) := fun _ b hab =>
  iSup₂_le fun i hi =>
    le_iSup₂_of_le (f := fun i (_ : i ∈ range b) => MeasurableSpace.comap (E i) inferInstance)
      i (mem_range.2 (lt_of_lt_of_le (mem_range.1 hi) hab)) le_rfl

omit [MeasurableSpace Ω] in
theorem comap_le_wealthFiltration (E : ℕ → Ω → ℝ≥0∞) {i n : ℕ} (hi : i < n) :
    MeasurableSpace.comap (E i) inferInstance ≤ wealthFiltration E n :=
  le_iSup₂_of_le (f := fun i (_ : i ∈ range n) => MeasurableSpace.comap (E i) inferInstance)
    i (mem_range.2 hi) le_rfl

omit [MeasurableSpace Ω] in
theorem wealth_adapted (E : ℕ → Ω → ℝ≥0∞) :
    ∀ n, Measurable[wealthFiltration E n] (wealth E n)
  | 0 => @measurable_const _ _ _ (wealthFiltration E 0) _
  | n + 1 => by
    have h1 : Measurable[wealthFiltration E (n + 1)] (wealth E n) :=
      (wealth_adapted E n).mono (wealthFiltration_mono E (Nat.le_succ n)) le_rfl
    have h2 : Measurable[wealthFiltration E (n + 1)] (E n) :=
      (comap_measurable (E n)).mono (comap_le_wealthFiltration E (Nat.lt_succ_self n)) le_rfl
    exact h1.mul h2

/-- `E n` is independent of the past `ℱ n` under mutual independence. -/
theorem indep_wealthFiltration {μ : Measure Ω} {E : ℕ → Ω → ℝ≥0∞}
    (hE : ∀ i, Measurable (E i)) (hind : iIndepFun E μ) (n : ℕ) :
    Indep (wealthFiltration E n) (MeasurableSpace.comap (E n) inferInstance) μ := by
  have hiind : iIndep (fun i => MeasurableSpace.comap (E i) inferInstance) μ :=
    by rwa [iIndepFun_iff_iIndep] at hind
  have h := indep_iSup_of_disjoint (fun i => (hE i).comap_le) hiind
    (S := (↑(range n) : Set ℕ)) (T := {n}) (by
      rw [Set.disjoint_singleton_right]; simp)
  refine indep_of_indep_of_le_right ?_ (le_iSup₂_of_le
    (f := fun i (_ : i ∈ ({n} : Set ℕ)) => MeasurableSpace.comap (E i) inferInstance)
    n rfl le_rfl)
  simpa [wealthFiltration] using h

/-- **Wealth of independent e-values is an adapted nonnegative supermartingale.** -/
theorem wealth_isAdaptedSupermartingale {μ : Measure Ω} {E : ℕ → Ω → ℝ≥0∞}
    (hE : ∀ i, IsEValue μ (E i)) (hind : iIndepFun E μ) :
    IsAdaptedSupermartingale μ (wealthFiltration E) (wealth E) where
  le := wealthFiltration_le fun i => (hE i).measurable
  mono := wealthFiltration_mono E
  adapted := wealth_adapted E
  step := by
    intro n B hB
    have hmeas : ∀ i, Measurable (E i) := fun i => (hE i).measurable
    have hBm : MeasurableSet B := wealthFiltration_le hmeas n B hB
    have hf : Measurable[wealthFiltration E n] (B.indicator (wealth E n)) :=
      (wealth_adapted E n).indicator hB
    have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (wealthFiltration_le hmeas n) (hmeas n).comap_le (indep_wealthFiltration hmeas hind n)
      hf (comap_measurable (E n))
    have hL : ∫⁻ ω in B, wealth E (n + 1) ω ∂μ =
        ∫⁻ ω, B.indicator (wealth E n) ω * E n ω ∂μ := by
      rw [← lintegral_indicator hBm]
      congr 1; funext ω
      by_cases hω : ω ∈ B
      · simp [Set.indicator_of_mem hω, wealth]
      · simp [Set.indicator_of_notMem hω]
    rw [hL, hprod, lintegral_indicator hBm]
    exact mul_le_of_le_one_right' (hE n).lintegral_le

/-- **Unconditional anytime-valid sequential test for independent e-values** (factor 1):
`μ(∃ k ≤ N, wealth E k ≥ 1/α) ≤ α`. -/
theorem anytime_valid_wealth {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ℕ → Ω → ℝ≥0∞}
    (hE : ∀ i, IsEValue μ (E i)) (hind : iIndepFun E μ) (N : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    μ {ω | ∃ k ≤ N, ENNReal.ofReal (1 / α) ≤ wealth E k ω} ≤ ENNReal.ofReal α :=
  (wealth_isAdaptedSupermartingale hE hind).anytime_valid
    (by simp [wealth, lintegral_const, measure_univ]) N hα0 hα1

end SharpVille

/-! ## Exact e-to-p bridge to `StatKit.MultipleTesting` -/

section EToP

open StatKit.MultipleTesting

omit [MeasurableSpace Ω] in
/-- e-to-p calibrator `p = min 1 (1/E)`, with `E = 0 ↦ 1` and `E = ∞ ↦ 0`. -/
noncomputable def eToP (E : Ω → ℝ≥0∞) (ω : Ω) : ℝ :=
  if E ω = 0 then 1 else min 1 (E ω)⁻¹.toReal

omit [MeasurableSpace Ω] in
theorem eToP_nonneg (E : Ω → ℝ≥0∞) (ω : Ω) : 0 ≤ eToP E ω := by
  unfold eToP; split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one ENNReal.toReal_nonneg

omit [MeasurableSpace Ω] in
theorem eToP_le_one (E : Ω → ℝ≥0∞) (ω : Ω) : eToP E ω ≤ 1 := by
  unfold eToP; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

omit [MeasurableSpace Ω] in
theorem eToP_top {E : Ω → ℝ≥0∞} {ω : Ω} (h : E ω = ∞) : eToP E ω = 0 := by
  simp [eToP, h]

omit [MeasurableSpace Ω] in
theorem eToP_zero {E : Ω → ℝ≥0∞} {ω : Ω} (h : E ω = 0) : eToP E ω = 1 := by
  simp [eToP, h]

omit [MeasurableSpace Ω] in
theorem eToP_of_pos_of_lt_top {E : Ω → ℝ≥0∞} {ω : Ω} (h0 : E ω ≠ 0) (_htop : E ω ≠ ∞) :
    eToP E ω = min 1 (1 / (E ω).toReal) := by
  simp [eToP, h0, ENNReal.toReal_inv, one_div]

omit [MeasurableSpace Ω] in
theorem eToP_le_imp {E : Ω → ℝ≥0∞} {ω : Ω} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (h : eToP E ω ≤ t) : ENNReal.ofReal (1 / t) ≤ E ω := by
  unfold eToP at h
  split_ifs at h with h0
  · linarith
  · have hx : (E ω)⁻¹.toReal ≤ t := by
      rcases min_le_iff.mp h with h1 | h1
      · linarith
      · exact h1
    by_cases htop : E ω = ∞
    · rw [htop]; exact le_top
    · have hpos : 0 < (E ω).toReal := ENNReal.toReal_pos h0 htop
      rw [ENNReal.toReal_inv] at hx
      apply ENNReal.ofReal_le_of_le_toReal
      rw [one_div]
      exact (inv_le_comm₀ hpos ht0).mp hx

omit [MeasurableSpace Ω] in
theorem eToP_nonpos_imp {E : Ω → ℝ≥0∞} {ω : Ω} (h : eToP E ω ≤ 0) : E ω = ∞ := by
  unfold eToP at h
  split_ifs at h with h0
  · linarith
  · have hx : (E ω)⁻¹.toReal ≤ 0 := by
      rcases min_le_iff.mp h with h1 | h1
      · linarith
      · exact h1
    have hx0 : (E ω)⁻¹.toReal = 0 := le_antisymm hx ENNReal.toReal_nonneg
    rcases (ENNReal.toReal_eq_zero_iff _).mp hx0 with h1 | h1
    · exact ENNReal.inv_eq_zero.mp h1
    · exact absurd (ENNReal.inv_eq_top.mp h1) h0

/-- **e-to-p**: the calibrated `eToP E` of an e-value is a valid (super-uniform) p-value. -/
theorem eToP_isValidPValue {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → ℝ≥0∞}
    (hE : IsEValue μ E) : IsValidPValue μ (eToP E) := by
  intro t ht0 ht1
  rcases ht0.lt_or_eq with htpos | rfl
  · rcases ht1.lt_or_eq with htlt | rfl
    · calc
        μ {ω | eToP E ω ≤ t} ≤ μ {ω | ENNReal.ofReal (1 / t) ≤ E ω} :=
          measure_mono fun ω hω => eToP_le_imp htpos htlt hω
        _ ≤ ENNReal.ofReal t := e_markov hE htpos ht1
    · calc
        μ {ω | eToP E ω ≤ 1} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
  · have h0 : μ {ω | E ω = ∞} = 0 :=
      measure_eq_top_of_lintegral_ne_top hE.measurable.aemeasurable
        (ne_top_of_le_ne_top ENNReal.one_ne_top hE.lintegral_le)
    calc
      μ {ω | eToP E ω ≤ 0} ≤ μ {ω | E ω = ∞} := measure_mono fun ω hω => eToP_nonpos_imp hω
      _ = 0 := h0
      _ ≤ _ := by simp

/-- **Bonferroni on calibrated e-values**: FWER ≤ α under arbitrary dependence. -/
theorem bonferroni_eToP_fwer_le {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    (E : Fin m → Ω → ℝ≥0∞) (H₀ : Finset (Fin m)) (hE : ∀ i ∈ H₀, IsEValue μ (E i))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hm : 0 < m) :
    FWER μ H₀ (fun ω => bonfSet α (fun i => eToP (E i) ω)) ≤ ENNReal.ofReal α :=
  bonferroni_fwer_le α (fun i => eToP (E i)) H₀ hα0 hα1 hm
    fun i hi => eToP_isValidPValue (hE i hi)

/-- **Holm on calibrated e-values**: FWER ≤ α under arbitrary dependence. -/
theorem holm_eToP_fwer_le {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    (E : Fin m → Ω → ℝ≥0∞) (H₀ : Finset (Fin m)) (hE : ∀ i ∈ H₀, IsEValue μ (E i))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    FWER μ H₀ (fun ω => holmSet α (fun i => eToP (E i) ω)) ≤ ENNReal.ofReal α :=
  holm_fwer_le α (fun i => eToP (E i)) H₀ hα0 hα1
    fun i hi => eToP_isValidPValue (hE i hi)

omit [MeasurableSpace Ω] in
/-- Concrete: e-value `16` calibrates to p-value `1/16`. -/
theorem example_eToP_16 : eToP (fun _ : Unit => (16 : ℝ≥0∞)) () = 1 / 16 := by
  rw [eToP_of_pos_of_lt_top (by norm_num) (by simp)]
  norm_num

omit [MeasurableSpace Ω] in
/-- Concrete: e-value `1/2` calibrates to p-value `1` (capped). -/
theorem example_eToP_half : eToP (fun _ : Unit => (2⁻¹ : ℝ≥0∞)) () = 1 := by
  rw [eToP_of_pos_of_lt_top (by simp) (by simp)]
  norm_num

end EToP

end StatKit.EValues
