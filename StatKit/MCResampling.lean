import Mathlib
import StatKit.MCUncertainty

/-!
# StatKit.MCResampling: random permutations generate the Monte Carlo draws

`StatKit.MCUncertainty` proves its bounds for an abstract sequence of `B` independent `{0,1}`
indicators with mean `p`.  This module builds the concrete resampling model and discharges those
hypotheses, conditionally on the observed data.

Setting: the observed data `x : Ω` is FIXED; a finite group `G` acts on `Ω`; `T : Ω → β` is any
statistic into a linear order.  The resampling law is `B` i.i.d. uniform draws from `G`,
`resampleLaw G B = Measure.pi (fun _ => unif G)` on `Fin B → G`, with
`unif G = Measure.uniformOfFinset univ`.  The `b`-th indicator is
`resampleX T x B b ω = 1{T x ≤ T (ω b • x)}`.

* `integral_unif`, `unif_real_singleton`: the uniform law on `G` is a probability measure with
  mass `1/|G|` at each point.
* `resample_iid_bernoulli` (headline): the indicators are measurable, `{0,1}`-valued, mutually
  independent, and each has mean exactly `gPValue T x` (the exact permutation p-value of
  `StatKit.PermValidity`).  These are precisely the hypotheses of `StatKit.MCUncertainty`.
* Corollaries, for every fixed `x`: `resample_unbiased` (`E[p̂] = gPValue T x`),
  `resample_variance` (`= p(1-p)/B`), `resample_chebyshev`, `resample_hoeffding`
  (`P(|p̂ - p(x)| ≥ ε) ≤ 2 exp(-2 B ε²)`), and the sample-size forms
  `resample_chebyshev_error_le`, `resample_hoeffding_error_le`.
* `resample_hoeffding_averaged`: averaging the conditional bound over any data PMF `P` keeps it
  (`∑ₓ P x · P(|p̂ - p(x)| ≥ ε | x) ≤ 2 exp(-2 B ε²)`).
* `resample_plusOne_mean`, `resample_plusOne_bias`: the `+1` estimator `(1 + count)/(B + 1)` has
  mean `(1 + B p)/(B + 1)`, i.e. upward bias exactly `(1 - p)/(B + 1)`.
* Symmetric group `S_n` acting on samples (`PermValidity.sampleAction`): `perm_resample_mean`
  identifies the mean with `StatKit.Permutation.permPValue`, `perm_resample_hoeffding`.
* Exact example (two-sample data `(9, 8 | 3, 1, 2)`, exact p-value `1/10` by kernel enumeration):
  `example_unbiased` (`E[p̂] = 1/10`), `example_B20000_hoeffding` and
  `example_B50000_chebyshev` (`P(|p̂ - 1/10| ≥ 1/100) ≤ 1/20`).

Not covered: draws WITHOUT replacement / exhaustive enumeration designs (only i.i.d. uniform
draws with replacement); the joint law of observed data and draws is handled only by averaging
the conditional bound over a finite data PMF, not as a product measure; pseudo-random number
generation (the draws are assumed exactly uniform and independent); floating point.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace StatKit.MCResampling

open StatKit.PermValidity StatKit.MCUncertainty

/-! ## 1. Uniform law on a finite group -/

section Uniform

variable (G : Type*) [Fintype G] [Nonempty G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- Uniform probability measure on the finite type `G`. -/
noncomputable def unif : Measure G := Measure.uniformOfFinset (univ : Finset G)

instance unif_isProb : IsProbabilityMeasure (unif G) := by
  classical
  constructor
  rw [unif, Measure.uniformOfFinset, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, sum_const, card_univ,
    nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp)

omit [Nonempty G] in
theorem unif_real_singleton (g : G) : (unif G).real {g} = (Fintype.card G : ℝ)⁻¹ := by
  classical
  simp [unif, measureReal_def, Measure.uniformOfFinset_apply_singleton, ENNReal.toReal_inv]

theorem integral_unif (f : G → ℝ) : ∫ g, f g ∂(unif G) = (∑ g, f g) / Fintype.card G := by
  rw [integral_fintype .of_finite, sum_div]
  simp [unif_real_singleton, div_eq_inv_mul]

end Uniform

/-! ## 2. The resampling model, conditional on fixed observed data `x` -/

section Model

variable {G Ω β : Type*} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [MulAction G Ω] [LinearOrder β]

variable (G) in
/-- Law of `B` i.i.d. uniform group elements. -/
noncomputable def resampleLaw (B : ℕ) : Measure (Fin B → G) := Measure.pi (fun _ => unif G)

instance resampleLaw_isProb (B : ℕ) : IsProbabilityMeasure (resampleLaw G B) := by
  unfold resampleLaw; infer_instance

/-- Exceedance indicator of one draw: `1{T x ≤ T (g • x)}`. -/
def exceed (T : Ω → β) (x : Ω) (g : G) : ℝ := if T x ≤ T (g • x) then 1 else 0

/-- The `B` Monte Carlo indicators `I_b = 1{T x ≤ T (g_b • x)}`. -/
def resampleX (T : Ω → β) (x : Ω) (B : ℕ) : Fin B → (Fin B → G) → ℝ :=
  fun b ω => exceed T x (ω b)

/-- One uniform draw exceeds with probability exactly the permutation p-value. -/
theorem integral_exceed (T : Ω → β) (x : Ω) :
    ∫ g, exceed T x g ∂(unif G) = (gPValue (G := G) T x : ℝ) := by
  classical
  rw [integral_unif]
  simp only [exceed, gPValue, sum_boole, Rat.cast_div, Rat.cast_natCast]

theorem resampleX_measurable (T : Ω → β) (x : Ω) (B : ℕ) (b : Fin B) :
    Measurable (resampleX (G := G) T x B b) :=
  (measurable_of_finite _).comp (measurable_pi_apply b)

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem resampleX_bin (T : Ω → β) (x : Ω) (B : ℕ) (b : Fin B) (ω : Fin B → G) :
    resampleX T x B b ω = 0 ∨ resampleX T x B b ω = 1 := by
  unfold resampleX exceed; split_ifs <;> simp

theorem resampleX_mean (T : Ω → β) (x : Ω) (B : ℕ) (b : Fin B) :
    (resampleLaw G B)[resampleX T x B b] = (gPValue (G := G) T x : ℝ) := by
  unfold resampleLaw resampleX
  rw [integral_comp_eval (measurable_of_finite _).aestronglyMeasurable]
  exact integral_exceed T x

theorem resampleX_indep (T : Ω → β) (x : Ω) (B : ℕ) :
    iIndepFun (resampleX (G := G) T x B) (resampleLaw G B) :=
  iIndepFun_pi (X := fun _ : Fin B => exceed (G := G) T x)
    (fun _ => (measurable_of_finite _).aemeasurable)

/-- **Headline.**  Conditionally on the observed data `x`, the resampling indicators are
measurable, `{0,1}`-valued, mutually independent, and each has mean the exact permutation
p-value `gPValue T x`: exactly the hypotheses of `StatKit.MCUncertainty`. -/
theorem resample_iid_bernoulli (T : Ω → β) (x : Ω) (B : ℕ) :
    (∀ b, Measurable (resampleX (G := G) T x B b)) ∧
    (∀ b ω, resampleX (G := G) T x B b ω = 0 ∨ resampleX (G := G) T x B b ω = 1) ∧
    (∀ b, (resampleLaw G B)[resampleX T x B b] = (gPValue (G := G) T x : ℝ)) ∧
    iIndepFun (resampleX (G := G) T x B) (resampleLaw G B) :=
  ⟨resampleX_measurable T x B, resampleX_bin T x B, resampleX_mean T x B,
    resampleX_indep T x B⟩

/-- **Unbiasedness**: `E[p̂ | x] = gPValue T x`. -/
theorem resample_unbiased (T : Ω → β) (x : Ω) {B : ℕ} (hB : 0 < B) :
    (resampleLaw G B)[pHat (resampleX T x B)] = (gPValue (G := G) T x : ℝ) :=
  integral_pHat hB (resampleX_measurable T x B) (resampleX_bin T x B) (resampleX_mean T x B)

/-- `Var[p̂ | x] = p(1-p)/B` with `p = gPValue T x`. -/
theorem resample_variance (T : Ω → β) (x : Ω) {B : ℕ} (hB : 0 < B) :
    variance (pHat (resampleX (G := G) T x B)) (resampleLaw G B)
      = (gPValue (G := G) T x : ℝ) * (1 - gPValue (G := G) T x) / B :=
  variance_pHat hB (resampleX_measurable T x B) (resampleX_bin T x B) (resampleX_mean T x B)
    (resampleX_indep T x B)

/-- **Chebyshev, conditional on `x`**: `P(|p̂ - p(x)| ≥ ε) ≤ 1/(4 B ε²)`. -/
theorem resample_chebyshev (T : Ω → β) (x : Ω) {B : ℕ} (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    (resampleLaw G B).real {ω | ε ≤ |pHat (resampleX T x B) ω - gPValue (G := G) T x|}
      ≤ 1 / (4 * B * ε ^ 2) :=
  chebyshev_pHat_uniform hB (resampleX_measurable T x B) (resampleX_bin T x B)
    (resampleX_mean T x B) (resampleX_indep T x B) hε

/-- **Hoeffding, conditional on `x`**: `P(|p̂ - p(x)| ≥ ε) ≤ 2 exp(-2 B ε²)`. -/
theorem resample_hoeffding (T : Ω → β) (x : Ω) {B : ℕ} (hB : 0 < B) {ε : ℝ} (hε : 0 ≤ ε) :
    (resampleLaw G B).real {ω | ε ≤ |pHat (resampleX T x B) ω - gPValue (G := G) T x|}
      ≤ 2 * Real.exp (-2 * B * ε ^ 2) :=
  hoeffding_pHat hB (resampleX_measurable T x B) (resampleX_bin T x B)
    (resampleX_mean T x B) (resampleX_indep T x B) hε

/-- Chebyshev sample size: `B ≥ 1/(4 δ ε²)` gives error probability `≤ δ`, for every `x`. -/
theorem resample_chebyshev_error_le (T : Ω → β) (x : Ω) {B : ℕ} (hB : 0 < B) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hBδ : 1 / (4 * δ * ε ^ 2) ≤ B) :
    (resampleLaw G B).real {ω | ε ≤ |pHat (resampleX T x B) ω - gPValue (G := G) T x|} ≤ δ :=
  chebyshev_error_le hB (resampleX_measurable T x B) (resampleX_bin T x B)
    (resampleX_mean T x B) (resampleX_indep T x B) hε hδ hBδ

/-- Hoeffding sample size: `B ≥ log(2/δ)/(2 ε²)` gives error probability `≤ δ`, for every `x`. -/
theorem resample_hoeffding_error_le (T : Ω → β) (x : Ω) {B : ℕ} (hB : 0 < B) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hBδ : Real.log (2 / δ) / (2 * ε ^ 2) ≤ B) :
    (resampleLaw G B).real {ω | ε ≤ |pHat (resampleX T x B) ω - gPValue (G := G) T x|} ≤ δ :=
  hoeffding_error_le hB (resampleX_measurable T x B) (resampleX_bin T x B)
    (resampleX_mean T x B) (resampleX_indep T x B) hε hδ hBδ

/-- Averaging the conditional Hoeffding bound over any data PMF `P` on a finite `Ω`. -/
theorem resample_hoeffding_averaged [Fintype Ω] (T : Ω → β) (P : Ω → ℝ) (hP : ∀ x, 0 ≤ P x)
    (hsum : ∑ x, P x = 1) {B : ℕ} (hB : 0 < B) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ x, P x * (resampleLaw G B).real
        {ω | ε ≤ |pHat (resampleX T x B) ω - gPValue (G := G) T x|}
      ≤ 2 * Real.exp (-2 * B * ε ^ 2) := by
  calc ∑ x, P x * (resampleLaw G B).real
          {ω | ε ≤ |pHat (resampleX T x B) ω - gPValue (G := G) T x|}
      ≤ ∑ x, P x * (2 * Real.exp (-2 * B * ε ^ 2)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (resample_hoeffding T x hB hε) (hP x)
    _ = 2 * Real.exp (-2 * B * ε ^ 2) := by rw [← sum_mul, hsum, one_mul]

/-- The `+1` estimator `(1 + count)/(B + 1)` has mean `(1 + B p)/(B + 1)`. -/
theorem resample_plusOne_mean (T : Ω → β) (x : Ω) (B : ℕ) :
    (resampleLaw G B)[fun ω => (1 + count (resampleX T x B) ω) / ((B : ℝ) + 1)]
      = (1 + B * (gPValue (G := G) T x : ℝ)) / ((B : ℝ) + 1) := by
  have hint : ∀ b ∈ (univ : Finset (Fin B)),
      Integrable (resampleX (G := G) T x B b) (resampleLaw G B) := fun b _ =>
    (memLp_two_of_bin (resampleX_measurable T x B b) (resampleX_bin T x B b)).integrable
      one_le_two
  have hs : count (resampleX (G := G) T x B) = fun ω => ∑ b, resampleX T x B b ω := by
    funext ω; rfl
  have hcI : Integrable (count (resampleX (G := G) T x B)) (resampleLaw G B) := by
    rw [hs]; exact integrable_finsetSum _ hint
  have hc : (resampleLaw G B)[count (resampleX T x B)] = B * (gPValue (G := G) T x : ℝ) := by
    rw [hs, integral_finsetSum _ hint]
    simp [resampleX_mean]
  rw [integral_div, integral_add (integrable_const _) hcI, hc]
  simp

/-- Upward bias of the `+1` estimator: exactly `(1 - p)/(B + 1) ≥ 0`. -/
theorem resample_plusOne_bias (T : Ω → β) (x : Ω) (B : ℕ) :
    (resampleLaw G B)[fun ω => (1 + count (resampleX T x B) ω) / ((B : ℝ) + 1)]
        - gPValue (G := G) T x
      = (1 - (gPValue (G := G) T x : ℝ)) / ((B : ℝ) + 1) := by
  rw [resample_plusOne_mean]
  field_simp
  ring

end Model

/-! ## 3. The symmetric group acting on samples -/

section Perm

/-- Discrete σ-algebra on permutations (scoped, used for the uniform draw). -/
scoped instance permMeasurableSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

scoped instance permDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

-- `S_n` acts on samples by `π • x = x ∘ π⁻¹` (scoped; activated by `open StatKit.MCResampling`).
attribute [scoped instance] StatKit.PermValidity.sampleAction

variable {n : ℕ} {V β : Type*} [LinearOrder β]

/-- Resampling uniform permutations: mean of each indicator is `permPValue T x`. -/
theorem perm_resample_mean (T : (Fin n → V) → β) (x : Fin n → V) (B : ℕ) (b : Fin B) :
    (resampleLaw (Equiv.Perm (Fin n)) B)[resampleX T x B b]
      = (StatKit.Permutation.permPValue T x : ℝ) := by
  rw [resampleX_mean, gPValue_eq_permPValue]

theorem perm_resample_unbiased (T : (Fin n → V) → β) (x : Fin n → V) {B : ℕ} (hB : 0 < B) :
    (resampleLaw (Equiv.Perm (Fin n)) B)[pHat (resampleX T x B)]
      = (StatKit.Permutation.permPValue T x : ℝ) := by
  rw [resample_unbiased T x hB, gPValue_eq_permPValue]

/-- **Hoeffding for random permutations**: `P(|p̂ - permPValue T x| ≥ ε) ≤ 2 exp(-2 B ε²)`. -/
theorem perm_resample_hoeffding (T : (Fin n → V) → β) (x : Fin n → V) {B : ℕ} (hB : 0 < B)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (resampleLaw (Equiv.Perm (Fin n)) B).real
        {ω | ε ≤ |pHat (resampleX T x B) ω - StatKit.Permutation.permPValue T x|}
      ≤ 2 * Real.exp (-2 * B * ε ^ 2) := by
  have h := resample_hoeffding (G := Equiv.Perm (Fin n)) T x hB hε
  rwa [gPValue_eq_permPValue] at h

theorem perm_resample_chebyshev (T : (Fin n → V) → β) (x : Fin n → V) {B : ℕ} (hB : 0 < B)
    {ε : ℝ} (hε : 0 < ε) :
    (resampleLaw (Equiv.Perm (Fin n)) B).real
        {ω | ε ≤ |pHat (resampleX T x B) ω - StatKit.Permutation.permPValue T x|}
      ≤ 1 / (4 * B * ε ^ 2) := by
  have h := resample_chebyshev (G := Equiv.Perm (Fin n)) T x hB hε
  rwa [gPValue_eq_permPValue] at h

/-! ## 4. Exact example: two-sample data `(9, 8 | 3, 1, 2)`, exact p-value `1/10` -/

/-- Example data and statistic (sum of the first sample of size 2). -/
def exData : Fin 5 → ℚ := ![9, 8, 3, 1, 2]

def exStat : (Fin 5 → ℚ) → ℚ := twoSampleStat (id : ℚ → ℚ) 2 3

theorem example_exact_pvalue : StatKit.Permutation.permPValue exStat exData = 1 / 10 :=
  twoSample_example_top

/-- `E[p̂] = 1/10` for every `B > 0` (uniform permutation draws). -/
theorem example_unbiased {B : ℕ} (hB : 0 < B) :
    (resampleLaw (Equiv.Perm (Fin 5)) B)[pHat (resampleX exStat exData B)] = 1 / 10 := by
  rw [perm_resample_unbiased exStat exData hB, example_exact_pvalue]; norm_num

/-- `B = 20000` permutation draws: `P(|p̂ - 1/10| ≥ 1/100) ≤ 1/20` (Hoeffding). -/
theorem example_B20000_hoeffding :
    (resampleLaw (Equiv.Perm (Fin 5)) 20000).real
        {ω | (1 / 100 : ℝ) ≤ |pHat (resampleX exStat exData 20000) ω - 1 / 10|}
      ≤ 1 / 20 := by
  have h := perm_resample_hoeffding exStat exData (B := 20000) (by norm_num)
    (ε := 1 / 100) (by norm_num)
  rw [example_exact_pvalue] at h
  simp only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  exact h.trans hoeffding_B20000

/-- `B = 50000` permutation draws: `P(|p̂ - 1/10| ≥ 1/100) ≤ 1/20` (Chebyshev). -/
theorem example_B50000_chebyshev :
    (resampleLaw (Equiv.Perm (Fin 5)) 50000).real
        {ω | (1 / 100 : ℝ) ≤ |pHat (resampleX exStat exData 50000) ω - 1 / 10|}
      ≤ 1 / 20 := by
  have h := perm_resample_chebyshev exStat exData (B := 50000) (by norm_num)
    (ε := 1 / 100) (by norm_num)
  rw [example_exact_pvalue] at h
  simp only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  refine h.trans (le_of_eq ?_)
  norm_num

end Perm

end StatKit.MCResampling
