import Mathlib

/-!
# StatKit.HypothesisTesting: Neyman–Pearson lemma and Karlin–Rubin UMP tests

Setting.  A dominating measure `ν : Measure Ω` and nonnegative integrable densities `f0 f1`
(`∫ f0 ∂ν = 1`, `∫ f1 ∂ν = 1`), i.e. `P0 = ν.withDensity (ofReal ∘ f0)`, `P1 = ...`.
A (randomized) test is `phi : Ω → ℝ` with `0 ≤ phi ≤ 1` (`IsTest`), measurable.

* `testSize ν f0 phi := ∫ phi f0`, `testPower ν f1 phi := ∫ phi f1`; both lie in `[0, 1]`
  (`testSize_nonneg`, `testSize_le_one`, ...); `testSize_eq_integral_withDensity`:
  `testSize ν f0 phi = ∫ phi ∂P0`.
* `IsNPTest f0 f1 k phiStar`: `phiStar = 1` where `f1 > k f0`, `= 0` where `f1 < k f0`.
  - `np_key_pointwise`: `0 ≤ (phiStar - phi) (f1 - k f0)`.
  - `np_optimal` (Neyman–Pearson fundamental lemma): size `≤` size of `phiStar` implies
    power `≤` power of `phiStar`.
  - `np_power_ge_size`: `size phiStar ≤ power phiStar` (compare with a constant test).
  - `np_unique_ae`, `np_eq_ae_of_ne`: equal size and power force `phi = phiStar` a.e. on
    `{f1 ≠ k f0}`.
* `HasMLROn Θ f T` (monotone likelihood ratio, multiplicative form
  `f θ1 = g (T ω) · f θ0` with `g ≥ 0` nondecreasing) and threshold tests in `T`:
  - `threshold_isNPTest`: a threshold test in `T` is an NP test for every `θ0 < θ1`.
  - `karlin_rubin_mp`, `karlin_rubin_power_mono`, `karlin_rubin_level`, `karlin_rubin_ump`:
    the threshold test is UMP for `H0 : θ ≤ θ0` vs `H1 : θ > θ0`.
* Families: Normal (known `σ`, `normDens σ μ = gaussianPDFReal μ σ²`, MLR in `x`, `normal_ump`);
  Binomial(`n, p`) on `Fin (n+1)` with counting measure (`binDens`, MLR in `s` on `(0,1)`,
  `binom_ump`).
* Concrete 3-point example (`ex_*`): `k = 2`, NP test has size `1/5`, power `3/5`; a non-NP
  test of the same size has power `1/5`.

Not covered: existence of an NP test of every prescribed size `α` (the randomization constant
at the boundary), two-sided / unbiased tests, nuisance parameters.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace StatKit.HypothesisTesting

/-! ## 1. Randomized tests, size and power -/

section General

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A randomized test: a rejection probability in `[0, 1]` at every point. -/
def IsTest (phi : Ω → ℝ) : Prop := ∀ ω, 0 ≤ phi ω ∧ phi ω ≤ 1

/-- Size of `phi` under the null density `f0` (w.r.t. `ν`). -/
noncomputable def testSize (ν : Measure Ω) (f0 phi : Ω → ℝ) : ℝ := ∫ ω, phi ω * f0 ω ∂ν

/-- Power of `phi` under the alternative density `f1` (w.r.t. `ν`). -/
noncomputable def testPower (ν : Measure Ω) (f1 phi : Ω → ℝ) : ℝ := ∫ ω, phi ω * f1 ω ∂ν

theorem testPower_eq_testSize (ν : Measure Ω) (f phi : Ω → ℝ) :
    testPower ν f phi = testSize ν f phi := rfl

omit [MeasurableSpace Ω] in
theorem isTest_const {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : IsTest (fun _ : Ω => c) :=
  fun _ => ⟨h0, h1⟩

theorem integrable_test_mul {ν : Measure Ω} {phi f : Ω → ℝ} (hphi : IsTest phi)
    (hm : Measurable phi) (hf : Integrable f ν) : Integrable (fun ω => phi ω * f ω) ν :=
  hf.bdd_mul (c := 1) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hphi ω])

theorem testSize_nonneg (ν : Measure Ω) {f0 phi : Ω → ℝ} (hphi : IsTest phi)
    (hf : ∀ ω, 0 ≤ f0 ω) : 0 ≤ testSize ν f0 phi :=
  integral_nonneg fun ω => mul_nonneg (hphi ω).1 (hf ω)

theorem testSize_le_one {ν : Measure Ω} {f0 phi : Ω → ℝ} (hphi : IsTest phi)
    (hf : ∀ ω, 0 ≤ f0 ω) (hi : Integrable f0 ν) (h1 : ∫ ω, f0 ω ∂ν = 1) :
    testSize ν f0 phi ≤ 1 := by
  rw [← h1, testSize]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) hi
    (Filter.Eventually.of_forall fun ω => ?_)
  · exact mul_nonneg (hphi ω).1 (hf ω)
  · simpa using mul_le_of_le_one_left (hf ω) (hphi ω).2

theorem testPower_nonneg (ν : Measure Ω) {f1 phi : Ω → ℝ} (hphi : IsTest phi)
    (hf : ∀ ω, 0 ≤ f1 ω) : 0 ≤ testPower ν f1 phi :=
  testSize_nonneg ν hphi hf

theorem testPower_le_one {ν : Measure Ω} {f1 phi : Ω → ℝ} (hphi : IsTest phi)
    (hf : ∀ ω, 0 ≤ f1 ω) (hi : Integrable f1 ν) (h1 : ∫ ω, f1 ω ∂ν = 1) :
    testPower ν f1 phi ≤ 1 :=
  testSize_le_one hphi hf hi h1

/-- Size of a constant test `c` is `c`. -/
theorem testSize_const (ν : Measure Ω) {f0 : Ω → ℝ} (h1 : ∫ ω, f0 ω ∂ν = 1) (c : ℝ) :
    testSize ν f0 (fun _ => c) = c := by
  rw [testSize, integral_const_mul, h1, mul_one]

/-- Size as an expectation under `P0 = ν.withDensity (ofReal ∘ f0)`. -/
theorem testSize_eq_integral_withDensity (ν : Measure Ω) {f0 : Ω → ℝ} (hm : Measurable f0)
    (hf : ∀ ω, 0 ≤ f0 ω) (phi : Ω → ℝ) :
    testSize ν f0 phi = ∫ ω, phi ω ∂(ν.withDensity fun ω => ENNReal.ofReal (f0 ω)) := by
  have e : (fun ω => ENNReal.ofReal (f0 ω)) = fun ω => ((Real.toNNReal (f0 ω) : ℝ≥0) : ℝ≥0∞) :=
    rfl
  rw [e, integral_withDensity_eq_integral_smul hm.real_toNNReal, testSize]
  congr 1; funext ω
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hf ω), mul_comm]

/-- `P0 = ν.withDensity (ofReal ∘ f0)` is a probability measure when `∫ f0 = 1`. -/
theorem isProbabilityMeasure_withDensity {ν : Measure Ω} {f0 : Ω → ℝ} (hf : ∀ ω, 0 ≤ f0 ω)
    (hi : Integrable f0 ν) (h1 : ∫ ω, f0 ω ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity fun ω => ENNReal.ofReal (f0 ω)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf), h1,
    ENNReal.ofReal_one]

/-! ## 2. Neyman–Pearson fundamental lemma -/

/-- `phiStar` is a Neyman–Pearson (likelihood-ratio) test with threshold `k`. -/
def IsNPTest (f0 f1 : Ω → ℝ) (k : ℝ) (phiStar : Ω → ℝ) : Prop :=
  0 ≤ k ∧ IsTest phiStar ∧
    ∀ ω, (f1 ω > k * f0 ω → phiStar ω = 1) ∧ (f1 ω < k * f0 ω → phiStar ω = 0)

omit [MeasurableSpace Ω] in
/-- The pointwise key inequality of the NP lemma. -/
theorem np_key_pointwise {f0 f1 : Ω → ℝ} {k : ℝ} {phiStar phi : Ω → ℝ}
    (hNP : IsNPTest f0 f1 k phiStar) (hphi : IsTest phi) (ω : Ω) :
    0 ≤ (phiStar ω - phi ω) * (f1 ω - k * f0 ω) := by
  obtain ⟨_, _, h⟩ := hNP
  rcases lt_trichotomy (f1 ω) (k * f0 ω) with hl | he | hg
  · rw [(h ω).2 hl]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hphi ω]) (by linarith)
  · rw [he, sub_self, mul_zero]
  · rw [(h ω).1 hg]
    exact mul_nonneg (by linarith [hphi ω]) (by linarith)

/-- `∫ (phiStar - phi)(f1 - k f0) = (power* - power) - k (size* - size)`. -/
theorem integral_np_expand {ν : Measure Ω} {f0 f1 phiStar phi : Ω → ℝ} (k : ℝ)
    (h1s : Integrable (fun ω => phiStar ω * f1 ω) ν) (h1 : Integrable (fun ω => phi ω * f1 ω) ν)
    (h0s : Integrable (fun ω => phiStar ω * f0 ω) ν) (h0 : Integrable (fun ω => phi ω * f0 ω) ν) :
    ∫ ω, (phiStar ω - phi ω) * (f1 ω - k * f0 ω) ∂ν =
      (testPower ν f1 phiStar - testPower ν f1 phi) -
        k * (testSize ν f0 phiStar - testSize ν f0 phi) := by
  have e : (fun ω => (phiStar ω - phi ω) * (f1 ω - k * f0 ω)) =
      fun ω => (phiStar ω * f1 ω - phi ω * f1 ω) - k * (phiStar ω * f0 ω - phi ω * f0 ω) := by
    funext ω; ring
  have i1 : Integrable (fun ω => phiStar ω * f1 ω - phi ω * f1 ω) ν := h1s.sub h1
  have i0 : Integrable (fun ω => phiStar ω * f0 ω - phi ω * f0 ω) ν := h0s.sub h0
  have i2 : Integrable (fun ω => k * (phiStar ω * f0 ω - phi ω * f0 ω)) ν := i0.const_mul k
  rw [e, integral_sub i1 i2, integral_const_mul, integral_sub h1s h1, integral_sub h0s h0]
  rfl

/-- Nonnegativity of the NP integral. -/
theorem np_integral_nonneg {ν : Measure Ω} {f0 f1 : Ω → ℝ} {k : ℝ} {phiStar phi : Ω → ℝ}
    (hNP : IsNPTest f0 f1 k phiStar) (hphi : IsTest phi) :
    0 ≤ ∫ ω, (phiStar ω - phi ω) * (f1 ω - k * f0 ω) ∂ν :=
  integral_nonneg fun ω => np_key_pointwise hNP hphi ω

/-- **Neyman–Pearson lemma (optimality).** Among tests of size at most that of the NP test,
the NP test has the largest power. -/
theorem np_optimal {ν : Measure Ω} {f0 f1 : Ω → ℝ} {k : ℝ} {phiStar phi : Ω → ℝ}
    (hNP : IsNPTest f0 f1 k phiStar) (hms : Measurable phiStar) (hphi : IsTest phi)
    (hm : Measurable phi) (hi0 : Integrable f0 ν) (hi1 : Integrable f1 ν)
    (hsize : testSize ν f0 phi ≤ testSize ν f0 phiStar) :
    testPower ν f1 phi ≤ testPower ν f1 phiStar := by
  have hI := np_integral_nonneg (ν := ν) hNP hphi
  rw [integral_np_expand k (integrable_test_mul hNP.2.1 hms hi1) (integrable_test_mul hphi hm hi1)
    (integrable_test_mul hNP.2.1 hms hi0) (integrable_test_mul hphi hm hi0)] at hI
  nlinarith [hNP.1]

/-- **Power at least size** for an NP test (compare with the constant test `≡ size`). -/
theorem np_power_ge_size {ν : Measure Ω} {f0 f1 : Ω → ℝ} {k : ℝ} {phiStar : Ω → ℝ}
    (hNP : IsNPTest f0 f1 k phiStar) (hms : Measurable phiStar) (hf0 : ∀ ω, 0 ≤ f0 ω)
    (hi0 : Integrable f0 ν) (hi1 : Integrable f1 ν) (h0 : ∫ ω, f0 ω ∂ν = 1)
    (h1 : ∫ ω, f1 ω ∂ν = 1) :
    testSize ν f0 phiStar ≤ testPower ν f1 phiStar := by
  set α := testSize ν f0 phiStar
  have hα0 : 0 ≤ α := testSize_nonneg ν hNP.2.1 hf0
  have hα1 : α ≤ 1 := testSize_le_one hNP.2.1 hf0 hi0 h0
  have := np_optimal (phi := fun _ => α) hNP hms (isTest_const hα0 hα1) measurable_const hi0 hi1
    (by rw [testSize_const ν h0])
  rwa [testPower, integral_const_mul, h1, mul_one] at this

/-- **Uniqueness on the strict region**: equal size and equal power force
`(phiStar - phi)(f1 - k f0) = 0` a.e. -/
theorem np_unique_ae {ν : Measure Ω} {f0 f1 : Ω → ℝ} {k : ℝ} {phiStar phi : Ω → ℝ}
    (hNP : IsNPTest f0 f1 k phiStar) (hms : Measurable phiStar) (hphi : IsTest phi)
    (hm : Measurable phi) (hi0 : Integrable f0 ν) (hi1 : Integrable f1 ν)
    (hsize : testSize ν f0 phi = testSize ν f0 phiStar)
    (hpow : testPower ν f1 phi = testPower ν f1 phiStar) :
    (fun ω => (phiStar ω - phi ω) * (f1 ω - k * f0 ω)) =ᵐ[ν] 0 := by
  have hint : Integrable (fun ω => (phiStar ω - phi ω) * (f1 ω - k * f0 ω)) ν := by
    have e : (fun ω => (phiStar ω - phi ω) * (f1 ω - k * f0 ω)) =
        fun ω => (phiStar ω * f1 ω - phi ω * f1 ω) - k * (phiStar ω * f0 ω - phi ω * f0 ω) := by
      funext ω; ring
    rw [e]
    exact ((integrable_test_mul hNP.2.1 hms hi1).sub (integrable_test_mul hphi hm hi1)).sub
      (((integrable_test_mul hNP.2.1 hms hi0).sub (integrable_test_mul hphi hm hi0)).const_mul k)
  refine (integral_eq_zero_iff_of_nonneg (fun ω => np_key_pointwise hNP hphi ω) hint).1 ?_
  rw [integral_np_expand k (integrable_test_mul hNP.2.1 hms hi1) (integrable_test_mul hphi hm hi1)
    (integrable_test_mul hNP.2.1 hms hi0) (integrable_test_mul hphi hm hi0), hsize, hpow]
  ring

/-- A most powerful test of the same size agrees with the NP test a.e. off `{f1 = k f0}`. -/
theorem np_eq_ae_of_ne {ν : Measure Ω} {f0 f1 : Ω → ℝ} {k : ℝ} {phiStar phi : Ω → ℝ}
    (hNP : IsNPTest f0 f1 k phiStar) (hms : Measurable phiStar) (hphi : IsTest phi)
    (hm : Measurable phi) (hi0 : Integrable f0 ν) (hi1 : Integrable f1 ν)
    (hsize : testSize ν f0 phi = testSize ν f0 phiStar)
    (hpow : testPower ν f1 phi = testPower ν f1 phiStar) :
    ∀ᵐ ω ∂ν, f1 ω ≠ k * f0 ω → phi ω = phiStar ω := by
  filter_upwards [np_unique_ae hNP hms hphi hm hi0 hi1 hsize hpow] with ω hω hne
  rcases mul_eq_zero.1 hω with h | h
  · linarith
  · exact absurd (sub_eq_zero.1 h) hne

/-! ## 3. Monotone likelihood ratio and Karlin–Rubin -/

/-- Monotone likelihood ratio on a parameter set `Θ`, multiplicative form:
for `θ0 < θ1` in `Θ`, `f θ1 ω = g (T ω) * f θ0 ω` with `g ≥ 0` nondecreasing. -/
def HasMLROn (Θ : Set ℝ) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) : Prop :=
  ∀ θ0 ∈ Θ, ∀ θ1 ∈ Θ, θ0 < θ1 →
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ t, 0 ≤ g t) ∧ ∀ ω, f θ1 ω = g (T ω) * f θ0 ω

/-- MLR on all of `ℝ`. -/
def HasMLR (f : ℝ → Ω → ℝ) (T : Ω → ℝ) : Prop := HasMLROn Set.univ f T

/-- `phiStar` is a (randomized at the boundary) threshold test in `T` at cut-off `c`. -/
def IsThresholdTest (T : Ω → ℝ) (c : ℝ) (phiStar : Ω → ℝ) : Prop :=
  IsTest phiStar ∧ ∀ ω, (T ω > c → phiStar ω = 1) ∧ (T ω < c → phiStar ω = 0)

/-- The deterministic threshold test `1{T > c}`. -/
noncomputable def threshTest (T : Ω → ℝ) (c : ℝ) (ω : Ω) : ℝ := if c < T ω then 1 else 0

omit [MeasurableSpace Ω] in
theorem threshTest_isThreshold (T : Ω → ℝ) (c : ℝ) : IsThresholdTest T c (threshTest T c) := by
  refine ⟨fun ω => ?_, fun ω => ⟨fun h => by simp [threshTest, h], fun h => by simp [threshTest, not_lt.2 h.le]⟩⟩
  unfold threshTest; split_ifs <;> norm_num

theorem measurable_threshTest {T : Ω → ℝ} (hT : Measurable T) (c : ℝ) :
    Measurable (threshTest T c) :=
  Measurable.ite (measurableSet_lt measurable_const hT) measurable_const measurable_const

omit [MeasurableSpace Ω] in
/-- A threshold test in `T` is a Neyman–Pearson test for `g c`. -/
theorem threshold_isNPTest_of_ratio {f0 f1 : Ω → ℝ} {T : Ω → ℝ} {g : ℝ → ℝ} (hg : Monotone g)
    (hg0 : ∀ t, 0 ≤ g t) (hr : ∀ ω, f1 ω = g (T ω) * f0 ω) (hf0 : ∀ ω, 0 ≤ f0 ω) {c : ℝ}
    {phiStar : Ω → ℝ} (hth : IsThresholdTest T c phiStar) : IsNPTest f0 f1 (g c) phiStar := by
  refine ⟨hg0 c, hth.1, fun ω => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hr] at h
    apply (hth.2 ω).1
    by_contra hle
    exact absurd h (not_lt.2 (mul_le_mul_of_nonneg_right (hg (not_lt.1 hle)) (hf0 ω)))
  · rw [hr] at h
    apply (hth.2 ω).2
    by_contra hle
    exact absurd h (not_lt.2 (mul_le_mul_of_nonneg_right (hg (not_lt.1 hle)) (hf0 ω)))

omit [MeasurableSpace Ω] in
/-- **Threshold-in-`T` is an NP test** for every pair `θ0 < θ1` under MLR. -/
theorem threshold_isNPTest {Θ : Set ℝ} {f : ℝ → Ω → ℝ} {T : Ω → ℝ} (hMLR : HasMLROn Θ f T)
    (hf : ∀ θ ∈ Θ, ∀ ω, 0 ≤ f θ ω) {c : ℝ} {phiStar : Ω → ℝ} (hth : IsThresholdTest T c phiStar)
    {θ0 θ1 : ℝ} (h0 : θ0 ∈ Θ) (h1 : θ1 ∈ Θ) (hlt : θ0 < θ1) :
    ∃ k, IsNPTest (f θ0) (f θ1) k phiStar := by
  obtain ⟨g, hg, hg0, hr⟩ := hMLR θ0 h0 θ1 h1 hlt
  exact ⟨g c, threshold_isNPTest_of_ratio hg hg0 hr (hf θ0 h0) hth⟩

/-- Regularity bundle for a parametric family of densities on `Θ`. -/
structure IsDensityFamily (ν : Measure Ω) (Θ : Set ℝ) (f : ℝ → Ω → ℝ) : Prop where
  nonneg : ∀ θ ∈ Θ, ∀ ω, 0 ≤ f θ ω
  integrable : ∀ θ ∈ Θ, Integrable (f θ) ν
  integral_one : ∀ θ ∈ Θ, ∫ ω, f θ ω ∂ν = 1

/-- **Karlin–Rubin (1): most powerful at every alternative.** -/
theorem karlin_rubin_mp {ν : Measure Ω} {Θ : Set ℝ} {f : ℝ → Ω → ℝ} {T : Ω → ℝ}
    (hF : IsDensityFamily ν Θ f) (hMLR : HasMLROn Θ f T) {c : ℝ} {phiStar : Ω → ℝ}
    (hth : IsThresholdTest T c phiStar) (hms : Measurable phiStar) {θ0 θ1 : ℝ} (h0 : θ0 ∈ Θ)
    (h1 : θ1 ∈ Θ) (hlt : θ0 < θ1) {phi : Ω → ℝ} (hphi : IsTest phi) (hm : Measurable phi)
    (hsize : testSize ν (f θ0) phi ≤ testSize ν (f θ0) phiStar) :
    testPower ν (f θ1) phi ≤ testPower ν (f θ1) phiStar := by
  obtain ⟨k, hNP⟩ := threshold_isNPTest hMLR hF.nonneg hth h0 h1 hlt
  exact np_optimal hNP hms hphi hm (hF.integrable θ0 h0) (hF.integrable θ1 h1) hsize

/-- **Karlin–Rubin (2): the power function is nondecreasing in `θ`.** -/
theorem karlin_rubin_power_mono {ν : Measure Ω} {Θ : Set ℝ} {f : ℝ → Ω → ℝ} {T : Ω → ℝ}
    (hF : IsDensityFamily ν Θ f) (hMLR : HasMLROn Θ f T) {c : ℝ} {phiStar : Ω → ℝ}
    (hth : IsThresholdTest T c phiStar) (hms : Measurable phiStar) {θ θ' : ℝ} (h : θ ∈ Θ)
    (h' : θ' ∈ Θ) (hle : θ ≤ θ') :
    testPower ν (f θ) phiStar ≤ testPower ν (f θ') phiStar := by
  rcases hle.lt_or_eq with hlt | rfl
  · obtain ⟨k, hNP⟩ := threshold_isNPTest hMLR hF.nonneg hth h h' hlt
    exact np_power_ge_size hNP hms (hF.nonneg θ h) (hF.integrable θ h) (hF.integrable θ' h')
      (hF.integral_one θ h) (hF.integral_one θ' h')
  · exact le_rfl

/-- **Karlin–Rubin (3): level on the composite null** `θ ≤ θ0`. -/
theorem karlin_rubin_level {ν : Measure Ω} {Θ : Set ℝ} {f : ℝ → Ω → ℝ} {T : Ω → ℝ}
    (hF : IsDensityFamily ν Θ f) (hMLR : HasMLROn Θ f T) {c : ℝ} {phiStar : Ω → ℝ}
    (hth : IsThresholdTest T c phiStar) (hms : Measurable phiStar) {θ0 θ : ℝ} (h0 : θ0 ∈ Θ)
    (h : θ ∈ Θ) (hle : θ ≤ θ0) :
    testSize ν (f θ) phiStar ≤ testSize ν (f θ0) phiStar :=
  karlin_rubin_power_mono hF hMLR hth hms h h0 hle

/-- **Karlin–Rubin UMP theorem.** The threshold test has level `α = size at θ0` on
`H0 : θ ≤ θ0`, and any test of level `α` on `H0` has power at most that of the threshold test
at every alternative `θ1 > θ0`. -/
theorem karlin_rubin_ump {ν : Measure Ω} {Θ : Set ℝ} {f : ℝ → Ω → ℝ} {T : Ω → ℝ}
    (hF : IsDensityFamily ν Θ f) (hMLR : HasMLROn Θ f T) {c : ℝ} {phiStar : Ω → ℝ}
    (hth : IsThresholdTest T c phiStar) (hms : Measurable phiStar) {θ0 : ℝ} (h0 : θ0 ∈ Θ) :
    (∀ θ ∈ Θ, θ ≤ θ0 → testSize ν (f θ) phiStar ≤ testSize ν (f θ0) phiStar) ∧
    ∀ phi : Ω → ℝ, IsTest phi → Measurable phi →
      (∀ θ ∈ Θ, θ ≤ θ0 → testSize ν (f θ) phi ≤ testSize ν (f θ0) phiStar) →
      ∀ θ1 ∈ Θ, θ0 < θ1 → testPower ν (f θ1) phi ≤ testPower ν (f θ1) phiStar :=
  ⟨fun _ h hle => karlin_rubin_level hF hMLR hth hms h0 h hle,
    fun _ hphi hm hlev _ h1 hlt =>
      karlin_rubin_mp hF hMLR hth hms h0 h1 hlt hphi hm (hlev θ0 h0 le_rfl)⟩

end General

/-! ## 4. Normal family with known variance -/

section Normal

/-- `N(μ, σ²)` density `exp(-(x - μ)² / (2σ²)) / √(2πσ²)`. -/
noncomputable def normDens (σ μ x : ℝ) : ℝ :=
  Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) / Real.sqrt (2 * π * σ ^ 2)

/-- The Normal likelihood ratio factor. -/
noncomputable def normRatio (σ μ0 μ1 t : ℝ) : ℝ :=
  Real.exp ((μ1 - μ0) * t / σ ^ 2 - (μ1 ^ 2 - μ0 ^ 2) / (2 * σ ^ 2))

theorem normDens_eq_gaussianPDFReal (σ μ : ℝ) :
    normDens σ μ = gaussianPDFReal μ (σ ^ 2).toNNReal := by
  funext x
  simp only [normDens, gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg σ)]
  rw [div_eq_inv_mul]

theorem normDens_pos {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) : 0 < normDens σ μ x :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by positivity))

theorem normDens_ratio {σ : ℝ} (hσ : 0 < σ) (μ0 μ1 x : ℝ) :
    normDens σ μ1 x = normRatio σ μ0 μ1 x * normDens σ μ0 x := by
  simp only [normDens, normRatio, mul_div_assoc']
  congr 1
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

theorem normRatio_strictMono {σ μ0 μ1 : ℝ} (hσ : 0 < σ) (hlt : μ0 < μ1) :
    StrictMono (normRatio σ μ0 μ1) := by
  intro s t hst
  apply Real.exp_lt_exp.2
  have : (μ1 - μ0) * s / σ ^ 2 < (μ1 - μ0) * t / σ ^ 2 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hst (by linarith)) (by positivity)
  linarith

/-- **Normal MLR** in `T(x) = x`. -/
theorem normal_hasMLR {σ : ℝ} (hσ : 0 < σ) : HasMLR (fun μ => normDens σ μ) id := by
  intro μ0 _ μ1 _ hlt
  exact ⟨normRatio σ μ0 μ1, (normRatio_strictMono hσ hlt).monotone,
    fun _ => (Real.exp_pos _).le, fun x => normDens_ratio hσ μ0 μ1 x⟩

theorem normal_isDensityFamily {σ : ℝ} (hσ : 0 < σ) :
    IsDensityFamily volume Set.univ (fun μ => normDens σ μ) where
  nonneg _ _ x := (normDens_pos hσ _ x).le
  integrable μ _ := by rw [normDens_eq_gaussianPDFReal]; exact integrable_gaussianPDFReal _ _
  integral_one μ _ := by
    rw [normDens_eq_gaussianPDFReal]
    exact integral_gaussianPDFReal_eq_one _ (by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity)

/-- **UMP one-sided Normal test** `1{x > c}` for `H0 : μ ≤ μ0` vs `H1 : μ > μ0`. -/
theorem normal_ump {σ : ℝ} (hσ : 0 < σ) (c μ0 : ℝ) :
    (∀ μ ≤ μ0, testSize volume (normDens σ μ) (threshTest id c) ≤
        testSize volume (normDens σ μ0) (threshTest id c)) ∧
    ∀ phi : ℝ → ℝ, IsTest phi → Measurable phi →
      (∀ μ ≤ μ0, testSize volume (normDens σ μ) phi ≤
        testSize volume (normDens σ μ0) (threshTest id c)) →
      ∀ μ1, μ0 < μ1 → testPower volume (normDens σ μ1) phi ≤
        testPower volume (normDens σ μ1) (threshTest id c) := by
  have h := karlin_rubin_ump (normal_isDensityFamily hσ) (normal_hasMLR hσ)
    (threshTest_isThreshold id c) (measurable_threshTest measurable_id c) (Set.mem_univ μ0)
  exact ⟨fun μ hle => h.1 μ (Set.mem_univ _) hle,
    fun phi hphi hm hlev μ1 hlt => h.2 phi hphi hm (fun μ _ hle => hlev μ hle) μ1
      (Set.mem_univ _) hlt⟩

end Normal

/-! ## 5. Binomial family on `Fin (n+1)` with counting measure -/

section Binomial

theorem integral_count_fin {n : ℕ} (f : Fin n → ℝ) :
    ∫ x, f x ∂(Measure.count : Measure (Fin n)) = ∑ x, f x := by
  rw [integral_fintype (Integrable.of_finite)]
  simp [Measure.real]

/-- Binomial(`n, p`) pmf at `s`. -/
noncomputable def binDens (n : ℕ) (p : ℝ) (s : Fin (n + 1)) : ℝ :=
  (n.choose s : ℝ) * p ^ (s : ℕ) * (1 - p) ^ (n - s)

/-- Odds ratio base `r = p1 (1 - p0) / (p0 (1 - p1))`. -/
noncomputable def binOdds (p0 p1 : ℝ) : ℝ := p1 * (1 - p0) / (p0 * (1 - p1))

/-- Binomial likelihood ratio factor `((1-p1)/(1-p0))^n · r^t`. -/
noncomputable def binRatio (n : ℕ) (p0 p1 t : ℝ) : ℝ :=
  ((1 - p1) / (1 - p0)) ^ n * binOdds p0 p1 ^ t

theorem one_le_binOdds {p0 p1 : ℝ} (h0 : 0 < p0) (hlt : p0 < p1) (h1 : p1 < 1) :
    1 ≤ binOdds p0 p1 := by
  rw [binOdds, one_le_div (mul_pos h0 (by linarith))]
  nlinarith

theorem binOdds_lt_one {p0 p1 : ℝ} (h0 : 0 < p1) (hlt : p1 < p0) (h1 : p0 < 1) :
    binOdds p0 p1 < 1 := by
  rw [binOdds, div_lt_one (mul_pos (by linarith) (by linarith))]
  nlinarith

theorem binRatio_monotone {n : ℕ} {p0 p1 : ℝ} (h0 : 0 < p0) (hlt : p0 < p1) (h1 : p1 < 1) :
    Monotone (binRatio n p0 p1) := fun s t hst =>
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_binOdds h0 hlt h1) hst)
    (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)

/-- With `p1 < p0` the binomial ratio is strictly DEcreasing in `s` (MLR in `-s`). -/
theorem binRatio_strictAnti {n : ℕ} {p0 p1 : ℝ} (h0 : 0 < p1) (hlt : p1 < p0) (h1 : p0 < 1) :
    StrictAnti (binRatio n p0 p1) := fun s t hst =>
  mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_gt (by
      rw [binOdds]; exact div_pos (mul_pos h0 (by linarith)) (mul_pos (by linarith) (by linarith)))
      (binOdds_lt_one h0 hlt h1) hst)
    (pow_pos (div_pos (by linarith) (by linarith)) _)

theorem binRatio_nonneg {n : ℕ} {p0 p1 : ℝ} (h0 : 0 < p0) (hlt : p0 < p1) (h1 : p1 < 1)
    (t : ℝ) : 0 ≤ binRatio n p0 p1 t :=
  mul_nonneg (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)
    (Real.rpow_nonneg (by linarith [one_le_binOdds h0 hlt h1]) _)

theorem binDens_ratio {n : ℕ} {p0 p1 : ℝ} (h0 : 0 < p0) (hp0 : p0 < 1) (hp1 : p1 < 1)
    (s : Fin (n + 1)) : binDens n p1 s = binRatio n p0 p1 (s : ℕ) * binDens n p0 s := by
  have hs : (s : ℕ) ≤ n := Nat.lt_succ_iff.1 s.2
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hs
  simp only [binDens, binRatio, binOdds, Real.rpow_natCast]
  rw [show n - (s : ℕ) = m by omega,
    show ((1 - p1) / (1 - p0)) ^ n = ((1 - p1) / (1 - p0)) ^ ((s : ℕ) + m) by rw [← hm]]
  generalize (n.choose s : ℝ) = C
  generalize (s : ℕ) = j
  rw [pow_add, div_pow, div_pow, div_pow, mul_pow, mul_pow]
  have : (1 - p0) ≠ 0 := by linarith
  have : (1 - p1) ≠ 0 := by linarith
  field_simp

/-- **Binomial MLR** in `T(s) = s` on `0 < p < 1`. -/
theorem binom_hasMLROn (n : ℕ) :
    HasMLROn (Set.Ioo 0 1) (fun p => binDens n p) (fun s : Fin (n + 1) => ((s : ℕ) : ℝ)) := by
  intro p0 hp0 p1 hp1 hlt
  exact ⟨binRatio n p0 p1, binRatio_monotone hp0.1 hlt hp1.2,
    binRatio_nonneg hp0.1 hlt hp1.2, fun s => binDens_ratio hp0.1 hp0.2 hp1.2 s⟩

theorem binDens_sum (n : ℕ) (p : ℝ) : ∑ s, binDens n p s = 1 := by
  have h := (add_pow p (1 - p) n).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h, ← Fin.sum_univ_eq_sum_range (fun s => p ^ s * (1 - p) ^ (n - s) * (n.choose s : ℝ))]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [binDens]; ring

theorem binom_isDensityFamily (n : ℕ) :
    IsDensityFamily (Measure.count : Measure (Fin (n + 1))) (Set.Ioo 0 1)
      (fun p => binDens n p) where
  nonneg p hp s := by
    unfold binDens
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1.le _))
      (pow_nonneg (by linarith [hp.2]) _)
  integrable _ _ := Integrable.of_finite
  integral_one p _ := by rw [integral_count_fin]; exact binDens_sum n p

/-- **UMP one-sided binomial test** `1{s > c}` for `H0 : p ≤ p0` vs `H1 : p > p0`. -/
theorem binom_ump (n : ℕ) (c : ℝ) {p0 : ℝ} (hp0 : p0 ∈ Set.Ioo (0 : ℝ) 1) :
    let T : Fin (n + 1) → ℝ := fun s => ((s : ℕ) : ℝ)
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, p ≤ p0 → testSize Measure.count (binDens n p) (threshTest T c) ≤
        testSize Measure.count (binDens n p0) (threshTest T c)) ∧
    ∀ phi : Fin (n + 1) → ℝ, IsTest phi → Measurable phi →
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, p ≤ p0 → testSize Measure.count (binDens n p) phi ≤
        testSize Measure.count (binDens n p0) (threshTest T c)) →
      ∀ p1 ∈ Set.Ioo (0 : ℝ) 1, p0 < p1 → testPower Measure.count (binDens n p1) phi ≤
        testPower Measure.count (binDens n p1) (threshTest T c) :=
  karlin_rubin_ump (binom_isDensityFamily n) (binom_hasMLROn n) (threshTest_isThreshold _ c)
    (measurable_of_finite _) hp0

end Binomial

/-! ## 6. Concrete 3-point example -/

section Example

/-- Null pmf `(1/2, 3/10, 1/5)`. -/
noncomputable def exF0 : Fin 3 → ℝ := ![1 / 2, 3 / 10, 1 / 5]
/-- Alternative pmf `(1/10, 3/10, 3/5)`; likelihood ratios `1/5, 1, 3`. -/
noncomputable def exF1 : Fin 3 → ℝ := ![1 / 10, 3 / 10, 3 / 5]
/-- NP test: reject only at the point with likelihood ratio 3. -/
noncomputable def exNP : Fin 3 → ℝ := ![0, 0, 1]
/-- A non-NP test of the same size: reject at the middle point with probability 2/3. -/
noncomputable def exBad : Fin 3 → ℝ := ![0, 2 / 3, 0]

theorem ex_isNPTest : IsNPTest exF0 exF1 2 exNP := by
  refine ⟨by norm_num, fun i => ?_, fun i => ?_⟩
  · fin_cases i <;> simp [exNP]
  · fin_cases i <;> simp [exF0, exF1, exNP] <;> norm_num

theorem ex_isTest_bad : IsTest exBad := fun i => by fin_cases i <;> norm_num [exBad]

theorem ex_f0_sum : ∫ i, exF0 i ∂(Measure.count : Measure (Fin 3)) = 1 := by
  rw [integral_count_fin, Fin.sum_univ_three]; simp [exF0]; norm_num

theorem ex_f1_sum : ∫ i, exF1 i ∂(Measure.count : Measure (Fin 3)) = 1 := by
  rw [integral_count_fin, Fin.sum_univ_three]; simp [exF1]; norm_num

theorem ex_size_np : testSize Measure.count exF0 exNP = 1 / 5 := by
  rw [testSize, integral_count_fin, Fin.sum_univ_three]; simp [exF0, exNP]

theorem ex_power_np : testPower Measure.count exF1 exNP = 3 / 5 := by
  rw [testPower, integral_count_fin, Fin.sum_univ_three]; simp [exF1, exNP]

theorem ex_size_bad : testSize Measure.count exF0 exBad = 1 / 5 := by
  rw [testSize, integral_count_fin, Fin.sum_univ_three]; simp [exF0, exBad]; norm_num

theorem ex_power_bad : testPower Measure.count exF1 exBad = 1 / 5 := by
  rw [testPower, integral_count_fin, Fin.sum_univ_three]; simp [exF1, exBad]; norm_num

/-- The NP test strictly beats the same-size non-NP test; also obtained from `np_optimal`. -/
theorem ex_np_beats_bad :
    testPower Measure.count exF1 exBad < testPower Measure.count exF1 exNP ∧
      testPower Measure.count exF1 exBad ≤ testPower Measure.count exF1 exNP := by
  refine ⟨by rw [ex_power_bad, ex_power_np]; norm_num, ?_⟩
  exact np_optimal ex_isNPTest (measurable_of_finite _) ex_isTest_bad (measurable_of_finite _)
    Integrable.of_finite Integrable.of_finite (by rw [ex_size_bad, ex_size_np])

/-- Power exceeds size for the NP test (`1/5 ≤ 3/5`), via `np_power_ge_size`. -/
theorem ex_power_ge_size :
    testSize Measure.count exF0 exNP ≤ testPower Measure.count exF1 exNP :=
  np_power_ge_size ex_isNPTest (measurable_of_finite _)
    (fun i => by fin_cases i <;> norm_num [exF0])
    Integrable.of_finite Integrable.of_finite ex_f0_sum ex_f1_sum

end Example

end StatKit.HypothesisTesting
