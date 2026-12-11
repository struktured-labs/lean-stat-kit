import Mathlib
import StatKit.BetaBernoulli

/-!
# StatKit.DecisionTheory: Bayesian decision theory and proper scoring rules

* **Squared error / bias-variance** (`integral_sq_sub_eq`): for `θ ∈ L²(μ)`,
  `∫ (θ - a)² = Var θ + (a - E θ)²`; hence the mean is the unique Bayes action
  (`mean_optimal`, `mean_optimal_eq_iff`, `mean_optimal_lt`).
* **Absolute error / median** (`median_optimal`): any median `m`
  (`μ{θ ≤ m} ≥ 1/2`, `μ{θ ≥ m} ≥ 1/2`) minimises `a ↦ ∫ |θ - a|` for integrable `θ`.
* **Asymmetric binary decisions** (`actOptimal_iff`): with costs `cFP, cFN > 0`, acting is
  Bayes-optimal iff `p ≥ cFP / (cFP + cFN)`; Beta-Bernoulli instantiation
  (`beta_act_iff`): act iff `(a + s) / (a + b + n) ≥ cFP / (cFP + cFN)`, where the posterior
  expected losses are computed as integrals against the exact posterior
  (`posterior_expected_loss_act`, `posterior_expected_loss_wait`).
* **Proper scoring rules**: Brier excess `= (p - q)²` (strictly proper,
  `brierExcess_eq`, `brierExcess_eq_zero_iff`); discrete KL / Gibbs' inequality
  (`klDiv_nonneg`, `klDiv_eq_zero_iff`), i.e. the log score is strictly proper.
* Concrete examples: threshold `1/4` for `cFP = 1, cFN = 3`; Beta(1,1) with 1 success in 5
  trials gives posterior mean `2/7 > 1/4`, so act; Brier excess `1/16` at `q = 3/4, p = 1/2`.

Not covered: general (non-finite) decision spaces, minimax / admissibility, continuous KL.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal

namespace StatKit.DecisionTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## 1. Squared-error loss: bias-variance and the posterior mean -/

/-- **Bias-variance decomposition**: `∫ (θ - a)² = Var θ + (a - E θ)²`. -/
theorem integral_sq_sub_eq {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ}
    (h : MemLp θ 2 μ) (a : ℝ) :
    ∫ ω, (θ ω - a) ^ 2 ∂μ = variance θ μ + (a - ∫ ω, θ ω ∂μ) ^ 2 := by
  have hi : Integrable θ μ := h.integrable one_le_two
  have hi2 : Integrable (fun ω => θ ω ^ 2) μ := h.integrable_sq
  have hexp : (fun ω => (θ ω - a) ^ 2) = fun ω => (θ ω ^ 2 - 2 * a * θ ω) + a ^ 2 := by
    funext ω; ring
  have hf : Integrable (fun ω => θ ω ^ 2 - 2 * a * θ ω) μ := hi2.sub (hi.const_mul _)
  rw [hexp, integral_add hf (integrable_const _), integral_sub hi2 (hi.const_mul _), integral_const_mul, integral_const, variance_eq_sub h]
  simp only [Pi.pow_apply, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- `∫ (θ - E θ)² = Var θ`. -/
theorem integral_sq_sub_mean {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ}
    (h : MemLp θ 2 μ) : ∫ ω, (θ ω - ∫ ω, θ ω ∂μ) ^ 2 ∂μ = variance θ μ := by
  rw [integral_sq_sub_eq h]; simp

/-- **Bayes optimality of the mean** under squared error. -/
theorem mean_optimal {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ}
    (h : MemLp θ 2 μ) (a : ℝ) :
    ∫ ω, (θ ω - ∫ ω, θ ω ∂μ) ^ 2 ∂μ ≤ ∫ ω, (θ ω - a) ^ 2 ∂μ := by
  rw [integral_sq_sub_mean h, integral_sq_sub_eq h]
  linarith [sq_nonneg (a - ∫ ω, θ ω ∂μ)]

/-- Uniqueness: the squared-error risk of `a` equals the minimum iff `a = E θ`. -/
theorem mean_optimal_eq_iff {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ}
    (h : MemLp θ 2 μ) (a : ℝ) :
    ∫ ω, (θ ω - a) ^ 2 ∂μ = ∫ ω, (θ ω - ∫ ω, θ ω ∂μ) ^ 2 ∂μ ↔ a = ∫ ω, θ ω ∂μ := by
  rw [integral_sq_sub_mean h, integral_sq_sub_eq h]
  constructor
  · intro he
    have : (a - ∫ ω, θ ω ∂μ) ^ 2 = 0 := by linarith
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro he; rw [he]; simp

/-- Strict optimality: any `a ≠ E θ` has strictly larger squared-error risk. -/
theorem mean_optimal_lt {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ}
    (h : MemLp θ 2 μ) {a : ℝ} (ha : a ≠ ∫ ω, θ ω ∂μ) :
    ∫ ω, (θ ω - ∫ ω, θ ω ∂μ) ^ 2 ∂μ < ∫ ω, (θ ω - a) ^ 2 ∂μ :=
  lt_of_le_of_ne (mean_optimal h a) fun he => ha ((mean_optimal_eq_iff h a).1 he.symm)

/-! ## 2. Absolute-error loss: medians -/

/-- `m` is a median of `θ` under `μ`. -/
def IsMedian (μ : Measure Ω) (θ : Ω → ℝ) (m : ℝ) : Prop :=
  1 / 2 ≤ μ {ω | θ ω ≤ m} ∧ 1 / 2 ≤ μ {ω | m ≤ θ ω}

theorem half_le_real {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω}
    (h : 1 / 2 ≤ μ s) : (1 / 2 : ℝ) ≤ μ.real s := by
  have := ENNReal.toReal_mono (measure_ne_top μ s) h
  simpa [Measure.real] using this

/-- Integral of `|θ - m| + d (2·1_S - 1)`. -/
theorem integral_abs_add_indicator {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ}
    (hθ : Integrable θ μ) {S : Set Ω} (hS : MeasurableSet S) (m d : ℝ) :
    ∫ ω, (|θ ω - m| + d * (2 * S.indicator 1 ω - 1)) ∂μ =
      ∫ ω, |θ ω - m| ∂μ + d * (2 * μ.real S - 1) := by
  have hA : Integrable (fun ω => |θ ω - m|) μ := (hθ.sub (integrable_const m)).abs
  have hI : Integrable (S.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hS
  have hB : Integrable (fun ω => d * (2 * S.indicator 1 ω - 1)) μ :=
    ((hI.const_mul 2).sub (integrable_const 1)).const_mul d
  rw [integral_add hA hB, integral_const_mul, integral_sub (hI.const_mul 2) (integrable_const 1),
    integral_const_mul, integral_indicator_one hS]
  simp

theorem median_optimal_of_measurable {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ}
    (hθm : Measurable θ) (hθ : Integrable θ μ) {m : ℝ} (hmed : IsMedian μ θ m) (a : ℝ) :
    ∫ ω, |θ ω - m| ∂μ ≤ ∫ ω, |θ ω - a| ∂μ := by
  have hAa : Integrable (fun ω => |θ ω - a|) μ := (hθ.sub (integrable_const a)).abs
  rcases le_total m a with hma | ham
  · set S := {ω | θ ω ≤ m}
    have hS : MeasurableSet S := measurableSet_le hθm measurable_const
    have hS2 := half_le_real (μ := μ) hmed.1
    have hpt : ∀ ω, |θ ω - m| + (a - m) * (2 * S.indicator 1 ω - 1) ≤ |θ ω - a| := by
      intro ω
      by_cases hx : θ ω ≤ m
      · rw [Set.indicator_of_mem (show ω ∈ S from hx), abs_of_nonpos (by linarith : θ ω - m ≤ 0),
          abs_of_nonpos (by linarith : θ ω - a ≤ 0)]
        simp only [Pi.one_apply]; linarith
      · rw [Set.indicator_of_notMem (show ω ∉ S from hx),
          abs_of_pos (by linarith : 0 < θ ω - m)]
        have := le_abs_self (θ ω - a)
        linarith
    have hB : Integrable (fun ω => |θ ω - m| + (a - m) * (2 * S.indicator 1 ω - 1)) μ :=
      ((hθ.sub (integrable_const m)).abs).add
        ((((integrable_const (1 : ℝ)).indicator hS).const_mul 2).sub (integrable_const 1)
          |>.const_mul (a - m))
    have h1 := integral_mono hB hAa hpt
    rw [integral_abs_add_indicator hθ hS] at h1
    nlinarith
  · set S := {ω | m ≤ θ ω}
    have hS : MeasurableSet S := measurableSet_le measurable_const hθm
    have hS2 := half_le_real (μ := μ) hmed.2
    have hpt : ∀ ω, |θ ω - m| + (m - a) * (2 * S.indicator 1 ω - 1) ≤ |θ ω - a| := by
      intro ω
      by_cases hx : m ≤ θ ω
      · rw [Set.indicator_of_mem (show ω ∈ S from hx), abs_of_nonneg (by linarith : 0 ≤ θ ω - m),
          abs_of_nonneg (by linarith : 0 ≤ θ ω - a)]
        simp only [Pi.one_apply]; linarith
      · rw [Set.indicator_of_notMem (show ω ∉ S from hx),
          abs_of_neg (by linarith : θ ω - m < 0)]
        have := neg_abs_le (θ ω - a)
        linarith
    have hB : Integrable (fun ω => |θ ω - m| + (m - a) * (2 * S.indicator 1 ω - 1)) μ :=
      ((hθ.sub (integrable_const m)).abs).add
        ((((integrable_const (1 : ℝ)).indicator hS).const_mul 2).sub (integrable_const 1)
          |>.const_mul (m - a))
    have h1 := integral_mono hB hAa hpt
    rw [integral_abs_add_indicator hθ hS] at h1
    nlinarith

/-- **Posterior median optimality**: any median minimises the expected absolute error. -/
theorem median_optimal {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ}
    (hθ : Integrable θ μ) {m : ℝ} (hmed : IsMedian μ θ m) (a : ℝ) :
    ∫ ω, |θ ω - m| ∂μ ≤ ∫ ω, |θ ω - a| ∂μ := by
  set θ' := hθ.1.mk θ
  have hae : θ =ᵐ[μ] θ' := hθ.1.ae_eq_mk
  have hθ'm : Measurable θ' := hθ.1.stronglyMeasurable_mk.measurable
  have hθ' : Integrable θ' μ := hθ.congr hae
  have hset : ∀ (P : ℝ → Prop), {ω | P (θ ω)} =ᵐ[μ] {ω | P (θ' ω)} := fun P =>
    hae.mono fun ω hω => by
      change P (θ ω) = P (θ' ω)
      rw [hω]
  have hmed' : IsMedian μ θ' m :=
    ⟨(measure_congr (hset (· ≤ m))) ▸ hmed.1, (measure_congr (hset (m ≤ ·))) ▸ hmed.2⟩
  have hc : ∀ c : ℝ, ∫ ω, |θ ω - c| ∂μ = ∫ ω, |θ' ω - c| ∂μ := fun c =>
    integral_congr_ae (hae.mono fun ω hω => by simp only [hω])
  rw [hc, hc]
  exact median_optimal_of_measurable hθ'm hθ' hmed' a

/-! ## 3. Asymmetric binary decisions -/

/-- Expected loss of acting (false-positive cost if the state is negative). -/
def lossAct (cFP p : ℝ) : ℝ := (1 - p) * cFP

/-- Expected loss of not acting (false-negative cost if the state is positive). -/
def lossWait (cFN p : ℝ) : ℝ := p * cFN

/-- Acting is Bayes-optimal (weakly). -/
def ActOptimal (cFP cFN p : ℝ) : Prop := lossAct cFP p ≤ lossWait cFN p

/-- Acting threshold `cFP / (cFP + cFN)`. -/
noncomputable def threshold (cFP cFN : ℝ) : ℝ := cFP / (cFP + cFN)

/-- **Bayes-optimal binary action**: act iff `p ≥ cFP / (cFP + cFN)`. -/
theorem actOptimal_iff {cFP cFN : ℝ} (hFP : 0 < cFP) (hFN : 0 < cFN) (p : ℝ) :
    ActOptimal cFP cFN p ↔ threshold cFP cFN ≤ p := by
  unfold ActOptimal lossAct lossWait threshold
  rw [div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Strictly below the threshold, not acting is strictly better. -/
theorem wait_strict_of_lt {cFP cFN : ℝ} (hFP : 0 < cFP) (hFN : 0 < cFN) {p : ℝ}
    (hp : p < threshold cFP cFN) : lossWait cFN p < lossAct cFP p := by
  unfold lossAct lossWait
  unfold threshold at hp
  rw [lt_div_iff₀ (by positivity)] at hp
  linarith

theorem threshold_mem {cFP cFN : ℝ} (hFP : 0 < cFP) (hFN : 0 < cFN) :
    0 < threshold cFP cFN ∧ threshold cFP cFN < 1 := by
  unfold threshold
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]; linarith

open StatKit.BetaBernoulli in
theorem integrable_id_posterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : List Bool) :
    Integrable (fun θ : ℝ => θ) (posterior a b d) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [posterior_mean ha hb]
  have : 0 < a + d.count true := by positivity
  positivity

open StatKit.BetaBernoulli in
/-- Posterior expected loss of acting: `∫ (1 - θ) cFP d(posterior) = (1 - E θ) cFP`. -/
theorem posterior_expected_loss_act {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : List Bool)
    (cFP : ℝ) :
    ∫ θ, (1 - θ) * cFP ∂(posterior a b d) = lossAct cFP (∫ θ, θ ∂(posterior a b d)) := by
  have := isProbabilityMeasure_posterior ha hb d
  have hi := integrable_id_posterior ha hb d
  rw [integral_mul_const, integral_sub (integrable_const 1) hi]
  simp [lossAct]

open StatKit.BetaBernoulli in
/-- Posterior expected loss of not acting: `∫ θ cFN d(posterior) = E θ · cFN`. -/
theorem posterior_expected_loss_wait {a b : ℝ} (d : List Bool) (cFN : ℝ) :
    ∫ θ, θ * cFN ∂(posterior a b d) = lossWait cFN (∫ θ, θ ∂(posterior a b d)) := by
  rw [integral_mul_const]; rfl

open StatKit.BetaBernoulli in
/-- **Beta-Bernoulli decision rule**: under a `Beta(a, b)` prior and data `d` with `s`
successes in `n` trials, acting is Bayes-optimal iff
`(a + s) / (a + b + n) ≥ cFP / (cFP + cFN)`. -/
theorem beta_act_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : List Bool) {cFP cFN : ℝ}
    (hFP : 0 < cFP) (hFN : 0 < cFN) :
    ActOptimal cFP cFN (∫ θ, θ ∂(posterior a b d)) ↔
      cFP / (cFP + cFN) ≤ (a + d.count true) / (a + b + d.length) := by
  rw [actOptimal_iff hFP hFN, posterior_mean ha hb]; rfl

/-! ## 4. Proper scoring rules -/

/-- Brier score of forecast `p` for outcome `y`. -/
def brierScore (p y : ℝ) : ℝ := (p - y) ^ 2

/-- Expected Brier score of forecast `p` when the outcome is Bernoulli(`q`). -/
def expectedBrier (q p : ℝ) : ℝ := q * brierScore p 1 + (1 - q) * brierScore p 0

/-- Expected Brier excess of forecasting `p` instead of the truth `q`. -/
def brierExcess (q p : ℝ) : ℝ := expectedBrier q p - expectedBrier q q

theorem brierExcess_eq (q p : ℝ) : brierExcess q p = (p - q) ^ 2 := by
  unfold brierExcess expectedBrier brierScore; ring

theorem brierExcess_expand (q p : ℝ) :
    q * (p - 1) ^ 2 + (1 - q) * p ^ 2 - (q * (q - 1) ^ 2 + (1 - q) * q ^ 2) = (p - q) ^ 2 := by
  ring

theorem brierExcess_nonneg (q p : ℝ) : 0 ≤ brierExcess q p := by
  rw [brierExcess_eq]; exact sq_nonneg _

/-- **Brier is strictly proper**: zero excess iff the forecast is the truth. -/
theorem brierExcess_eq_zero_iff (q p : ℝ) : brierExcess q p = 0 ↔ p = q := by
  rw [brierExcess_eq, sq_eq_zero_iff, sub_eq_zero]

theorem brier_optimal (q p : ℝ) : expectedBrier q q ≤ expectedBrier q p := by
  have := brierExcess_nonneg q p
  unfold brierExcess at this; linarith

/-- Discrete KL divergence with the `0 log 0 = 0` convention. -/
noncomputable def klDiv {k : ℕ} (q p : Fin k → ℝ) : ℝ :=
  ∑ i, if q i = 0 then 0 else q i * Real.log (q i / p i)

theorem kl_term_ge {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) :
    q - p ≤ (if q = 0 then 0 else q * Real.log (q / p)) := by
  split_ifs with h0
  · linarith
  · have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm h0)
    have hl := Real.log_le_sub_one_of_pos (div_pos hp hq')
    have he : Real.log (q / p) = -Real.log (p / q) := by rw [← Real.log_inv, inv_div]
    have hm : q * (p / q - 1) = p - q := by field_simp
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hl hq'.le]

theorem kl_term_gt {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) (hne : q ≠ p) :
    q - p < (if q = 0 then 0 else q * Real.log (q / p)) := by
  split_ifs with h0
  · linarith
  · have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm h0)
    have hne' : p / q ≠ 1 := by
      intro h; rw [div_eq_one_iff_eq hq'.ne'] at h; exact hne h.symm
    have hl := Real.log_lt_sub_one_of_pos (div_pos hp hq') hne'
    have he : Real.log (q / p) = -Real.log (p / q) := by rw [← Real.log_inv, inv_div]
    have hm : q * (p / q - 1) = p - q := by field_simp
    rw [he]
    nlinarith [mul_lt_mul_of_pos_left hl hq']

/-- **Gibbs' inequality**: `KL(q ‖ p) ≥ 0`. -/
theorem klDiv_nonneg {k : ℕ} {q p : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (hq1 : ∑ i, q i = 1) (hp1 : ∑ i, p i = 1) : 0 ≤ klDiv q p := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ univ) => kl_term_ge (hq i) (hp i)
  rw [sum_sub_distrib, hq1, hp1, sub_self] at h
  exact h

/-- **Strict propriety of the log score**: `KL(q ‖ p) = 0` iff `q = p`. -/
theorem klDiv_eq_zero_iff {k : ℕ} {q p : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (hq1 : ∑ i, q i = 1) (hp1 : ∑ i, p i = 1) : klDiv q p = 0 ↔ ∀ i, q i = p i := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    obtain ⟨j, hj⟩ := hne
    have h := Finset.sum_lt_sum (fun i (_ : i ∈ univ) => kl_term_ge (hq i) (hp i))
      ⟨j, mem_univ j, kl_term_gt (hq j) (hp j) hj⟩
    rw [sum_sub_distrib, hq1, hp1, sub_self] at h
    unfold klDiv at h0
    linarith
  · intro he
    unfold klDiv
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h0
    · rfl
    · rw [he i, div_self (hp i).ne', Real.log_one, mul_zero]

/-- Expected log score `∑ qᵢ log pᵢ` is maximised at the truth (over positive `q`). -/
theorem log_score_optimal {k : ℕ} {q p : Fin k → ℝ} (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 < p i)
    (hq1 : ∑ i, q i = 1) (hp1 : ∑ i, p i = 1) :
    ∑ i, q i * Real.log (p i) ≤ ∑ i, q i * Real.log (q i) := by
  have h := klDiv_nonneg (fun i => (hq i).le) hp hq1 hp1
  unfold klDiv at h
  have hterm : ∀ i, (if q i = 0 then 0 else q i * Real.log (q i / p i)) =
      q i * Real.log (q i) - q i * Real.log (p i) := by
    intro i
    simp only [(hq i).ne', ↓reduceIte, Real.log_div (hq i).ne' (hp i).ne']; ring
  simp only [hterm, sum_sub_distrib] at h
  linarith

/-! ## 5. Concrete examples -/

/-- `cFP = 1, cFN = 3` gives threshold `1/4`. -/
theorem example_threshold : threshold 1 3 = 1 / 4 := by
  unfold threshold; norm_num

/-- The example data set: 1 success in 5 trials. -/
def exData : List Bool := [true, false, false, false, false]

open StatKit.BetaBernoulli in
/-- Beta(1,1) prior, 1 success in 5 trials: posterior mean `2/7`. -/
theorem example_posterior_mean : ∫ θ, θ ∂(posterior 1 1 exData) = 2 / 7 := by
  rw [posterior_mean one_pos one_pos]; simp [exData]; norm_num

open StatKit.BetaBernoulli in
/-- ... and `2/7 > 1/4`, so acting is Bayes-optimal with `cFP = 1, cFN = 3`. -/
theorem example_act : ActOptimal 1 3 (∫ θ, θ ∂(posterior 1 1 exData)) := by
  rw [actOptimal_iff one_pos (by norm_num), example_posterior_mean, example_threshold]
  norm_num

open StatKit.BetaBernoulli in
/-- With `cFP = 1, cFN = 2` (threshold `1/3 > 2/7`), not acting is strictly better. -/
theorem example_wait :
    lossWait 2 (∫ θ, θ ∂(posterior 1 1 exData)) < lossAct 1 (∫ θ, θ ∂(posterior 1 1 exData)) := by
  rw [example_posterior_mean]; unfold lossWait lossAct; norm_num

/-- Brier excess for `q = 3/4, p = 1/2` is `1/16`. -/
theorem example_brier : brierExcess (3 / 4) (1 / 2) = 1 / 16 := by
  rw [brierExcess_eq]; norm_num

/-- `KL(q ‖ q) = 0` for the uniform distribution on two points. -/
theorem example_kl_self : klDiv (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] = 0 :=
  (klDiv_eq_zero_iff (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num) (by simp [Fin.sum_univ_two]; norm_num)).2
    fun _ => rfl

end StatKit.DecisionTheory
