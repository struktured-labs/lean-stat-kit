/-
  StatKit.BetaBernoulli: EXACT Beta-Bernoulli conjugacy, from a concrete dataset to its posterior.

  Model.  Parameter `θ ∈ (0,1)`, prior `Beta(a,b)` = Mathlib's `ProbabilityTheory.betaMeasure a b`
  (Lebesgue measure with density `betaPDF a b`), `a, b > 0`.  A dataset is `d : List Bool`
  (`true` = success); its likelihood is `lik θ d = ∏ (if x then θ else 1 - θ)` (i.i.d. Bernoulli(θ)).
  The posterior is DEFINED by Bayes' rule as a measure:
      `posterior a b d = (∫⁻ lik d ∂prior)⁻¹ • prior.withDensity (lik d)`.

  Headlines.
  * `lik_eq`:                    `lik θ d = θ ^ s * (1 - θ) ^ (n - s)`  (s = #successes, n = length).
  * `betaPDFReal_mul_lik`:       density-level conjugacy: prior density × likelihood
                                 = evidence × `Beta(a+s, b+n-s)` density, pointwise on ℝ.
  * `marginal_eq`:               the marginal likelihood is `B(a+s, b+n-s) / B(a,b)`.
  * `posterior_eq_betaMeasure`:  `posterior a b d = betaMeasure (a + s) (b + (n - s))` (measures on ℝ).
  * `posterior_perm`, `posterior_eq_of_stats`: the posterior depends on the data only via `(s, n)`.
  * `posterior_append`:          updating on `d₁` then on `d₂` (the `d₁` posterior as new prior)
                                 = updating once on `d₁ ++ d₂`.
  * `sequential_eq_batch`:       hyperparameter form: folding the one-point update over the data
                                 equals the batch update `(a + s, b + (n - s))`, over any field.
  * `integral_betaMeasure`:      mean of `Beta(a,b)` is `a / (a + b)`.
  * `posterior_mean`:            `∫ θ ∂posterior = (a + s) / (a + b + n)`.
  * `predictive_eq`:             `P(next = 1 | d) := marginal (d ++ [true]) / marginal d`
                                 `= (a + s) / (a + b + n)` = the posterior mean (`predictive_eq_posterior_mean`).
  * `mean_sub_freq_tendsto_zero`: `(a + s_n)/(a + b + n) - s_n / n → 0` for any success counts `s_n ≤ n`.
  * exact-ℚ dataset-to-posterior examples (`ex_uniform`, `ex_beta23`, `ex_jeffreys`) and the
    measure-level example `ex_uniform_measure` (Beta(1,1), data 1,0,1,1 gives Beta(4,2), mean 2/3).

  Not covered: improper priors (a = 0 or b = 0), non-Bernoulli likelihoods, rates of
  concentration (only the mean's consistency is proved), floating-point evaluation of `B(·,·)`.
-/
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace StatKit.BetaBernoulli

/-! ## 1. Datasets, sufficient statistics, hyperparameter updates (any field) -/

/-- Beta hyperparameters `(a, b)`. -/
@[ext] structure Params (K : Type*) where
  a : K
  b : K
deriving DecidableEq

section Hyper

variable {K : Type*} [Field K]

/-- One-observation update: a success bumps `a`, a failure bumps `b`. -/
def update (p : Params K) (x : Bool) : Params K :=
  if x then ⟨p.a + 1, p.b⟩ else ⟨p.a, p.b + 1⟩

/-- Batch update with `s = #true`, `n - s = #false`. -/
def batch (p : Params K) (d : List Bool) : Params K :=
  ⟨p.a + (d.count true : K), p.b + (d.count false : K)⟩

/-- Sequential update: fold `update` over the data in order. -/
def sequential (p : Params K) (d : List Bool) : Params K := d.foldl update p

/-- Mean of `Beta(a,b)` as a function of the hyperparameters. -/
def mean (p : Params K) : K := p.a / (p.a + p.b)

theorem count_false_eq (d : List Bool) : d.count false = d.length - d.count true := by
  have := List.count_true_add_count_false d; omega

theorem batch_eq (p : Params K) (d : List Bool) :
    batch p d = ⟨p.a + (d.count true : K), p.b + ((d.length - d.count true : ℕ) : K)⟩ := by
  rw [batch, count_false_eq]

theorem sequential_eq_batch (p : Params K) (d : List Bool) : sequential p d = batch p d := by
  induction d generalizing p with
  | nil => simp [sequential, batch]
  | cons x d ih =>
    simp only [sequential, List.foldl_cons] at ih ⊢
    rw [ih]
    cases x <;> ext <;> simp [update, batch] <;> ring

theorem batch_append (p : Params K) (d₁ d₂ : List Bool) :
    batch (batch p d₁) d₂ = batch p (d₁ ++ d₂) := by
  ext <;> simp [batch, List.count_append] <;> ring

theorem batch_perm (p : Params K) {d d' : List Bool} (h : d.Perm d') : batch p d = batch p d' := by
  simp [batch, h.count_eq]

theorem sequential_perm (p : Params K) {d d' : List Bool} (h : d.Perm d') :
    sequential p d = sequential p d' := by
  rw [sequential_eq_batch, sequential_eq_batch, batch_perm p h]

theorem batch_eq_of_stats (p : Params K) {d d' : List Bool}
    (hs : d.count true = d'.count true) (hn : d.length = d'.length) : batch p d = batch p d' := by
  rw [batch_eq, batch_eq, hs, hn]

theorem mean_batch (p : Params K) (d : List Bool) :
    mean (batch p d) = (p.a + d.count true) / (p.a + p.b + d.length) := by
  simp only [mean, batch]
  congr 1
  rw [← List.count_true_add_count_false d]; push_cast; ring

end Hyper

/-! ### Exact-ℚ dataset-to-posterior examples -/

/-- Uniform prior Beta(1,1), data 1,0,1,1: posterior Beta(4,2), mean 2/3. -/
theorem ex_uniform :
    sequential (⟨1, 1⟩ : Params ℚ) [true, false, true, true] = ⟨4, 2⟩ ∧
      mean (sequential (⟨1, 1⟩ : Params ℚ) [true, false, true, true]) = 2 / 3 := by
  constructor <;> norm_num [sequential, update, mean]

/-- Beta(2,3), data 0,0,1,0,1: posterior Beta(4,6), mean 2/5. -/
theorem ex_beta23 :
    batch (⟨2, 3⟩ : Params ℚ) [false, false, true, false, true] = ⟨4, 6⟩ ∧
      mean (batch (⟨2, 3⟩ : Params ℚ) [false, false, true, false, true]) = 2 / 5 := by
  constructor <;> norm_num [batch, mean]

/-- Jeffreys prior Beta(1/2,1/2), data 1,1,1: posterior Beta(7/2,1/2), mean 7/8. -/
theorem ex_jeffreys :
    sequential (⟨1/2, 1/2⟩ : Params ℚ) [true, true, true] = ⟨7/2, 1/2⟩ ∧
      mean (sequential (⟨1/2, 1/2⟩ : Params ℚ) [true, true, true]) = 7 / 8 := by
  constructor <;> norm_num [sequential, update, mean]

/-- Order does not matter: two orderings of the same data give the same posterior `Beta(4,3)`. -/
theorem ex_order :
    sequential (⟨1, 1⟩ : Params ℚ) [true, true, false, false, true] = ⟨4, 3⟩ ∧
      sequential (⟨1, 1⟩ : Params ℚ) [false, true, false, true, true] = ⟨4, 3⟩ := by
  constructor <;> norm_num [sequential, update]

/-! ## 2. Likelihood and density-level conjugacy (over ℝ) -/

/-- Bernoulli likelihood of a dataset at parameter `θ`. -/
noncomputable def lik (θ : ℝ) (d : List Bool) : ℝ := (d.map fun x => if x then θ else 1 - θ).prod

theorem lik_eq (θ : ℝ) (d : List Bool) :
    lik θ d = θ ^ d.count true * (1 - θ) ^ d.count false := by
  induction d with
  | nil => simp [lik]
  | cons x d ih =>
    simp only [lik, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    cases x <;> simp [pow_succ] <;> ring

theorem lik_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (d : List Bool) : 0 ≤ lik θ d := by
  rw [lik_eq]; exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

theorem measurable_lik (d : List Bool) : Measurable fun θ => lik θ d := by
  simp_rw [lik_eq]; fun_prop

/-- The evidence (marginal likelihood) in closed form: `B(a+s, b+f) / B(a,b)`. -/
noncomputable def evidence (a b : ℝ) (s f : ℕ) : ℝ := beta (a + s) (b + f) / beta a b

theorem evidence_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s f : ℕ) : 0 < evidence a b s f :=
  div_pos (beta_pos (by positivity) (by positivity)) (beta_pos ha hb)

theorem betaPDFReal_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) : 0 ≤ betaPDFReal a b x := by
  by_cases h : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos h.1 h.2 ha hb).le
  · simp [betaPDFReal, h]

/-- Density-level conjugacy, pointwise on all of ℝ:
`Beta(a,b)` density × `θ^s (1-θ)^f` = evidence × `Beta(a+s, b+f)` density. -/
theorem betaPDFReal_mul_lik {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s f : ℕ) (x : ℝ) :
    betaPDFReal a b x * (x ^ s * (1 - x) ^ f) =
      evidence a b s f * betaPDFReal (a + s) (b + f) x := by
  have hB := beta_pos ha hb
  have hB' := beta_pos (α := a + s) (β := b + f) (by positivity) (by positivity)
  unfold betaPDFReal evidence
  split_ifs with h
  · obtain ⟨h0, h1⟩ := h
    have h1' : 0 < 1 - x := by linarith
    rw [show a + s - 1 = (a - 1) + s by ring, show b + f - 1 = (b - 1) + f by ring,
      Real.rpow_add_natCast h0.ne', Real.rpow_add_natCast h1'.ne']
    field_simp
  · simp

/-! ## 3. Posterior as a measure: Bayes' rule gives exactly `Beta(a+s, b+n-s)` -/

/-- Marginal likelihood `∫⁻ lik θ d ∂Beta(a,b)`. -/
noncomputable def marginal (a b : ℝ) (d : List Bool) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal (lik θ d) ∂(betaMeasure a b)

/-- Bayes' rule: posterior = normalized `prior × likelihood`. -/
noncomputable def posterior (a b : ℝ) (d : List Bool) : Measure ℝ :=
  (marginal a b d)⁻¹ • (betaMeasure a b).withDensity (fun θ => ENNReal.ofReal (lik θ d))

theorem prior_withDensity_lik {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : List Bool) :
    (betaMeasure a b).withDensity (fun θ => ENNReal.ofReal (lik θ d)) =
      ENNReal.ofReal (evidence a b (d.count true) (d.count false)) •
        betaMeasure (a + d.count true) (b + d.count false) := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  have hl : Measurable fun θ => ENNReal.ofReal (lik θ d) := (measurable_lik d).ennreal_ofReal
  have hm' : Measurable (betaPDF (a + d.count true) (b + d.count false)) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [betaMeasure, ← withDensity_mul _ hm hl, betaMeasure, ← withDensity_smul _ hm']
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, betaPDF]
  rw [← ENNReal.ofReal_mul (betaPDFReal_nonneg ha hb x), lik_eq, betaPDFReal_mul_lik ha hb,
    ENNReal.ofReal_mul (evidence_pos ha hb _ _).le]

/-- The marginal likelihood is `B(a+s, b+n-s) / B(a,b)`. -/
theorem marginal_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : List Bool) :
    marginal a b d = ENNReal.ofReal (evidence a b (d.count true) (d.count false)) := by
  have key := congrArg (fun μ : Measure ℝ => μ univ) (prior_withDensity_lik ha hb d)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.smul_apply,
    smul_eq_mul] at key
  have := isProbabilityMeasureBeta (α := a + d.count true) (β := b + d.count false)
    (by positivity) (by positivity)
  rw [marginal, key, measure_univ, mul_one]

/-- **Conjugacy (headline).** Beta(a,b) prior, Bernoulli data with `s` successes in `n` trials:
the Bayes posterior is exactly `Beta(a + s, b + (n - s))`. -/
theorem posterior_eq_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : List Bool) :
    posterior a b d =
      betaMeasure (a + d.count true) (b + ((d.length - d.count true : ℕ) : ℝ)) := by
  rw [posterior, marginal_eq ha hb, prior_withDensity_lik ha hb, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (evidence_pos ha hb _ _)).ne' ENNReal.ofReal_ne_top,
    one_smul, count_false_eq]

theorem isProbabilityMeasure_posterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : List Bool) :
    IsProbabilityMeasure (posterior a b d) := by
  rw [posterior_eq_betaMeasure ha hb]; exact isProbabilityMeasureBeta (by positivity) (by positivity)

/-- The posterior depends on the data only through `(s, n)`. -/
theorem posterior_eq_of_stats {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {d d' : List Bool}
    (hs : d.count true = d'.count true) (hn : d.length = d'.length) :
    posterior a b d = posterior a b d' := by
  rw [posterior_eq_betaMeasure ha hb, posterior_eq_betaMeasure ha hb, hs, hn]

/-- Permutation invariance: reordering the data does not change the posterior. -/
theorem posterior_perm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {d d' : List Bool} (h : d.Perm d') :
    posterior a b d = posterior a b d' :=
  posterior_eq_of_stats ha hb (h.count_eq _) h.length_eq

/-- Sequential = batch at the measure level: use the `d₁` posterior `Beta(a+s₁, b+f₁)` as the prior
for `d₂`; the result is the posterior of `d₁ ++ d₂` under the original prior. -/
theorem posterior_append {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d₁ d₂ : List Bool) :
    posterior (a + d₁.count true) (b + d₁.count false) d₂ = posterior a b (d₁ ++ d₂) := by
  rw [posterior_eq_betaMeasure (by positivity) (by positivity), posterior_eq_betaMeasure ha hb,
    ← count_false_eq, ← count_false_eq, List.count_append, List.count_append]
  push_cast; ring_nf

/-! ## 4. Posterior mean and posterior predictive -/

theorem beta_add_one_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    beta (a + 1) b = a / (a + b) * beta a b := by
  have hab : 0 < a + b := by linarith
  simp only [beta]
  rw [show a + 1 + b = (a + b) + 1 by ring, Real.Gamma_add_one ha.ne', Real.Gamma_add_one hab.ne']
  have := (Real.Gamma_pos_of_pos hab).ne'
  field_simp

/-- Mean of `Beta(a,b)`: `∫ θ ∂Beta(a,b) = a / (a + b)`. -/
theorem integral_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ θ, θ ∂(betaMeasure a b) = a / (a + b) := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  have hnn : 0 ≤ᵐ[betaMeasure a b] fun θ : ℝ => θ := by
    rw [betaMeasure, Filter.EventuallyLE, ae_withDensity_iff hm]
    refine Eventually.of_forall fun x hx => ?_
    by_contra h
    exact hx (betaPDF_eq_zero_of_nonpos (not_le.1 h).le)
  rw [integral_eq_lintegral_of_nonneg_ae hnn measurable_id.aestronglyMeasurable]
  have h1 : ∫⁻ θ, ENNReal.ofReal θ ∂(betaMeasure a b) = marginal a b [true] := by
    simp [marginal, lik]
  rw [h1, marginal_eq ha hb]
  simp only [List.count_cons, List.count_nil]
  rw [ENNReal.toReal_ofReal (evidence_pos ha hb _ _).le, evidence]
  norm_num
  rw [beta_add_one_left ha hb, mul_div_assoc, div_self (beta_pos ha hb).ne', mul_one]

/-- Posterior mean `(a + s) / (a + b + n)`. -/
theorem posterior_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : List Bool) :
    ∫ θ, θ ∂(posterior a b d) = (a + d.count true) / (a + b + d.length) := by
  rw [posterior_eq_betaMeasure ha hb, integral_betaMeasure (by positivity) (by positivity)]
  congr 1
  rw [← count_false_eq, ← List.count_true_add_count_false d]; push_cast; ring

/-- Posterior predictive `P(next = 1 | d)` as a ratio of marginal likelihoods. -/
noncomputable def predictive (a b : ℝ) (d : List Bool) : ℝ :=
  (marginal a b (d ++ [true])).toReal / (marginal a b d).toReal

theorem predictive_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : List Bool) :
    predictive a b d = (a + d.count true) / (a + b + d.length) := by
  have hs : 0 < a + d.count true := by positivity
  have hf : 0 < b + d.count false := by positivity
  rw [predictive, marginal_eq ha hb, marginal_eq ha hb,
    ENNReal.toReal_ofReal (evidence_pos ha hb _ _).le, ENNReal.toReal_ofReal (evidence_pos ha hb _ _).le]
  simp only [evidence, List.count_append, List.count_singleton_self, List.count_singleton]
  norm_num
  rw [show a + ((d.count true : ℝ) + 1) = (a + d.count true) + 1 by ring, beta_add_one_left hs hf,
    ← List.count_true_add_count_false d]
  have := (beta_pos ha hb).ne'
  have := (beta_pos hs hf).ne'
  push_cast
  field_simp
  ring

/-- The predictive probability of a success equals the posterior mean. -/
theorem predictive_eq_posterior_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : List Bool) :
    predictive a b d = ∫ θ, θ ∂(posterior a b d) := by
  rw [predictive_eq ha hb, posterior_mean ha hb]

/-! ## 5. Consistency of the posterior mean -/

theorem abs_mean_sub_freq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s n : ℕ) (hs : s ≤ n) :
    |(a + s) / (a + b + n) - (s : ℝ) / n| ≤ (2 * a + b) / (a + b + n) := by
  have hA : 0 < a + b + n := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : s = 0 := by omega
    simp only [Nat.cast_zero, add_zero, div_zero, sub_zero]
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsn : (s : ℝ) ≤ n := by exact_mod_cast hs
    have hs0 : (0 : ℝ) ≤ s := by positivity
    rw [div_sub_div _ _ hA.ne' hn'.ne', abs_div, abs_of_pos (show (0 : ℝ) < (a + b + n) * n by positivity), div_le_div_iff₀
      (by positivity) hA]
    have : |(a + s) * n - (a + b + n) * s| ≤ (2 * a + b) * n := by
      rw [abs_le]; constructor <;> nlinarith
    calc |(a + s) * n - (a + b + n) * s| * (a + b + n)
        ≤ (2 * a + b) * n * (a + b + n) := by gcongr
      _ = (2 * a + b) * ((a + b + n) * n) := by ring

/-- **Consistency.** For any success counts `s n ≤ n`, the posterior mean minus the empirical
frequency tends to 0 as `n → ∞`. -/
theorem mean_sub_freq_tendsto_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℕ → ℕ)
    (hs : ∀ n, s n ≤ n) :
    Tendsto (fun n : ℕ => (a + s n) / (a + b + n) - (s n : ℝ) / n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => abs_mean_sub_freq_le ha hb (s n) n (hs n)) ?_
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

/-- Same statement for a data stream: the posterior mean after the first `n` observations
minus the running success frequency tends to 0. -/
theorem posterior_mean_sub_freq_tendsto_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℕ → Bool) :
    Tendsto (fun n : ℕ => (∫ θ, θ ∂(posterior a b ((List.range n).map x))) -
      (((List.range n).map x).count true : ℝ) / n) atTop (𝓝 0) := by
  have := mean_sub_freq_tendsto_zero ha hb (fun n => ((List.range n).map x).count true)
    (fun n => by simpa using List.count_le_length (a := true) (l := (List.range n).map x))
  refine this.congr fun n => ?_
  rw [posterior_mean ha hb]; simp

/-! ## 6. Measure-level example -/

/-- Beta(1,1) prior, data 1,0,1,1: the Bayes posterior is `Beta(4,2)` with mean 2/3,
which is also the predictive probability that the next observation is 1. -/
theorem ex_uniform_measure :
    posterior 1 1 [true, false, true, true] = betaMeasure 4 2 ∧
      ∫ θ, θ ∂(posterior 1 1 [true, false, true, true]) = 2 / 3 ∧
      predictive 1 1 [true, false, true, true] = 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [posterior_eq_betaMeasure one_pos one_pos]; norm_num
  · rw [posterior_mean one_pos one_pos]; norm_num
  · rw [predictive_eq one_pos one_pos]; norm_num

end StatKit.BetaBernoulli
