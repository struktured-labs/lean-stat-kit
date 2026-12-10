import Mathlib

/-!
# StatKit.GammaPoisson: exact Gamma-Poisson conjugacy, from a count dataset to its posterior

Model.  Rate parameter `θ > 0`, prior `Gamma(a, r)` in the **shape-rate** parametrization
= Mathlib's `ProbabilityTheory.gammaMeasure a r` (Lebesgue measure with density `gammaPDF a r`,
`∝ θ^(a-1) e^(-rθ)`), `a, r > 0`.  A dataset is `d : List ℕ` of counts; its likelihood is
`lik θ d = ∏ poisPMF θ x` with `poisPMF θ k = e^(-θ) θ^k / k!`, which agrees with Mathlib's
`poissonMeasure` point masses (`poisPMF_eq_poissonMeasure`).  The posterior is DEFINED by
Bayes' rule as a measure on ℝ:
    `posterior a r d = (∫⁻ lik d ∂prior)⁻¹ • prior.withDensity (lik d)`.

Headlines (`S = d.sum`, `n = d.length`).
* `lik_eq`:                       `lik θ d = θ^S e^(-nθ) / ∏ xᵢ!`.
* `gammaPDFReal_mul_kernel`:      density-level conjugacy, pointwise on ℝ:
                                  Gamma(a,r) density × `θ^S e^(-nθ)` = evidence × Gamma(a+S, r+n) density.
* `marginal_eq`:                  marginal likelihood `= r^a Γ(a+S) / (Γ(a) (r+n)^(a+S) ∏ xᵢ!)`.
* `posterior_eq_gammaMeasure`:    `posterior a r d = gammaMeasure (a + S) (r + n)` (measures on ℝ).
* `posterior_perm`, `posterior_eq_of_stats`: the posterior depends on the data only via `(S, n)`.
* `posterior_append`:             updating on `d₁`, then on `d₂` with the `d₁` posterior as prior,
                                  = updating once on `d₁ ++ d₂`.
* `sequential_eq_batch`:          hyperparameter form over any field: folding the one-count update
                                  `(a, r) ↦ (a + x, r + 1)` equals the batch update `(a + S, r + n)`.
* `integral_gammaMeasure`:        mean of `Gamma(a, r)` is `a / r`.
* `posterior_mean`:               `∫ θ ∂posterior = (a + S) / (r + n)`.
* `predictive_eq`:                posterior predictive `P(next = k | d) := marginal (d ++ [k]) / marginal d`
                                  is the negative binomial pmf `negBinPMF (a + S) (r + n) k`
                                  `= Γ(α+k)/(Γ(α) k!) (β/(β+1))^α (1/(β+1))^k`.
* `posterior_mean_tendsto`:       if the sample mean `S_n / n → m` then the posterior mean `→ m`;
  `abs_mean_sub_avg_le`, `mean_sub_avg_tendsto_zero`: under `S_n ≤ M n`, posterior mean − sample
  mean `= O(1/n) → 0`.
* exact-ℚ examples (`ex_gamma21`, `ex_half`, `ex_order`) and the measure-level example
  `ex_gamma21_measure` (Gamma(2,1), counts 3,1,4 gives Gamma(10,4), mean 5/2, `P(next = 0) = (4/5)^10`).

Not covered: improper priors (`a = 0` or `r = 0`), the shape-scale parametrization (only rate),
summing the predictive over `k` (normalization of `negBinPMF` is not proved here; it is a ratio
of marginals, so it is a probability by construction only informally), posterior concentration
rates / credible intervals (only consistency of the mean), floating-point evaluation of `Γ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace StatKit.GammaPoisson

/-! ## 1. Hyperparameter updates (any field) -/

/-- Gamma hyperparameters: shape `a`, rate `r`. -/
@[ext] structure Params (K : Type*) where
  a : K
  r : K
deriving DecidableEq

section Hyper

variable {K : Type*} [Field K]

/-- One-count update: a count `x` adds `x` to the shape and `1` to the rate. -/
def update (p : Params K) (x : ℕ) : Params K := ⟨p.a + x, p.r + 1⟩

/-- Batch update with `S = Σ x`, `n = #counts`. -/
def batch (p : Params K) (d : List ℕ) : Params K := ⟨p.a + (d.sum : K), p.r + (d.length : K)⟩

/-- Sequential update: fold `update` over the data in order. -/
def sequential (p : Params K) (d : List ℕ) : Params K := d.foldl update p

/-- Mean of `Gamma(a, r)` (rate form) as a function of the hyperparameters. -/
def mean (p : Params K) : K := p.a / p.r

theorem sequential_eq_batch (p : Params K) (d : List ℕ) : sequential p d = batch p d := by
  induction d generalizing p with
  | nil => simp [sequential, batch]
  | cons x d ih =>
    simp only [sequential, List.foldl_cons] at ih ⊢
    rw [ih]
    ext <;> simp [update, batch] <;> ring

theorem batch_append (p : Params K) (d₁ d₂ : List ℕ) :
    batch (batch p d₁) d₂ = batch p (d₁ ++ d₂) := by
  ext <;> simp [batch, List.sum_append] <;> ring

theorem batch_perm (p : Params K) {d d' : List ℕ} (h : d.Perm d') : batch p d = batch p d' := by
  simp [batch, h.sum_eq, h.length_eq]

theorem sequential_perm (p : Params K) {d d' : List ℕ} (h : d.Perm d') :
    sequential p d = sequential p d' := by
  rw [sequential_eq_batch, sequential_eq_batch, batch_perm p h]

theorem batch_eq_of_stats (p : Params K) {d d' : List ℕ}
    (hs : d.sum = d'.sum) (hn : d.length = d'.length) : batch p d = batch p d' := by
  simp [batch, hs, hn]

theorem mean_batch (p : Params K) (d : List ℕ) :
    mean (batch p d) = (p.a + d.sum) / (p.r + d.length) := rfl

end Hyper

/-! ### Exact-ℚ dataset-to-posterior examples -/

/-- Gamma(2,1) prior, counts 3,1,4: posterior Gamma(10,4), mean 5/2. -/
theorem ex_gamma21 :
    sequential (⟨2, 1⟩ : Params ℚ) [3, 1, 4] = ⟨10, 4⟩ ∧
      mean (sequential (⟨2, 1⟩ : Params ℚ) [3, 1, 4]) = 5 / 2 := by
  constructor <;> norm_num [sequential, update, mean]

/-- Gamma(1/2, 1) prior, counts 0,2,1,0,5: posterior Gamma(17/2, 6), mean 17/12. -/
theorem ex_half :
    batch (⟨1/2, 1⟩ : Params ℚ) [0, 2, 1, 0, 5] = ⟨17/2, 6⟩ ∧
      mean (batch (⟨1/2, 1⟩ : Params ℚ) [0, 2, 1, 0, 5]) = 17 / 12 := by
  constructor <;> norm_num [batch, mean]

/-- Order does not matter: two orderings of the same counts give the same posterior Gamma(9, 7/2). -/
theorem ex_order :
    sequential (⟨1, 1/2⟩ : Params ℚ) [5, 0, 3] = ⟨9, 7/2⟩ ∧
      sequential (⟨1, 1/2⟩ : Params ℚ) [0, 3, 5] = ⟨9, 7/2⟩ := by
  constructor <;> norm_num [sequential, update]

/-! ## 2. Poisson likelihood and density-level conjugacy (over ℝ) -/

/-- Poisson(θ) probability of the count `k`. -/
noncomputable def poisPMF (θ : ℝ) (k : ℕ) : ℝ := exp (-θ) * θ ^ k / (k.factorial : ℝ)

/-- Agreement with Mathlib's Poisson measure. -/
theorem poisPMF_eq_poissonMeasure (θ : ℝ≥0) (k : ℕ) :
    poisPMF θ k = (poissonMeasure θ).real {k} := by
  rw [poissonMeasure_real_singleton]; rfl

/-- Poisson likelihood of a count dataset at rate `θ`. -/
noncomputable def lik (θ : ℝ) (d : List ℕ) : ℝ := (d.map (poisPMF θ)).prod

/-- `∏ xᵢ!` (the θ-free part of the likelihood). -/
noncomputable def facProd (d : List ℕ) : ℝ := (d.map fun k => (k.factorial : ℝ)).prod

theorem facProd_pos (d : List ℕ) : 0 < facProd d := by
  induction d with
  | nil => simp [facProd]
  | cons x d ih =>
    simp only [facProd, List.map_cons, List.prod_cons] at ih ⊢
    exact mul_pos (by exact_mod_cast Nat.factorial_pos x) ih

theorem lik_eq (θ : ℝ) (d : List ℕ) :
    lik θ d = θ ^ d.sum * exp (-(d.length * θ)) / facProd d := by
  induction d with
  | nil => simp [lik, facProd]
  | cons x d ih =>
    have hF := (facProd_pos d).ne'
    have hx : (x.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos x).ne'
    simp only [lik, facProd, List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
      at ih ⊢
    rw [ih, poisPMF, pow_add, show -(((d.length + 1 : ℕ) : ℝ) * θ) = -θ + -(d.length * θ) by
      push_cast; ring, exp_add]
    simp only [facProd] at hF
    field_simp

/-- The evidence kernel constant: `∫ Gamma(a,r)(θ) θ^S e^(-nθ) dθ = r^a Γ(a+S) / (Γ(a) (r+n)^(a+S))`. -/
noncomputable def evidence (a r : ℝ) (S n : ℕ) : ℝ :=
  r ^ a / Gamma a * (Gamma (a + S) / (r + n) ^ (a + S))

theorem evidence_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (S n : ℕ) : 0 < evidence a r S n := by
  have := Gamma_pos_of_pos ha
  have := Gamma_pos_of_pos (show 0 < a + S by positivity)
  have : 0 < r + n := by positivity
  unfold evidence; positivity

theorem rpow_shape_add {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (S : ℕ) :
    x ^ (a + S - 1) = x ^ (a - 1) * x ^ S := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  · have : (1 : ℝ) ≤ S := by exact_mod_cast hS
    rw [show a + S - 1 = (a - 1) + S by ring]
    exact rpow_add_natCast' hx (by linarith)

/-- **Density-level conjugacy**, pointwise on all of ℝ:
`Gamma(a,r)` density × `θ^S e^(-nθ)` = evidence × `Gamma(a+S, r+n)` density. -/
theorem gammaPDFReal_mul_kernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (S n : ℕ) (x : ℝ) :
    gammaPDFReal a r x * (x ^ S * exp (-(n * x))) =
      evidence a r S n * gammaPDFReal (a + S) (r + n) x := by
  have hG := (Gamma_pos_of_pos ha).ne'
  have hG' := (Gamma_pos_of_pos (show 0 < a + S by positivity)).ne'
  have hrn : 0 < r + n := by positivity
  have h1 := (rpow_pos_of_pos hrn (a + S)).ne'
  unfold gammaPDFReal evidence
  split_ifs with h
  · rw [rpow_shape_add h ha, show -((r + n) * x) = -(r * x) + -(n * x) by ring, exp_add]
    field_simp
  · simp

theorem measurable_kernel (S n : ℕ) :
    Measurable fun x : ℝ => ENNReal.ofReal (x ^ S * exp (-(n * x))) := by
  fun_prop

theorem gamma_withDensity_kernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (S n : ℕ) :
    (gammaMeasure a r).withDensity (fun x => ENNReal.ofReal (x ^ S * exp (-(n * x)))) =
      ENNReal.ofReal (evidence a r S n) • gammaMeasure (a + S) (r + n) := by
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have hm' : Measurable (gammaPDF (a + S) (r + n)) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [gammaMeasure, ← withDensity_mul _ hm (measurable_kernel S n), gammaMeasure,
    ← withDensity_smul _ hm']
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gammaPDF]
  rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr x), gammaPDFReal_mul_kernel ha hr,
    ENNReal.ofReal_mul (evidence_pos ha hr _ _).le]

theorem lintegral_kernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (S n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (x ^ S * exp (-(n * x))) ∂(gammaMeasure a r) =
      ENNReal.ofReal (evidence a r S n) := by
  have key := congrArg (fun μ : Measure ℝ => μ univ) (gamma_withDensity_kernel ha hr S n)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.smul_apply,
    smul_eq_mul] at key
  have := isProbabilityMeasure_gammaMeasure (a := a + S) (r := r + n) (by positivity) (by positivity)
  rw [key, measure_univ, mul_one]

/-! ## 3. Posterior as a measure: Bayes' rule gives exactly `Gamma(a+S, r+n)` -/

/-- Marginal likelihood `∫⁻ lik θ d ∂Gamma(a,r)`. -/
noncomputable def marginal (a r : ℝ) (d : List ℕ) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal (lik θ d) ∂(gammaMeasure a r)

/-- Bayes' rule: posterior = normalized `prior × likelihood`. -/
noncomputable def posterior (a r : ℝ) (d : List ℕ) : Measure ℝ :=
  (marginal a r d)⁻¹ • (gammaMeasure a r).withDensity (fun θ => ENNReal.ofReal (lik θ d))

theorem ofReal_lik (d : List ℕ) :
    (fun θ => ENNReal.ofReal (lik θ d)) =
      ENNReal.ofReal (facProd d)⁻¹ • fun θ : ℝ => ENNReal.ofReal (θ ^ d.sum * exp (-(d.length * θ))) := by
  funext θ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (facProd_pos d).le), lik_eq, div_eq_mul_inv, mul_comm]

theorem prior_withDensity_lik {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (d : List ℕ) :
    (gammaMeasure a r).withDensity (fun θ => ENNReal.ofReal (lik θ d)) =
      ENNReal.ofReal (evidence a r d.sum d.length / facProd d) •
        gammaMeasure (a + d.sum) (r + d.length) := by
  rw [ofReal_lik, withDensity_smul _ (measurable_kernel _ _), gamma_withDensity_kernel ha hr,
    smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 (facProd_pos d).le), inv_mul_eq_div]

theorem evidence_div_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (d : List ℕ) :
    0 < evidence a r d.sum d.length / facProd d :=
  div_pos (evidence_pos ha hr _ _) (facProd_pos d)

/-- The marginal likelihood in closed form. -/
theorem marginal_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (d : List ℕ) :
    marginal a r d = ENNReal.ofReal (evidence a r d.sum d.length / facProd d) := by
  have key := congrArg (fun μ : Measure ℝ => μ univ) (prior_withDensity_lik ha hr d)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.smul_apply,
    smul_eq_mul] at key
  have := isProbabilityMeasure_gammaMeasure (a := a + d.sum) (r := r + d.length)
    (by positivity) (by positivity)
  rw [marginal, key, measure_univ, mul_one]

/-- **Conjugacy (headline).** Gamma(a, r) prior (rate form), Poisson counts with total `S` in
`n` observations: the Bayes posterior is exactly `Gamma(a + S, r + n)`. -/
theorem posterior_eq_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (d : List ℕ) :
    posterior a r d = gammaMeasure (a + d.sum) (r + d.length) := by
  rw [posterior, marginal_eq ha hr, prior_withDensity_lik ha hr, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (evidence_div_pos ha hr d)).ne'
      ENNReal.ofReal_ne_top, one_smul]

theorem isProbabilityMeasure_posterior {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (d : List ℕ) :
    IsProbabilityMeasure (posterior a r d) := by
  rw [posterior_eq_gammaMeasure ha hr]
  exact isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)

/-- The posterior depends on the data only through `(S, n)`. -/
theorem posterior_eq_of_stats {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {d d' : List ℕ}
    (hs : d.sum = d'.sum) (hn : d.length = d'.length) :
    posterior a r d = posterior a r d' := by
  rw [posterior_eq_gammaMeasure ha hr, posterior_eq_gammaMeasure ha hr, hs, hn]

/-- Permutation invariance: reordering the counts does not change the posterior. -/
theorem posterior_perm {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {d d' : List ℕ} (h : d.Perm d') :
    posterior a r d = posterior a r d' :=
  posterior_eq_of_stats ha hr h.sum_eq h.length_eq

/-- Sequential = batch at the measure level: use the `d₁` posterior `Gamma(a+S₁, r+n₁)` as the
prior for `d₂`; the result is the posterior of `d₁ ++ d₂` under the original prior. -/
theorem posterior_append {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (d₁ d₂ : List ℕ) :
    posterior (a + d₁.sum) (r + d₁.length) d₂ = posterior a r (d₁ ++ d₂) := by
  rw [posterior_eq_gammaMeasure (by positivity) (by positivity), posterior_eq_gammaMeasure ha hr,
    List.sum_append, List.length_append]
  congr 1 <;> push_cast <;> ring

/-! ## 4. Posterior mean and negative-binomial posterior predictive -/

/-- Mean of `Gamma(a, r)`: `∫ θ ∂Gamma(a,r) = a / r`. -/
theorem integral_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ θ, θ ∂(gammaMeasure a r) = a / r := by
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have hnn : 0 ≤ᵐ[gammaMeasure a r] fun θ : ℝ => θ := by
    rw [gammaMeasure, Filter.EventuallyLE, ae_withDensity_iff hm]
    refine Eventually.of_forall fun x hx => ?_
    by_contra h
    exact hx (gammaPDF_of_neg (not_le.1 h))
  rw [integral_eq_lintegral_of_nonneg_ae hnn measurable_id.aestronglyMeasurable]
  have h1 := lintegral_kernel ha hr 1 0
  simp only [pow_one, Nat.cast_zero, zero_mul, neg_zero, exp_zero, mul_one] at h1
  rw [h1, ENNReal.toReal_ofReal (evidence_pos ha hr _ _).le, evidence]
  simp only [Nat.cast_one, Nat.cast_zero, add_zero]
  rw [Gamma_add_one ha.ne', rpow_add_one hr.ne']
  have := (Gamma_pos_of_pos ha).ne'
  have := (rpow_pos_of_pos hr a).ne'
  field_simp

/-- Posterior mean `(a + S) / (r + n)`. -/
theorem posterior_mean {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (d : List ℕ) :
    ∫ θ, θ ∂(posterior a r d) = (a + d.sum) / (r + d.length) := by
  rw [posterior_eq_gammaMeasure ha hr, integral_gammaMeasure (by positivity) (by positivity)]

/-- Negative binomial pmf with (real) shape `α` and success odds `β`:
`Γ(α+k)/(Γ(α) k!) · (β/(β+1))^α · (1/(β+1))^k`. -/
noncomputable def negBinPMF (α β : ℝ) (k : ℕ) : ℝ :=
  Gamma (α + k) / (Gamma α * k.factorial) * (β / (β + 1)) ^ α * (1 / (β + 1)) ^ k

/-- Posterior predictive `P(next = k | d)` as a ratio of marginal likelihoods. -/
noncomputable def predictive (a r : ℝ) (d : List ℕ) (k : ℕ) : ℝ :=
  (marginal a r (d ++ [k])).toReal / (marginal a r d).toReal

theorem facProd_append_singleton (d : List ℕ) (k : ℕ) :
    facProd (d ++ [k]) = facProd d * k.factorial := by
  simp [facProd, List.map_append, List.prod_append]

/-- **Posterior predictive is negative binomial**: `P(next = k | d) = NB(a + S, r + n)(k)`. -/
theorem predictive_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (d : List ℕ) (k : ℕ) :
    predictive a r d k = negBinPMF (a + d.sum) (r + d.length) k := by
  rw [predictive, marginal_eq ha hr, marginal_eq ha hr,
    ENNReal.toReal_ofReal (evidence_div_pos ha hr _).le,
    ENNReal.toReal_ofReal (evidence_div_pos ha hr _).le, facProd_append_singleton]
  simp only [evidence, negBinPMF, List.sum_append, List.sum_singleton, List.length_append,
    List.length_singleton, Nat.cast_add, Nat.cast_one]
  set α := a + (d.sum : ℝ) with hα
  set β := r + (d.length : ℝ) with hβ
  have hαp : 0 < α := by positivity
  have hβp : 0 < β := by positivity
  rw [show a + ((d.sum : ℝ) + k) = α + k by rw [hα]; ring,
    show r + ((d.length : ℝ) + 1) = β + 1 by rw [hβ]; ring,
    rpow_add_natCast (by positivity : β + 1 ≠ 0), div_rpow hβp.le (by positivity : (0:ℝ) ≤ β + 1),
    one_div_pow]
  have := (Gamma_pos_of_pos ha).ne'
  have := (Gamma_pos_of_pos hαp).ne'
  have := (rpow_pos_of_pos hr a).ne'
  have := (rpow_pos_of_pos hβp α).ne'
  have := (rpow_pos_of_pos (show 0 < β + 1 by positivity) α).ne'
  have := (facProd_pos d).ne'
  have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have : (β + 1) ^ k ≠ 0 := pow_ne_zero _ (by positivity)
  field_simp

/-! ## 5. Consistency of the posterior mean -/

theorem abs_mean_sub_avg_le {a r M : ℝ} (ha : 0 < a) (hr : 0 < r) (hM : 0 ≤ M) (S n : ℕ)
    (hS : (S : ℝ) ≤ M * n) :
    |(a + S) / (r + n) - (S : ℝ) / n| ≤ (a + r * M) / (r + n) := by
  have hA : 0 < r + n := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hS0 : (S : ℝ) = 0 := le_antisymm (by simpa using hS) (Nat.cast_nonneg S)
    rw [hS0]
    simp only [Nat.cast_zero, add_zero, div_zero, sub_zero]
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (by nlinarith) hr.le
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs0 : (0 : ℝ) ≤ S := by positivity
    rw [div_sub_div _ _ hA.ne' hn'.ne', abs_div,
      abs_of_pos (show (0 : ℝ) < (r + n) * n by positivity), div_le_div_iff₀ (by positivity) hA]
    have : |(a + S) * n - (r + n) * S| ≤ (a + r * M) * n := by
      rw [abs_le]; constructor <;> nlinarith
    calc |(a + S) * n - (r + n) * S| * (r + n)
        ≤ (a + r * M) * n * (r + n) := by gcongr
      _ = (a + r * M) * ((r + n) * n) := by ring

/-- For count totals with bounded sample mean (`S_n ≤ M n`), posterior mean − sample mean → 0. -/
theorem mean_sub_avg_tendsto_zero {a r M : ℝ} (ha : 0 < a) (hr : 0 < r) (hM : 0 ≤ M)
    (S : ℕ → ℕ) (hS : ∀ n, (S n : ℝ) ≤ M * n) :
    Tendsto (fun n : ℕ => (a + S n) / (r + n) - (S n : ℝ) / n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => abs_mean_sub_avg_le ha hr hM (S n) n (hS n)) ?_
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

/-- **Consistency.** If the sample mean `S_n / n` converges to `m`, so does the posterior mean
`(a + S_n) / (r + n)`. -/
theorem posterior_mean_tendsto {a r m : ℝ} (S : ℕ → ℕ)
    (h : Tendsto (fun n : ℕ => (S n : ℝ) / n) atTop (𝓝 m)) :
    Tendsto (fun n : ℕ => (a + S n) / (r + n)) atTop (𝓝 m) := by
  have h1 : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => r / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have := (h1.add h).div (h2.add_const 1) (by norm_num)
  simp only [zero_add, div_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Pi.div_apply]
  field_simp

/-- Same for a data stream: the posterior after the first `n` counts has mean → `m` whenever the
running sample mean → `m`. -/
theorem posterior_mean_stream_tendsto {a r m : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℕ → ℕ)
    (h : Tendsto (fun n : ℕ => (((List.range n).map x).sum : ℝ) / n) atTop (𝓝 m)) :
    Tendsto (fun n : ℕ => ∫ θ, θ ∂(posterior a r ((List.range n).map x))) atTop (𝓝 m) := by
  refine (posterior_mean_tendsto (a := a) (r := r) (fun n => ((List.range n).map x).sum) h).congr
    fun n => ?_
  rw [posterior_mean ha hr]; simp

/-! ## 6. Measure-level example -/

/-- Gamma(2,1) prior, counts 3,1,4: the Bayes posterior is `Gamma(10,4)` with mean 5/2, and the
predictive probability of a zero next count is `(4/5)^10`. -/
theorem ex_gamma21_measure :
    posterior 2 1 [3, 1, 4] = gammaMeasure 10 4 ∧
      ∫ θ, θ ∂(posterior 2 1 [3, 1, 4]) = 5 / 2 ∧
      predictive 2 1 [3, 1, 4] 0 = (4 / 5 : ℝ) ^ (10 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [posterior_eq_gammaMeasure two_pos one_pos]; norm_num
  · rw [posterior_mean two_pos one_pos]; norm_num
  · rw [predictive_eq two_pos one_pos]
    have := (Gamma_pos_of_pos (show (0 : ℝ) < 10 by norm_num)).ne'
    norm_num [negBinPMF, this]

end StatKit.GammaPoisson
