import Mathlib

/-!
# StatKit.NormalNormal: exact Normal-Normal conjugacy (known variance), as measures

Model.  Unknown mean `θ ∈ ℝ`, prior `N(μ₀, v₀)` = Mathlib's `ProbabilityTheory.gaussianReal μ₀ v₀`
(`v₀ : ℝ≥0`, `v₀ ≠ 0`); data `d : List ℝ` i.i.d. `N(θ, σ²)` with KNOWN `σ² ≠ 0`, likelihood
`lik σ² θ d = ∏ gaussianPDFReal θ σ² xᵢ`.  The posterior is DEFINED by Bayes' rule as a measure:
    `posterior μ₀ v₀ σ² d = (∫⁻ lik d ∂prior)⁻¹ • prior.withDensity (lik d)`.

Precision-weighted update (`S = Σ xᵢ`, `n = d.length`):
    `1 / v₁ = 1 / v₀ + n / σ²`,   `μ₁ = v₁ · (μ₀ / v₀ + S / σ²)`.

Headlines.
* `lik_eq`:                        closed form `c^n · exp(-(Σx² - 2θS + nθ²) / (2σ²))`.
* `exponent_identity`:             completing the square (pure algebra).
* `prior_mul_lik`:                 density-level conjugacy, pointwise on ℝ:
                                   prior density × likelihood = evidence × `N(μ₁, v₁)` density.
* `posterior_eq_gaussianReal`:     `posterior μ₀ v₀ σ² d = gaussianReal μ₁ v₁` (measures on ℝ).
* `posterior_mean`, `posterior_variance`: `∫ θ = μ₁`, `Var = v₁`.
* `posterior_eq_of_stats`, `posterior_perm`: depends on the data only via `(S, n)`.
* `posterior_append`:              sequential = batch at the measure level.
* `sequential_eq_batch`:           hyperparameter form (precision, mean) over any ordered field.
* exact-ℚ examples `ex_std`, `ex_order` and the measure-level example `ex_std_measure`
  (N(0,1) prior, σ² = 1, data 1,2,3 gives N(3/2, 1/4)).

Not covered: unknown variance (Normal-Inverse-Gamma), improper flat prior (`v₀ = ∞`),
posterior predictive `N(μ₁, v₁ + σ²)` (needs a Gaussian convolution step), multivariate case.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace StatKit.NormalNormal

/-! ## 1. Hyperparameter (precision-weighted) updates -/

/-- Normal hyperparameters: prior mean and prior precision `1 / v`. -/
@[ext] structure Params (K : Type*) where
  mean : K
  prec : K
deriving DecidableEq

section Hyper

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- One-observation update with known variance `s2`. -/
def update (s2 : K) (p : Params K) (x : K) : Params K :=
  ⟨(p.prec * p.mean + x / s2) / (p.prec + 1 / s2), p.prec + 1 / s2⟩

/-- Batch update: precision adds `n / s2`; the mean is the precision-weighted average. -/
def batch (s2 : K) (p : Params K) (d : List K) : Params K :=
  ⟨(p.prec * p.mean + d.sum / s2) / (p.prec + d.length / s2), p.prec + d.length / s2⟩

def sequential (s2 : K) (p : Params K) (d : List K) : Params K := d.foldl (update s2) p

theorem sequential_eq_batch {s2 : K} (hs : 0 < s2) (p : Params K) (hp : 0 < p.prec) (d : List K) :
    sequential s2 p d = batch s2 p d := by
  induction d generalizing p with
  | nil => ext <;> simp [sequential, batch, hp.ne']
  | cons x d ih =>
    have h1 : 0 < p.prec + 1 / s2 := by positivity
    simp only [sequential, List.foldl_cons] at ih ⊢
    rw [ih (update s2 p x) h1]
    have h2 : 0 < p.prec + 1 / s2 + (d.length : K) / s2 := by positivity
    have h3 : 0 < p.prec + ((d.length : K) + 1) / s2 := by positivity
    ext <;> simp only [batch, update, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    · field_simp; ring
    · field_simp; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem batch_perm (s2 : K) (p : Params K) {d d' : List K} (h : d.Perm d') :
    batch s2 p d = batch s2 p d' := by
  simp [batch, h.sum_eq, h.length_eq]

end Hyper

/-- Prior N(0, 1), σ² = 1, data 1,2,3: posterior precision 4, mean 3/2. -/
theorem ex_std : batch (1 : ℚ) ⟨0, 1⟩ [1, 2, 3] = ⟨3 / 2, 4⟩ := by
  norm_num [batch]

/-- Order does not matter (sequential, two orders): prior N(1, 1/2), σ² = 2, data 4,0,2. -/
theorem ex_order :
    sequential (2 : ℚ) ⟨1, 2⟩ [4, 0, 2] = ⟨10 / 7, 7 / 2⟩ ∧
      sequential (2 : ℚ) ⟨1, 2⟩ [0, 2, 4] = ⟨10 / 7, 7 / 2⟩ := by
  constructor <;> norm_num [sequential, update]

/-! ## 2. Likelihood, completing the square, density-level conjugacy -/

/-- Gaussian likelihood of the dataset at mean `θ`, known variance `σ2`. -/
noncomputable def lik (σ2 : ℝ≥0) (θ : ℝ) (d : List ℝ) : ℝ :=
  (d.map fun x => gaussianPDFReal θ σ2 x).prod

/-- `Σ xᵢ²`. -/
def sumSq (d : List ℝ) : ℝ := (d.map fun x => x ^ 2).sum

theorem lik_eq (σ2 : ℝ≥0) (θ : ℝ) (d : List ℝ) :
    lik σ2 θ d = (√(2 * π * σ2))⁻¹ ^ d.length *
      rexp (-(sumSq d - 2 * θ * d.sum + d.length * θ ^ 2) / (2 * σ2)) := by
  induction d with
  | nil => simp [lik, sumSq]
  | cons x d ih =>
    simp only [lik, sumSq, List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
      at ih ⊢
    rw [ih, gaussianPDFReal, pow_succ]
    have e : -(x - θ) ^ 2 / (2 * (σ2 : ℝ)) +
        -((d.map fun x => x ^ 2).sum - 2 * θ * d.sum + d.length * θ ^ 2) / (2 * σ2) =
        -((x ^ 2 + (d.map fun x => x ^ 2).sum) - 2 * θ * (x + d.sum) +
          ((d.length + 1 : ℕ) : ℝ) * θ ^ 2) / (2 * σ2) := by
      push_cast; ring
    rw [← e, exp_add]; ring_nf

theorem lik_pos (σ2 : ℝ≥0) (θ : ℝ) (d : List ℝ) (hσ : σ2 ≠ 0) : 0 < lik σ2 θ d := by
  rw [lik_eq]
  have : (0 : ℝ) < σ2 := by positivity
  positivity

theorem measurable_lik (σ2 : ℝ≥0) (d : List ℝ) : Measurable fun θ => lik σ2 θ d := by
  simp_rw [lik_eq]; fun_prop

/-- Completing the square (pure algebra): with `w = (1/v₀ + n/σ)⁻¹`, `μ₁ = w (μ₀/v₀ + S/σ)`,
prior exponent + likelihood exponent − posterior exponent does not depend on `θ`. -/
theorem exponent_identity {μ₀ v₀ σ Q S n w μ₁ : ℝ} (hv : 0 < v₀) (hσ : 0 < σ) (hn : 0 ≤ n)
    (hw : w = (v₀⁻¹ + n / σ)⁻¹) (hμ : μ₁ = w * (μ₀ / v₀ + S / σ)) (θ : ℝ) :
    -(θ - μ₀) ^ 2 / (2 * v₀) + -(Q - 2 * θ * S + n * θ ^ 2) / (2 * σ) + -(0 - μ₁) ^ 2 / (2 * w) =
      -(0 - μ₀) ^ 2 / (2 * v₀) + -(Q - 2 * 0 * S + n * 0 ^ 2) / (2 * σ) +
        -(θ - μ₁) ^ 2 / (2 * w) := by
  have hp : 0 < v₀⁻¹ + n / σ := by positivity
  subst hμ hw
  field_simp
  ring

/-- Posterior variance `v₁ = (1/v₀ + n/σ²)⁻¹` (as `ℝ≥0`). -/
noncomputable def postVar (v₀ σ2 : ℝ≥0) (n : ℕ) : ℝ≥0 := (v₀⁻¹ + n / σ2)⁻¹

theorem coe_postVar (v₀ σ2 : ℝ≥0) (n : ℕ) :
    (postVar v₀ σ2 n : ℝ) = ((v₀ : ℝ)⁻¹ + n / σ2)⁻¹ := by
  simp [postVar]

theorem postVar_ne_zero {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) (σ2 : ℝ≥0) (n : ℕ) : postVar v₀ σ2 n ≠ 0 := by
  rw [postVar, ne_eq, inv_eq_zero]
  exact (add_pos_of_pos_of_nonneg (inv_pos.2 (pos_iff_ne_zero.2 hv₀)) (by positivity)).ne'

/-- Posterior mean `μ₁ = v₁ (μ₀/v₀ + S/σ²)`. -/
noncomputable def postMean (μ₀ : ℝ) (v₀ σ2 : ℝ≥0) (d : List ℝ) : ℝ :=
  postVar v₀ σ2 d.length * (μ₀ / v₀ + d.sum / σ2)

/-- The θ-free proportionality constant (the evidence). -/
noncomputable def evidence (μ₀ : ℝ) (v₀ σ2 : ℝ≥0) (d : List ℝ) : ℝ :=
  gaussianPDFReal μ₀ v₀ 0 * lik σ2 0 d /
    gaussianPDFReal (postMean μ₀ v₀ σ2 d) (postVar v₀ σ2 d.length) 0

theorem evidence_pos {v₀ σ2 : ℝ≥0} (hv₀ : v₀ ≠ 0) (hσ : σ2 ≠ 0) (μ₀ : ℝ) (d : List ℝ) :
    0 < evidence μ₀ v₀ σ2 d :=
  div_pos (mul_pos (gaussianPDFReal_pos _ _ _ hv₀) (lik_pos _ _ _ hσ))
    (gaussianPDFReal_pos _ _ _ (postVar_ne_zero hv₀ _ _))

/-- **Density-level conjugacy**, pointwise on ℝ:
`N(μ₀, v₀)` density × likelihood = evidence × `N(μ₁, v₁)` density. -/
theorem prior_mul_lik {v₀ σ2 : ℝ≥0} (hv₀ : v₀ ≠ 0) (hσ : σ2 ≠ 0) (μ₀ : ℝ) (d : List ℝ) (θ : ℝ) :
    gaussianPDFReal μ₀ v₀ θ * lik σ2 θ d =
      evidence μ₀ v₀ σ2 d * gaussianPDFReal (postMean μ₀ v₀ σ2 d) (postVar v₀ σ2 d.length) θ := by
  have h0 := (gaussianPDFReal_pos (postMean μ₀ v₀ σ2 d) _ 0 (postVar_ne_zero hv₀ σ2 d.length)).ne'
  rw [evidence, div_mul_eq_mul_div, eq_div_iff h0]
  have key := exponent_identity (μ₀ := μ₀) (Q := sumSq d) (S := d.sum) (n := d.length)
    (w := postVar v₀ σ2 d.length) (μ₁ := postMean μ₀ v₀ σ2 d)
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv₀)) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)) (Nat.cast_nonneg _)
    (coe_postVar v₀ σ2 d.length) (by rw [postMean, coe_postVar]) θ
  simp only [gaussianPDFReal, lik_eq]
  set A := (√(2 * π * (v₀ : ℝ)))⁻¹
  set B := (√(2 * π * (σ2 : ℝ)))⁻¹ ^ d.length
  set C := (√(2 * π * (postVar v₀ σ2 d.length : ℝ)))⁻¹
  have e := congrArg rexp key
  simp only [exp_add] at e
  linear_combination (A * B * C) * e

/-! ## 3. Posterior as a measure: Bayes' rule gives exactly `N(μ₁, v₁)` -/

noncomputable def marginal (μ₀ : ℝ) (v₀ σ2 : ℝ≥0) (d : List ℝ) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal (lik σ2 θ d) ∂(gaussianReal μ₀ v₀)

noncomputable def posterior (μ₀ : ℝ) (v₀ σ2 : ℝ≥0) (d : List ℝ) : Measure ℝ :=
  (marginal μ₀ v₀ σ2 d)⁻¹ • (gaussianReal μ₀ v₀).withDensity (fun θ => ENNReal.ofReal (lik σ2 θ d))

theorem prior_withDensity_lik {v₀ σ2 : ℝ≥0} (hv₀ : v₀ ≠ 0) (hσ : σ2 ≠ 0) (μ₀ : ℝ) (d : List ℝ) :
    (gaussianReal μ₀ v₀).withDensity (fun θ => ENNReal.ofReal (lik σ2 θ d)) =
      ENNReal.ofReal (evidence μ₀ v₀ σ2 d) •
        gaussianReal (postMean μ₀ v₀ σ2 d) (postVar v₀ σ2 d.length) := by
  have hm : Measurable (gaussianPDF μ₀ v₀) := (measurable_gaussianPDFReal _ _).ennreal_ofReal
  have hm' : Measurable (gaussianPDF (postMean μ₀ v₀ σ2 d) (postVar v₀ σ2 d.length)) :=
    (measurable_gaussianPDFReal _ _).ennreal_ofReal
  rw [gaussianReal_of_var_ne_zero _ hv₀, ← withDensity_mul _ hm (measurable_lik σ2 d).ennreal_ofReal,
    gaussianReal_of_var_ne_zero _ (postVar_ne_zero hv₀ σ2 d.length), ← withDensity_smul _ hm']
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), prior_mul_lik hv₀ hσ,
    ENNReal.ofReal_mul (evidence_pos hv₀ hσ _ _).le]

theorem marginal_eq {v₀ σ2 : ℝ≥0} (hv₀ : v₀ ≠ 0) (hσ : σ2 ≠ 0) (μ₀ : ℝ) (d : List ℝ) :
    marginal μ₀ v₀ σ2 d = ENNReal.ofReal (evidence μ₀ v₀ σ2 d) := by
  have key := congrArg (fun μ : Measure ℝ => μ univ) (prior_withDensity_lik hv₀ hσ μ₀ d)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.smul_apply,
    smul_eq_mul] at key
  rw [marginal, key, measure_univ, mul_one]

/-- **Conjugacy (headline).** `N(μ₀, v₀)` prior, `N(θ, σ²)` data with known `σ²`: the Bayes
posterior is exactly `N(μ₁, v₁)` with `1/v₁ = 1/v₀ + n/σ²`, `μ₁ = v₁ (μ₀/v₀ + S/σ²)`. -/
theorem posterior_eq_gaussianReal {v₀ σ2 : ℝ≥0} (hv₀ : v₀ ≠ 0) (hσ : σ2 ≠ 0) (μ₀ : ℝ)
    (d : List ℝ) :
    posterior μ₀ v₀ σ2 d = gaussianReal (postMean μ₀ v₀ σ2 d) (postVar v₀ σ2 d.length) := by
  rw [posterior, marginal_eq hv₀ hσ, prior_withDensity_lik hv₀ hσ, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (evidence_pos hv₀ hσ _ _)).ne'
      ENNReal.ofReal_ne_top, one_smul]

theorem posterior_mean {v₀ σ2 : ℝ≥0} (hv₀ : v₀ ≠ 0) (hσ : σ2 ≠ 0) (μ₀ : ℝ) (d : List ℝ) :
    ∫ θ, θ ∂(posterior μ₀ v₀ σ2 d) = postMean μ₀ v₀ σ2 d := by
  rw [posterior_eq_gaussianReal hv₀ hσ, integral_id_gaussianReal]

theorem posterior_variance {v₀ σ2 : ℝ≥0} (hv₀ : v₀ ≠ 0) (hσ : σ2 ≠ 0) (μ₀ : ℝ) (d : List ℝ) :
    Var[fun θ ↦ θ; posterior μ₀ v₀ σ2 d] = postVar v₀ σ2 d.length := by
  rw [posterior_eq_gaussianReal hv₀ hσ, variance_fun_id_gaussianReal]

theorem posterior_eq_of_stats {v₀ σ2 : ℝ≥0} (hv₀ : v₀ ≠ 0) (hσ : σ2 ≠ 0) (μ₀ : ℝ) {d d' : List ℝ}
    (hs : d.sum = d'.sum) (hn : d.length = d'.length) :
    posterior μ₀ v₀ σ2 d = posterior μ₀ v₀ σ2 d' := by
  rw [posterior_eq_gaussianReal hv₀ hσ, posterior_eq_gaussianReal hv₀ hσ, postMean, postMean, hs, hn]

theorem posterior_perm {v₀ σ2 : ℝ≥0} (hv₀ : v₀ ≠ 0) (hσ : σ2 ≠ 0) (μ₀ : ℝ) {d d' : List ℝ}
    (h : d.Perm d') : posterior μ₀ v₀ σ2 d = posterior μ₀ v₀ σ2 d' :=
  posterior_eq_of_stats hv₀ hσ μ₀ h.sum_eq h.length_eq

theorem postVar_postVar (v₀ σ2 : ℝ≥0) (n₁ n₂ : ℕ) :
    postVar (postVar v₀ σ2 n₁) σ2 n₂ = postVar v₀ σ2 (n₁ + n₂) := by
  simp only [postVar, inv_inv, Nat.cast_add, add_div, add_assoc]

/-- Sequential = batch at the measure level: the `d₁` posterior `N(μ₁, v₁)` used as the prior
for `d₂` gives the posterior of `d₁ ++ d₂` under the original prior. -/
theorem posterior_append {v₀ σ2 : ℝ≥0} (hv₀ : v₀ ≠ 0) (hσ : σ2 ≠ 0) (μ₀ : ℝ) (d₁ d₂ : List ℝ) :
    posterior (postMean μ₀ v₀ σ2 d₁) (postVar v₀ σ2 d₁.length) σ2 d₂ =
      posterior μ₀ v₀ σ2 (d₁ ++ d₂) := by
  have hw := postVar_ne_zero hv₀ σ2 d₁.length
  rw [posterior_eq_gaussianReal hw hσ, posterior_eq_gaussianReal hv₀ hσ, postVar_postVar,
    List.length_append]
  congr 1
  have hw' : (postVar v₀ σ2 d₁.length : ℝ) ≠ 0 := by exact_mod_cast hw
  simp only [postMean, List.sum_append, List.length_append, postVar_postVar]
  field_simp
  ring

/-! ## 4. Measure-level example -/

/-- `N(0, 1)` prior, `σ² = 1`, data 1,2,3: the Bayes posterior is `N(3/2, 1/4)`. -/
theorem ex_std_measure :
    posterior 0 1 1 [1, 2, 3] = gaussianReal (3 / 2) (1 / 4) ∧
      ∫ θ, θ ∂(posterior 0 1 1 [1, 2, 3]) = 3 / 2 := by
  have hv : postVar 1 1 3 = 1 / 4 := by
    rw [postVar]; norm_num
  have hm : postMean 0 1 1 [1, 2, 3] = 3 / 2 := by
    rw [postMean]; norm_num [hv]
  refine ⟨?_, ?_⟩
  · rw [posterior_eq_gaussianReal one_ne_zero one_ne_zero, hm]; norm_num [hv]
  · rw [posterior_mean one_ne_zero one_ne_zero, hm]

end StatKit.NormalNormal
