import Mathlib
import StatKit.GammaPoisson

/-!
# StatKit.NormalInvGamma: exact Normal-Inverse-Gamma conjugacy (unknown mean AND variance)

Model (precision form).  Parameter `(μ, τ) ∈ ℝ × ℝ`, `τ = 1/σ²` the precision.  We work with
the precision `τ ~ Gamma(α, β)` (shape-rate, Mathlib `gammaMeasure α β`), which is the same model
as `σ² ~ InvGamma(α, β)` under `σ² = 1/τ`; this form is used because `gammaMeasure` and
`gaussianPDFReal` are in Mathlib while an inverse-gamma measure is not.  Conditionally
`μ | τ ~ N(m, 1/(κτ))` (= `N(μ₀, σ²/κ₀)`).  The prior `nig p` (`p = (m, κ, α, β)`, all of
`κ, α, β > 0`) is Lebesgue measure on `ℝ × ℝ` with density
    `nigPDF p (μ, τ) = gammaPDFReal α β τ · gaussianPDFReal m (1/(κτ)) μ`   (zero for `τ ≤ 0`).
Data `d : List ℝ` i.i.d. `N(μ, σ² = 1/τ)`: `lik d (μ, τ) = ∏ gaussianPDFReal μ (1/τ) xᵢ`.  The
posterior is DEFINED by Bayes' rule as a measure on `ℝ × ℝ`:
    `posterior p d = (∫⁻ lik d ∂prior)⁻¹ • prior.withDensity (lik d)`.

Update (`n = #d`, `S = Σ xᵢ`, `Q = Σ xᵢ²`, `x̄ = S/n`):
    `κₙ = κ + n`, `mₙ = (κ m + S)/κₙ`, `αₙ = α + n/2`,
    `βₙ = β + (Q + κ m² - κₙ mₙ²)/2 = β + ½ Σ(xᵢ - x̄)² + κ n (x̄ - m)²/(2 κₙ)`  (`batch_β_textbook`).

Headlines.
* `exponent_identity`, `lik_eq`:   completing the square; closed-form likelihood for `τ > 0`.
* `nigPDF_mul_lik`:                density-level conjugacy, pointwise on all of `ℝ × ℝ`:
                                   prior density × likelihood = evidence × `NG(mₙ, κₙ, αₙ, βₙ)` density.
* `lintegral_nig`:                 the prior IS the hierarchical model `τ ~ Gamma(α, β)`,
                                   `μ | τ ~ N(m, 1/(κτ))` (Tonelli form, every measurable `f ≥ 0`).
* `nig_map_snd`, `isProbabilityMeasure_nig`: `τ`-marginal `Gamma(α, β)`; `nig p` is a probability.
* `marginal_eq`:                   marginal likelihood
                                   `= β^α Γ(αₙ) √κ / (Γ(α) βₙ^αₙ √κₙ (2π)^(n/2))`.
* `posterior_eq_nig`:              `posterior p d = nig (batch p d)` (measures on `ℝ × ℝ`).
* `lintegral_posterior`, `posterior_map_snd`: posterior hierarchical form; `τ | d ~ Gamma(αₙ, βₙ)`.
* `posterior_prec_mean`:           `E[τ | d] = αₙ / βₙ`.
* `posterior_mean`, `posterior_mean_of_ne_nil`: `E[μ | d] = mₙ` whenever `αₙ > 1/2` (automatic
                                   for `n ≥ 1`); via `integrable_fst_nig` + reflection `nig_map_reflect`.
* `posterior_eq_of_stats`, `posterior_perm`, `batch_eq_of_stats`, `batch_perm`: sufficiency of
                                   `(n, S, Q)`; permutation invariance.
* `sequential_eq_batch`, `batch_append`, `posterior_append`: sequential = batch (hyperparameters
                                   over any ordered field, and at the measure level).
* exact-ℚ examples `ex_std`, `ex_std_textbook`, `ex_order`, and `ex_std_measure`:
  `NG(0, 1, 1, 1)` + data 1,2,3 gives `NG(3/2, 4, 5/2, 7/2)`, `E[μ | d] = 3/2`, `E[τ | d] = 5/7`.

* Student-t (section 6; `studentTPDFReal`, `studentT` defined here, Mathlib has none):
  `nig_map_fst`:                   `μ`-marginal of `NG(m, κ, α, β)` is `t_{2α}(m, β/(ακ))`;
  `posterior_map_fst`:             `μ | d ~ t_{2αₙ}(mₙ, βₙ/(αₙκₙ))`;
  `isProbabilityMeasure_studentT`, `lintegral_studentTPDF`: the t density integrates to 1;
  `predPDF_eq`, `predictive_eq_studentT`: posterior predictive `x_new | d ~ t_{2αₙ}(mₙ, βₙ(κₙ+1)/(αₙκₙ))`;
  example `ex_std_student_t`: `μ | d ~ t₅(3/2, 7/20)`, `x_new | d ~ t₅(3/2, 7/4)`.

Not covered: `E[σ²] = βₙ/(αₙ - 1)` and posterior variances, an explicit `InvGamma` measure on
`σ²` (we state everything for `τ = 1/σ²`), Student-t moments / CDF / quantiles, improper /
reference priors (`κ = 0`, Jeffreys), multivariate (Normal-Wishart), and floating-point
evaluation of `Γ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace StatKit.NormalInvGamma

/-! ## 1. Hyperparameter updates (any field) -/

/-- Normal-Gamma hyperparameters `(m, κ, α, β)`: `τ ~ Gamma(α, β)` (rate form),
`μ | τ ~ N(m, 1/(κ τ))`. Equivalently `σ² = 1/τ ~ InvGamma(α, β)`, `μ | σ² ~ N(m, σ²/κ)`. -/
@[ext] structure Params (K : Type*) where
  m : K
  κ : K
  α : K
  β : K
deriving DecidableEq

section Hyper

variable {K : Type*} [Field K]

/-- `Σ xᵢ²`. -/
def sumSq (d : List K) : K := (d.map fun x => x ^ 2).sum

/-- One-observation update. -/
def update (p : Params K) (x : K) : Params K :=
  ⟨(p.κ * p.m + x) / (p.κ + 1), p.κ + 1, p.α + 1 / 2,
    p.β + p.κ * (x - p.m) ^ 2 / (2 * (p.κ + 1))⟩

/-- Batch update from the sufficient statistics `(n, S, Q) = (#d, Σx, Σx²)`:
`κₙ = κ + n`, `mₙ = (κ m + S)/κₙ`, `αₙ = α + n/2`, `βₙ = β + (Q + κ m² - κₙ mₙ²)/2`. -/
def batch (p : Params K) (d : List K) : Params K :=
  ⟨(p.κ * p.m + d.sum) / (p.κ + d.length), p.κ + d.length, p.α + d.length / 2,
    p.β + (sumSq d + p.κ * p.m ^ 2 - (p.κ * p.m + d.sum) ^ 2 / (p.κ + d.length)) / 2⟩

/-- Sequential (one observation at a time) updating. -/
def sequential (p : Params K) (d : List K) : Params K := d.foldl update p

/-- Mean of the precision `τ ~ Gamma(α, β)`: `α / β`. -/
def precMean (p : Params K) : K := p.α / p.β

theorem sumSq_perm {d d' : List K} (h : d.Perm d') : sumSq d = sumSq d' :=
  (h.map _).sum_eq

/-- Sufficiency: the batch update depends on the data only through `(n, S, Q)`. -/
theorem batch_eq_of_stats (p : Params K) {d d' : List K} (hn : d.length = d'.length)
    (hs : d.sum = d'.sum) (hq : sumSq d = sumSq d') : batch p d = batch p d' := by
  simp only [batch, hn, hs, hq]

theorem batch_perm (p : Params K) {d d' : List K} (h : d.Perm d') : batch p d = batch p d' :=
  batch_eq_of_stats p h.length_eq h.sum_eq (sumSq_perm h)

/-- `Σ (xᵢ - c)² = Q - 2 c S + n c²`. -/
theorem sum_sq_sub (d : List K) (c : K) :
    (d.map fun x => (x - c) ^ 2).sum = sumSq d - 2 * c * d.sum + d.length * c ^ 2 := by
  induction d with
  | nil => simp [sumSq]
  | cons x d ih =>
    simp only [sumSq, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    rw [ih]; ring

end Hyper

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A proper Normal-Gamma prior: `κ, α, β > 0`. -/
structure Valid (p : Params K) : Prop where
  κ_pos : 0 < p.κ
  α_pos : 0 < p.α
  β_pos : 0 < p.β

theorem Valid.update {p : Params K} (hp : Valid p) (x : K) : Valid (update p x) := by
  have hκ := hp.κ_pos
  refine ⟨by simp only [NormalInvGamma.update]; linarith,
    by simp only [NormalInvGamma.update]; linarith [hp.α_pos], ?_⟩
  simp only [NormalInvGamma.update]
  exact add_pos_of_pos_of_nonneg hp.β_pos
    (div_nonneg (mul_nonneg hκ.le (sq_nonneg _)) (by linarith))

theorem Valid.sequential {p : Params K} (hp : Valid p) (d : List K) : Valid (sequential p d) := by
  induction d generalizing p with
  | nil => simpa [NormalInvGamma.sequential] using hp
  | cons x d ih =>
    simp only [NormalInvGamma.sequential, List.foldl_cons] at ih ⊢
    exact ih (hp.update x)

/-- **Sequential = batch** for the hyperparameters. -/
theorem sequential_eq_batch (p : Params K) (hκ : 0 < p.κ) (d : List K) :
    sequential p d = batch p d := by
  induction d generalizing p with
  | nil =>
    have := hκ.ne'
    ext <;> simp only [sequential, batch, sumSq, List.foldl_nil, List.sum_nil, List.map_nil,
      List.length_nil, Nat.cast_zero, add_zero, zero_div] <;> field_simp <;> ring_nf
  | cons x d ih =>
    have h1 : 0 < p.κ + 1 := by linarith
    simp only [sequential, List.foldl_cons] at ih ⊢
    rw [ih (update p x) h1]
    have h2 : 0 < p.κ + 1 + (d.length : K) := by positivity
    have h3 : 0 < p.κ + ((d.length : K) + 1) := by positivity
    ext <;> simp only [batch, update, sumSq, List.sum_cons, List.map_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] <;> field_simp <;> ring

theorem Valid.batch {p : Params K} (hp : Valid p) (d : List K) : Valid (batch p d) := by
  rw [← sequential_eq_batch p hp.κ_pos]; exact hp.sequential d

theorem batch_append (p : Params K) (hκ : 0 < p.κ) (d₁ d₂ : List K) :
    batch (batch p d₁) d₂ = batch p (d₁ ++ d₂) := by
  have h1 : 0 < (batch p d₁).κ := by simp only [batch]; positivity
  rw [← sequential_eq_batch _ h1, ← sequential_eq_batch _ hκ, ← sequential_eq_batch _ hκ,
    sequential, sequential, sequential, List.foldl_append]

theorem sequential_perm (p : Params K) (hκ : 0 < p.κ) {d d' : List K} (h : d.Perm d') :
    sequential p d = sequential p d' := by
  rw [sequential_eq_batch p hκ, sequential_eq_batch p hκ, batch_perm p h]

/-- Textbook form: for `n > 0`, with `x̄ = S/n`,
`βₙ = β + ½ Σ (xᵢ - x̄)² + κ n (x̄ - m)² / (2 κₙ)`. -/
theorem batch_β_textbook (p : Params K) (hκ : 0 < p.κ) {d : List K} (hd : d ≠ []) :
    (batch p d).β = p.β + (d.map fun x => (x - d.sum / d.length) ^ 2).sum / 2 +
      p.κ * d.length * (d.sum / d.length - p.m) ^ 2 / (2 * (p.κ + d.length)) := by
  have hn : (0 : K) < d.length := by exact_mod_cast List.length_pos_of_ne_nil hd
  have : 0 < p.κ + d.length := by positivity
  rw [sum_sq_sub]
  simp only [batch]
  field_simp
  ring

end Ordered

/-- Prior `(m, κ, α, β) = (0, 1, 1, 1)`, data 1,2,3: `NG(3/2, 4, 5/2, 7/2)`, `E[τ] = 5/7`. -/
theorem ex_std : batch (⟨0, 1, 1, 1⟩ : Params ℚ) [1, 2, 3] = ⟨3 / 2, 4, 5 / 2, 7 / 2⟩ ∧
    precMean (batch (⟨0, 1, 1, 1⟩ : Params ℚ) [1, 2, 3]) = 5 / 7 := by
  constructor <;> norm_num [batch, sumSq, precMean]

/-- The same posterior from the textbook `βₙ` (`x̄ = 2`, `Σ(xᵢ-x̄)² = 2`). -/
theorem ex_std_textbook :
    (1 : ℚ) + ([1, 2, 3].map fun x : ℚ => (x - 2) ^ 2).sum / 2 + 1 * 3 * (2 - 0) ^ 2 / (2 * (1 + 3))
      = 7 / 2 := by
  norm_num

/-- Order does not matter (sequential, two orders): prior `(1, 2, 3, 1/2)`, data 4,0,2 vs 0,2,4. -/
theorem ex_order :
    sequential (⟨1, 2, 3, 1 / 2⟩ : Params ℚ) [4, 0, 2] = ⟨8 / 5, 5, 9 / 2, 51 / 10⟩ ∧
      sequential (⟨1, 2, 3, 1 / 2⟩ : Params ℚ) [0, 2, 4] = ⟨8 / 5, 5, 9 / 2, 51 / 10⟩ := by
  constructor <;> norm_num [sequential, update]


/-! ## 2. Densities on `ℝ × ℝ` (points `(μ, τ)`), likelihood, density-level conjugacy -/

/-- Conditional variance of `μ` given the precision `τ`: `(κ τ)⁻¹` (clamped to `ℝ≥0`). -/
noncomputable def condVar (κ τ : ℝ) : ℝ≥0 := ((κ * τ)⁻¹).toNNReal

/-- Normal-Gamma density at `(μ, τ)`: `Gamma(α, β)(τ) · N(m, 1/(κτ))(μ)`.  It vanishes for `τ ≤ 0`
(`gammaPDFReal` is `0` for `τ < 0`; at `τ = 0` the Gaussian factor has variance `0`, density `0`). -/
noncomputable def nigPDF (p : Params ℝ) (q : ℝ × ℝ) : ℝ :=
  gammaPDFReal p.α p.β q.2 * gaussianPDFReal p.m (condVar p.κ q.2) q.1

/-- The Normal-Gamma prior as a measure on `ℝ × ℝ` (Lebesgue measure with density `nigPDF`). -/
noncomputable def nig (p : Params ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun q => ENNReal.ofReal (nigPDF p q)

/-- Likelihood of `d` at `(μ, τ)`: `∏ N(μ, 1/τ)(xᵢ)` with Mathlib's `gaussianPDFReal`
(variance `σ² = 1/τ`). -/
noncomputable def lik (d : List ℝ) (q : ℝ × ℝ) : ℝ :=
  (d.map fun x => gaussianPDFReal q.1 (q.2⁻¹).toNNReal x).prod

/-- Gaussian density with variance `c⁻¹` in precision form. -/
theorem gaussianPDFReal_inv {c : ℝ} (hc : 0 < c) (m x : ℝ) :
    gaussianPDFReal m (c⁻¹).toNNReal x = √c / √(2 * π) * rexp (-(c * (x - m) ^ 2) / 2) := by
  rw [gaussianPDFReal, Real.coe_toNNReal _ (inv_nonneg.2 hc.le), Real.sqrt_mul (by positivity),
    Real.sqrt_inv, mul_inv, inv_inv]
  have : 0 < √c := Real.sqrt_pos.2 hc
  congr 1
  · ring
  · congr 1; field_simp

/-- Closed form of the likelihood for `τ > 0`. -/
theorem lik_eq (d : List ℝ) (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    lik d (μ, τ) = (√τ / √(2 * π)) ^ d.length *
      rexp (-(τ * (sumSq d - 2 * μ * d.sum + d.length * μ ^ 2)) / 2) := by
  induction d with
  | nil => simp [lik, sumSq]
  | cons x d ih =>
    simp only [lik, sumSq, List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
      at ih ⊢
    rw [ih, gaussianPDFReal_inv hτ, pow_succ, mul_mul_mul_comm, ← exp_add]
    congr 1
    · ring
    · congr 1; push_cast; ring

theorem lik_nonneg (d : List ℝ) (q : ℝ × ℝ) : 0 ≤ lik d q :=
  List.prod_nonneg fun _ h => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    exact gaussianPDFReal_nonneg _ _ _

theorem nigPDF_nonneg {p : Params ℝ} (hp : Valid p) (q : ℝ × ℝ) : 0 ≤ nigPDF p q :=
  mul_nonneg (gammaPDFReal_nonneg hp.α_pos hp.β_pos _) (gaussianPDFReal_nonneg _ _ _)

theorem measurable_nigPDF (p : Params ℝ) : Measurable (nigPDF p) := by
  have h : Measurable fun q : ℝ × ℝ => gammaPDFReal p.α p.β q.2 :=
    (measurable_gammaPDFReal p.α p.β).comp measurable_snd
  unfold nigPDF condVar gaussianPDFReal
  simp only [Real.coe_toNNReal']
  exact h.mul (by fun_prop)

theorem measurable_lik (d : List ℝ) : Measurable (lik d) := by
  induction d with
  | nil => unfold lik; simp only [List.map_nil, List.prod_nil]; exact measurable_const
  | cons x d ih =>
    unfold lik at ih ⊢
    simp only [List.map_cons, List.prod_cons]
    refine Measurable.mul ?_ ih
    unfold gaussianPDFReal
    simp only [Real.coe_toNNReal']
    fun_prop

/-- Completing the square in `μ` (pure algebra): prior exponent + likelihood exponent
= posterior exponent. -/
theorem exponent_identity (m κ β Q S n μ τ : ℝ) (hκ : κ + n ≠ 0) :
    -(β * τ) + -(κ * τ * (μ - m) ^ 2) / 2 + -(τ * (Q - 2 * μ * S + n * μ ^ 2)) / 2 =
      -((β + (Q + κ * m ^ 2 - (κ * m + S) ^ 2 / (κ + n)) / 2) * τ) +
        -((κ + n) * τ * (μ - (κ * m + S) / (κ + n)) ^ 2) / 2 := by
  field_simp
  ring

/-- `τ^(α + n/2 - 1) = τ^(α - 1) · (√τ)^n`. -/
theorem rpow_shape_half {τ : ℝ} (hτ : 0 < τ) (a : ℝ) (n : ℕ) :
    τ ^ (a + n / 2 - 1) = τ ^ (a - 1) * √τ ^ n := by
  rw [show a + n / 2 - 1 = (a - 1) + n / 2 by ring, rpow_add hτ, Real.sqrt_eq_rpow,
    ← rpow_natCast, ← rpow_mul hτ.le]
  congr 2; ring

/-- The `(μ, τ)`-free proportionality constant (the marginal likelihood):
`β^α Γ(αₙ) √κ / (Γ(α) βₙ^αₙ √κₙ (2π)^(n/2))`. -/
noncomputable def evidence (p : Params ℝ) (d : List ℝ) : ℝ :=
  p.β ^ p.α / Gamma p.α * (Gamma (batch p d).α / (batch p d).β ^ (batch p d).α) *
    (√p.κ / √(batch p d).κ) / √(2 * π) ^ d.length

theorem evidence_pos {p : Params ℝ} (hp : Valid p) (d : List ℝ) : 0 < evidence p d := by
  have hb := hp.batch d
  have := Gamma_pos_of_pos hp.α_pos
  have := Gamma_pos_of_pos hb.α_pos
  have := rpow_pos_of_pos hp.β_pos p.α
  have := rpow_pos_of_pos hb.β_pos (batch p d).α
  have := Real.sqrt_pos.2 hp.κ_pos
  have := Real.sqrt_pos.2 hb.κ_pos
  unfold evidence; positivity

/-- **Density-level conjugacy**, pointwise on all of `ℝ × ℝ`:
`NG(m, κ, α, β)` density × likelihood = evidence × `NG(mₙ, κₙ, αₙ, βₙ)` density. -/
theorem nigPDF_mul_lik {p : Params ℝ} (hp : Valid p) (d : List ℝ) (q : ℝ × ℝ) :
    nigPDF p q * lik d q = evidence p d * nigPDF (batch p d) q := by
  obtain ⟨μ, τ⟩ := q
  have hb := hp.batch d
  rcases lt_trichotomy τ 0 with h | rfl | h
  · simp [nigPDF, gammaPDFReal, not_le.2 h]
  · simp [nigPDF, condVar, gaussianPDFReal]
  · have hκτ : 0 < p.κ * τ := mul_pos hp.κ_pos h
    have hκτ' : 0 < (batch p d).κ * τ := mul_pos hb.κ_pos h
    simp only [nigPDF, gammaPDFReal, h.le, ↓reduceIte, condVar]
    rw [gaussianPDFReal_inv hκτ, gaussianPDFReal_inv hκτ', lik_eq d μ h,
      Real.sqrt_mul hp.κ_pos.le, Real.sqrt_mul hb.κ_pos.le,
      show (batch p d).α - 1 = p.α + d.length / 2 - 1 by simp only [batch],
      rpow_shape_half h, div_pow]
    have hE : rexp (-(p.β * τ)) * rexp (-(p.κ * τ * (μ - p.m) ^ 2) / 2) *
        rexp (-(τ * (sumSq d - 2 * μ * d.sum + d.length * μ ^ 2)) / 2) =
        rexp (-((batch p d).β * τ)) * rexp (-((batch p d).κ * τ * (μ - (batch p d).m) ^ 2) / 2) := by
      simp only [← exp_add]
      congr 1
      simp only [batch]
      exact exponent_identity _ _ _ _ _ _ _ _ hb.κ_pos.ne'
    have h1 := (Gamma_pos_of_pos hp.α_pos).ne'
    have h2 := (Gamma_pos_of_pos hb.α_pos).ne'
    have h3 := (rpow_pos_of_pos hb.β_pos (batch p d).α).ne'
    have h4 := (Real.sqrt_pos.2 hb.κ_pos).ne'
    have h5 : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    unfold evidence
    simp only [mul_comm p.β τ, mul_comm (batch p d).β τ] at hE ⊢
    linear_combination (norm := skip) (p.β ^ p.α / Gamma p.α * τ ^ (p.α - 1) * √τ ^ d.length *
      (√p.κ * √τ / √(2 * π)) / √(2 * π) ^ d.length) * hE
    field_simp
    ring

/-! ## 3. The prior as a hierarchical model; posterior as a measure -/

theorem ae_ne_zero : ∀ᵐ τ : ℝ ∂volume, τ ≠ 0 := by
  rw [ae_iff]; simp

/-- **The prior is the hierarchical model** `τ ~ Gamma(α, β)`, `μ | τ ~ N(m, 1/(κτ))`:
for every measurable `f ≥ 0`, `∫ f dNG = ∫ (∫ f(μ, τ) dN(m, 1/(κτ))(μ)) dGamma(α, β)(τ)`. -/
theorem lintegral_nig {p : Params ℝ} (hp : Valid p) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ q, f q ∂(nig p) =
      ∫⁻ τ, ∫⁻ μ, f (μ, τ) ∂(gaussianReal p.m (condVar p.κ τ)) ∂(gammaMeasure p.α p.β) := by
  rw [nig, lintegral_withDensity_eq_lintegral_mul _ (measurable_nigPDF p).ennreal_ofReal hf,
    Measure.volume_eq_prod,
    lintegral_prod_symm _ (((measurable_nigPDF p).ennreal_ofReal.mul hf).aemeasurable),
    gammaMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (show Measurable (gammaPDF p.α p.β) from (measurable_gammaPDFReal _ _).ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne_zero] with τ hτ0
  simp only [Pi.mul_apply]
  rcases lt_or_gt_of_ne hτ0 with h | h
  · simp [nigPDF, gammaPDF, gammaPDFReal, not_le.2 h]
  · have hv : condVar p.κ τ ≠ 0 := by
      simp only [condVar, ne_eq, Real.toNNReal_eq_zero, not_le]
      exact inv_pos.2 (mul_pos hp.κ_pos h)
    rw [gaussianReal_of_var_ne_zero _ hv,
      lintegral_withDensity_eq_lintegral_mul _
        (show Measurable (gaussianPDF p.m (condVar p.κ τ)) from
          (measurable_gaussianPDFReal _ _).ennreal_ofReal)
        (show Measurable fun μ => f (μ, τ) from hf.comp measurable_prodMk_right),
      ← lintegral_const_mul' (gammaPDF p.α p.β τ) _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun μ => ?_
    simp only [Pi.mul_apply, nigPDF, gammaPDF, gaussianPDF]
    rw [ENNReal.ofReal_mul (gammaPDFReal_nonneg hp.α_pos hp.β_pos _), mul_assoc]

/-- The `τ`-marginal of `NG(m, κ, α, β)` is `Gamma(α, β)`. -/
theorem nig_map_snd {p : Params ℝ} (hp : Valid p) :
    (nig p).map Prod.snd = gammaMeasure p.α p.β := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs,
    ← lintegral_indicator_one (hs.preimage measurable_snd),
    lintegral_nig hp _ ((measurable_one.indicator (hs.preimage measurable_snd))),
    ← lintegral_indicator_one hs]
  refine lintegral_congr fun τ => ?_
  have e : ∀ μ : ℝ, (Prod.snd ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (μ, τ) =
      s.indicator 1 τ := fun _ => rfl
  simp only [e, lintegral_const, measure_univ, mul_one]

theorem isProbabilityMeasure_nig {p : Params ℝ} (hp : Valid p) : IsProbabilityMeasure (nig p) := by
  have := isProbabilityMeasure_gammaMeasure hp.α_pos hp.β_pos
  constructor
  rw [← Set.preimage_univ (f := Prod.snd), ← Measure.map_apply measurable_snd MeasurableSet.univ,
    nig_map_snd hp, measure_univ]

/-- `E[τ] = α / β` under `NG(m, κ, α, β)`. -/
theorem integral_snd_nig {p : Params ℝ} (hp : Valid p) :
    ∫ q, q.2 ∂(nig p) = p.α / p.β := by
  have h := integral_map (μ := nig p) measurable_snd.aemeasurable
    (f := fun τ : ℝ => τ) measurable_id.aestronglyMeasurable
  rw [nig_map_snd hp] at h
  rw [← h, StatKit.GammaPoisson.integral_gammaMeasure hp.α_pos hp.β_pos]

/-- Marginal likelihood `∫ lik d dNG`. -/
noncomputable def marginal (p : Params ℝ) (d : List ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (lik d q) ∂(nig p)

/-- Bayes' rule: posterior = normalized `prior × likelihood`, a measure on `ℝ × ℝ`. -/
noncomputable def posterior (p : Params ℝ) (d : List ℝ) : Measure (ℝ × ℝ) :=
  (marginal p d)⁻¹ • (nig p).withDensity fun q => ENNReal.ofReal (lik d q)

theorem nig_withDensity_lik {p : Params ℝ} (hp : Valid p) (d : List ℝ) :
    (nig p).withDensity (fun q => ENNReal.ofReal (lik d q)) =
      ENNReal.ofReal (evidence p d) • nig (batch p d) := by
  rw [nig, ← withDensity_mul _ (measurable_nigPDF p).ennreal_ofReal
    (measurable_lik d).ennreal_ofReal, nig, ← withDensity_smul _
    (measurable_nigPDF _).ennreal_ofReal]
  congr 1
  funext q
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (nigPDF_nonneg hp q), nigPDF_mul_lik hp,
    ENNReal.ofReal_mul (evidence_pos hp d).le]

/-- The marginal likelihood in closed form. -/
theorem marginal_eq {p : Params ℝ} (hp : Valid p) (d : List ℝ) :
    marginal p d = ENNReal.ofReal (evidence p d) := by
  have key := congrArg (fun μ : Measure (ℝ × ℝ) => μ univ) (nig_withDensity_lik hp d)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.smul_apply,
    smul_eq_mul] at key
  have := isProbabilityMeasure_nig (hp.batch d)
  rw [marginal, key, measure_univ, mul_one]

/-- **Conjugacy (headline).** Normal-Gamma prior `NG(m, κ, α, β)` on `(μ, τ)`, data i.i.d.
`N(μ, 1/τ)`: the Bayes posterior is exactly `NG(mₙ, κₙ, αₙ, βₙ) = nig (batch p d)`. -/
theorem posterior_eq_nig {p : Params ℝ} (hp : Valid p) (d : List ℝ) :
    posterior p d = nig (batch p d) := by
  rw [posterior, marginal_eq hp, nig_withDensity_lik hp, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (evidence_pos hp d)).ne'
      ENNReal.ofReal_ne_top, one_smul]

theorem isProbabilityMeasure_posterior {p : Params ℝ} (hp : Valid p) (d : List ℝ) :
    IsProbabilityMeasure (posterior p d) := by
  rw [posterior_eq_nig hp]; exact isProbabilityMeasure_nig (hp.batch d)

/-- The posterior, as a hierarchical model: `τ | d ~ Gamma(αₙ, βₙ)`, `μ | τ, d ~ N(mₙ, 1/(κₙτ))`. -/
theorem lintegral_posterior {p : Params ℝ} (hp : Valid p) (d : List ℝ) (f : ℝ × ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ q, f q ∂(posterior p d) =
      ∫⁻ τ, ∫⁻ μ, f (μ, τ) ∂(gaussianReal (batch p d).m (condVar (batch p d).κ τ))
        ∂(gammaMeasure (batch p d).α (batch p d).β) := by
  rw [posterior_eq_nig hp, lintegral_nig (hp.batch d) f hf]

/-- Posterior `τ`-marginal: `Gamma(αₙ, βₙ)`. -/
theorem posterior_map_snd {p : Params ℝ} (hp : Valid p) (d : List ℝ) :
    (posterior p d).map Prod.snd = gammaMeasure (batch p d).α (batch p d).β := by
  rw [posterior_eq_nig hp, nig_map_snd (hp.batch d)]

/-- Posterior mean of the precision: `E[τ | d] = αₙ / βₙ`. -/
theorem posterior_prec_mean {p : Params ℝ} (hp : Valid p) (d : List ℝ) :
    ∫ q, q.2 ∂(posterior p d) = precMean (batch p d) := by
  rw [posterior_eq_nig hp, integral_snd_nig (hp.batch d), precMean]

/-- Sufficiency at the measure level: the posterior depends on the data only via `(n, S, Q)`. -/
theorem posterior_eq_of_stats {p : Params ℝ} (hp : Valid p) {d d' : List ℝ}
    (hn : d.length = d'.length) (hs : d.sum = d'.sum) (hq : sumSq d = sumSq d') :
    posterior p d = posterior p d' := by
  rw [posterior_eq_nig hp, posterior_eq_nig hp, batch_eq_of_stats p hn hs hq]

theorem posterior_perm {p : Params ℝ} (hp : Valid p) {d d' : List ℝ} (h : d.Perm d') :
    posterior p d = posterior p d' :=
  posterior_eq_of_stats hp h.length_eq h.sum_eq (sumSq_perm h)

/-- Sequential = batch at the measure level: the `d₁` posterior `NG(batch p d₁)` used as the
prior for `d₂` gives the posterior of `d₁ ++ d₂` under the original prior. -/
theorem posterior_append {p : Params ℝ} (hp : Valid p) (d₁ d₂ : List ℝ) :
    posterior (batch p d₁) d₂ = posterior p (d₁ ++ d₂) := by
  rw [posterior_eq_nig (hp.batch d₁), posterior_eq_nig hp, batch_append p hp.κ_pos]

/-! ## 4. Posterior mean of `μ` (needs `αₙ > 1/2`)

The `μ`-marginal of `NG(m, κ, α, β)` is a Student-t with `2α` degrees of freedom, whose mean exists
iff `2α > 1`.  Integrability is proved by Tonelli: `E|μ| ≤ |m| + E[(κτ)^(-1/2)]` and
`∫ τ^(-1/2) dGamma(α, β) < ∞` for `α > 1/2`; the value `m` then follows from the reflection
symmetry `μ ↦ 2m - μ` of the prior. -/

theorem lintegral_sq_sub_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫⁻ x, ‖x - m‖ₑ ^ 2 ∂(gaussianReal m v) = ENNReal.ofReal v := by
  have hm : MemLp (fun x : ℝ => x) 2 (gaussianReal m v) := memLp_id_gaussianReal' 2 (by simp)
  have h := ofReal_variance hm
  rw [variance_fun_id_gaussianReal, evariance, integral_id_gaussianReal] at h
  exact h.symm

/-- `E|X| ≤ |m| + √v` for `X ~ N(m, v)`. -/
theorem lintegral_enorm_gaussianReal_le (m : ℝ) (v : ℝ≥0) :
    ∫⁻ x, ‖x‖ₑ ∂(gaussianReal m v) ≤ ‖m‖ₑ + ENNReal.ofReal √(v : ℝ) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var, lintegral_dirac' _ measurable_enorm]; simp
  · have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hv2 : (v : ℝ) = √(v : ℝ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
    set s := √(v : ℝ)
    have hpt : ∀ x : ℝ, ‖x‖ₑ ≤ ‖m‖ₑ + (ENNReal.ofReal (s / 2) +
        ENNReal.ofReal (1 / (2 * s)) * ‖x - m‖ₑ ^ 2) := by
      intro x
      have h1 : ‖x‖ₑ ≤ ‖m‖ₑ + ‖x - m‖ₑ := by
        calc ‖x‖ₑ = ‖m + (x - m)‖ₑ := by rw [add_sub_cancel]
          _ ≤ _ := enorm_add_le _ _
      refine h1.trans (add_le_add le_rfl ?_)
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := sq_nonneg (|x - m| - s)
      rw [show s / 2 + 1 / (2 * s) * |x - m| ^ 2 = (s ^ 2 + |x - m| ^ 2) / (2 * s) by
        field_simp, le_div_iff₀ (by positivity)]
      nlinarith
    calc ∫⁻ x, ‖x‖ₑ ∂(gaussianReal m v)
        ≤ ∫⁻ x, ‖m‖ₑ + (ENNReal.ofReal (s / 2) + ENNReal.ofReal (1 / (2 * s)) * ‖x - m‖ₑ ^ 2)
            ∂(gaussianReal m v) := lintegral_mono hpt
      _ = ‖m‖ₑ + (ENNReal.ofReal (s / 2) + ENNReal.ofReal (1 / (2 * s)) * ENNReal.ofReal v) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (by fun_prop), lintegral_sq_sub_gaussianReal]
      _ = ‖m‖ₑ + ENNReal.ofReal s := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), hv2]
        congr 2
        field_simp
        ring

theorem measurable_sqrt_condVar (κ : ℝ) :
    Measurable fun τ : ℝ => ENNReal.ofReal √(condVar κ τ : ℝ) := by
  unfold condVar
  simp only [Real.coe_toNNReal']
  fun_prop

/-- `∫ (κτ)^(-1/2) dGamma(α, β)(τ) < ∞` for `α > 1/2`. -/
theorem lintegral_sqrt_condVar_lt_top {p : Params ℝ} (hp : Valid p) (hα : 1 / 2 < p.α) :
    ∫⁻ τ, ENNReal.ofReal √(condVar p.κ τ : ℝ) ∂(gammaMeasure p.α p.β) < ∞ := by
  have hα' : 0 < p.α - 1 / 2 := by linarith
  set C := √p.β * Gamma (p.α - 1 / 2) / (Gamma p.α * √p.κ)
  have hm : Measurable (gammaPDF p.α p.β) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hm' : Measurable (gammaPDF (p.α - 1 / 2) p.β) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm (measurable_sqrt_condVar _)]
  calc ∫⁻ τ, (gammaPDF p.α p.β * fun τ => ENNReal.ofReal √(condVar p.κ τ : ℝ)) τ
      ≤ ∫⁻ τ, ENNReal.ofReal C * gammaPDF (p.α - 1 / 2) p.β τ := by
        refine lintegral_mono fun τ => ?_
        simp only [Pi.mul_apply]
        rcases lt_trichotomy τ 0 with h | rfl | h
        · rw [gammaPDF_of_neg h, zero_mul]; exact bot_le
        · simp [condVar]
        · have hκτ : 0 ≤ (p.κ * τ)⁻¹ := (inv_pos.2 (mul_pos hp.κ_pos h)).le
          refine le_of_eq ?_
          simp only [gammaPDF, gammaPDFReal, h.le, ↓reduceIte, condVar,
            Real.coe_toNNReal _ hκτ]
          rw [← ENNReal.ofReal_mul (by
              have := gammaPDFReal_nonneg hp.α_pos hp.β_pos τ
              simp only [gammaPDFReal, h.le, ↓reduceIte] at this; exact this),
            ← ENNReal.ofReal_mul (by
              have := Gamma_pos_of_pos hp.α_pos; have := Gamma_pos_of_pos hα'
              have := Real.sqrt_pos.2 hp.κ_pos; positivity)]
          congr 1
          have h1 : τ ^ (p.α - 1 / 2 - 1) = τ ^ (p.α - 1) / √τ := by
            rw [show p.α - 1 / 2 - 1 = (p.α - 1) - 1 / 2 by ring, rpow_sub h, Real.sqrt_eq_rpow]
          have h2 : p.β ^ p.α = p.β ^ (p.α - 1 / 2) * √p.β := by
            rw [Real.sqrt_eq_rpow, ← rpow_add hp.β_pos]; ring_nf
          have := (Gamma_pos_of_pos hp.α_pos).ne'
          have := (Gamma_pos_of_pos hα').ne'
          have := (Real.sqrt_pos.2 hp.κ_pos).ne'
          have := (Real.sqrt_pos.2 h).ne'
          rw [h1, h2, Real.sqrt_inv, Real.sqrt_mul hp.κ_pos.le]
          simp only [C]
          generalize Gamma (p.α - 1 / 2) = G at *
          field_simp
    _ = ENNReal.ofReal C := by
        rw [lintegral_const_mul _ hm', lintegral_gammaPDF_eq_one hα' hp.β_pos, mul_one]
    _ < ∞ := ENNReal.ofReal_lt_top

/-- `μ` is integrable under `NG(m, κ, α, β)` when `α > 1/2`. -/
theorem integrable_fst_nig {p : Params ℝ} (hp : Valid p) (hα : 1 / 2 < p.α) :
    Integrable (fun q : ℝ × ℝ => q.1) (nig p) := by
  have := isProbabilityMeasure_gammaMeasure hp.α_pos hp.β_pos
  refine ⟨measurable_fst.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_nig hp _ measurable_fst.enorm]
  calc ∫⁻ τ, ∫⁻ μ, ‖(μ, τ).1‖ₑ ∂(gaussianReal p.m (condVar p.κ τ)) ∂(gammaMeasure p.α p.β)
      ≤ ∫⁻ τ, ‖p.m‖ₑ + ENNReal.ofReal √(condVar p.κ τ : ℝ) ∂(gammaMeasure p.α p.β) :=
        lintegral_mono fun τ => lintegral_enorm_gaussianReal_le _ _
    _ = ‖p.m‖ₑ + ∫⁻ τ, ENNReal.ofReal √(condVar p.κ τ : ℝ) ∂(gammaMeasure p.α p.β) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨enorm_lt_top, lintegral_sqrt_condVar_lt_top hp hα⟩

/-- Reflection symmetry `μ ↦ 2m - μ` of `NG(m, κ, α, β)`. -/
theorem nig_map_reflect {p : Params ℝ} (hp : Valid p) :
    (nig p).map (fun q : ℝ × ℝ => (2 * p.m - q.1, q.2)) = nig p := by
  have hR : Measurable fun q : ℝ × ℝ => (2 * p.m - q.1, q.2) := by fun_prop
  ext s hs
  rw [Measure.map_apply hR hs, ← lintegral_indicator_one (hs.preimage hR),
    lintegral_nig hp _ (measurable_one.indicator (hs.preimage hR)),
    ← lintegral_indicator_one hs, lintegral_nig hp _ (measurable_one.indicator hs)]
  refine lintegral_congr fun τ => ?_
  have e : ∀ μ : ℝ, ((fun q : ℝ × ℝ => (2 * p.m - q.1, q.2)) ⁻¹' s).indicator
      (1 : ℝ × ℝ → ℝ≥0∞) (μ, τ) = s.indicator 1 (2 * p.m - μ, τ) := fun _ => rfl
  simp only [e]
  have hg : Measurable fun μ : ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (μ, τ) :=
    (measurable_one.indicator hs).comp measurable_prodMk_right
  rw [← lintegral_map (f := fun μ : ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (μ, τ))
    (g := fun μ : ℝ => 2 * p.m - μ) hg (by fun_prop), gaussianReal_map_const_sub,
    show 2 * p.m - p.m = p.m by ring]

/-- `E[μ] = m` under `NG(m, κ, α, β)` when `α > 1/2`. -/
theorem integral_fst_nig {p : Params ℝ} (hp : Valid p) (hα : 1 / 2 < p.α) :
    ∫ q, q.1 ∂(nig p) = p.m := by
  have := isProbabilityMeasure_nig hp
  have hi := integrable_fst_nig hp hα
  have hR : Measurable fun q : ℝ × ℝ => (2 * p.m - q.1, q.2) := by fun_prop
  have h := integral_map (μ := nig p) hR.aemeasurable (f := fun q : ℝ × ℝ => q.1)
    measurable_fst.aestronglyMeasurable
  rw [nig_map_reflect hp, integral_sub (integrable_const _) hi] at h
  simp at h
  linarith

/-- **Posterior mean of `μ`:** `E[μ | d] = mₙ = (κ m + S)/(κ + n)`, whenever `αₙ > 1/2`. -/
theorem posterior_mean {p : Params ℝ} (hp : Valid p) (d : List ℝ) (hα : 1 / 2 < (batch p d).α) :
    ∫ q, q.1 ∂(posterior p d) = (batch p d).m := by
  rw [posterior_eq_nig hp, integral_fst_nig (hp.batch d) hα]

/-- With at least one observation, `αₙ = α + n/2 > 1/2` automatically. -/
theorem posterior_mean_of_ne_nil {p : Params ℝ} (hp : Valid p) {d : List ℝ} (hd : d ≠ []) :
    ∫ q, q.1 ∂(posterior p d) = (p.κ * p.m + d.sum) / (p.κ + d.length) := by
  have hn : (1 : ℝ) ≤ d.length := by exact_mod_cast List.length_pos_of_ne_nil hd
  refine posterior_mean hp d ?_
  simp only [batch]
  linarith [hp.α_pos]

/-! ## 5. Measure-level example -/

/-- `NG(0, 1, 1, 1)` prior, data 1,2,3: the Bayes posterior is `NG(3/2, 4, 5/2, 7/2)`,
`E[μ | d] = 3/2` and `E[τ | d] = 5/7`. -/
theorem ex_std_measure :
    posterior ⟨0, 1, 1, 1⟩ [1, 2, 3] = nig ⟨3 / 2, 4, 5 / 2, 7 / 2⟩ ∧
      ∫ q, q.1 ∂(posterior ⟨0, 1, 1, 1⟩ [1, 2, 3]) = 3 / 2 ∧
      ∫ q, q.2 ∂(posterior ⟨0, 1, 1, 1⟩ [1, 2, 3]) = 5 / 7 := by
  have hp : Valid (⟨0, 1, 1, 1⟩ : Params ℝ) := ⟨one_pos, one_pos, one_pos⟩
  have hb : batch (⟨0, 1, 1, 1⟩ : Params ℝ) [1, 2, 3] = ⟨3 / 2, 4, 5 / 2, 7 / 2⟩ := by
    norm_num [batch, sumSq]
  refine ⟨?_, ?_, ?_⟩
  · rw [posterior_eq_nig hp, hb]
  · rw [posterior_mean hp _ (by rw [hb]; norm_num), hb]
  · rw [posterior_prec_mean hp, hb, precMean]; norm_num

/-! ## 6. Student-t marginal of `μ` and Student-t posterior predictive

Mathlib has no Student-t law, so we define `studentTPDFReal ν μ σ2` (degrees of freedom `ν`,
location `μ`, scale² `σ2`) and `studentT ν μ σ2 = volume.withDensity …`.  Integrating the precision
out of the Normal-Gamma density is a Gamma integral (`nigPDF_eq_gamma`, `lintegral_nigPDF_snd`),
giving `nig_map_fst : (nig p).map Prod.fst = studentT (2α) m (β/(ακ))`; normalization of the
Student-t law follows (`isProbabilityMeasure_studentT`, `lintegral_studentTPDF`).  The posterior
predictive density `predPDF p d x = ∫ N(x; μ, 1/τ) d posterior` is the one-observation evidence of
`NG(batch p d)`, which is `t_{2αₙ}(mₙ, βₙ(κₙ+1)/(αₙκₙ))` (`predPDF_eq`, `predictive_eq_studentT`). -/

/-- Student-t density with `ν` degrees of freedom, location `μ`, scale² `σ2`. -/
noncomputable def studentTPDFReal (ν μ σ2 x : ℝ) : ℝ :=
  Gamma ((ν + 1) / 2) / (Gamma (ν / 2) * √(ν * π * σ2)) *
    (1 + (x - μ) ^ 2 / (ν * σ2)) ^ (-((ν + 1) / 2))

/-- Student-t measure (Lebesgue measure with density `studentTPDFReal`). -/
noncomputable def studentT (ν μ σ2 : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (studentTPDFReal ν μ σ2 x)

theorem measurable_studentTPDFReal (ν μ σ2 : ℝ) : Measurable (studentTPDFReal ν μ σ2) := by
  unfold studentTPDFReal; fun_prop

theorem studentTPDFReal_nonneg {ν σ2 : ℝ} (hν : 0 < ν) (hσ : 0 < σ2) (μ x : ℝ) :
    0 ≤ studentTPDFReal ν μ σ2 x := by
  unfold studentTPDFReal
  refine mul_nonneg (div_nonneg (Gamma_pos_of_pos (by linarith)).le
    (mul_nonneg (Gamma_pos_of_pos (by linarith)).le (Real.sqrt_nonneg _)))
    (Real.rpow_nonneg ?_ _)
  have : 0 ≤ (x - μ) ^ 2 / (ν * σ2) := div_nonneg (sq_nonneg _) (mul_pos hν hσ).le
  linarith

/-- Student-t density in Normal-Gamma coordinates: `ν = 2α`, `σ2 = β/(ακ)`. -/
theorem studentTPDFReal_nig {α β κ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hκ : 0 < κ) (m x : ℝ) :
    studentTPDFReal (2 * α) m (β / (α * κ)) x =
      β ^ α / Gamma α * (√κ / √(2 * π)) *
        (Gamma (α + 1 / 2) / (β + κ * (x - m) ^ 2 / 2) ^ (α + 1 / 2)) := by
  have hr : 0 < β + κ * (x - m) ^ 2 / 2 := by positivity
  unfold studentTPDFReal
  have h1 : (2 * α + 1) / 2 = α + 1 / 2 := by ring
  have h2 : 2 * α / 2 = α := by ring
  have h3 : 2 * α * π * (β / (α * κ)) = 2 * π * β / κ := by field_simp
  have h4 : 1 + (x - m) ^ 2 / (2 * α * (β / (α * κ))) = (β + κ * (x - m) ^ 2 / 2) / β := by
    field_simp
  rw [h1, h2, h3, h4, Real.rpow_neg (div_pos hr hβ).le, Real.div_rpow hr.le hβ.le,
    inv_div, Real.rpow_add hβ, ← Real.sqrt_eq_rpow,
    Real.sqrt_div' _ hκ.le, Real.sqrt_mul (by positivity)]
  have hsβ : 0 < √β := Real.sqrt_pos.2 hβ
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  have hs2 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have hg : 0 < Gamma α := Gamma_pos_of_pos hα
  have hrc : 0 < (β + κ * (x - m) ^ 2 / 2) ^ α := Real.rpow_pos_of_pos hr _
  have hrc' : 0 < (β + κ * (x - m) ^ 2 / 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hr _
  field_simp

/-- Pointwise: the Normal-Gamma density at `(μ, τ)`, `τ > 0`, is a multiple of a Gamma density
in `τ` with shape `α + 1/2` and rate `β + κ(μ - m)²/2`. -/
theorem nigPDF_eq_gamma {p : Params ℝ} (hp : Valid p) (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    nigPDF p (μ, τ) =
      p.β ^ p.α / Gamma p.α * (√p.κ / √(2 * π)) *
        (Gamma (p.α + 1 / 2) / (p.β + p.κ * (μ - p.m) ^ 2 / 2) ^ (p.α + 1 / 2)) *
        gammaPDFReal (p.α + 1 / 2) (p.β + p.κ * (μ - p.m) ^ 2 / 2) τ := by
  have hr : 0 < p.β + p.κ * (μ - p.m) ^ 2 / 2 := by have := hp.β_pos; have := hp.κ_pos; positivity
  have hκτ : 0 < p.κ * τ := mul_pos hp.κ_pos hτ
  unfold nigPDF condVar
  simp only
  rw [gaussianPDFReal_inv hκτ, gammaPDFReal, gammaPDFReal, ite_eq_left hτ.le, ite_eq_left hτ.le,
    Real.sqrt_mul hp.κ_pos.le, Real.sqrt_eq_rpow τ]
  have hg : 0 < Gamma (p.α + 1 / 2) := Gamma_pos_of_pos (by linarith [hp.α_pos])
  have hrc : 0 < (p.β + p.κ * (μ - p.m) ^ 2 / 2) ^ (p.α + 1 / 2) := Real.rpow_pos_of_pos hr _
  have e1 : τ ^ (p.α + 1 / 2 - 1) = τ ^ (p.α - 1) * τ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hτ]; ring_nf
  have e2 : rexp (-((p.β + p.κ * (μ - p.m) ^ 2 / 2) * τ)) =
      rexp (-(p.β * τ)) * rexp (-(p.κ * τ * (μ - p.m) ^ 2) / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2]
  set G := Gamma (p.α + 1 / 2)
  set R := (p.β + p.κ * (μ - p.m) ^ 2 / 2) ^ (p.α + 1 / 2)
  have hG : G ≠ 0 := hg.ne'
  have hR : R ≠ 0 := hrc.ne'
  field_simp

/-- **Mixture integral.** Integrating the precision out of the Normal-Gamma density gives the
Student-t density `t_{2α}(m, β/(ακ))` in `μ`. -/
theorem lintegral_nigPDF_snd {p : Params ℝ} (hp : Valid p) (μ : ℝ) :
    ∫⁻ τ, ENNReal.ofReal (nigPDF p (μ, τ)) =
      ENNReal.ofReal (studentTPDFReal (2 * p.α) p.m (p.β / (p.α * p.κ)) μ) := by
  have hr : 0 < p.β + p.κ * (μ - p.m) ^ 2 / 2 := by have := hp.β_pos; have := hp.κ_pos; positivity
  have ha : 0 < p.α + 1 / 2 := by linarith [hp.α_pos]
  set C := p.β ^ p.α / Gamma p.α * (√p.κ / √(2 * π)) *
        (Gamma (p.α + 1 / 2) / (p.β + p.κ * (μ - p.m) ^ 2 / 2) ^ (p.α + 1 / 2)) with hC
  have hC0 : 0 ≤ C := by
    have := hp.β_pos; have := Gamma_pos_of_pos hp.α_pos; have := Gamma_pos_of_pos ha
    have := Real.rpow_pos_of_pos hr (p.α + 1 / 2); positivity
  have hae : (fun τ => ENNReal.ofReal (nigPDF p (μ, τ))) =ᵐ[volume]
      fun τ => ENNReal.ofReal C * gammaPDF (p.α + 1 / 2) (p.β + p.κ * (μ - p.m) ^ 2 / 2) τ := by
    filter_upwards [ae_ne_zero] with τ hτ0
    rcases lt_or_gt_of_ne hτ0 with h | h
    · simp [nigPDF, gammaPDF, gammaPDFReal, not_le.2 h]
    · rw [nigPDF_eq_gamma hp μ h, gammaPDF, ENNReal.ofReal_mul hC0]
  have hgm : Measurable (gammaPDF (p.α + 1 / 2) (p.β + p.κ * (μ - p.m) ^ 2 / 2)) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [lintegral_congr_ae hae, lintegral_const_mul _ hgm,
    lintegral_gammaPDF_eq_one ha hr, mul_one, studentTPDFReal_nig hp.α_pos hp.β_pos hp.κ_pos]

/-- **Marginal of `μ` under `NG(m, κ, α, β)` is Student-t** with `2α` degrees of freedom,
location `m`, scale² `β/(ακ)`. -/
theorem nig_map_fst {p : Params ℝ} (hp : Valid p) :
    (nig p).map Prod.fst = studentT (2 * p.α) p.m (p.β / (p.α * p.κ)) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, nig, withDensity_apply _ (hs.preimage measurable_fst),
    studentT, withDensity_apply _ hs, ← lintegral_indicator (hs.preimage measurable_fst),
    ← lintegral_indicator hs, Measure.volume_eq_prod,
    lintegral_prod _ ((measurable_nigPDF p).ennreal_ofReal.indicator
      (hs.preimage measurable_fst)).aemeasurable]
  refine lintegral_congr fun μ => ?_
  by_cases hμ : μ ∈ s
  · rw [indicator_of_mem hμ, ← lintegral_nigPDF_snd hp μ]
    refine lintegral_congr fun τ => ?_
    rw [indicator_of_mem (show (μ, τ) ∈ Prod.fst ⁻¹' s from hμ)]
  · rw [indicator_of_notMem hμ]
    have : ∀ τ : ℝ, (Prod.fst ⁻¹' s).indicator (fun q => ENNReal.ofReal (nigPDF p q)) (μ, τ) = 0 :=
      fun τ => indicator_of_notMem (show (μ, τ) ∉ Prod.fst ⁻¹' s from hμ) _
    simp_rw [this, lintegral_zero]

/-- The Student-t law is a probability measure (`ν > 0`, `σ2 > 0`): it is the `μ`-marginal of
`NG(μ, 1, ν/2, σ2 ν/2)`. -/
theorem isProbabilityMeasure_studentT {ν σ2 : ℝ} (hν : 0 < ν) (hσ : 0 < σ2) (μ : ℝ) :
    IsProbabilityMeasure (studentT ν μ σ2) := by
  have hp : Valid (⟨μ, 1, ν / 2, σ2 * ν / 2⟩ : Params ℝ) :=
    ⟨one_pos, by positivity, by positivity⟩
  have h := nig_map_fst hp
  simp only at h
  rw [show 2 * (ν / 2) = ν by ring, show σ2 * ν / 2 / (ν / 2 * 1) = σ2 by field_simp] at h
  have := isProbabilityMeasure_nig hp
  rw [← h]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this

/-- `∫ t-density = 1`. -/
theorem lintegral_studentTPDF {ν σ2 : ℝ} (hν : 0 < ν) (hσ : 0 < σ2) (μ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (studentTPDFReal ν μ σ2 x) = 1 := by
  have := isProbabilityMeasure_studentT hν hσ μ
  have h := measure_univ (μ := studentT ν μ σ2)
  rwa [studentT, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

/-- **Posterior marginal of `μ` is Student-t**: `t_{2αₙ}(mₙ, βₙ/(αₙ κₙ))`. -/
theorem posterior_map_fst {p : Params ℝ} (hp : Valid p) (d : List ℝ) :
    (posterior p d).map Prod.fst =
      studentT (2 * (batch p d).α) (batch p d).m ((batch p d).β / ((batch p d).α * (batch p d).κ)) := by
  rw [posterior_eq_nig hp, nig_map_fst (hp.batch d)]

/-! ### Posterior predictive -/

/-- Posterior predictive density of a new observation `x`: `∫ N(x; μ, 1/τ) d(posterior)(μ, τ)`. -/
noncomputable def predPDF (p : Params ℝ) (d : List ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (lik [x] q) ∂(posterior p d)

/-- Posterior predictive law (Lebesgue measure with density `predPDF`). -/
noncomputable def predictive (p : Params ℝ) (d : List ℝ) : Measure ℝ :=
  volume.withDensity (predPDF p d)

/-- One-step prior predictive: the evidence of a single observation is a Student-t density
`t_{2α}(m, β(κ+1)/(ακ))`. -/
theorem evidence_single_eq {p : Params ℝ} (hp : Valid p) (x : ℝ) :
    evidence p [x] = studentTPDFReal (2 * p.α) p.m (p.β * (p.κ + 1) / (p.α * p.κ)) x := by
  have hκ := hp.κ_pos; have hα := hp.α_pos; have hβ := hp.β_pos
  have hk' : 0 < p.κ / (p.κ + 1) := by positivity
  have e : p.β * (p.κ + 1) / (p.α * p.κ) = p.β / (p.α * (p.κ / (p.κ + 1))) := by field_simp
  rw [e, studentTPDFReal_nig hα hβ hk', evidence]
  have hb : batch p [x] = ⟨(p.κ * p.m + x) / (p.κ + 1), p.κ + 1, p.α + 1 / 2,
      p.β + p.κ / (p.κ + 1) * (x - p.m) ^ 2 / 2⟩ := by
    simp only [batch, sumSq, List.sum_cons, List.sum_nil, List.map_cons, List.map_nil,
      List.length_cons, List.length_nil]
    ext
    all_goals (norm_num; try field_simp; try ring)
  rw [hb]
  simp only [List.length_cons, List.length_nil, pow_one, zero_add]
  rw [Real.sqrt_div' _ (by linarith : (0:ℝ) ≤ p.κ + 1)]
  have : 0 < √(p.κ + 1) := Real.sqrt_pos.2 (by linarith)
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  ring

/-- **Posterior predictive is Student-t**: `t_{2αₙ}(mₙ, βₙ(κₙ+1)/(αₙ κₙ))`. -/
theorem predPDF_eq {p : Params ℝ} (hp : Valid p) (d : List ℝ) (x : ℝ) :
    predPDF p d x = ENNReal.ofReal (studentTPDFReal (2 * (batch p d).α) (batch p d).m
      ((batch p d).β * ((batch p d).κ + 1) / ((batch p d).α * (batch p d).κ)) x) := by
  rw [predPDF, posterior_eq_nig hp, ← marginal, marginal_eq (hp.batch d),
    evidence_single_eq (hp.batch d)]

theorem predictive_eq_studentT {p : Params ℝ} (hp : Valid p) (d : List ℝ) :
    predictive p d = studentT (2 * (batch p d).α) (batch p d).m
      ((batch p d).β * ((batch p d).κ + 1) / ((batch p d).α * (batch p d).κ)) := by
  rw [predictive, studentT]; congr 1; funext x; exact predPDF_eq hp d x

theorem isProbabilityMeasure_predictive {p : Params ℝ} (hp : Valid p) (d : List ℝ) :
    IsProbabilityMeasure (predictive p d) := by
  have hb := hp.batch d
  rw [predictive_eq_studentT hp]
  exact isProbabilityMeasure_studentT (by linarith [hb.α_pos])
    (by have := hb.α_pos; have := hb.β_pos; have := hb.κ_pos; positivity) _

/-- Example: `NG(0, 1, 1, 1)` + data 1,2,3 ⇒ `μ | d ~ t₅(3/2, 7/20)` and the next observation
`~ t₅(3/2, 7/4)`. -/
theorem ex_std_student_t :
    (posterior ⟨0, 1, 1, 1⟩ [1, 2, 3]).map Prod.fst = studentT 5 (3 / 2) (7 / 20) ∧
      predictive ⟨0, 1, 1, 1⟩ [1, 2, 3] = studentT 5 (3 / 2) (7 / 4) := by
  have hp : Valid (⟨0, 1, 1, 1⟩ : Params ℝ) := ⟨one_pos, one_pos, one_pos⟩
  have hb : batch (⟨0, 1, 1, 1⟩ : Params ℝ) [1, 2, 3] = ⟨3 / 2, 4, 5 / 2, 7 / 2⟩ := by
    norm_num [batch, sumSq]
  refine ⟨?_, ?_⟩
  · rw [posterior_map_fst hp, hb]; norm_num
  · rw [predictive_eq_studentT hp, hb]; norm_num

end StatKit.NormalInvGamma
