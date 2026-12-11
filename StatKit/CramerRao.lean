import Mathlib
import StatKit.DecisionTheory
import StatKit.MCUncertainty

/-!
# StatKit.CramerRao: Fisher information and the Cramér–Rao lower bound

Score-based ("information inequality") form of the Cramér–Rao bound on a probability space
`(Ω, μ)`.  The regularity step `d/dθ E_θ[T] = E_θ[T · S]` is taken as a hypothesis (`hg`):
the theorems are exact statements about `L²` random variables `T` (estimator) and `S` (score,
`E[S] = 0`).

* `fisherInfo μ S := ∫ S²`;  `fisherInfo_eq_variance`: `= Var S` when `E[S] = 0`.
* `integral_mul_sq_le` (Cauchy–Schwarz in `L²`), `cov_sq_le` :
  `(∫ (T - E T) S)² ≤ Var T · I(S)`, and `integral_centered_mul_score`: `∫ (T - E T) S = ∫ T S`.
* `crlb` : `g'² / I ≤ Var T`;  `crlb_unbiased` : `1 / I ≤ Var T`;
  `crlb_attained` : `T - E T = c S` a.e. ⇒ `Var T = (∫ T S)² / I` (efficiency);
  `crlb_mse` : `∫ (T - θ)² ≥ g'² / I + (E T - θ)²` (via `StatKit.DecisionTheory.integral_sq_sub_eq`).
* `fisherInfo_sum` : independent zero-mean scores add;  `fisherInfo_sum_iid` : `= n I₁`;
  `crlb_iid` : `1 / (n I₁) ≤ Var T`.
* Canonical families, each attaining the bound:
  Bernoulli(`p`) on `Bool` (`bernoulliMeasure true false p`), score `x/p - (1-x)/(1-p)`,
  `I₁ = 1/(p(1-p))`, `Var X = p(1-p)`, and for `n` i.i.d. draws `Var X̄ = p(1-p)/n = 1/(n I₁)`
  with `I(∑ scores) = n I₁` (`bernModel` of `StatKit.MCUncertainty`);
  Normal(`m, σ²`) (`gaussianReal`), score `(x - m)/σ²`, `I₁ = 1/σ²`, `Var X = σ²`;
  Poisson(`λ`) (`poissonMeasure`), score `k/λ - 1`, `I₁ = 1/λ`, `Var K = λ` (Poisson first and
  second moments are proved here from the series).
* Examples: Bernoulli(1/4): `I₁ = 16/3`, CRLB(`n = 100`) `= 3/1600`; Normal(0, 4): `I₁ = 1/4`,
  CRLB(`n = 10`) `= 2/5`.

Not covered: differentiation under the integral sign (the score identity is an assumption),
multiparameter (matrix) Fisher information.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal Nat

namespace StatKit.CramerRao

/-! ## 1. Cauchy–Schwarz and the information inequality -/

section General

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Fisher information of a score `S` under `μ`: `∫ S²`. -/
noncomputable def fisherInfo (μ : Measure Ω) (S : Ω → ℝ) : ℝ := ∫ ω, S ω ^ 2 ∂μ

theorem fisherInfo_nonneg (μ : Measure Ω) (S : Ω → ℝ) : 0 ≤ fisherInfo μ S :=
  integral_nonneg fun _ => sq_nonneg _

/-- With `E[S] = 0`, Fisher information is the variance of the score. -/
theorem fisherInfo_eq_variance {μ : Measure Ω} {S : Ω → ℝ} (hS : MemLp S 2 μ)
    (h0 : ∫ ω, S ω ∂μ = 0) : fisherInfo μ S = variance S μ :=
  (variance_of_integral_eq_zero hS.aemeasurable h0).symm

/-- Real-quadratic discriminant: `a - 2tc + t²b ≥ 0` for all `t` forces `c² ≤ ab`. -/
theorem sq_le_mul_of_quadratic {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ a - 2 * t * c + t ^ 2 * b) :
    c ^ 2 ≤ a * b := by
  have := discrim_le_zero (a := b) (b := -2 * c) (c := a) fun x => by
    have := h x; nlinarith
  unfold discrim at this; nlinarith

theorem integrable_mul_of_memLp {μ : Measure Ω} {A B : Ω → ℝ} (hA : MemLp A 2 μ)
    (hB : MemLp B 2 μ) : Integrable (fun ω => A ω * B ω) μ :=
  hA.integrable_mul hB

/-- **Cauchy–Schwarz** in `L²(μ)`: `(∫ A B)² ≤ (∫ A²)(∫ B²)`. -/
theorem integral_mul_sq_le {μ : Measure Ω} {A B : Ω → ℝ} (hA : MemLp A 2 μ)
    (hB : MemLp B 2 μ) :
    (∫ ω, A ω * B ω ∂μ) ^ 2 ≤ (∫ ω, A ω ^ 2 ∂μ) * ∫ ω, B ω ^ 2 ∂μ := by
  apply sq_le_mul_of_quadratic
  intro t
  have hAB := integrable_mul_of_memLp hA hB
  have hA2 := hA.integrable_sq
  have hB2 := hB.integrable_sq
  have hexp : (fun ω => (A ω - t * B ω) ^ 2) =
      fun ω => A ω ^ 2 - 2 * t * (A ω * B ω) + t ^ 2 * B ω ^ 2 := by
    funext ω; ring
  have h0 : 0 ≤ ∫ ω, (A ω - t * B ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [hexp, integral_add (f := fun ω => A ω ^ 2 - 2 * t * (A ω * B ω))
    (g := fun ω => t ^ 2 * B ω ^ 2) (hA2.sub (hAB.const_mul _)) (hB2.const_mul _),
    integral_sub (f := fun ω => A ω ^ 2) (g := fun ω => 2 * t * (A ω * B ω)) hA2
      (hAB.const_mul _), integral_const_mul, integral_const_mul] at h0
  linarith

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {T S : Ω → ℝ}

/-- Centering the estimator does not change `E[T S]` when `E[S] = 0`. -/
theorem integral_centered_mul_score (hT : MemLp T 2 μ) (hS : MemLp S 2 μ)
    (h0 : ∫ ω, S ω ∂μ = 0) :
    ∫ ω, (T ω - ∫ ω, T ω ∂μ) * S ω ∂μ = ∫ ω, T ω * S ω ∂μ := by
  have hTS := integrable_mul_of_memLp hT hS
  have hSi := hS.integrable one_le_two
  have : (fun ω => (T ω - ∫ ω, T ω ∂μ) * S ω) =
      fun ω => T ω * S ω - (∫ ω, T ω ∂μ) * S ω := by funext ω; ring
  rw [this, integral_sub hTS (hSi.const_mul _), integral_const_mul, h0, mul_zero, sub_zero]

/-- **Covariance inequality**: `(∫ (T - E T) S)² ≤ Var T · I(S)`. -/
theorem cov_sq_le (hT : MemLp T 2 μ) (hS : MemLp S 2 μ) :
    (∫ ω, (T ω - ∫ ω, T ω ∂μ) * S ω ∂μ) ^ 2 ≤ variance T μ * fisherInfo μ S := by
  have hc : MemLp (fun ω => T ω - ∫ ω, T ω ∂μ) 2 μ := hT.sub (memLp_const _)
  have := integral_mul_sq_le hc hS
  rwa [← variance_eq_integral hT.aemeasurable] at this

/-- Covariance inequality in the `E[T S]` form (zero-mean score). -/
theorem integral_mul_score_sq_le (hT : MemLp T 2 μ) (hS : MemLp S 2 μ)
    (h0 : ∫ ω, S ω ∂μ = 0) :
    (∫ ω, T ω * S ω ∂μ) ^ 2 ≤ variance T μ * fisherInfo μ S := by
  rw [← integral_centered_mul_score hT hS h0]; exact cov_sq_le hT hS

/-- **Cramér–Rao lower bound**: if `E[T S] = g'` (score identity) and `I(S) > 0`,
then `g'² / I ≤ Var T`. -/
theorem crlb (hT : MemLp T 2 μ) (hS : MemLp S 2 μ) (h0 : ∫ ω, S ω ∂μ = 0)
    (hI : 0 < fisherInfo μ S) {g' : ℝ} (hg : ∫ ω, T ω * S ω ∂μ = g') :
    g' ^ 2 / fisherInfo μ S ≤ variance T μ := by
  rw [div_le_iff₀ hI, ← hg]; exact integral_mul_score_sq_le hT hS h0

/-- **Unbiased Cramér–Rao** (`g' = 1`): `1 / I ≤ Var T`. -/
theorem crlb_unbiased (hT : MemLp T 2 μ) (hS : MemLp S 2 μ) (h0 : ∫ ω, S ω ∂μ = 0)
    (hI : 0 < fisherInfo μ S) (hg : ∫ ω, T ω * S ω ∂μ = 1) :
    1 / fisherInfo μ S ≤ variance T μ := by
  simpa using crlb hT hS h0 hI hg

/-- **Efficiency**: if `T - E T = c S` a.e. then the bound is an equality. -/
theorem crlb_attained (hT : MemLp T 2 μ) (hS : MemLp S 2 μ) (h0 : ∫ ω, S ω ∂μ = 0)
    (hI : 0 < fisherInfo μ S) {c : ℝ}
    (hlin : ∀ᵐ ω ∂μ, T ω - ∫ ω, T ω ∂μ = c * S ω) :
    variance T μ = (∫ ω, T ω * S ω ∂μ) ^ 2 / fisherInfo μ S := by
  have hv : variance T μ = c ^ 2 * fisherInfo μ S := by
    rw [variance_eq_integral hT.aemeasurable, fisherInfo, ← integral_const_mul]
    refine integral_congr_ae (hlin.mono fun ω h => ?_)
    simp only; rw [h]; ring
  have hc : ∫ ω, T ω * S ω ∂μ = c * fisherInfo μ S := by
    rw [← integral_centered_mul_score hT hS h0, fisherInfo, ← integral_const_mul]
    refine integral_congr_ae (hlin.mono fun ω h => ?_)
    simp only; rw [h]; ring
  rw [hv, hc]; field_simp

/-- Efficiency, everywhere version. -/
theorem crlb_attained_of_forall (hT : MemLp T 2 μ) (hS : MemLp S 2 μ) (h0 : ∫ ω, S ω ∂μ = 0)
    (hI : 0 < fisherInfo μ S) {c : ℝ} (hlin : ∀ ω, T ω - ∫ ω, T ω ∂μ = c * S ω) :
    variance T μ = (∫ ω, T ω * S ω ∂μ) ^ 2 / fisherInfo μ S :=
  crlb_attained hT hS h0 hI (Filter.Eventually.of_forall hlin)

/-- **Biased MSE form**: `∫ (T - θ)² ≥ g'² / I + (E T - θ)²`. -/
theorem crlb_mse (hT : MemLp T 2 μ) (hS : MemLp S 2 μ) (h0 : ∫ ω, S ω ∂μ = 0)
    (hI : 0 < fisherInfo μ S) {g' : ℝ} (hg : ∫ ω, T ω * S ω ∂μ = g') (θ : ℝ) :
    g' ^ 2 / fisherInfo μ S + (∫ ω, T ω ∂μ - θ) ^ 2 ≤ ∫ ω, (T ω - θ) ^ 2 ∂μ := by
  rw [StatKit.DecisionTheory.integral_sq_sub_eq hT θ]
  have := crlb hT hS h0 hI hg
  nlinarith [sq_nonneg (θ - ∫ ω, T ω ∂μ)]

/-! ## 2. Additivity of Fisher information -/

/-- Zero-mean scores: the sum has zero mean. -/
theorem integral_sum_score {n : ℕ} {S : Fin n → Ω → ℝ} (hS : ∀ i, MemLp (S i) 2 μ)
    (h0 : ∀ i, ∫ ω, S i ω ∂μ = 0) : ∫ ω, ∑ i, S i ω ∂μ = 0 := by
  rw [integral_finsetSum _ fun i _ => (hS i).integrable one_le_two]
  simp [h0]

omit [IsProbabilityMeasure μ] in
theorem memLp_sum_score {n : ℕ} {S : Fin n → Ω → ℝ} (hS : ∀ i, MemLp (S i) 2 μ) :
    MemLp (fun ω => ∑ i, S i ω) 2 μ := by
  have := memLp_finsetSum' (μ := μ) (p := 2) (Finset.univ : Finset (Fin n)) (fun i _ => hS i)
  convert this using 1; funext ω; simp

/-- **Additivity**: independent zero-mean scores have additive Fisher information. -/
theorem fisherInfo_sum {n : ℕ} {S : Fin n → Ω → ℝ} (hind : iIndepFun S μ)
    (hS : ∀ i, MemLp (S i) 2 μ) (h0 : ∀ i, ∫ ω, S i ω ∂μ = 0) :
    fisherInfo μ (fun ω => ∑ i, S i ω) = ∑ i, fisherInfo μ (S i) := by
  rw [fisherInfo_eq_variance (memLp_sum_score hS) (integral_sum_score hS h0)]
  have hfun : (fun ω => ∑ i, S i ω) = ∑ i, S i := by funext ω; simp
  rw [hfun, IndepFun.variance_sum (fun i _ => hS i)
    (fun i _ j _ hij => hind.indepFun hij)]
  exact Finset.sum_congr rfl fun i _ => (fisherInfo_eq_variance (hS i) (h0 i)).symm

/-- **i.i.d. additivity**: `I(∑ S_i) = n I₁`. -/
theorem fisherInfo_sum_iid {n : ℕ} {S : Fin n → Ω → ℝ} (hind : iIndepFun S μ)
    (hS : ∀ i, MemLp (S i) 2 μ) (h0 : ∀ i, ∫ ω, S i ω ∂μ = 0) {I₁ : ℝ}
    (hI : ∀ i, fisherInfo μ (S i) = I₁) :
    fisherInfo μ (fun ω => ∑ i, S i ω) = n * I₁ := by
  rw [fisherInfo_sum hind hS h0]; simp [hI]

/-- **i.i.d. Cramér–Rao**: an unbiased estimator from `n` i.i.d. observations has
`Var T ≥ 1 / (n I₁)`. -/
theorem crlb_iid {n : ℕ} {S : Fin n → Ω → ℝ} (hind : iIndepFun S μ)
    (hS : ∀ i, MemLp (S i) 2 μ) (h0 : ∀ i, ∫ ω, S i ω ∂μ = 0) {I₁ : ℝ}
    (hI : ∀ i, fisherInfo μ (S i) = I₁) (hn : 0 < n) (hI₁ : 0 < I₁)
    (hT : MemLp T 2 μ) (hg : ∫ ω, T ω * ∑ i, S i ω ∂μ = 1) :
    1 / (n * I₁) ≤ variance T μ := by
  have hsum := fisherInfo_sum_iid hind hS h0 hI
  rw [← hsum]
  refine crlb_unbiased hT (memLp_sum_score hS) (integral_sum_score hS h0) ?_ hg
  rw [hsum]; positivity

end General

/-! ## 3a. Bernoulli(`p`) -/

section Bernoulli

open unitInterval StatKit.MCUncertainty

/-- Bernoulli score `x/p - (1-x)/(1-p)`. -/
noncomputable def bernScore (p x : ℝ) : ℝ := x / p - (1 - x) / (1 - p)

/-- Expectation under `Ber(true, false, p)`. -/
theorem integral_bern (p : I) (f : Bool → ℝ) :
    ∫ b, f b ∂(bernoulliMeasure true false p) = p * f true + (1 - p) * f false := by
  simp only [bernoulliMeasure_def]
  simp [integral_add_measure, NNReal.smul_def]

theorem memLp_bern (p : I) (f : Bool → ℝ) : MemLp f 2 (bernoulliMeasure true false p) :=
  MemLp.of_discrete

variable {p : I}

theorem bern_score_mean (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    ∫ b, bernScore p (indB b) ∂(bernoulliMeasure true false p) = 0 := by
  have : (1 : ℝ) - p ≠ 0 := by linarith
  rw [integral_bern]; simp only [bernScore, indB]; field_simp; simp; ring

/-- `I₁(p) = 1 / (p (1 - p))`. -/
theorem bern_fisher (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    fisherInfo (bernoulliMeasure true false p) (fun b => bernScore p (indB b)) =
      1 / (p * (1 - p)) := by
  have : (1 : ℝ) - p ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := h0.ne'
  rw [fisherInfo, integral_bern]; simp only [bernScore, indB]; field_simp; simp; ring

theorem bern_fisher_pos (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    0 < fisherInfo (bernoulliMeasure true false p) (fun b => bernScore p (indB b)) := by
  rw [bern_fisher h0 h1]; have : 0 < 1 - (p : ℝ) := by linarith
  positivity

/-- Score identity `E[X S] = 1` (`X` unbiased for `p`). -/
theorem bern_mul_score (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    ∫ b, indB b * bernScore p (indB b) ∂(bernoulliMeasure true false p) = 1 := by
  have : (p : ℝ) ≠ 0 := h0.ne'
  rw [integral_bern]; simp only [bernScore, indB]; field_simp; simp

theorem bern_mean : ∫ b, indB b ∂(bernoulliMeasure true false p) = p := by
  rw [integral_bern]; simp [indB]

theorem bern_variance : variance indB (bernoulliMeasure true false p) = p * (1 - p) := by
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable, bern_mean, integral_bern]
  simp only [indB]; simp; ring

/-- Bernoulli attains the CRLB: `Var X = p (1 - p) = 1 / I₁(p)`. -/
theorem bern_variance_eq_crlb (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    variance indB (bernoulliMeasure true false p) =
      1 / fisherInfo (bernoulliMeasure true false p) (fun b => bernScore p (indB b)) := by
  rw [bern_variance, bern_fisher h0 h1]; simp

/-- Efficiency via the general theorem: `X - p = p(1-p) · S`. -/
theorem bern_efficient (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    variance indB (bernoulliMeasure true false p) =
      (∫ b, indB b * bernScore p (indB b) ∂(bernoulliMeasure true false p)) ^ 2 /
        fisherInfo (bernoulliMeasure true false p) (fun b => bernScore p (indB b)) := by
  refine crlb_attained_of_forall (memLp_bern p _) (memLp_bern p _) (bern_score_mean h0 h1)
    (bern_fisher_pos h0 h1) (c := p * (1 - p)) fun b => ?_
  have : (1 : ℝ) - p ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := h0.ne'
  rw [bern_mean]; cases b <;> simp [bernScore, indB] <;> field_simp

/-- Score of the `i`-th coordinate in the i.i.d. model `bernModel n p`. -/
noncomputable def bernScoreN (n : ℕ) (p : I) (i : Fin n) (ω : Fin n → Bool) : ℝ :=
  bernScore p (indB (ω i))

theorem bernScoreN_indep (n : ℕ) (p : I) : iIndepFun (bernScoreN n p) (bernModel n p) :=
  iIndepFun_pi (X := fun _ : Fin n => fun b => bernScore p (indB b))
    (fun _ => (measurable_of_finite _).aemeasurable)

theorem integral_bernModel_coord (n : ℕ) (p : I) (i : Fin n) (f : Bool → ℝ) :
    ∫ ω, f (ω i) ∂(bernModel n p) = ∫ b, f b ∂(bernoulliMeasure true false p) := by
  unfold bernModel
  rw [← integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable,
    (measurePreserving_eval (fun _ : Fin n => bernoulliMeasure true false p) i).map_eq]

/-- **`n` i.i.d. Bernoulli draws**: `I(∑ scores) = n I₁(p) = n / (p (1 - p))`. -/
theorem bern_fisher_iid (n : ℕ) (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    fisherInfo (bernModel n p) (fun ω => ∑ i, bernScoreN n p i ω) = n * (1 / (p * (1 - p))) := by
  refine fisherInfo_sum_iid (bernScoreN_indep n p) (fun _ => MemLp.of_discrete)
    (fun i => ?_) (fun i => ?_)
  · unfold bernScoreN; rw [integral_bernModel_coord n p i (fun b => bernScore p (indB b))]
    exact bern_score_mean h0 h1
  · unfold fisherInfo bernScoreN
    rw [integral_bernModel_coord n p i (fun b => bernScore p (indB b) ^ 2)]
    exact bern_fisher h0 h1

/-- **`Var X̄ = p (1 - p) / n = 1 / (n I₁(p))`**: the sample mean attains the i.i.d. CRLB. -/
theorem bern_mean_variance_eq_crlb (n : ℕ) (hn : 0 < n) (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    variance (pHat (bernX n)) (bernModel n p) = p * (1 - p) / n ∧
      variance (pHat (bernX n)) (bernModel n p) =
        1 / fisherInfo (bernModel n p) (fun ω => ∑ i, bernScoreN n p i ω) := by
  have hv := bernModel_variance n hn p
  refine ⟨hv, ?_⟩
  rw [hv, bern_fisher_iid n h0 h1]
  have : (1 : ℝ) - p ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := h0.ne'
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end Bernoulli

/-! ## 3b. Normal(`m, σ²`), `σ²` known -/

section Normal

/-- Variance parameter `σ²` as an `ℝ≥0`. -/
def nvar (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

@[simp] theorem nvar_coe (σ : ℝ) : ((nvar σ : ℝ≥0) : ℝ) = σ ^ 2 := rfl

/-- Normal location score `(x - m) / σ²`. -/
noncomputable def normScore (m σ x : ℝ) : ℝ := (x - m) / σ ^ 2

variable {m σ : ℝ}

theorem memLp_id_normal : MemLp (fun x : ℝ => x) 2 (gaussianReal m (nvar σ)) :=
  memLp_id_gaussianReal' 2 (by simp)

theorem memLp_normScore : MemLp (normScore m σ) 2 (gaussianReal m (nvar σ)) := by
  have := ((memLp_id_normal (m := m) (σ := σ)).sub (memLp_const m)).const_mul (σ ^ 2)⁻¹
  convert this using 1; funext x; simp [normScore, div_eq_inv_mul]

theorem integral_sq_sub_normal :
    ∫ x, (x - m) ^ 2 ∂(gaussianReal m (nvar σ)) = σ ^ 2 := by
  have := variance_fun_id_gaussianReal (μ := m) (v := nvar σ)
  rw [variance_eq_integral aemeasurable_id', integral_id_gaussianReal] at this
  simpa using this

theorem norm_score_mean : ∫ x, normScore m σ x ∂(gaussianReal m (nvar σ)) = 0 := by
  unfold normScore
  rw [integral_div, integral_sub (memLp_id_normal.integrable one_le_two) (integrable_const m),
    integral_id_gaussianReal]
  simp

/-- `I₁ = 1 / σ²`. -/
theorem norm_fisher (hσ : 0 < σ) :
    fisherInfo (gaussianReal m (nvar σ)) (normScore m σ) = 1 / σ ^ 2 := by
  unfold fisherInfo normScore
  simp_rw [div_pow]
  rw [integral_div, integral_sq_sub_normal]
  have : σ ^ 2 ≠ 0 := by positivity
  field_simp

theorem norm_fisher_pos (hσ : 0 < σ) :
    0 < fisherInfo (gaussianReal m (nvar σ)) (normScore m σ) := by
  rw [norm_fisher hσ]; positivity

/-- Score identity `E[X S] = 1`. -/
theorem norm_mul_score (hσ : 0 < σ) :
    ∫ x, x * normScore m σ x ∂(gaussianReal m (nvar σ)) = 1 := by
  have h := integral_centered_mul_score (memLp_id_normal (m := m) (σ := σ)) memLp_normScore
    norm_score_mean
  rw [← h, integral_id_gaussianReal]
  unfold normScore
  have : (fun x : ℝ => (x - m) * ((x - m) / σ ^ 2)) = fun x => (x - m) ^ 2 / σ ^ 2 := by
    funext x; ring
  rw [this, integral_div, integral_sq_sub_normal]
  have : σ ^ 2 ≠ 0 := by positivity
  field_simp

/-- Normal attains the CRLB: `Var X = σ² = 1 / I₁`. -/
theorem norm_variance_eq_crlb (hσ : 0 < σ) :
    variance (fun x => x) (gaussianReal m (nvar σ)) = σ ^ 2 ∧
      variance (fun x => x) (gaussianReal m (nvar σ)) =
        1 / fisherInfo (gaussianReal m (nvar σ)) (normScore m σ) := by
  have hv : variance (fun x => x) (gaussianReal m (nvar σ)) = σ ^ 2 := by
    rw [variance_fun_id_gaussianReal]; rfl
  refine ⟨hv, ?_⟩
  rw [hv, norm_fisher hσ]; have : σ ^ 2 ≠ 0 := by positivity
  field_simp

/-- Efficiency via the general theorem: `X - m = σ² · S`. -/
theorem norm_efficient (hσ : 0 < σ) :
    variance (fun x => x) (gaussianReal m (nvar σ)) =
      (∫ x, x * normScore m σ x ∂(gaussianReal m (nvar σ))) ^ 2 /
        fisherInfo (gaussianReal m (nvar σ)) (normScore m σ) := by
  refine crlb_attained_of_forall memLp_id_normal memLp_normScore norm_score_mean (norm_fisher_pos hσ)
    (c := σ ^ 2) fun x => ?_
  rw [integral_id_gaussianReal]; unfold normScore
  have : σ ^ 2 ≠ 0 := by positivity
  field_simp

end Normal

/-! ## 3c. Poisson(`λ`) -/

section Poisson

/-- Poisson weights. -/
noncomputable def pw (r : ℝ≥0) (n : ℕ) : ℝ := exp (-r) * r ^ n / (n)!

theorem pw_succ (r : ℝ≥0) (n : ℕ) : pw r (n + 1) * ((n + 1 : ℕ) : ℝ) = r * pw r n := by
  unfold pw
  rw [Nat.factorial_succ]; push_cast
  have : ((n)! : ℝ) ≠ 0 := by positivity
  field_simp; ring

theorem hasSum_pw (r : ℝ≥0) : HasSum (pw r) 1 := hasSum_one_poissonMeasure r

theorem hasSum_pw_mul (r : ℝ≥0) : HasSum (fun n => pw r n * n) r := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  have := (hasSum_pw r).mul_left (r : ℝ)
  simp only [mul_one] at this
  convert this using 1; funext n; exact_mod_cast pw_succ r n

theorem hasSum_pw_mul_sq (r : ℝ≥0) : HasSum (fun n => pw r n * (n : ℝ) ^ 2) (r ^ 2 + r) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero]
  have := ((hasSum_pw_mul r).add (hasSum_pw r)).mul_left (r : ℝ)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
  convert this using 1
  · funext n
    have := pw_succ r n
    push_cast at this ⊢
    calc pw r (n + 1) * ((n : ℝ) + 1) ^ 2 = (pw r (n + 1) * ((n : ℝ) + 1)) * ((n : ℝ) + 1) := by
          ring
      _ = _ := by rw [this]; ring
  · ring

/-- Polynomial moments up to order 2: `E[a + b K + c K²] = a + b λ + c (λ² + λ)`. -/
theorem integral_poisson_poly (r : ℝ≥0) (a b c : ℝ) :
    ∫ k, (a + b * (k : ℝ) + c * (k : ℝ) ^ 2) ∂(poissonMeasure r) =
      a + b * r + c * (r ^ 2 + r) := by
  rw [integral_poissonMeasure]
  have h := (((hasSum_pw r).mul_left a).add ((hasSum_pw_mul r).mul_left b)).add
    ((hasSum_pw_mul_sq r).mul_left c)
  simp only [mul_one] at h
  refine (HasSum.tsum_eq ?_)
  convert h using 1; funext n; simp only [smul_eq_mul, pw]; ring

/-- Poisson score `k/λ - 1`. -/
noncomputable def poisScore (lam : ℝ) (k : ℕ) : ℝ := (k : ℝ) / lam - 1

variable {r : ℝ≥0}

theorem poisson_mean (r : ℝ≥0) : ∫ k, (k : ℝ) ∂(poissonMeasure r) = r := by
  have := integral_poisson_poly r 0 1 0
  simp only [zero_add, one_mul, zero_mul, add_zero] at this; exact this

theorem integrable_poisson_poly (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ) ^ 2) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine (hasSum_pw_mul_sq r).summable.congr fun n => ?_
  simp [pw]

theorem memLp_poisson_id (r : ℝ≥0) : MemLp (fun k : ℕ => (k : ℝ)) 2 (poissonMeasure r) :=
  (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    (integrable_poisson_poly r)

theorem memLp_poisScore (r : ℝ≥0) : MemLp (poisScore r) 2 (poissonMeasure r) :=
  by
    have := ((memLp_poisson_id r).const_mul (r : ℝ)⁻¹).sub (memLp_const 1)
    convert this using 1; funext k; simp [poisScore, div_eq_inv_mul]

theorem pois_score_mean (hr : 0 < r) : ∫ k, poisScore r k ∂(poissonMeasure r) = 0 := by
  have := integral_poisson_poly r (-1) (1 / r) 0
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold poisScore
  rw [show (fun k : ℕ => (k : ℝ) / r - 1) = fun k : ℕ => (-1 + 1 / r * (k : ℝ) + 0 * (k : ℝ) ^ 2)
    by funext k; ring, this]
  field_simp; ring

/-- `I₁ = 1 / λ`. -/
theorem pois_fisher (hr : 0 < r) :
    fisherInfo (poissonMeasure r) (poisScore r) = 1 / r := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold fisherInfo poisScore
  rw [show (fun k : ℕ => ((k : ℝ) / r - 1) ^ 2) =
      fun k : ℕ => (1 + (-2 / r) * (k : ℝ) + (1 / r ^ 2) * (k : ℝ) ^ 2) by
    funext k; field_simp; ring, integral_poisson_poly]
  field_simp; ring

theorem pois_fisher_pos (hr : 0 < r) : 0 < fisherInfo (poissonMeasure r) (poisScore r) := by
  rw [pois_fisher hr]; have : (0 : ℝ) < r := by exact_mod_cast hr
  positivity

/-- Score identity `E[K S] = 1`. -/
theorem pois_mul_score (hr : 0 < r) :
    ∫ k, (k : ℝ) * poisScore r k ∂(poissonMeasure r) = 1 := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold poisScore
  rw [show (fun k : ℕ => (k : ℝ) * ((k : ℝ) / r - 1)) =
      fun k : ℕ => (0 + (-1) * (k : ℝ) + (1 / r) * (k : ℝ) ^ 2) by
    funext k; field_simp; ring, integral_poisson_poly]
  field_simp; ring

/-- Poisson attains the CRLB: `Var K = λ = 1 / I₁`. -/
theorem pois_variance_eq_crlb (hr : 0 < r) :
    variance (fun k : ℕ => (k : ℝ)) (poissonMeasure r) = r ∧
      variance (fun k : ℕ => (k : ℝ)) (poissonMeasure r) =
        1 / fisherInfo (poissonMeasure r) (poisScore r) := by
  have hv : variance (fun k : ℕ => (k : ℝ)) (poissonMeasure r) = r := by
    rw [variance_eq_integral (measurable_of_countable _).aemeasurable, poisson_mean]
    rw [show (fun k : ℕ => ((k : ℝ) - r) ^ 2) =
        fun k : ℕ => ((r : ℝ) ^ 2 + (-2 * r) * (k : ℝ) + 1 * (k : ℝ) ^ 2) by
      funext k; ring, integral_poisson_poly]
    ring
  refine ⟨hv, ?_⟩
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [hv, pois_fisher hr]; field_simp

/-- Efficiency via the general theorem: `K - λ = λ · S`. -/
theorem pois_efficient (hr : 0 < r) :
    variance (fun k : ℕ => (k : ℝ)) (poissonMeasure r) =
      (∫ k, (k : ℝ) * poisScore r k ∂(poissonMeasure r)) ^ 2 /
        fisherInfo (poissonMeasure r) (poisScore r) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  refine crlb_attained_of_forall (memLp_poisson_id r) (memLp_poisScore r) (pois_score_mean hr)
    (pois_fisher_pos hr) (c := r) fun k => ?_
  rw [poisson_mean]; unfold poisScore; field_simp

end Poisson

/-! ## 4. Concrete numbers -/

section Examples

open unitInterval StatKit.MCUncertainty

/-- `1/4 ∈ [0, 1]`. -/
noncomputable def pQuarter : I := ⟨1 / 4, by norm_num, by norm_num⟩

theorem ex_bern_fisher :
    fisherInfo (bernoulliMeasure true false pQuarter) (fun b => bernScore pQuarter (indB b)) =
      16 / 3 := by
  rw [bern_fisher (by simp [pQuarter]) (by simp [pQuarter]; norm_num)]
  simp [pQuarter]; norm_num

/-- Bernoulli(1/4), `n = 100`: CRLB `1 / (n I₁) = 3/1600`. -/
theorem ex_bern_crlb_100 :
    1 / ((100 : ℝ) * fisherInfo (bernoulliMeasure true false pQuarter)
      (fun b => bernScore pQuarter (indB b))) = 3 / 1600 := by
  rw [ex_bern_fisher]; norm_num

/-- ... and it is attained by the sample mean of 100 draws. -/
theorem ex_bern_mean_100 :
    variance (StatKit.MCUncertainty.pHat (StatKit.MCUncertainty.bernX 100))
      (StatKit.MCUncertainty.bernModel 100 pQuarter) = 3 / 1600 := by
  rw [(bern_mean_variance_eq_crlb 100 (by norm_num) (by simp [pQuarter])
    (by simp [pQuarter]; norm_num)).1]
  simp [pQuarter]; norm_num

theorem ex_norm_fisher : fisherInfo (gaussianReal 0 (nvar 2)) (normScore 0 2) = 1 / 4 := by
  rw [norm_fisher (by norm_num)]; norm_num

/-- Normal(0, 4), `n = 10`: CRLB `1 / (n I₁) = 2/5`. -/
theorem ex_norm_crlb_10 :
    1 / ((10 : ℝ) * fisherInfo (gaussianReal 0 (nvar 2)) (normScore 0 2)) = 2 / 5 := by
  rw [ex_norm_fisher]; norm_num

theorem ex_pois_fisher :
    fisherInfo (poissonMeasure 3) (poisScore ((3 : ℝ≥0) : ℝ)) = 1 / 3 := by
  rw [pois_fisher (by norm_num)]; norm_num

end Examples

end StatKit.CramerRao
