import StatKit.CopulasAndDependence

/-!
# StatKit.EmpiricalBayes: empirical Bayes theory with exact formulas

Normal-Normal hierarchy, Tweedie and Robbins formulas for finite mixtures, Efron-Morris risk, the
Beta-Binomial overdispersion model and SURE for linear shrinkage. Every statement is exact.
-/

namespace StatKit.EmpiricalBayes

open Finset Filter Topology

noncomputable section

/-! ## Normal-Normal hierarchy -/

/-- Shrinkage factor `B = σ² / (σ² + τ²)` of the Normal-Normal model. -/
def nnShrink (σ τ : ℝ) : ℝ := σ ^ 2 / (σ ^ 2 + τ ^ 2)

/-- Posterior mean `(1 - B) x + B μ0`. -/
def nnPostMean (μ0 σ τ x : ℝ) : ℝ := (1 - nnShrink σ τ) * x + nnShrink σ τ * μ0

/-- Posterior variance `(1 - B) σ²`. -/
def nnPostVar (σ τ : ℝ) : ℝ := (1 - nnShrink σ τ) * σ ^ 2

/-- Gaussian density with mean `μ` and standard deviation `s`. -/
def normalPdf (μ s x : ℝ) : ℝ :=
  Real.exp (-(x - μ) ^ 2 / (2 * s ^ 2)) / Real.sqrt (2 * Real.pi * s ^ 2)

section NN

variable {μ0 σ τ x : ℝ}

theorem nnShrink_pos (hσ : σ ≠ 0) (hτ : τ ≠ 0) : 0 < nnShrink σ τ := by
  unfold nnShrink
  have h1 : 0 < σ ^ 2 := by positivity
  have h2 : 0 < τ ^ 2 := by positivity
  positivity

theorem nnShrink_lt_one (hσ : σ ≠ 0) (hτ : τ ≠ 0) : nnShrink σ τ < 1 := by
  unfold nnShrink
  have h1 : 0 < σ ^ 2 := by positivity
  have h2 : 0 < τ ^ 2 := by positivity
  rw [div_lt_one (by positivity)]
  linarith

theorem nnShrink_mem (hσ : σ ≠ 0) (hτ : τ ≠ 0) : nnShrink σ τ ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨nnShrink_pos hσ hτ, nnShrink_lt_one hσ hτ⟩

theorem one_sub_nnShrink (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    1 - nnShrink σ τ = τ ^ 2 / (σ ^ 2 + τ ^ 2) := by
  unfold nnShrink
  have h1 : 0 < σ ^ 2 := by positivity
  have h2 : 0 < τ ^ 2 := by positivity
  field_simp
  ring

theorem nnShrink_mul_sum (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    nnShrink σ τ * (σ ^ 2 + τ ^ 2) = σ ^ 2 := by
  unfold nnShrink
  have h1 : 0 < σ ^ 2 := by positivity
  have h2 : 0 < τ ^ 2 := by positivity
  field_simp

/-- Shrinkage increases with the sampling noise `σ`. -/
theorem nnShrink_strictMonoOn_sigma (hτ : τ ≠ 0) {σ1 σ2 : ℝ} (h1 : 0 < σ1) (h12 : σ1 < σ2) :
    nnShrink σ1 τ < nnShrink σ2 τ := by
  unfold nnShrink
  have hτ2 : 0 < τ ^ 2 := by positivity
  have a1 : 0 < σ1 ^ 2 := by positivity
  have a2 : σ1 ^ 2 < σ2 ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Shrinkage decreases with the prior spread `τ`. -/
theorem nnShrink_strictAntiOn_tau (hσ : σ ≠ 0) {τ1 τ2 : ℝ} (h1 : 0 < τ1) (h12 : τ1 < τ2) :
    nnShrink σ τ2 < nnShrink σ τ1 := by
  unfold nnShrink
  have hs : 0 < σ ^ 2 := by positivity
  have a1 : 0 < τ1 ^ 2 := by positivity
  have a2 : τ1 ^ 2 < τ2 ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem nnShrink_antitone_tau (hσ : σ ≠ 0) {τ1 τ2 : ℝ} (h1 : 0 < τ1) (h12 : τ1 ≤ τ2) :
    nnShrink σ τ2 ≤ nnShrink σ τ1 := by
  rcases h12.lt_or_eq with h | h
  · exact (nnShrink_strictAntiOn_tau hσ h1 h).le
  · rw [h]

theorem nnShrink_monotone_sigma (hτ : τ ≠ 0) {σ1 σ2 : ℝ} (h1 : 0 < σ1) (h12 : σ1 ≤ σ2) :
    nnShrink σ1 τ ≤ nnShrink σ2 τ := by
  rcases h12.lt_or_eq with h | h
  · exact (nnShrink_strictMonoOn_sigma hτ h1 h).le
  · rw [h]

theorem nnPostMean_eq_sub : nnPostMean μ0 σ τ x = x - nnShrink σ τ * (x - μ0) := by
  unfold nnPostMean; ring

theorem nnPostMean_sub_prior :
    nnPostMean μ0 σ τ x - μ0 = (1 - nnShrink σ τ) * (x - μ0) := by
  unfold nnPostMean; ring

theorem nnPostMean_sub_obs : nnPostMean μ0 σ τ x - x = -(nnShrink σ τ * (x - μ0)) := by
  unfold nnPostMean; ring

theorem nnPostMean_convex (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ nnPostMean μ0 σ τ x = (1 - a) * x + a * μ0 :=
  ⟨nnShrink σ τ, nnShrink_pos hσ hτ, nnShrink_lt_one hσ hτ, rfl⟩

theorem nnPostMean_between_le (hσ : σ ≠ 0) (hτ : τ ≠ 0) (h : μ0 ≤ x) :
    μ0 ≤ nnPostMean μ0 σ τ x ∧ nnPostMean μ0 σ τ x ≤ x := by
  have h0 := nnShrink_pos hσ hτ
  have h1 := nnShrink_lt_one hσ hτ
  unfold nnPostMean
  exact ⟨by nlinarith, by nlinarith⟩

theorem nnPostMean_between_ge (hσ : σ ≠ 0) (hτ : τ ≠ 0) (h : x ≤ μ0) :
    x ≤ nnPostMean μ0 σ τ x ∧ nnPostMean μ0 σ τ x ≤ μ0 := by
  have h0 := nnShrink_pos hσ hτ
  have h1 := nnShrink_lt_one hσ hτ
  unfold nnPostMean
  exact ⟨by nlinarith, by nlinarith⟩

theorem abs_nnPostMean_sub_prior (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    |nnPostMean μ0 σ τ x - μ0| = (1 - nnShrink σ τ) * |x - μ0| := by
  rw [nnPostMean_sub_prior, abs_mul, abs_of_pos (sub_pos.2 (nnShrink_lt_one hσ hτ))]

/-- Strict shrinkage toward the prior mean. -/
theorem nnPostMean_strict_shrink (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hx : x ≠ μ0) :
    |nnPostMean μ0 σ τ x - μ0| < |x - μ0| := by
  rw [abs_nnPostMean_sub_prior hσ hτ]
  have h0 := nnShrink_pos hσ hτ
  have hpos : 0 < |x - μ0| := abs_pos.2 (sub_ne_zero.2 hx)
  nlinarith

theorem nnPostMean_at_prior : nnPostMean μ0 σ τ μ0 = μ0 := by
  unfold nnPostMean; ring

/-- Shift equivariance: translating data and prior mean translates the posterior mean. -/
theorem nnPostMean_shift (c : ℝ) :
    nnPostMean (μ0 + c) σ τ (x + c) = nnPostMean μ0 σ τ x + c := by
  unfold nnPostMean; ring

theorem nnPostMean_strictMono (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    StrictMono (nnPostMean μ0 σ τ) := by
  intro a b hab
  have h1 := nnShrink_lt_one hσ hτ
  unfold nnPostMean
  nlinarith

theorem nnPostMean_hasDerivAt (x : ℝ) :
    HasDerivAt (nnPostMean μ0 σ τ) (1 - nnShrink σ τ) x := by
  have h := ((hasDerivAt_id' x).const_mul (1 - nnShrink σ τ)).add_const (nnShrink σ τ * μ0)
  have e : nnPostMean μ0 σ τ = fun y => (1 - nnShrink σ τ) * y + nnShrink σ τ * μ0 := rfl
  rw [e]
  exact h.congr_deriv (by ring)

theorem nnPostVar_pos (hσ : σ ≠ 0) (hτ : τ ≠ 0) : 0 < nnPostVar σ τ := by
  unfold nnPostVar
  have h := nnShrink_lt_one hσ hτ
  have h1 : 0 < σ ^ 2 := by positivity
  exact mul_pos (sub_pos.2 h) h1

theorem nnPostVar_eq (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    nnPostVar σ τ = σ ^ 2 * τ ^ 2 / (σ ^ 2 + τ ^ 2) := by
  unfold nnPostVar
  rw [one_sub_nnShrink hσ hτ, div_mul_eq_mul_div, mul_comm (τ ^ 2)]

theorem nnPostVar_lt_sigma_sq (hσ : σ ≠ 0) (hτ : τ ≠ 0) : nnPostVar σ τ < σ ^ 2 := by
  unfold nnPostVar
  have h0 := nnShrink_pos hσ hτ
  have h1 : 0 < σ ^ 2 := by positivity
  nlinarith

theorem nnPostVar_lt_tau_sq (hσ : σ ≠ 0) (hτ : τ ≠ 0) : nnPostVar σ τ < τ ^ 2 := by
  rw [nnPostVar_eq hσ hτ]
  have h1 : 0 < σ ^ 2 := by positivity
  have h2 : 0 < τ ^ 2 := by positivity
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem nnPostVar_lt_min (hσ : σ ≠ 0) (hτ : τ ≠ 0) : nnPostVar σ τ < min (σ ^ 2) (τ ^ 2) :=
  lt_min (nnPostVar_lt_sigma_sq hσ hτ) (nnPostVar_lt_tau_sq hσ hτ)

/-- Harmonic precision form: posterior precision is the sum of data and prior precisions. -/
theorem nnPostVar_precision (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    1 / nnPostVar σ τ = 1 / σ ^ 2 + 1 / τ ^ 2 := by
  rw [nnPostVar_eq hσ hτ]
  have h1 : 0 < σ ^ 2 := by positivity
  have h2 : 0 < τ ^ 2 := by positivity
  field_simp
  ring

/-- Bayes risk of the MLE `X` is `σ²`. -/
def nnMleRisk (σ : ℝ) : ℝ := σ ^ 2

/-- Bayes risk of the Bayes estimator is the posterior variance `(1 - B) σ²`. -/
def nnBayesRisk (σ τ : ℝ) : ℝ := (1 - nnShrink σ τ) * σ ^ 2

theorem nnBayesRisk_eq_postVar : nnBayesRisk σ τ = nnPostVar σ τ := rfl

theorem nnBayesRisk_lt_mle (hσ : σ ≠ 0) (hτ : τ ≠ 0) : nnBayesRisk σ τ < nnMleRisk σ :=
  nnPostVar_lt_sigma_sq hσ hτ

theorem nnSavings_eq : nnMleRisk σ - nnBayesRisk σ τ = nnShrink σ τ * σ ^ 2 := by
  unfold nnMleRisk nnBayesRisk; ring

theorem nnSavings_eq_div :
    nnMleRisk σ - nnBayesRisk σ τ = σ ^ 4 / (σ ^ 2 + τ ^ 2) := by
  rw [nnSavings_eq]
  unfold nnShrink
  ring

theorem nnSavings_pos (hσ : σ ≠ 0) (hτ : τ ≠ 0) : 0 < nnMleRisk σ - nnBayesRisk σ τ := by
  rw [nnSavings_eq]
  have h1 : 0 < σ ^ 2 := by positivity
  exact mul_pos (nnShrink_pos hσ hτ) h1

theorem nnSavings_ratio (hσ : σ ≠ 0) :
    (nnMleRisk σ - nnBayesRisk σ τ) / nnMleRisk σ = nnShrink σ τ := by
  rw [nnSavings_eq]
  unfold nnMleRisk
  have h1 : 0 < σ ^ 2 := by positivity
  field_simp

end NN

/-! ## Gaussian density -/

section Pdf

variable {μ s x : ℝ}

theorem normalPdf_pos (hs : s ≠ 0) : 0 < normalPdf μ s x := by
  unfold normalPdf
  apply div_pos (Real.exp_pos _)
  apply Real.sqrt_pos.2
  have := Real.pi_pos
  have : 0 < s ^ 2 := by positivity
  positivity

theorem normalPdf_symm (d : ℝ) : normalPdf μ s (μ + d) = normalPdf μ s (μ - d) := by
  unfold normalPdf
  congr 3
  ring

theorem normalPdf_comm : normalPdf μ s x = normalPdf x s μ := by
  unfold normalPdf
  congr 3
  ring

theorem normalPdf_le_peak (hs : s ≠ 0) : normalPdf μ s x ≤ normalPdf μ s μ := by
  unfold normalPdf
  have : 0 < Real.sqrt (2 * Real.pi * s ^ 2) := by
    apply Real.sqrt_pos.2
    have := Real.pi_pos
    have : 0 < s ^ 2 := by positivity
    positivity
  apply div_le_div_of_nonneg_right _ this.le
  apply Real.exp_le_exp.2
  have : 0 < s ^ 2 := by positivity
  have h : 0 ≤ (x - μ) ^ 2 / (2 * s ^ 2) := by positivity
  have e : -(x - μ) ^ 2 / (2 * s ^ 2) = -((x - μ) ^ 2 / (2 * s ^ 2)) := by ring
  have e0 : -(μ - μ) ^ 2 / (2 * s ^ 2) = 0 := by simp
  rw [e, e0]
  linarith

theorem normalPdf_hasDerivAt (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (normalPdf μ s) (-(x - μ) / s ^ 2 * normalPdf μ s x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y - μ) ^ 2 / (2 * s ^ 2)) (-(x - μ) / s ^ 2) x := by
    have h := (((hasDerivAt_id x).sub_const μ).pow 2).neg.div_const (2 * s ^ 2)
    refine h.congr_deriv ?_
    simp
    field_simp
    ring
  have h2 := (h1.exp).div_const (Real.sqrt (2 * Real.pi * s ^ 2))
  refine h2.congr_deriv ?_
  unfold normalPdf
  ring

theorem normalPdf_deriv (hs : s ≠ 0) (x : ℝ) :
    deriv (normalPdf μ s) x = -(x - μ) / s ^ 2 * normalPdf μ s x :=
  (normalPdf_hasDerivAt hs x).deriv

/-- Exact derivative of the log-density (the Gaussian score). -/
theorem normalPdf_log_hasDerivAt (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => Real.log (normalPdf μ s y)) (-(x - μ) / s ^ 2) x := by
  have h := (normalPdf_hasDerivAt (μ := μ) hs x).log (normalPdf_pos hs).ne'
  refine h.congr_deriv ?_
  have := (normalPdf_pos (μ := μ) (x := x) hs).ne'
  field_simp

theorem normalPdf_log_eq (hs : s ≠ 0) :
    Real.log (normalPdf μ s x) =
      -(x - μ) ^ 2 / (2 * s ^ 2) - Real.log (Real.sqrt (2 * Real.pi * s ^ 2)) := by
  unfold normalPdf
  have : 0 < s ^ 2 := by positivity
  have hp := Real.pi_pos
  rw [Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.2 (by positivity)).ne', Real.log_exp]

/-- Exact second derivative of the density, as the derivative of its first derivative. -/
theorem normalPdf_hasDerivAt_deriv (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => -(y - μ) / s ^ 2 * normalPdf μ s y)
      (((x - μ) ^ 2 / s ^ 4 - 1 / s ^ 2) * normalPdf μ s x) x := by
  have hu : HasDerivAt (fun y : ℝ => -(y - μ) / s ^ 2) (-1 / s ^ 2) x := by
    have h := ((hasDerivAt_id x).sub_const μ).neg.div_const (s ^ 2)
    refine h.congr_deriv ?_
    simp
  have h := hu.mul (normalPdf_hasDerivAt (μ := μ) hs x)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- Conjugate Tweedie check: the Gaussian marginal of the Normal-Normal model recovers the
posterior mean from its score. -/
theorem nn_tweedie (hσ : 0 < σ) (hτ : 0 < τ) (μ0 x : ℝ) :
    x + σ ^ 2 *
        (deriv (normalPdf μ0 (Real.sqrt (σ ^ 2 + τ ^ 2))) x /
          normalPdf μ0 (Real.sqrt (σ ^ 2 + τ ^ 2)) x) = nnPostMean μ0 σ τ x := by
  have h2 : 0 < σ ^ 2 + τ ^ 2 := by positivity
  have hs : Real.sqrt (σ ^ 2 + τ ^ 2) ≠ 0 := (Real.sqrt_pos.2 h2).ne'
  have hsq : Real.sqrt (σ ^ 2 + τ ^ 2) ^ 2 = σ ^ 2 + τ ^ 2 := Real.sq_sqrt h2.le
  have hp := (normalPdf_pos (μ := μ0) (x := x) hs).ne'
  rw [normalPdf_deriv hs, hsq]
  unfold nnPostMean nnShrink
  field_simp
  ring

theorem nn_score (hσ : 0 < σ) (hτ : 0 < τ) (μ0 x : ℝ) :
    deriv (normalPdf μ0 (Real.sqrt (σ ^ 2 + τ ^ 2))) x /
        normalPdf μ0 (Real.sqrt (σ ^ 2 + τ ^ 2)) x = -(x - μ0) / (σ ^ 2 + τ ^ 2) := by
  have h2 : 0 < σ ^ 2 + τ ^ 2 := by positivity
  have hs : Real.sqrt (σ ^ 2 + τ ^ 2) ≠ 0 := (Real.sqrt_pos.2 h2).ne'
  have hsq : Real.sqrt (σ ^ 2 + τ ^ 2) ^ 2 = σ ^ 2 + τ ^ 2 := Real.sq_sqrt h2.le
  have hp := (normalPdf_pos (μ := μ0) (x := x) hs).ne'
  rw [normalPdf_deriv hs, hsq]
  field_simp

end Pdf

/-! ## Finite normal location mixtures: Tweedie's formulas -/

/-- Probability weights on a finite index set. -/
structure IsProbVec {K : ℕ} (w : Fin K → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ w k
  sum_eq_one : ∑ k, w k = 1

theorem IsProbVec.exists_pos {K : ℕ} {w : Fin K → ℝ} (hw : IsProbVec w) : ∃ k, 0 < w k := by
  by_contra h
  have h0 : ∑ k, w k = 0 :=
    Finset.sum_eq_zero fun k _ => le_antisymm (not_lt.1 fun hk => h ⟨k, hk⟩) (hw.nonneg k)
  rw [hw.sum_eq_one] at h0
  exact one_ne_zero h0

/-- Marginal density of `X` under a finite prior `(w, θ)` with `X | θ ~ N(θ, σ²)`. -/
def normMixPdf {K : ℕ} (σ : ℝ) (w θ : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ k, w k * normalPdf (θ k) σ x

/-- Exact first derivative of the mixture density. -/
def normMixPdfDeriv {K : ℕ} (σ : ℝ) (w θ : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ k, w k * (-(x - θ k) / σ ^ 2) * normalPdf (θ k) σ x

/-- Exact second derivative of the mixture density. -/
def normMixPdfDeriv2 {K : ℕ} (σ : ℝ) (w θ : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ k, w k * (((x - θ k) ^ 2 / σ ^ 4) - 1 / σ ^ 2) * normalPdf (θ k) σ x

/-- Posterior weight of atom `k`. -/
def normMixPostW {K : ℕ} (σ : ℝ) (w θ : Fin K → ℝ) (x : ℝ) (k : Fin K) : ℝ :=
  w k * normalPdf (θ k) σ x / normMixPdf σ w θ x

/-- Posterior mean of `θ` given `X = x`. -/
def normMixPostMean {K : ℕ} (σ : ℝ) (w θ : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ k, normMixPostW σ w θ x k * θ k

/-- Posterior variance of `θ` given `X = x`. -/
def normMixPostVar {K : ℕ} (σ : ℝ) (w θ : Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ k, normMixPostW σ w θ x k * (θ k - normMixPostMean σ w θ x) ^ 2

/-- Second derivative of the log marginal density, `m'' / m - (m' / m)²`. -/
def logMixDeriv2 {K : ℕ} (σ : ℝ) (w θ : Fin K → ℝ) (x : ℝ) : ℝ :=
  normMixPdfDeriv2 σ w θ x / normMixPdf σ w θ x -
    (normMixPdfDeriv σ w θ x / normMixPdf σ w θ x) ^ 2

section Mix

variable {K : ℕ} {σ x : ℝ} {w θ : Fin K → ℝ}

theorem normMixPdf_nonneg (hw : IsProbVec w) (hσ : σ ≠ 0) : 0 ≤ normMixPdf σ w θ x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hw.nonneg k) (normalPdf_pos hσ).le

theorem normMixPdf_pos (hw : IsProbVec w) (hσ : σ ≠ 0) : 0 < normMixPdf σ w θ x := by
  obtain ⟨k0, hk0⟩ := hw.exists_pos
  unfold normMixPdf
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hw.nonneg k) (normalPdf_pos hσ).le)
    ⟨k0, Finset.mem_univ _, mul_pos hk0 (normalPdf_pos hσ)⟩

theorem normMixPdf_hasDerivAt (hσ : σ ≠ 0) (x : ℝ) :
    HasDerivAt (normMixPdf σ w θ) (normMixPdfDeriv σ w θ x) x := by
  have h : HasDerivAt (fun y => ∑ k, w k * normalPdf (θ k) σ y)
      (∑ k, w k * (-(x - θ k) / σ ^ 2 * normalPdf (θ k) σ x)) x :=
    HasDerivAt.fun_sum fun k _ => (normalPdf_hasDerivAt hσ x).const_mul (w k)
  unfold normMixPdf normMixPdfDeriv
  refine h.congr_deriv ?_
  exact Finset.sum_congr rfl fun k _ => by ring

theorem normMixPdfDeriv_hasDerivAt (hσ : σ ≠ 0) (x : ℝ) :
    HasDerivAt (normMixPdfDeriv σ w θ) (normMixPdfDeriv2 σ w θ x) x := by
  have h : HasDerivAt (fun y => ∑ k, w k * (-(y - θ k) / σ ^ 2 * normalPdf (θ k) σ y))
      (∑ k, w k * (((x - θ k) ^ 2 / σ ^ 4 - 1 / σ ^ 2) * normalPdf (θ k) σ x)) x :=
    HasDerivAt.fun_sum fun k _ => (normalPdf_hasDerivAt_deriv (μ := θ k) hσ x).const_mul (w k)
  have e : normMixPdfDeriv σ w θ =
      fun y => ∑ k, w k * (-(y - θ k) / σ ^ 2 * normalPdf (θ k) σ y) := by
    funext y
    unfold normMixPdfDeriv
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  unfold normMixPdfDeriv2
  refine h.congr_deriv ?_
  exact Finset.sum_congr rfl fun k _ => by ring

theorem normMixPdfDeriv_eq_deriv (hσ : σ ≠ 0) (x : ℝ) :
    deriv (normMixPdf σ w θ) x = normMixPdfDeriv σ w θ x :=
  (normMixPdf_hasDerivAt hσ x).deriv

theorem normMixPdfDeriv2_eq_deriv (hσ : σ ≠ 0) (x : ℝ) :
    deriv (normMixPdfDeriv σ w θ) x = normMixPdfDeriv2 σ w θ x :=
  (normMixPdfDeriv_hasDerivAt hσ x).deriv

theorem normMixPostW_nonneg (hw : IsProbVec w) (hσ : σ ≠ 0) (k : Fin K) :
    0 ≤ normMixPostW σ w θ x k :=
  div_nonneg (mul_nonneg (hw.nonneg k) (normalPdf_pos hσ).le) (normMixPdf_pos hw hσ).le

theorem normMixPostW_sum (hw : IsProbVec w) (hσ : σ ≠ 0) :
    ∑ k, normMixPostW σ w θ x k = 1 := by
  have hm := (normMixPdf_pos (x := x) (θ := θ) hw hσ).ne'
  unfold normMixPostW
  rw [← Finset.sum_div]
  exact div_self hm

theorem normMixPostW_le_one (hw : IsProbVec w) (hσ : σ ≠ 0) (k : Fin K) :
    normMixPostW σ w θ x k ≤ 1 := by
  rw [← normMixPostW_sum (x := x) (θ := θ) hw hσ]
  exact Finset.single_le_sum (f := fun j => normMixPostW σ w θ x j)
    (fun j _ => normMixPostW_nonneg hw hσ j) (Finset.mem_univ k)

theorem normMixPostMean_mem_Icc (hw : IsProbVec w) (hσ : σ ≠ 0) {a b : ℝ}
    (h : ∀ k, a ≤ θ k ∧ θ k ≤ b) : a ≤ normMixPostMean σ w θ x ∧ normMixPostMean σ w θ x ≤ b := by
  have hs := normMixPostW_sum (x := x) (θ := θ) hw hσ
  have hn := fun k => normMixPostW_nonneg (x := x) (θ := θ) hw hσ k
  constructor
  · calc a = ∑ k, normMixPostW σ w θ x k * a := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k).1 (hn k)
  · calc normMixPostMean σ w θ x ≤ ∑ k, normMixPostW σ w θ x k * b :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k).2 (hn k)
      _ = b := by rw [← Finset.sum_mul, hs, one_mul]

theorem normMixPostVar_nonneg (hw : IsProbVec w) (hσ : σ ≠ 0) : 0 ≤ normMixPostVar σ w θ x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (normMixPostW_nonneg hw hσ k) (sq_nonneg _)

/-- Posterior variance as second moment minus squared mean. -/
theorem normMixPostVar_eq (hw : IsProbVec w) (hσ : σ ≠ 0) :
    normMixPostVar σ w θ x =
      ∑ k, normMixPostW σ w θ x k * θ k ^ 2 - normMixPostMean σ w θ x ^ 2 := by
  have hs := normMixPostW_sum (x := x) (θ := θ) hw hσ
  have key : ∀ c : ℝ, ∑ k, normMixPostW σ w θ x k * (θ k - c) ^ 2 =
      ∑ k, normMixPostW σ w θ x k * θ k ^ 2 - 2 * c * ∑ k, normMixPostW σ w θ x k * θ k +
        c ^ 2 := by
    intro c
    have e : ∀ k, normMixPostW σ w θ x k * (θ k - c) ^ 2 =
        normMixPostW σ w θ x k * θ k ^ 2 - 2 * c * (normMixPostW σ w θ x k * θ k) +
          c ^ 2 * normMixPostW σ w θ x k := fun k => by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum, hs]
    ring
  unfold normMixPostVar
  rw [key]
  have : ∑ k, normMixPostW σ w θ x k * θ k = normMixPostMean σ w θ x := rfl
  rw [this]
  ring

theorem normMixPdfDeriv_div :
    normMixPdfDeriv σ w θ x / normMixPdf σ w θ x =
      ∑ k, normMixPostW σ w θ x k * (-(x - θ k) / σ ^ 2) := by
  unfold normMixPdfDeriv normMixPostW
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem normMixPdfDeriv2_div :
    normMixPdfDeriv2 σ w θ x / normMixPdf σ w θ x =
      ∑ k, normMixPostW σ w θ x k * ((x - θ k) ^ 2 / σ ^ 4 - 1 / σ ^ 2) := by
  unfold normMixPdfDeriv2 normMixPostW
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Score as posterior mean minus observation, scaled by the noise variance. -/
theorem normMixScore_eq (hw : IsProbVec w) (hσ : σ ≠ 0) :
    normMixPdfDeriv σ w θ x / normMixPdf σ w θ x =
      (normMixPostMean σ w θ x - x) / σ ^ 2 := by
  have hs := normMixPostW_sum (x := x) (θ := θ) hw hσ
  have e : ∀ k, normMixPostW σ w θ x k * (-(x - θ k) / σ ^ 2) =
      (normMixPostW σ w θ x k * θ k - x * normMixPostW σ w θ x k) / σ ^ 2 := fun k => by ring
  rw [normMixPdfDeriv_div]
  simp_rw [e]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  unfold normMixPostMean
  ring

/-- **Tweedie's first-order formula** (exact, finite normal location mixtures). -/
theorem tweedie_first (hw : IsProbVec w) (hσ : σ ≠ 0) (x : ℝ) :
    normMixPostMean σ w θ x = x + σ ^ 2 * (normMixPdfDeriv σ w θ x / normMixPdf σ w θ x) := by
  rw [normMixScore_eq hw hσ]
  field_simp
  ring

theorem normMixPdfDeriv2_div_eq (hw : IsProbVec w) (hσ : σ ≠ 0) :
    normMixPdfDeriv2 σ w θ x / normMixPdf σ w θ x =
      ((x - normMixPostMean σ w θ x) ^ 2 + normMixPostVar σ w θ x) / σ ^ 4 - 1 / σ ^ 2 := by
  have hs := normMixPostW_sum (x := x) (θ := θ) hw hσ
  have hv := normMixPostVar_eq (x := x) (θ := θ) hw hσ
  have e : ∀ k, normMixPostW σ w θ x k * ((x - θ k) ^ 2 / σ ^ 4 - 1 / σ ^ 2) =
      (x ^ 2 / σ ^ 4 - 1 / σ ^ 2) * normMixPostW σ w θ x k -
        (2 * x / σ ^ 4) * (normMixPostW σ w θ x k * θ k) +
          (1 / σ ^ 4) * (normMixPostW σ w θ x k * θ k ^ 2) := fun k => by ring
  rw [normMixPdfDeriv2_div]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum, hs]
  have h2 : ∑ k, normMixPostW σ w θ x k * θ k ^ 2 =
      normMixPostVar σ w θ x + normMixPostMean σ w θ x ^ 2 := by rw [hv]; ring
  have hm : ∑ k, normMixPostW σ w θ x k * θ k = normMixPostMean σ w θ x := rfl
  rw [hm, h2]
  field_simp
  ring

theorem logMixDeriv2_eq (hw : IsProbVec w) (hσ : σ ≠ 0) :
    logMixDeriv2 σ w θ x = normMixPostVar σ w θ x / σ ^ 4 - 1 / σ ^ 2 := by
  unfold logMixDeriv2
  rw [normMixPdfDeriv2_div_eq hw hσ, normMixScore_eq hw hσ]
  field_simp
  ring

/-- **Tweedie's second-order formula** (exact, finite normal location mixtures). -/
theorem tweedie_second (hw : IsProbVec w) (hσ : σ ≠ 0) (x : ℝ) :
    normMixPostVar σ w θ x = σ ^ 2 * (1 + σ ^ 2 * logMixDeriv2 σ w θ x) := by
  rw [logMixDeriv2_eq hw hσ]
  field_simp
  ring

/-- Every normal location mixture has log-density curvature at least `-1/σ²`. -/
theorem logMixDeriv2_ge (hw : IsProbVec w) (hσ : σ ≠ 0) (x : ℝ) :
    -1 / σ ^ 2 ≤ logMixDeriv2 σ w θ x := by
  rw [logMixDeriv2_eq hw hσ]
  have h : 0 ≤ normMixPostVar σ w θ x / σ ^ 4 :=
    div_nonneg (normMixPostVar_nonneg hw hσ) (by positivity)
  have e : -1 / σ ^ 2 = -(1 / σ ^ 2) := by ring
  rw [e]
  linarith

theorem one_add_mul_logMixDeriv2_nonneg (hw : IsProbVec w) (hσ : σ ≠ 0) (x : ℝ) :
    0 ≤ 1 + σ ^ 2 * logMixDeriv2 σ w θ x := by
  have h := logMixDeriv2_ge hw hσ x (θ := θ)
  have h2 : 0 < σ ^ 2 := by positivity
  have : σ ^ 2 * (-1 / σ ^ 2) ≤ σ ^ 2 * logMixDeriv2 σ w θ x := mul_le_mul_of_nonneg_left h h2.le
  have e : σ ^ 2 * (-1 / σ ^ 2) = -1 := by field_simp
  linarith

theorem one_add_mul_logMixDeriv2_eq (hw : IsProbVec w) (hσ : σ ≠ 0) (x : ℝ) :
    1 + σ ^ 2 * logMixDeriv2 σ w θ x = normMixPostVar σ w θ x / σ ^ 2 := by
  rw [logMixDeriv2_eq hw hσ]
  field_simp
  ring

theorem logMixDeriv2_hasDerivAt (hw : IsProbVec w) (hσ : σ ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => normMixPdfDeriv σ w θ y / normMixPdf σ w θ y)
      (logMixDeriv2 σ w θ x) x := by
  have hm := normMixPdf_hasDerivAt (w := w) (θ := θ) hσ x
  have hm' := normMixPdfDeriv_hasDerivAt (w := w) (θ := θ) hσ x
  have hne := (normMixPdf_pos (x := x) (θ := θ) hw hσ).ne'
  refine (hm'.div hm hne).congr_deriv ?_
  unfold logMixDeriv2
  field_simp

theorem normMixPostMean_hasDerivAt (hw : IsProbVec w) (hσ : σ ≠ 0) (x : ℝ) :
    HasDerivAt (normMixPostMean σ w θ) (1 + σ ^ 2 * logMixDeriv2 σ w θ x) x := by
  have e : normMixPostMean σ w θ =
      fun y => y + σ ^ 2 * (normMixPdfDeriv σ w θ y / normMixPdf σ w θ y) :=
    funext fun y => tweedie_first hw hσ y
  rw [e]
  exact (hasDerivAt_id' x).add ((logMixDeriv2_hasDerivAt hw hσ x).const_mul (σ ^ 2))

theorem normMixPostMean_hasDerivAt_var (hw : IsProbVec w) (hσ : σ ≠ 0) (x : ℝ) :
    HasDerivAt (normMixPostMean σ w θ) (normMixPostVar σ w θ x / σ ^ 2) x := by
  have h := normMixPostMean_hasDerivAt hw hσ x (θ := θ)
  rwa [one_add_mul_logMixDeriv2_eq hw hσ] at h

/-- **Tweedie / Efron monotonicity**: the posterior mean is nondecreasing in the observation. -/
theorem normMixPostMean_monotone (hw : IsProbVec w) (hσ : σ ≠ 0) :
    Monotone (normMixPostMean σ w θ) := by
  apply monotone_of_deriv_nonneg
  · intro y
    exact (normMixPostMean_hasDerivAt hw hσ y).differentiableAt
  · intro y
    rw [(normMixPostMean_hasDerivAt_var hw hσ y).deriv]
    exact div_nonneg (normMixPostVar_nonneg hw hσ) (by positivity)

/-- Point-mass prior: the posterior is the point mass. -/
theorem normMixPostMean_pointMass (hw : IsProbVec w) (hσ : σ ≠ 0) {c : ℝ} (hθ : ∀ k, θ k = c) :
    normMixPostMean σ w θ x = c := by
  unfold normMixPostMean
  simp_rw [hθ]
  rw [← Finset.sum_mul, normMixPostW_sum hw hσ, one_mul]

theorem normMixPostVar_pointMass (hw : IsProbVec w) (hσ : σ ≠ 0) {c : ℝ} (hθ : ∀ k, θ k = c) :
    normMixPostVar σ w θ x = 0 := by
  unfold normMixPostVar
  rw [normMixPostMean_pointMass hw hσ hθ]
  exact Finset.sum_eq_zero fun k _ => by rw [hθ k]; ring

theorem logMixDeriv2_pointMass (hw : IsProbVec w) (hσ : σ ≠ 0) {c : ℝ} (hθ : ∀ k, θ k = c) :
    logMixDeriv2 σ w θ x = -1 / σ ^ 2 := by
  rw [logMixDeriv2_eq hw hσ, normMixPostVar_pointMass hw hσ hθ]
  ring

theorem normMixPdf_pointMass (hw : IsProbVec w) {c : ℝ} (hθ : ∀ k, θ k = c) :
    normMixPdf σ w θ x = normalPdf c σ x := by
  unfold normMixPdf
  simp_rw [hθ]
  rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]

theorem normMixPostW_pointMass (hw : IsProbVec w) (hσ : σ ≠ 0) {c : ℝ} (hθ : ∀ k, θ k = c) (k : Fin K) :
    normMixPostW σ w θ x k = w k := by
  unfold normMixPostW
  rw [normMixPdf_pointMass hw hθ, hθ k, mul_div_assoc, div_self (normalPdf_pos hσ).ne', mul_one]

end Mix

/-! ## Robbins' formulas for Poisson mixtures -/

/-- Poisson mass function. -/
def poissonPmf (lam : ℝ) (x : ℕ) : ℝ := Real.exp (-lam) * lam ^ x / (Nat.factorial x : ℝ)

section Poisson

variable {lam : ℝ} {x : ℕ}

theorem poissonPmf_nonneg (h : 0 ≤ lam) : 0 ≤ poissonPmf lam x := by
  unfold poissonPmf
  positivity

theorem poissonPmf_pos (h : 0 < lam) : 0 < poissonPmf lam x := by
  unfold poissonPmf
  positivity

theorem poissonPmf_zero (lam : ℝ) : poissonPmf lam 0 = Real.exp (-lam) := by
  simp [poissonPmf]

theorem poissonPmf_succ (lam : ℝ) (x : ℕ) :
    ((x + 1 : ℕ) : ℝ) * poissonPmf lam (x + 1) = lam * poissonPmf lam x := by
  unfold poissonPmf
  rw [Nat.factorial_succ]
  push_cast
  have : (x.factorial : ℝ) ≠ 0 := by positivity
  have h1 : ((x : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem poissonPmf_succ_succ (lam : ℝ) (x : ℕ) :
    ((x + 2 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) * poissonPmf lam (x + 2) = lam ^ 2 * poissonPmf lam x := by
  have h1 := poissonPmf_succ lam (x + 1)
  have h2 := poissonPmf_succ lam x
  calc ((x + 2 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) * poissonPmf lam (x + 2)
      = ((x + 1 : ℕ) : ℝ) * (((x + 1 + 1 : ℕ) : ℝ) * poissonPmf lam (x + 1 + 1)) := by ring
    _ = ((x + 1 : ℕ) : ℝ) * (lam * poissonPmf lam (x + 1)) := by rw [h1]
    _ = lam * (((x + 1 : ℕ) : ℝ) * poissonPmf lam (x + 1)) := by ring
    _ = lam ^ 2 * poissonPmf lam x := by rw [h2]; ring

/-- Point-mass Robbins identity. -/
theorem poissonPmf_ratio (h : 0 < lam) (x : ℕ) :
    ((x + 1 : ℕ) : ℝ) * poissonPmf lam (x + 1) / poissonPmf lam x = lam := by
  rw [poissonPmf_succ]
  have := (poissonPmf_pos (x := x) h).ne'
  field_simp

end Poisson

/-- Cauchy-Schwarz with nonnegative weights. -/
theorem weighted_cs {K : ℕ} (u a : Fin K → ℝ) (hu : ∀ k, 0 ≤ u k) :
    (∑ k, u k * a k) ^ 2 ≤ (∑ k, u k) * ∑ k, u k * a k ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt (u k))
    (fun k => Real.sqrt (u k) * a k)
  have e1 : ∀ k, Real.sqrt (u k) * (Real.sqrt (u k) * a k) = u k * a k := fun k => by
    rw [← mul_assoc, Real.mul_self_sqrt (hu k)]
  have e2 : ∀ k, Real.sqrt (u k) ^ 2 = u k := fun k => Real.sq_sqrt (hu k)
  have e3 : ∀ k, (Real.sqrt (u k) * a k) ^ 2 = u k * a k ^ 2 := fun k => by rw [mul_pow, e2]
  simp only [e1, e2, e3] at h
  exact h

/-- Marginal mass function of a Poisson mixture. -/
def poisMixPmf {K : ℕ} (w lam : Fin K → ℝ) (x : ℕ) : ℝ := ∑ k, w k * poissonPmf (lam k) x

/-- Posterior weight of atom `k`. -/
def poisMixPostW {K : ℕ} (w lam : Fin K → ℝ) (x : ℕ) (k : Fin K) : ℝ :=
  w k * poissonPmf (lam k) x / poisMixPmf w lam x

/-- Posterior mean of the Poisson rate. -/
def poisMixPostMean {K : ℕ} (w lam : Fin K → ℝ) (x : ℕ) : ℝ :=
  ∑ k, poisMixPostW w lam x k * lam k

/-- Posterior second moment of the Poisson rate. -/
def poisMixPostSecond {K : ℕ} (w lam : Fin K → ℝ) (x : ℕ) : ℝ :=
  ∑ k, poisMixPostW w lam x k * lam k ^ 2

/-- Posterior variance of the Poisson rate. -/
def poisMixPostVar {K : ℕ} (w lam : Fin K → ℝ) (x : ℕ) : ℝ :=
  poisMixPostSecond w lam x - poisMixPostMean w lam x ^ 2

section PoisMix

variable {K : ℕ} {w lam : Fin K → ℝ} {x : ℕ}

theorem poisMixPmf_nonneg (hw : IsProbVec w) (hl : ∀ k, 0 ≤ lam k) : 0 ≤ poisMixPmf w lam x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hw.nonneg k) (poissonPmf_nonneg (hl k))

theorem poisMixPmf_zero_pos (hw : IsProbVec w) : 0 < poisMixPmf w lam 0 := by
  obtain ⟨k0, hk0⟩ := hw.exists_pos
  unfold poisMixPmf
  refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ _, ?_⟩
  · rw [poissonPmf_zero]
    exact mul_nonneg (hw.nonneg k) (Real.exp_pos _).le
  · rw [poissonPmf_zero]
    exact mul_pos hk0 (Real.exp_pos _)

theorem poisMixPmf_pos (hw : IsProbVec w) (hl : ∀ k, 0 < lam k) : 0 < poisMixPmf w lam x := by
  obtain ⟨k0, hk0⟩ := hw.exists_pos
  unfold poisMixPmf
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hw.nonneg k) (poissonPmf_pos (hl k)).le)
    ⟨k0, Finset.mem_univ _, mul_pos hk0 (poissonPmf_pos (hl k0))⟩

theorem poisMixPostW_nonneg (hw : IsProbVec w) (hl : ∀ k, 0 ≤ lam k) (k : Fin K) :
    0 ≤ poisMixPostW w lam x k :=
  div_nonneg (mul_nonneg (hw.nonneg k) (poissonPmf_nonneg (hl k))) (poisMixPmf_nonneg hw hl)

theorem poisMixPostW_sum (hm : poisMixPmf w lam x ≠ 0) : ∑ k, poisMixPostW w lam x k = 1 := by
  unfold poisMixPostW
  rw [← Finset.sum_div]
  exact div_self hm

theorem poisMixPostW_sum_of_pos (hm : 0 < poisMixPmf w lam x) :
    ∑ k, poisMixPostW w lam x k = 1 :=
  poisMixPostW_sum hm.ne'

theorem poisMixPostW_eq_zero (hm : poisMixPmf w lam x = 0) (k : Fin K) :
    poisMixPostW w lam x k = 0 := by
  unfold poisMixPostW
  rw [hm, div_zero]

theorem poisMixPmf_succ (w lam : Fin K → ℝ) (x : ℕ) :
    ((x + 1 : ℕ) : ℝ) * poisMixPmf w lam (x + 1) = ∑ k, w k * lam k * poissonPmf (lam k) x := by
  unfold poisMixPmf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := poissonPmf_succ (lam k) x
  calc ((x + 1 : ℕ) : ℝ) * (w k * poissonPmf (lam k) (x + 1))
      = w k * (((x + 1 : ℕ) : ℝ) * poissonPmf (lam k) (x + 1)) := by ring
    _ = w k * lam k * poissonPmf (lam k) x := by rw [h]; ring

theorem poisMixPmf_succ_succ (w lam : Fin K → ℝ) (x : ℕ) :
    ((x + 2 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) * poisMixPmf w lam (x + 2) =
      ∑ k, w k * lam k ^ 2 * poissonPmf (lam k) x := by
  unfold poisMixPmf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := poissonPmf_succ_succ (lam k) x
  calc ((x + 2 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) * (w k * poissonPmf (lam k) (x + 2))
      = w k * (((x + 2 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) * poissonPmf (lam k) (x + 2)) := by ring
    _ = w k * lam k ^ 2 * poissonPmf (lam k) x := by rw [h]; ring

/-- **Robbins' first-order formula** (exact, unconditional with the convention `a / 0 = 0`). -/
theorem robbins_first (w lam : Fin K → ℝ) (x : ℕ) :
    poisMixPostMean w lam x =
      ((x + 1 : ℕ) : ℝ) * poisMixPmf w lam (x + 1) / poisMixPmf w lam x := by
  rw [poisMixPmf_succ]
  unfold poisMixPostMean poisMixPostW
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Robbins' second-order formula** (exact). -/
theorem robbins_second (w lam : Fin K → ℝ) (x : ℕ) :
    poisMixPostSecond w lam x =
      ((x + 2 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) * poisMixPmf w lam (x + 2) / poisMixPmf w lam x := by
  rw [poisMixPmf_succ_succ]
  unfold poisMixPostSecond poisMixPostW
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem robbins_variance (w lam : Fin K → ℝ) (x : ℕ) :
    poisMixPostVar w lam x =
      ((x + 2 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) * poisMixPmf w lam (x + 2) / poisMixPmf w lam x -
        (((x + 1 : ℕ) : ℝ) * poisMixPmf w lam (x + 1) / poisMixPmf w lam x) ^ 2 := by
  unfold poisMixPostVar
  rw [robbins_second, robbins_first]

theorem poisMixPostMean_nonneg (hw : IsProbVec w) (hl : ∀ k, 0 ≤ lam k) :
    0 ≤ poisMixPostMean w lam x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (poisMixPostW_nonneg hw hl k) (hl k)

theorem poisMixPostVar_eq_sum (hm : poisMixPmf w lam x ≠ 0) :
    poisMixPostVar w lam x = ∑ k, poisMixPostW w lam x k * (lam k - poisMixPostMean w lam x) ^ 2 := by
  have hs := poisMixPostW_sum hm
  have key : ∀ c : ℝ, ∑ k, poisMixPostW w lam x k * (lam k - c) ^ 2 =
      ∑ k, poisMixPostW w lam x k * lam k ^ 2 - 2 * c * ∑ k, poisMixPostW w lam x k * lam k +
        c ^ 2 := by
    intro c
    have e : ∀ k, poisMixPostW w lam x k * (lam k - c) ^ 2 =
        poisMixPostW w lam x k * lam k ^ 2 - 2 * c * (poisMixPostW w lam x k * lam k) +
          c ^ 2 * poisMixPostW w lam x k := fun k => by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum, hs]
    ring
  rw [key]
  unfold poisMixPostVar poisMixPostSecond
  have : ∑ k, poisMixPostW w lam x k * lam k = poisMixPostMean w lam x := rfl
  rw [this]
  ring

/-- The posterior variance of a Poisson mixture is nonnegative. -/
theorem poisMixPostVar_nonneg (hw : IsProbVec w) (hl : ∀ k, 0 ≤ lam k) :
    0 ≤ poisMixPostVar w lam x := by
  by_cases hm : poisMixPmf w lam x = 0
  · unfold poisMixPostVar poisMixPostSecond poisMixPostMean
    simp [poisMixPostW_eq_zero hm]
  · rw [poisMixPostVar_eq_sum hm]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (poisMixPostW_nonneg hw hl k) (sq_nonneg _)

/-- **Turán / log-convexity** of every Poisson mixture (exact). -/
theorem poisMix_turan (hw : IsProbVec w) (hl : ∀ k, 0 ≤ lam k) (x : ℕ) :
    ((x + 1 : ℕ) : ℝ) * poisMixPmf w lam (x + 1) ^ 2 ≤
      ((x + 2 : ℕ) : ℝ) * poisMixPmf w lam (x + 2) * poisMixPmf w lam x := by
  have hu : ∀ k, 0 ≤ w k * poissonPmf (lam k) x :=
    fun k => mul_nonneg (hw.nonneg k) (poissonPmf_nonneg (hl k))
  have h := weighted_cs (fun k => w k * poissonPmf (lam k) x) lam hu
  have a1 : ∑ k, w k * poissonPmf (lam k) x * lam k = ((x + 1 : ℕ) : ℝ) * poisMixPmf w lam (x + 1) := by
    rw [poisMixPmf_succ]
    exact Finset.sum_congr rfl fun k _ => by ring
  have a2 : ∑ k, w k * poissonPmf (lam k) x * lam k ^ 2 =
      ((x + 2 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) * poisMixPmf w lam (x + 2) := by
    rw [poisMixPmf_succ_succ]
    exact Finset.sum_congr rfl fun k _ => by ring
  have a0 : ∑ k, w k * poissonPmf (lam k) x = poisMixPmf w lam x := rfl
  rw [a1, a2, a0] at h
  have hx : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ hx
  nlinarith [h]

theorem poisMix_turan_ge (hw : IsProbVec w) (hl : ∀ k, 0 ≤ lam k) (x : ℕ) :
    ((x + 2 : ℕ) : ℝ) * poisMixPmf w lam (x + 2) * poisMixPmf w lam x ≥
      ((x + 1 : ℕ) : ℝ) * poisMixPmf w lam (x + 1) ^ 2 :=
  poisMix_turan hw hl x

/-- **Monotonicity of Robbins' estimator**: a corollary of Turán. -/
theorem robbins_monotone (hw : IsProbVec w) (hl : ∀ k, 0 ≤ lam k) (x : ℕ) :
    poisMixPostMean w lam x ≤ poisMixPostMean w lam (x + 1) := by
  have h0 := poisMixPmf_nonneg (x := x) hw hl
  have h1 := poisMixPmf_nonneg (x := x + 1) hw hl
  have h2 := poisMixPmf_nonneg (x := x + 2) hw hl
  have hr0 := robbins_first w lam x
  have hr1 := robbins_first w lam (x + 1)
  have e : x + 1 + 1 = x + 2 := rfl
  rw [e] at hr1
  rw [hr0, hr1]
  rcases h1.lt_or_eq with h1p | h1z
  · rcases h0.lt_or_eq with h0p | h0z
    · rw [div_le_div_iff₀ h0p h1p]
      have := poisMix_turan hw hl x
      have hx : (0 : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    · rw [← h0z, div_zero]
      positivity
  · rw [← h1z]
    simp

end PoisMix

/-! ## Gamma-Poisson: the Negative Binomial marginal -/

/-- Negative Binomial marginal of the Gamma(`α, β`)-Poisson model. -/
def nbPmf (α β : ℝ) (x : ℕ) : ℝ :=
  (∏ j ∈ Finset.range x, (α + j)) / (Nat.factorial x : ℝ) * (β / (β + 1)) ^ α * (1 / (β + 1)) ^ x

/-- Exact Gamma-Poisson posterior mean `(α + x) / (β + 1)`. -/
def gpPostMean (α β : ℝ) (x : ℕ) : ℝ := (α + x) / (β + 1)

section NB

variable {α β : ℝ}

theorem nbPmf_pos (hα : 0 < α) (hβ : 0 < β) (x : ℕ) : 0 < nbPmf α β x := by
  unfold nbPmf
  have h1 : 0 < ∏ j ∈ Finset.range x, (α + j) :=
    Finset.prod_pos fun j _ => by positivity
  have h2 : 0 < (β / (β + 1)) ^ α := Real.rpow_pos_of_pos (by positivity) α
  positivity

theorem nbPmf_zero (α β : ℝ) : nbPmf α β 0 = (β / (β + 1)) ^ α := by
  simp [nbPmf]

/-- **Gamma-Poisson Robbins check**: the Robbins ratio of the Negative Binomial marginal is the
exact Gamma posterior mean. -/
theorem nbPmf_ratio (hα : 0 < α) (hβ : 0 < β) (x : ℕ) :
    ((x + 1 : ℕ) : ℝ) * nbPmf α β (x + 1) / nbPmf α β x = (α + x) / (β + 1) := by
  have hne := (nbPmf_pos hα hβ x).ne'
  have h1 : 0 < ∏ j ∈ Finset.range x, (α + j) :=
    Finset.prod_pos fun j _ => by positivity
  have h2 : 0 < (β / (β + 1)) ^ α := Real.rpow_pos_of_pos (by positivity) α
  rw [div_eq_iff hne]
  unfold nbPmf
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have : (x.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((x : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (β + 1) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp

theorem nbPmf_ratio_second (hα : 0 < α) (hβ : 0 < β) (x : ℕ) :
    ((x + 2 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) * nbPmf α β (x + 2) / nbPmf α β x =
      (α + x) * (α + x + 1) / (β + 1) ^ 2 := by
  have h1 := nbPmf_ratio hα hβ (x + 1)
  have h0 := nbPmf_ratio hα hβ x
  have hne := (nbPmf_pos hα hβ x).ne'
  have hne1 := (nbPmf_pos hα hβ (x + 1)).ne'
  have e : x + 1 + 1 = x + 2 := rfl
  rw [e] at h1
  push_cast at h1 h0 ⊢
  have h4 : (β + 1) ≠ 0 := by positivity
  rw [div_eq_iff hne1] at h1
  rw [div_eq_iff hne] at h0
  rw [div_eq_iff hne]
  have : ((x : ℝ) + 2) * nbPmf α β (x + 2) = (α + (x + 1)) / (β + 1) * nbPmf α β (x + 1) := by
    have := h1
    linarith
  calc ((x : ℝ) + 2) * ((x : ℝ) + 1) * nbPmf α β (x + 2)
      = ((x : ℝ) + 1) * (((x : ℝ) + 2) * nbPmf α β (x + 2)) := by ring
    _ = (α + (x + 1)) / (β + 1) * (((x : ℝ) + 1) * nbPmf α β (x + 1)) := by rw [this]; ring
    _ = _ := by rw [h0]; field_simp; ring

theorem nbPmf_robbins_eq_gpPostMean (hα : 0 < α) (hβ : 0 < β) (x : ℕ) :
    ((x + 1 : ℕ) : ℝ) * nbPmf α β (x + 1) / nbPmf α β x = gpPostMean α β x :=
  nbPmf_ratio hα hβ x

theorem nbPmf_turan (hα : 0 < α) (hβ : 0 < β) (x : ℕ) :
    ((x + 1 : ℕ) : ℝ) * nbPmf α β (x + 1) ^ 2 ≤
      ((x + 2 : ℕ) : ℝ) * nbPmf α β (x + 2) * nbPmf α β x := by
  have h0 := nbPmf_pos hα hβ x
  have h1 := nbPmf_pos hα hβ (x + 1)
  have r0 := nbPmf_ratio hα hβ x
  have r2 := nbPmf_ratio hα hβ (x + 1)
  have e : x + 1 + 1 = x + 2 := rfl
  rw [e] at r2
  push_cast at r0 r2 ⊢
  have h4 : 0 < β + 1 := by positivity
  rw [div_eq_iff h0.ne'] at r0
  rw [div_eq_iff h1.ne'] at r2
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have key : ((x : ℝ) + 2) * nbPmf α β (x + 2) * nbPmf α β x -
      ((x : ℝ) + 1) * nbPmf α β (x + 1) ^ 2 = nbPmf α β (x + 1) * nbPmf α β x / (β + 1) := by
    have a : ((x : ℝ) + 2) * nbPmf α β (x + 2) = (α + (x + 1)) / (β + 1) * nbPmf α β (x + 1) := by
      linarith
    have b : ((x : ℝ) + 1) * nbPmf α β (x + 1) = (α + x) / (β + 1) * nbPmf α β x := by linarith
    calc ((x : ℝ) + 2) * nbPmf α β (x + 2) * nbPmf α β x -
          ((x : ℝ) + 1) * nbPmf α β (x + 1) ^ 2
        = (((x : ℝ) + 2) * nbPmf α β (x + 2)) * nbPmf α β x -
          (((x : ℝ) + 1) * nbPmf α β (x + 1)) * nbPmf α β (x + 1) := by ring
      _ = _ := by rw [a, b]; field_simp; ring
  have : 0 ≤ nbPmf α β (x + 1) * nbPmf α β x / (β + 1) := by positivity
  linarith

/-- The Gamma posterior mean is a convex combination of the prior mean `α / β` and the count. -/
theorem gpPostMean_convex (hβ : 0 < β) (x : ℕ) :
    gpPostMean α β x = (1 - 1 / (β + 1)) * (α / β) + (1 / (β + 1)) * x := by
  unfold gpPostMean
  have : β ≠ 0 := hβ.ne'
  have h4 : (β + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem gpPostMean_mono (hβ : 0 < β) (x : ℕ) : gpPostMean α β x < gpPostMean α β (x + 1) := by
  unfold gpPostMean
  push_cast
  have h4 : 0 < β + 1 := by positivity
  rw [div_lt_div_iff_of_pos_right h4]
  linarith

end NB

/-! ## Efron-Morris Bayes risk, relative savings loss, James-Stein -/

/-- Bayes risk of `(1 - b) X` under `θ ~ N(0, τ²)`, `X | θ ~ N(θ, σ²)`. -/
def emBayesRisk (σ τ b : ℝ) : ℝ := (1 - b) ^ 2 * σ ^ 2 + b ^ 2 * τ ^ 2

/-- Efron-Morris relative savings loss of the shrinkage coefficient `b`. -/
def emRSL (σ τ b : ℝ) : ℝ :=
  (emBayesRisk σ τ b - emBayesRisk σ τ (nnShrink σ τ)) /
    (emBayesRisk σ τ 0 - emBayesRisk σ τ (nnShrink σ τ))

section EM

variable {σ τ b : ℝ}

theorem emBayesRisk_zero (σ τ : ℝ) : emBayesRisk σ τ 0 = σ ^ 2 := by
  unfold emBayesRisk; ring

theorem emBayesRisk_one (σ τ : ℝ) : emBayesRisk σ τ 1 = τ ^ 2 := by
  unfold emBayesRisk; ring

/-- **Exact quadratic excess identity.** -/
theorem emBayesRisk_excess (hσ : σ ≠ 0) (hτ : τ ≠ 0) (b : ℝ) :
    emBayesRisk σ τ b = (1 - nnShrink σ τ) * σ ^ 2 + (b - nnShrink σ τ) ^ 2 * (σ ^ 2 + τ ^ 2) := by
  have h1 : 0 < σ ^ 2 := by positivity
  have h2 : 0 < τ ^ 2 := by positivity
  unfold emBayesRisk nnShrink
  field_simp
  ring

theorem emBayesRisk_at_shrink (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    emBayesRisk σ τ (nnShrink σ τ) = nnBayesRisk σ τ := by
  rw [emBayesRisk_excess hσ hτ]
  unfold nnBayesRisk
  ring

theorem emBayesRisk_sub_shrink (hσ : σ ≠ 0) (hτ : τ ≠ 0) (b : ℝ) :
    emBayesRisk σ τ b - emBayesRisk σ τ (nnShrink σ τ) = (b - nnShrink σ τ) ^ 2 * (σ ^ 2 + τ ^ 2) := by
  rw [emBayesRisk_excess hσ hτ b, emBayesRisk_excess hσ hτ (nnShrink σ τ)]
  ring

theorem emBayesRisk_ge (hσ : σ ≠ 0) (hτ : τ ≠ 0) (b : ℝ) :
    emBayesRisk σ τ (nnShrink σ τ) ≤ emBayesRisk σ τ b := by
  have h := emBayesRisk_sub_shrink hσ hτ b
  have h2 : 0 < σ ^ 2 := by positivity
  have h3 : 0 < τ ^ 2 := by positivity
  have : 0 ≤ (b - nnShrink σ τ) ^ 2 * (σ ^ 2 + τ ^ 2) := by positivity
  linarith

theorem emBayesRisk_eq_iff (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    emBayesRisk σ τ b = emBayesRisk σ τ (nnShrink σ τ) ↔ b = nnShrink σ τ := by
  have h := emBayesRisk_sub_shrink hσ hτ b
  have h2 : 0 < σ ^ 2 := by positivity
  have h3 : 0 < τ ^ 2 := by positivity
  constructor
  · intro he
    have : (b - nnShrink σ τ) ^ 2 * (σ ^ 2 + τ ^ 2) = 0 := by linarith
    have h4 : (b - nnShrink σ τ) ^ 2 = 0 := by
      rcases mul_eq_zero.1 this with h5 | h5
      · exact h5
      · exfalso; linarith
    exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h4)
  · intro hb
    rw [hb]

theorem emBayesRisk_lt_of_ne (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hb : b ≠ nnShrink σ τ) :
    emBayesRisk σ τ (nnShrink σ τ) < emBayesRisk σ τ b :=
  lt_of_le_of_ne (emBayesRisk_ge hσ hτ b) fun h => hb ((emBayesRisk_eq_iff hσ hτ).1 h.symm)

/-- The Bayes coefficient is the unique minimizer. -/
theorem emBayesRisk_minimizer_unique (hσ : σ ≠ 0) (hτ : τ ≠ 0)
    (h : ∀ c, emBayesRisk σ τ b ≤ emBayesRisk σ τ c) : b = nnShrink σ τ :=
  (emBayesRisk_eq_iff hσ hτ).1 (le_antisymm (h _) (emBayesRisk_ge hσ hτ b))

/-- Shrinkage strictly beats the MLE iff `0 < b < 2B`. -/
theorem emBayesRisk_lt_mle_iff (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    emBayesRisk σ τ b < emBayesRisk σ τ 0 ↔ 0 < b ∧ b < 2 * nnShrink σ τ := by
  have h1 := emBayesRisk_sub_shrink hσ hτ b
  have h2 := emBayesRisk_sub_shrink hσ hτ 0
  have hv : 0 < σ ^ 2 + τ ^ 2 := by positivity
  have hs := nnShrink_mul_sum hσ hτ
  have key : emBayesRisk σ τ b - emBayesRisk σ τ 0 =
      (σ ^ 2 + τ ^ 2) * (b * (b - 2 * nnShrink σ τ)) := by
    have : emBayesRisk σ τ b - emBayesRisk σ τ 0 =
        (b - nnShrink σ τ) ^ 2 * (σ ^ 2 + τ ^ 2) - (0 - nnShrink σ τ) ^ 2 * (σ ^ 2 + τ ^ 2) := by
      linarith
    rw [this]; ring
  rw [← sub_neg, key]
  constructor
  · intro h
    have h3 : b * (b - 2 * nnShrink σ τ) < 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    rcases lt_trichotomy b 0 with hb | hb | hb
    · nlinarith [nnShrink_pos hσ hτ]
    · rw [hb] at h3; simp at h3
    · refine ⟨hb, ?_⟩
      by_contra hc
      push Not at hc
      nlinarith
  · rintro ⟨hb, hb2⟩
    have : b * (b - 2 * nnShrink σ τ) < 0 := mul_neg_of_pos_of_neg hb (by linarith)
    exact mul_neg_of_pos_of_neg hv this

theorem emBayesRisk_le_mle_iff (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    emBayesRisk σ τ b ≤ emBayesRisk σ τ 0 ↔ 0 ≤ b ∧ b ≤ 2 * nnShrink σ τ := by
  have h1 := emBayesRisk_sub_shrink hσ hτ b
  have h2 := emBayesRisk_sub_shrink hσ hτ 0
  have hv : 0 < σ ^ 2 + τ ^ 2 := by positivity
  have key : emBayesRisk σ τ b - emBayesRisk σ τ 0 =
      (σ ^ 2 + τ ^ 2) * (b * (b - 2 * nnShrink σ τ)) := by
    have : emBayesRisk σ τ b - emBayesRisk σ τ 0 =
        (b - nnShrink σ τ) ^ 2 * (σ ^ 2 + τ ^ 2) - (0 - nnShrink σ τ) ^ 2 * (σ ^ 2 + τ ^ 2) := by
      linarith
    rw [this]; ring
  rw [← sub_nonpos, key]
  have h0 := nnShrink_pos hσ hτ
  constructor
  · intro h
    have h3 : b * (b - 2 * nnShrink σ τ) ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    constructor
    · by_contra hc
      push Not at hc
      nlinarith
    · by_contra hc
      push Not at hc
      nlinarith
  · rintro ⟨hb, hb2⟩
    have : b * (b - 2 * nnShrink σ τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos hv.le this

theorem emBayesRisk_denominator (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    emBayesRisk σ τ 0 - emBayesRisk σ τ (nnShrink σ τ) = nnShrink σ τ * σ ^ 2 := by
  rw [emBayesRisk_at_shrink hσ hτ, emBayesRisk_zero, nnBayesRisk]
  ring

/-- **Relative savings loss** (Efron-Morris 1973): `RSL(b) = ((b - B) / B)²`. -/
theorem emRSL_eq_sq (hσ : σ ≠ 0) (hτ : τ ≠ 0) (b : ℝ) :
    emRSL σ τ b = ((b - nnShrink σ τ) / nnShrink σ τ) ^ 2 := by
  have hB := (nnShrink_pos hσ hτ).ne'
  have h1 := emBayesRisk_sub_shrink hσ hτ b
  have h2 := emBayesRisk_sub_shrink hσ hτ 0
  have hs := nnShrink_mul_sum hσ hτ
  have hv : (σ ^ 2 + τ ^ 2) ≠ 0 := by positivity
  unfold emRSL
  rw [h1, h2, div_pow]
  have e : (0 - nnShrink σ τ) ^ 2 = nnShrink σ τ ^ 2 := by ring
  rw [e]
  field_simp

theorem emRSL_nonneg (hσ : σ ≠ 0) (hτ : τ ≠ 0) (b : ℝ) : 0 ≤ emRSL σ τ b := by
  rw [emRSL_eq_sq hσ hτ]; positivity

theorem emRSL_at_shrink (hσ : σ ≠ 0) (hτ : τ ≠ 0) : emRSL σ τ (nnShrink σ τ) = 0 := by
  rw [emRSL_eq_sq hσ hτ]; simp

theorem emRSL_at_zero (hσ : σ ≠ 0) (hτ : τ ≠ 0) : emRSL σ τ 0 = 1 := by
  rw [emRSL_eq_sq hσ hτ]
  have hB := (nnShrink_pos hσ hτ).ne'
  field_simp
  ring

theorem emRSL_eq_zero_iff (hσ : σ ≠ 0) (hτ : τ ≠ 0) : emRSL σ τ b = 0 ↔ b = nnShrink σ τ := by
  rw [emRSL_eq_sq hσ hτ]
  have hB := (nnShrink_pos hσ hτ).ne'
  constructor
  · intro h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    have := (div_eq_zero_iff.1 this).resolve_right hB
    linarith
  · intro h; rw [h]; simp

/-- Shrinkage beats the MLE exactly when the relative savings loss is below one. -/
theorem emRSL_lt_one_iff (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    emRSL σ τ b < 1 ↔ 0 < b ∧ b < 2 * nnShrink σ τ := by
  have hB := nnShrink_pos hσ hτ
  rw [emRSL_eq_sq hσ hτ, sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hB, div_lt_one hB,
    abs_sub_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- James-Stein shrinkage coefficient `b̂ = (p - 2) σ² / S`. -/
def jsB (p : ℕ) (σ2 S : ℝ) : ℝ := ((p : ℝ) - 2) * σ2 / S

/-- Expected excess Bayes risk per coordinate of James-Stein, from `E[S]` and `E[1/S]`. -/
def jsExcess (p : ℕ) (σ τ eS eInvS : ℝ) : ℝ :=
  (((p : ℝ) - 2) ^ 2 * σ ^ 4 * eInvS - 2 * nnShrink σ τ * ((p : ℝ) - 2) * σ ^ 2 +
      nnShrink σ τ ^ 2 * eS) / p

/-- Relative savings loss of James-Stein. -/
def jsRSL (p : ℕ) (σ τ eS eInvS : ℝ) : ℝ :=
  jsExcess p σ τ eS eInvS / (nnMleRisk σ - nnBayesRisk σ τ)

theorem jsB_mul_S {p : ℕ} {σ2 S : ℝ} (hS : S ≠ 0) : jsB p σ2 S * S = ((p : ℝ) - 2) * σ2 := by
  unfold jsB
  field_simp

/-- Pointwise first moment: `b̂ · S / (p v) = ((p - 2) / p) B` exactly, for every `S ≠ 0`. -/
theorem js_first_moment (hσ : σ ≠ 0) (hτ : τ ≠ 0) {p : ℕ} (hp : 0 < p) {S : ℝ} (hS : S ≠ 0) :
    jsB p (σ ^ 2) S * (S / (p * (σ ^ 2 + τ ^ 2))) = ((p : ℝ) - 2) / p * nnShrink σ τ := by
  have h1 : 0 < σ ^ 2 := by positivity
  have h2 : 0 < τ ^ 2 := by positivity
  have hp' : (p : ℝ) ≠ 0 := by positivity
  unfold jsB nnShrink
  field_simp

/-- Second moment of `b̂` against `S / (p v)`, from `E[1 / S] = 1 / ((p - 2) v)`. -/
theorem js_second_moment (hσ : σ ≠ 0) (hτ : τ ≠ 0) {p : ℕ} (hp : 3 ≤ p) {eInvS : ℝ}
    (h : eInvS = 1 / (((p : ℝ) - 2) * (σ ^ 2 + τ ^ 2))) :
    ((p : ℝ) - 2) ^ 2 * σ ^ 4 / (p * (σ ^ 2 + τ ^ 2)) * eInvS =
      ((p : ℝ) - 2) / p * nnShrink σ τ ^ 2 := by
  have h1 : 0 < σ ^ 2 := by positivity
  have h2 : 0 < τ ^ 2 := by positivity
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
  rw [h]
  unfold nnShrink
  field_simp

/-- Efron-Morris: `(m2 - 2 B m1 + B²) / B² = 2 / p` from the two moment identities. -/
theorem js_rsl_of_moments (hσ : σ ≠ 0) (hτ : τ ≠ 0) {p : ℕ} (hp : 0 < p) {m1 m2 : ℝ}
    (h1 : m1 = ((p : ℝ) - 2) / p * nnShrink σ τ)
    (h2 : m2 = ((p : ℝ) - 2) / p * nnShrink σ τ ^ 2) :
    (m2 - 2 * nnShrink σ τ * m1 + nnShrink σ τ ^ 2) / nnShrink σ τ ^ 2 = 2 / p := by
  have hB := (nnShrink_pos hσ hτ).ne'
  have hp' : (p : ℝ) ≠ 0 := by positivity
  rw [h1, h2]
  field_simp
  ring

/-- Pointwise Bayes-risk excess of `b̂`: `(b̂ - B)² S` expanded. -/
theorem js_sq_dev_mul_S {p : ℕ} {σ2 S B : ℝ} (hS : S ≠ 0) :
    (jsB p σ2 S - B) ^ 2 * S =
      ((p : ℝ) - 2) ^ 2 * σ2 ^ 2 * (1 / S) - 2 * B * (((p : ℝ) - 2) * σ2) + B ^ 2 * S := by
  unfold jsB
  field_simp
  ring

/-- Linearity over a finite distribution of `S`. -/
theorem js_excess_expect {n : ℕ} {q : Fin n → ℝ} (hq : IsProbVec q) {S : Fin n → ℝ}
    (hS : ∀ i, S i ≠ 0) (p : ℕ) (σ2 B : ℝ) :
    ∑ i, q i * ((jsB p σ2 (S i) - B) ^ 2 * S i) =
      ((p : ℝ) - 2) ^ 2 * σ2 ^ 2 * ∑ i, q i * (1 / S i) - 2 * B * (((p : ℝ) - 2) * σ2) +
        B ^ 2 * ∑ i, q i * S i := by
  have e : ∀ i, q i * ((jsB p σ2 (S i) - B) ^ 2 * S i) =
      (((p : ℝ) - 2) ^ 2 * σ2 ^ 2) * (q i * (1 / S i)) -
        (2 * B * (((p : ℝ) - 2) * σ2)) * q i + B ^ 2 * (q i * S i) := fun i => by
    rw [js_sq_dev_mul_S (hS i)]
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum, hq.sum_eq_one]
  ring

theorem jsExcess_eq (hσ : σ ≠ 0) (hτ : τ ≠ 0) {p : ℕ} (hp : 3 ≤ p) {eS eInvS : ℝ}
    (hS : eS = p * (σ ^ 2 + τ ^ 2)) (hI : eInvS = 1 / (((p : ℝ) - 2) * (σ ^ 2 + τ ^ 2))) :
    jsExcess p σ τ eS eInvS = 2 * nnShrink σ τ * σ ^ 2 / p := by
  have h1 : 0 < σ ^ 2 := by positivity
  have h2 : 0 < τ ^ 2 := by positivity
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
  unfold jsExcess nnShrink
  rw [hS, hI]
  field_simp
  ring

/-- **Exact Efron-Morris James-Stein RSL**: `RSL(JS) = 2 / p` for every `p ≥ 3`. -/
theorem jsRSL_eq (hσ : σ ≠ 0) (hτ : τ ≠ 0) {p : ℕ} (hp : 3 ≤ p) {eS eInvS : ℝ}
    (hS : eS = p * (σ ^ 2 + τ ^ 2)) (hI : eInvS = 1 / (((p : ℝ) - 2) * (σ ^ 2 + τ ^ 2))) :
    jsRSL p σ τ eS eInvS = 2 / p := by
  have h1 : 0 < σ ^ 2 := by positivity
  have hB := nnShrink_pos hσ hτ
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (p : ℝ) ≠ 0 := by positivity
  unfold jsRSL
  rw [jsExcess_eq hσ hτ hp hS hI, nnSavings_eq]
  field_simp

theorem jsRSL_lt_one (hσ : σ ≠ 0) (hτ : τ ≠ 0) {p : ℕ} (hp : 3 ≤ p) {eS eInvS : ℝ}
    (hS : eS = p * (σ ^ 2 + τ ^ 2)) (hI : eInvS = 1 / (((p : ℝ) - 2) * (σ ^ 2 + τ ^ 2))) :
    jsRSL p σ τ eS eInvS < 1 := by
  rw [jsRSL_eq hσ hτ hp hS hI]
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  rw [div_lt_one (by linarith)]
  linarith

theorem jsRSL_pos (hσ : σ ≠ 0) (hτ : τ ≠ 0) {p : ℕ} (hp : 3 ≤ p) {eS eInvS : ℝ}
    (hS : eS = p * (σ ^ 2 + τ ^ 2)) (hI : eInvS = 1 / (((p : ℝ) - 2) * (σ ^ 2 + τ ^ 2))) :
    0 < jsRSL p σ τ eS eInvS := by
  rw [jsRSL_eq hσ hτ hp hS hI]
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  positivity

/-- Bayes risk of James-Stein per coordinate: Bayes risk plus the exact excess. -/
theorem js_bayes_risk_lt_mle (hσ : σ ≠ 0) (hτ : τ ≠ 0) {p : ℕ} (hp : 3 ≤ p) {eS eInvS : ℝ}
    (hS : eS = p * (σ ^ 2 + τ ^ 2)) (hI : eInvS = 1 / (((p : ℝ) - 2) * (σ ^ 2 + τ ^ 2))) :
    nnBayesRisk σ τ + jsExcess p σ τ eS eInvS < nnMleRisk σ := by
  have h := jsRSL_lt_one hσ hτ hp hS hI
  have hs := nnSavings_pos hσ hτ
  unfold jsRSL at h
  rw [div_lt_one hs] at h
  linarith

end EM

/-! ## Beta-Binomial empirical Bayes and overdispersion -/

/-- Beta-Binomial shrinkage factor `B = M / (M + m)`. -/
def bbShrink (M : ℝ) (m : ℕ) : ℝ := M / (M + m)

/-- Posterior mean of the success probability after `x` successes in `m` trials. -/
def bbPostMean (μ M : ℝ) (m : ℕ) (x : ℝ) : ℝ := (1 - bbShrink M m) * (x / m) + bbShrink M m * μ

/-- Overdispersion factor `(M + m) / (M + 1)`. -/
def bbOverdisp (M : ℝ) (m : ℕ) : ℝ := (M + m) / (M + 1)

/-- Marginal variance of the observed proportion. -/
def bbPropVar (μ M : ℝ) (m : ℕ) : ℝ := μ * (1 - μ) * (M + m) / (m * (M + 1))

/-- Method-of-moments concentration from an observed variance `s2`. -/
def bbMoM (μ : ℝ) (m : ℕ) (s2 : ℝ) : ℝ := (μ * (1 - μ) - s2) / (s2 - μ * (1 - μ) / m)

section BB

variable {μ M : ℝ} {m : ℕ}

theorem bbShrink_pos (hM : 0 < M) : 0 < bbShrink M m := by
  unfold bbShrink; positivity

theorem bbShrink_lt_one (hM : 0 < M) (hm : 1 ≤ m) : bbShrink M m < 1 := by
  unfold bbShrink
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_lt_one (by positivity)]
  linarith

theorem bbShrink_mem (hM : 0 < M) (hm : 1 ≤ m) : bbShrink M m ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨bbShrink_pos hM, bbShrink_lt_one hM hm⟩

/-- More trials means less shrinkage. -/
theorem bbShrink_antitone_trials (hM : 0 < M) {m1 m2 : ℕ} (h : m1 ≤ m2) :
    bbShrink M m2 ≤ bbShrink M m1 := by
  unfold bbShrink
  have h' : (m1 : ℝ) ≤ m2 := by exact_mod_cast h
  have : (0 : ℝ) ≤ m1 := Nat.cast_nonneg m1
  exact div_le_div_of_nonneg_left hM.le (by positivity) (by linarith)

theorem bbShrink_strictMono_conc (hm : 1 ≤ m) {M1 M2 : ℝ} (h1 : 0 < M1) (h12 : M1 < M2) :
    bbShrink M1 m < bbShrink M2 m := by
  unfold bbShrink
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  nlinarith

theorem bbPostMean_eq (hM : 0 < M) (hm : 1 ≤ m) (x : ℝ) :
    bbPostMean μ M m x = (M * μ + x) / (M + m) := by
  unfold bbPostMean bbShrink
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : M + m ≠ 0 := by positivity
  have h2 : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Beta prior `α = M μ`, `β = M (1 - μ)`: the posterior mean is `(α + x) / (α + β + m)`. -/
theorem bbPostMean_beta (hM : 0 < M) (hm : 1 ≤ m) (x : ℝ) :
    bbPostMean μ M m x = (M * μ + x) / (M * μ + M * (1 - μ) + m) := by
  rw [bbPostMean_eq hM hm]
  congr 1
  ring

theorem bbPostMean_sub_prior (x : ℝ) :
    bbPostMean μ M m x - μ = (1 - bbShrink M m) * (x / m - μ) := by
  unfold bbPostMean; ring

theorem bbOverdisp_eq (hM : 0 < M) : bbOverdisp M m = 1 + ((m : ℝ) - 1) / (M + 1) := by
  unfold bbOverdisp
  have : M + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem bbOverdisp_ge_one (hM : 0 < M) (hm : 1 ≤ m) : 1 ≤ bbOverdisp M m := by
  rw [bbOverdisp_eq hM]
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : 0 ≤ ((m : ℝ) - 1) / (M + 1) := div_nonneg (by linarith) (by positivity)
  linarith

theorem bbOverdisp_gt_one (hM : 0 < M) (hm : 2 ≤ m) : 1 < bbOverdisp M m := by
  rw [bbOverdisp_eq hM]
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have : 0 < ((m : ℝ) - 1) / (M + 1) := div_pos (by linarith) (by positivity)
  linarith

theorem bbOverdisp_one_trial (hM : 0 < M) : bbOverdisp M 1 = 1 := by
  rw [bbOverdisp_eq hM]; simp

theorem bbOverdisp_le_trials (hM : 0 < M) (hm : 1 ≤ m) : bbOverdisp M m ≤ m := by
  unfold bbOverdisp
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem bbOverdisp_antitone (hm : 1 ≤ m) {M1 M2 : ℝ} (h1 : 0 < M1) (h12 : M1 ≤ M2) :
    bbOverdisp M2 m ≤ bbOverdisp M1 m := by
  rw [bbOverdisp_eq h1, bbOverdisp_eq (lt_of_lt_of_le h1 h12)]
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : ((m : ℝ) - 1) / (M2 + 1) ≤ ((m : ℝ) - 1) / (M1 + 1) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  linarith

theorem bbOverdisp_strictAnti (hm : 2 ≤ m) {M1 M2 : ℝ} (h1 : 0 < M1) (h12 : M1 < M2) :
    bbOverdisp M2 m < bbOverdisp M1 m := by
  rw [bbOverdisp_eq h1, bbOverdisp_eq (lt_trans h1 h12)]
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have : ((m : ℝ) - 1) / (M2 + 1) < ((m : ℝ) - 1) / (M1 + 1) :=
    div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
  linarith

/-- The overdispersion factor tends to one as the concentration grows. -/
theorem bbOverdisp_tendsto (m : ℕ) : Tendsto (fun M : ℝ => bbOverdisp M m) atTop (𝓝 1) := by
  have h : Tendsto (fun M : ℝ => 1 + ((m : ℝ) - 1) * (M + 1)⁻¹) atTop
      (𝓝 (1 + ((m : ℝ) - 1) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  rw [bbOverdisp_eq hM]
  ring

theorem bbPropVar_eq (hM : 0 < M) (hm : 1 ≤ m) :
    bbPropVar μ M m = μ * (1 - μ) / m * bbOverdisp M m := by
  unfold bbPropVar bbOverdisp
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m : ℝ) ≠ 0 := by positivity
  have h2 : M + 1 ≠ 0 := by positivity
  field_simp

theorem bbPropVar_ge (hμ0 : 0 < μ) (hμ1 : μ < 1) (hM : 0 < M) (hm : 1 ≤ m) :
    μ * (1 - μ) / m ≤ bbPropVar μ M m := by
  rw [bbPropVar_eq hM hm]
  have h1 := bbOverdisp_ge_one hM hm
  have : 0 < μ * (1 - μ) / m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : 0 < 1 - μ := by linarith
    positivity
  nlinarith

theorem bbPropVar_gt (hμ0 : 0 < μ) (hμ1 : μ < 1) (hM : 0 < M) (hm : 2 ≤ m) :
    μ * (1 - μ) / m < bbPropVar μ M m := by
  have hm1 : 1 ≤ m := by omega
  rw [bbPropVar_eq hM hm1]
  have h1 := bbOverdisp_gt_one hM hm
  have : 0 < μ * (1 - μ) / m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have : 0 < 1 - μ := by linarith
    positivity
  nlinarith

theorem bbPropVar_le (hμ0 : 0 < μ) (hμ1 : μ < 1) (hM : 0 < M) (hm : 1 ≤ m) :
    bbPropVar μ M m ≤ μ * (1 - μ) := by
  rw [bbPropVar_eq hM hm]
  have h1 := bbOverdisp_le_trials hM hm
  have hm' : (0 : ℝ) < m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have : 0 < μ * (1 - μ) := by
    have : 0 < 1 - μ := by linarith
    positivity
  calc μ * (1 - μ) / m * bbOverdisp M m ≤ μ * (1 - μ) / m * m :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = μ * (1 - μ) := by field_simp

theorem bbPropVar_strictAnti (hμ0 : 0 < μ) (hμ1 : μ < 1) (hm : 2 ≤ m) {M1 M2 : ℝ}
    (h1 : 0 < M1) (h12 : M1 < M2) : bbPropVar μ M2 m < bbPropVar μ M1 m := by
  have hm1 : 1 ≤ m := by omega
  rw [bbPropVar_eq h1 hm1, bbPropVar_eq (lt_trans h1 h12) hm1]
  have : 0 < μ * (1 - μ) / m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have : 0 < 1 - μ := by linarith
    positivity
  exact mul_lt_mul_of_pos_left (bbOverdisp_strictAnti hm h1 h12) this

/-- The concentration is identified by the marginal variance. -/
theorem bbPropVar_injOn (hμ0 : 0 < μ) (hμ1 : μ < 1) (hm : 2 ≤ m) {M1 M2 : ℝ}
    (h1 : 0 < M1) (h2 : 0 < M2) (h : bbPropVar μ M1 m = bbPropVar μ M2 m) : M1 = M2 := by
  rcases lt_trichotomy M1 M2 with hlt | heq | hgt
  · have := bbPropVar_strictAnti hμ0 hμ1 hm h1 hlt
    linarith
  · exact heq
  · have := bbPropVar_strictAnti hμ0 hμ1 hm h2 hgt
    linarith

theorem bbMoM_pos {s2 : ℝ}
    (hlo : μ * (1 - μ) / m < s2) (hhi : s2 < μ * (1 - μ)) : 0 < bbMoM μ m s2 := by
  unfold bbMoM
  exact div_pos (by linarith) (by linarith)

/-- **Exact method-of-moments recovery** of the concentration. -/
theorem bbPropVar_bbMoM (hm : 1 ≤ m) {s2 : ℝ}
    (hlo : μ * (1 - μ) / m < s2) (hhi : s2 < μ * (1 - μ)) :
    bbPropVar μ (bbMoM μ m s2) m = s2 := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (m : ℝ) ≠ 0 := by positivity
  set c := μ * (1 - μ) with hc
  have hd : 0 < s2 - c / m := by linarith
  have hMpos := bbMoM_pos hlo hhi
  set Mh := bbMoM μ m s2 with hMh
  have hM : Mh * (s2 - c / m) = c - s2 := by
    rw [hMh]; unfold bbMoM
    exact div_mul_cancel₀ _ hd.ne'
  have hM' : (m : ℝ) * Mh * s2 - Mh * c = m * c - m * s2 := by
    have : (m : ℝ) * (Mh * (s2 - c / m)) = m * (c - s2) := by rw [hM]
    have e : (m : ℝ) * (Mh * (s2 - c / m)) = m * Mh * s2 - Mh * c := by
      field_simp
    linarith
  unfold bbPropVar
  rw [← hc]
  have h2 : (m : ℝ) * (Mh + 1) ≠ 0 := by positivity
  rw [div_eq_iff h2]
  linarith

end BB

/-! ## SURE for linear shrinkage -/

/-- Stein's unbiased risk estimate of `(1 - b) X` when `X ~ N(θ, σ2 I_p)`, `S = ‖X‖²`. -/
def sureLinear (p : ℕ) (σ2 S b : ℝ) : ℝ := p * σ2 - 2 * p * σ2 * b + b ^ 2 * S

/-- The SURE-optimal shrinkage `p σ2 / S`. -/
def bStar (p : ℕ) (σ2 S : ℝ) : ℝ := p * σ2 / S

/-- SURE-estimated risk of James-Stein, `p σ2 - (p - 2)² σ2² / S`. -/
def sureJS (p : ℕ) (σ2 S : ℝ) : ℝ := p * σ2 - ((p : ℝ) - 2) ^ 2 * σ2 ^ 2 / S

section Sure

variable {p : ℕ} {σ2 S b : ℝ}

/-- Exact unbiasedness: plugging in `E[S] = p σ2 + ‖θ‖²` gives the true risk of `(1 - b) X`. -/
theorem sureLinear_unbiased (θNormSq : ℝ) :
    sureLinear p σ2 (p * σ2 + θNormSq) b = p * σ2 * (1 - b) ^ 2 + b ^ 2 * θNormSq := by
  unfold sureLinear; ring

/-- `SURE` is affine in `S`, so its expectation over any finite law of `S` is `SURE (E S)`. -/
theorem sureLinear_expect {n : ℕ} {q : Fin n → ℝ} (hq : IsProbVec q) (Sv : Fin n → ℝ) :
    ∑ i, q i * sureLinear p σ2 (Sv i) b = sureLinear p σ2 (∑ i, q i * Sv i) b := by
  have e : ∀ i, q i * sureLinear p σ2 (Sv i) b =
      (p * σ2 - 2 * p * σ2 * b) * q i + b ^ 2 * (q i * Sv i) := fun i => by
    unfold sureLinear; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, hq.sum_eq_one]
  unfold sureLinear
  ring

theorem sureLinear_unbiased_expect {n : ℕ} {q : Fin n → ℝ} (hq : IsProbVec q) (Sv : Fin n → ℝ)
    (θNormSq : ℝ) (hE : ∑ i, q i * Sv i = p * σ2 + θNormSq) :
    ∑ i, q i * sureLinear p σ2 (Sv i) b = p * σ2 * (1 - b) ^ 2 + b ^ 2 * θNormSq := by
  rw [sureLinear_expect hq, hE, sureLinear_unbiased]

theorem sureLinear_zero (p : ℕ) (σ2 S : ℝ) : sureLinear p σ2 S 0 = p * σ2 := by
  unfold sureLinear; ring

/-- **Exact excess identity** around the SURE minimizer. -/
theorem sureLinear_excess (hS : S ≠ 0) :
    sureLinear p σ2 S b = sureLinear p σ2 S (bStar p σ2 S) + S * (b - bStar p σ2 S) ^ 2 := by
  unfold sureLinear bStar
  field_simp
  ring

theorem sureLinear_bStar (hS : S ≠ 0) :
    sureLinear p σ2 S (bStar p σ2 S) = p * σ2 * (1 - p * σ2 / S) := by
  unfold sureLinear bStar
  field_simp
  ring

theorem sureLinear_bStar_le (hS : 0 < S) (b : ℝ) :
    sureLinear p σ2 S (bStar p σ2 S) ≤ sureLinear p σ2 S b := by
  rw [sureLinear_excess (b := b) hS.ne']
  have : 0 ≤ S * (b - bStar p σ2 S) ^ 2 := by positivity
  linarith

theorem sureLinear_eq_iff (hS : 0 < S) :
    sureLinear p σ2 S b = sureLinear p σ2 S (bStar p σ2 S) ↔ b = bStar p σ2 S := by
  constructor
  · intro h
    rw [sureLinear_excess (b := b) hS.ne'] at h
    have h2 : S * (b - bStar p σ2 S) ^ 2 = 0 := by linarith
    have h3 : (b - bStar p σ2 S) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · exact absurd h4 hS.ne'
      · exact h4
    exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h3)
  · intro h; rw [h]

theorem sureLinear_bStar_lt (hS : 0 < S) (hb : b ≠ bStar p σ2 S) :
    sureLinear p σ2 S (bStar p σ2 S) < sureLinear p σ2 S b :=
  lt_of_le_of_ne (sureLinear_bStar_le hS b) fun h => hb ((sureLinear_eq_iff hS).1 h.symm)

theorem bStar_unique_minimizer (hS : 0 < S) (h : ∀ c, sureLinear p σ2 S b ≤ sureLinear p σ2 S c) :
    b = bStar p σ2 S :=
  (sureLinear_eq_iff hS).1 (le_antisymm (h _) (sureLinear_bStar_le hS b))

/-- The SURE minimum is strictly below the MLE's SURE `p σ2`. -/
theorem sureLinear_bStar_lt_mle (hp : 0 < p) (hσ : 0 < σ2) (hS : 0 < S) :
    sureLinear p σ2 S (bStar p σ2 S) < sureLinear p σ2 S 0 := by
  rw [sureLinear_bStar hS.ne', sureLinear_zero]
  have : (0 : ℝ) < p := by exact_mod_cast hp
  have : 0 < p * σ2 / S := by positivity
  have hpσ : 0 < (p : ℝ) * σ2 := by positivity
  nlinarith [mul_pos hpσ this]

theorem sureLinear_savings (hS : 0 < S) :
    sureLinear p σ2 S 0 - sureLinear p σ2 S (bStar p σ2 S) = (p * σ2) ^ 2 / S := by
  rw [sureLinear_bStar hS.ne', sureLinear_zero]
  field_simp
  ring

theorem bStar_lt_one_iff (hS : 0 < S) : bStar p σ2 S < 1 ↔ p * σ2 < S := by
  unfold bStar
  rw [div_lt_one hS]

theorem sureLinear_bStar_le_sureJS (hp : 1 ≤ p) (hS : 0 < S) :
    sureLinear p σ2 S (bStar p σ2 S) ≤ sureJS p σ2 S := by
  rw [sureLinear_bStar hS.ne']
  unfold sureJS
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h : ((p : ℝ) - 2) ^ 2 * σ2 ^ 2 / S ≤ (p * σ2) ^ 2 / S :=
    div_le_div_of_nonneg_right
      (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ 4 * p - 4 by linarith) (sq_nonneg σ2)]) hS.le
  have e : (p : ℝ) * σ2 * (1 - p * σ2 / S) = p * σ2 - (p * σ2) ^ 2 / S := by
    field_simp
  rw [e]
  linarith

theorem sureJS_lt_mle (hp : 3 ≤ p) (hσ : 0 < σ2) (hS : 0 < S) : sureJS p σ2 S < p * σ2 := by
  unfold sureJS
  have : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have : 0 < ((p : ℝ) - 2) ^ 2 * σ2 ^ 2 / S := by
    have : 0 < (p : ℝ) - 2 := by linarith
    have := pow_pos hσ 2
    positivity
  linarith

end Sure

/-! ## Concrete verified examples -/

section Examples

/-- Normal-Normal `σ = τ = 1`, `μ0 = 0`: shrinkage factor `1/2`. -/
theorem ex_nn_shrink : nnShrink 1 1 = 1 / 2 := by
  unfold nnShrink; norm_num

theorem ex_nn_postMean : nnPostMean 0 1 1 4 = 2 := by
  unfold nnPostMean nnShrink; norm_num

/-- Tweedie recovers the same value `θ̂(4) = 2` from the Gaussian marginal `N(0, 2)`. -/
theorem ex_nn_tweedie :
    4 + (1 : ℝ) ^ 2 * (deriv (normalPdf 0 (Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2))) 4 /
      normalPdf 0 (Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2)) 4) = 2 := by
  rw [nn_tweedie (σ := 1) (τ := 1) one_pos one_pos 0 4]
  exact ex_nn_postMean

theorem ex_nn_postVar : nnPostVar 1 1 = 1 / 2 := by
  unfold nnPostVar nnShrink; norm_num

theorem ex_nn_bayesRisk : nnBayesRisk 1 1 = 1 / 2 := by
  unfold nnBayesRisk nnShrink; norm_num

theorem ex_em_risk_at_B : emBayesRisk 1 1 (1 / 2) = 1 / 2 := by
  unfold emBayesRisk; norm_num

theorem ex_em_rsl_quarter : emRSL 1 1 (1 / 4) = 1 / 4 := by
  rw [emRSL_eq_sq one_ne_zero one_ne_zero, ex_nn_shrink]; norm_num

theorem ex_em_rsl_direct : emRSL 1 1 (1 / 4) = 1 / 4 := by
  unfold emRSL emBayesRisk nnShrink; norm_num

/-- James-Stein RSL at `p = 10` is `1/5`. -/
theorem ex_js_rsl : jsRSL 10 1 1 (10 * (1 ^ 2 + 1 ^ 2)) (1 / (((10 : ℕ) - 2) * (1 ^ 2 + 1 ^ 2))) =
    1 / 5 := by
  have h := jsRSL_eq (σ := 1) (τ := 1) one_ne_zero one_ne_zero (p := 10) (by norm_num)
    (eS := 10 * (1 ^ 2 + 1 ^ 2)) (eInvS := 1 / (((10 : ℕ) - 2) * (1 ^ 2 + 1 ^ 2)))
    (by norm_num) rfl
  rw [h]; norm_num

/-- Two-component mixture `(1/2) N(0, 1) + (1/2) N(2, 1)`. -/
def exW : Fin 2 → ℝ := ![1 / 2, 1 / 2]

def exθ : Fin 2 → ℝ := ![0, 2]

theorem exW_prob : IsProbVec exW :=
  ⟨fun k => by fin_cases k <;> simp [exW], by simp [exW, Fin.sum_univ_two]; norm_num⟩

theorem ex_normalPdf_eq : normalPdf 0 1 1 = normalPdf 2 1 1 := by
  unfold normalPdf; norm_num

theorem ex_mix_pdf : normMixPdf 1 exW exθ 1 = normalPdf 0 1 1 := by
  unfold normMixPdf
  rw [Fin.sum_univ_two]
  simp only [exW, exθ, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← ex_normalPdf_eq]
  ring

theorem ex_mix_postW (k : Fin 2) : normMixPostW 1 exW exθ 1 k = 1 / 2 := by
  have hp := (normalPdf_pos (μ := 0) (x := 1) (s := 1) one_ne_zero).ne'
  unfold normMixPostW
  rw [ex_mix_pdf]
  fin_cases k
  · show (1 / 2 : ℝ) * normalPdf 0 1 1 / normalPdf 0 1 1 = 1 / 2
    field_simp
  · show (1 / 2 : ℝ) * normalPdf 2 1 1 / normalPdf 0 1 1 = 1 / 2
    rw [← ex_normalPdf_eq]
    field_simp

/-- Exact Tweedie posterior mean `1` at `x = 1`. -/
theorem ex_mix_postMean : normMixPostMean 1 exW exθ 1 = 1 := by
  unfold normMixPostMean
  rw [Fin.sum_univ_two, ex_mix_postW, ex_mix_postW]
  simp [exθ]

/-- Exact Tweedie posterior variance `1` at `x = 1`. -/
theorem ex_mix_postVar : normMixPostVar 1 exW exθ 1 = 1 := by
  unfold normMixPostVar
  rw [ex_mix_postMean, Fin.sum_univ_two, ex_mix_postW, ex_mix_postW]
  simp [exθ]
  norm_num

theorem ex_mix_tweedie_first :
    1 + (1 : ℝ) ^ 2 * (normMixPdfDeriv 1 exW exθ 1 / normMixPdf 1 exW exθ 1) = 1 := by
  rw [← tweedie_first exW_prob one_ne_zero 1]
  exact ex_mix_postMean

theorem ex_mix_logDeriv2 : logMixDeriv2 1 exW exθ 1 = 0 := by
  rw [logMixDeriv2_eq exW_prob one_ne_zero, ex_mix_postVar]
  norm_num

theorem ex_mix_tweedie_second :
    normMixPostVar 1 exW exθ 1 = 1 ^ 2 * (1 + 1 ^ 2 * logMixDeriv2 1 exW exθ 1) := by
  exact tweedie_second exW_prob one_ne_zero 1

/-- Gamma-Poisson `(α, β) = (2, 1)`: the Robbins ratio at `x = 3` is `5/2`. -/
theorem ex_gp_robbins : ((3 + 1 : ℕ) : ℝ) * nbPmf 2 1 (3 + 1) / nbPmf 2 1 3 = 5 / 2 := by
  rw [nbPmf_ratio (by norm_num) (by norm_num)]
  norm_num

theorem ex_gp_postMean : gpPostMean 2 1 3 = 5 / 2 := by
  unfold gpPostMean; norm_num

theorem ex_nb_pmf_three : nbPmf 2 1 3 = 1 / 8 := by
  unfold nbPmf
  rw [Real.rpow_two]
  norm_num [Finset.prod_range_succ, Nat.factorial]

/-- Beta-Binomial `(μ, M, m) = (1/2, 3, 9)`: overdispersion factor `3`. -/
theorem ex_bb_overdisp : bbOverdisp 3 9 = 3 := by
  unfold bbOverdisp; norm_num

theorem ex_bb_propVar : bbPropVar (1 / 2) 3 9 = 1 / 12 := by
  unfold bbPropVar; norm_num

theorem ex_bb_shrink : bbShrink 3 9 = 1 / 4 := by
  unfold bbShrink; norm_num

/-- Exact method-of-moments recovery of `M = 3` from the variance `1/12`. -/
theorem ex_bb_mom : bbMoM (1 / 2) 9 (1 / 12) = 3 := by
  unfold bbMoM; norm_num

theorem ex_bb_mom_recovers : bbPropVar (1 / 2) (bbMoM (1 / 2) 9 (1 / 12)) 9 = 1 / 12 :=
  bbPropVar_bbMoM (μ := 1 / 2) (m := 9) (s2 := 1 / 12) (by norm_num) (by norm_num) (by norm_num)

/-- SURE at `(p, σ2, S) = (4, 1, 16)`: minimizer `1/4`, minimum `3`. -/
theorem ex_sure_bStar : bStar 4 1 16 = 1 / 4 := by
  unfold bStar; norm_num

theorem ex_sure_min : sureLinear 4 1 16 (1 / 4) = 3 := by
  unfold sureLinear; norm_num

theorem ex_sure_min_eq : sureLinear 4 1 16 (bStar 4 1 16) = 3 := by
  rw [ex_sure_bStar]; exact ex_sure_min

end Examples

end

end StatKit.EmpiricalBayes
