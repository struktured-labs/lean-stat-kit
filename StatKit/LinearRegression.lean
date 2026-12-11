import Mathlib

/-!
# StatKit.LinearRegression: OLS, Gauss–Markov (BLUE) and ridge regression

For a design `X : Matrix (Fin n) (Fin p) ℝ` and response `y : Fin n → ℝ`:

* **OLS**: `rss X y β = ∑ (y i - (X *ᵥ β) i)²`. If `bh` solves the normal equations
  `Xᵀ *ᵥ (X *ᵥ bh) = Xᵀ *ᵥ y` then `rss β = rss bh + ‖X(bh - β)‖²` (`rss_pythag`), so `bh` is a
  global minimiser (`rss_le_of_normal`); conversely every minimiser solves the normal equations
  (`normal_of_isMin`). With `Xᵀ X` invertible the minimiser is unique and equals
  `(Xᵀ X)⁻¹ Xᵀ y` (`ols_closed_form_normal`, `isMin_iff_eq_closed_form`).
* **Gauss–Markov**: `olsMap X = (Xᵀ X)⁻¹ Xᵀ` satisfies `olsMap X * X = 1`; for any linear
  unbiased `C` (`C * X = 1`), `D = C - olsMap X` has `D X = 0`, `D (olsMap X)ᵀ = 0`, hence
  `C Cᵀ = A Aᵀ + D Dᵀ` (`gauss_markov_decomp`) and every contrast variance is dominated
  (`gauss_markov_contrast`). Under centred, uncorrelated, homoscedastic noise (`WhiteNoise`)
  the contrast estimator `v ⬝ᵥ (C *ᵥ y)` is unbiased with variance `σ² v ⬝ᵥ (C Cᵀ v)`
  (`linear_estimator_mean`, `linear_estimator_variance`), so OLS is BLUE
  (`gauss_markov_variance`).
* **Ridge** (`lam > 0`): `Xᵀ X + lam • 1` is positive definite and invertible
  (`ridge_posDef`, `ridge_det_isUnit`) even when `p > n`; exact optimality decomposition
  (`ridgeLoss_decomp`) and shrinkage `‖bhat_lam‖² ≤ ‖bhat_OLS‖²` (`ridge_shrinkage`).
* **ANOVA**: with an intercept in the column space, `SST = SSR + SSE` (`sst_eq_ssr_add_rss`),
  hence `0 ≤ R² ≤ 1`.
* Example: points `(0,1), (1,2), (2,2)`: `bh = (7/6, 1/2)`, `rss = 1/6`, `SST = 2/3`, `R² = 3/4`.
-/

open Matrix Finset MeasureTheory ProbabilityTheory

namespace StatKit.LinearRegression

variable {n p : ℕ}

/-! ## 0. Dot-product helpers -/

theorem sumsq_eq_dot {m : ℕ} (a : Fin m → ℝ) : ∑ i, a i ^ 2 = a ⬝ᵥ a := by
  simp [dotProduct, sq]

theorem dot_self_nonneg {m : ℕ} (a : Fin m → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_self_pos {m : ℕ} {a : Fin m → ℝ} (h : a ≠ 0) : 0 < a ⬝ᵥ a :=
  lt_of_le_of_ne (dot_self_nonneg a) (fun h0 => h (dotProduct_self_eq_zero.1 h0.symm))

theorem dot_add_self {m : ℕ} (a b : Fin m → ℝ) :
    (a + b) ⬝ᵥ (a + b) = a ⬝ᵥ a + 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  simp only [dotProduct_add, add_dotProduct, dotProduct_comm b a]
  ring

theorem dot_sub_self {m : ℕ} (a b : Fin m → ℝ) :
    (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a - 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm b a]
  ring

/-- `v ⬝ᵥ (M * Mᵀ *ᵥ v) = ‖v ᵥ* M‖²`. -/
theorem dot_mul_transpose {k m : ℕ} (M : Matrix (Fin k) (Fin m) ℝ) (v : Fin k → ℝ) :
    v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = (v ᵥ* M) ⬝ᵥ (v ᵥ* M) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-! ## 1. Ordinary least squares -/

/-- Residual sum of squares. -/
def rss (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ i, (y i - (X *ᵥ β) i) ^ 2

theorem rss_eq_dot (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) :
    rss X y β = (y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β) := by
  simp [rss, dotProduct, sq]

theorem rss_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) :
    0 ≤ rss X y β := by
  rw [rss_eq_dot]; exact dot_self_nonneg _

/-- `(y - X b) ⬝ᵥ (X d) = (Xᵀ (y - X b)) ⬝ᵥ d`. -/
theorem resid_dot_eq (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b d : Fin p → ℝ) :
    (y - X *ᵥ b) ⬝ᵥ (X *ᵥ d) = (Xᵀ *ᵥ y - Xᵀ *ᵥ (X *ᵥ b)) ⬝ᵥ d := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_sub]

/-- Residuals of a normal-equation solution are orthogonal to the column space. -/
theorem resid_orth {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {bh : Fin p → ℝ}
    (hne : Xᵀ *ᵥ (X *ᵥ bh) = Xᵀ *ᵥ y) (d : Fin p → ℝ) :
    (y - X *ᵥ bh) ⬝ᵥ (X *ᵥ d) = 0 := by
  rw [resid_dot_eq, hne, sub_self, zero_dotProduct]

/-- Expansion of the RSS along a direction. -/
theorem rss_add (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (b d : Fin p → ℝ) :
    rss X y (b + d) = rss X y b - 2 * ((y - X *ᵥ b) ⬝ᵥ (X *ᵥ d)) + (X *ᵥ d) ⬝ᵥ (X *ᵥ d) := by
  rw [rss_eq_dot, rss_eq_dot, mulVec_add, show y - (X *ᵥ b + X *ᵥ d) = (y - X *ᵥ b) - X *ᵥ d by
    abel, dot_sub_self]

/-- **Pythagorean decomposition** of the RSS at a normal-equation solution. -/
theorem rss_pythag {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {bh : Fin p → ℝ}
    (hne : Xᵀ *ᵥ (X *ᵥ bh) = Xᵀ *ᵥ y) (β : Fin p → ℝ) :
    rss X y β = rss X y bh + ∑ i, (X *ᵥ (bh - β)) i ^ 2 := by
  have h := resid_orth hne (bh - β)
  have e : y - X *ᵥ β = (y - X *ᵥ bh) + X *ᵥ (bh - β) := by rw [mulVec_sub]; abel
  rw [rss_eq_dot, rss_eq_dot, sumsq_eq_dot, e, dot_add_self, h]
  ring

/-- **Global optimality** of normal-equation solutions. -/
theorem rss_le_of_normal {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {bh : Fin p → ℝ}
    (hne : Xᵀ *ᵥ (X *ᵥ bh) = Xᵀ *ᵥ y) (β : Fin p → ℝ) : rss X y bh ≤ rss X y β := by
  rw [rss_pythag hne β, sumsq_eq_dot]
  linarith [dot_self_nonneg (X *ᵥ (bh - β))]

/-- **Converse**: every minimiser of the RSS solves the normal equations. -/
theorem normal_of_isMin {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {bh : Fin p → ℝ}
    (hmin : ∀ β, rss X y bh ≤ rss X y β) : Xᵀ *ᵥ (X *ᵥ bh) = Xᵀ *ᵥ y := by
  set g := Xᵀ *ᵥ y - Xᵀ *ᵥ (X *ᵥ bh) with hg
  set G := g ⬝ᵥ g
  set c := (X *ᵥ g) ⬝ᵥ (X *ᵥ g)
  have hG0 : 0 ≤ G := dot_self_nonneg g
  have hc0 : 0 ≤ c := dot_self_nonneg _
  have key : ∀ t : ℝ, 0 ≤ -2 * t * G + t ^ 2 * c := by
    intro t
    have h := hmin (bh + t • g)
    rw [rss_add, mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul, resid_dot_eq,
      ← hg] at h
    simp only [smul_eq_mul] at h
    nlinarith
  have hG : G = 0 := by
    by_contra hne
    have hGp : 0 < G := lt_of_le_of_ne hG0 (Ne.symm hne)
    have := key (G / (c + 1))
    have hc1 : 0 < c + 1 := by linarith
    have e : -2 * (G / (c + 1)) * G + (G / (c + 1)) ^ 2 * c =
        G ^ 2 / (c + 1) * (-2 + c / (c + 1)) := by field_simp
    rw [e] at this
    have hlt : c / (c + 1) < 2 := by rw [div_lt_iff₀ hc1]; linarith
    have : G ^ 2 / (c + 1) * (-2 + c / (c + 1)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  have : g = 0 := dotProduct_self_eq_zero.1 hG
  rw [hg, sub_eq_zero] at this
  exact this.symm

/-- RSS minimisers are exactly the normal-equation solutions. -/
theorem isMin_iff_normal (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (bh : Fin p → ℝ) :
    (∀ β, rss X y bh ≤ rss X y β) ↔ Xᵀ *ᵥ (X *ᵥ bh) = Xᵀ *ᵥ y :=
  ⟨normal_of_isMin, rss_le_of_normal⟩

/-- The closed-form OLS estimator. -/
noncomputable def olsHat (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- The closed form solves the normal equations when `Xᵀ X` is invertible. -/
theorem ols_closed_form_normal {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (Xᵀ * X).det)
    (y : Fin n → ℝ) : Xᵀ *ᵥ (X *ᵥ olsHat X y) = Xᵀ *ᵥ y := by
  rw [olsHat, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hX, one_mulVec]

/-- Normal-equation solutions are unique when `Xᵀ X` is invertible. -/
theorem eq_closed_form_of_normal {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (Xᵀ * X).det)
    {y : Fin n → ℝ} {β : Fin p → ℝ} (hne : Xᵀ *ᵥ (X *ᵥ β) = Xᵀ *ᵥ y) : β = olsHat X y := by
  rw [olsHat, ← hne, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hX, one_mulVec]

/-- **Closed form and uniqueness**: with `Xᵀ X` invertible, `β` minimises the RSS iff
`β = (Xᵀ X)⁻¹ Xᵀ y`. -/
theorem isMin_iff_eq_closed_form {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (Xᵀ * X).det)
    (y : Fin n → ℝ) (β : Fin p → ℝ) : (∀ β', rss X y β ≤ rss X y β') ↔ β = olsHat X y := by
  constructor
  · intro h; exact eq_closed_form_of_normal hX (normal_of_isMin h)
  · rintro rfl; exact rss_le_of_normal (ols_closed_form_normal hX y)

/-! ## 2. Gauss–Markov -/

/-- The OLS linear map `(Xᵀ X)⁻¹ Xᵀ`. -/
noncomputable def olsMap (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  (Xᵀ * X)⁻¹ * Xᵀ

theorem olsMap_mulVec (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    olsMap X *ᵥ y = olsHat X y := by
  rw [olsMap, olsHat, mulVec_mulVec]

/-- Algebraic unbiasedness: `olsMap X * X = 1`. -/
theorem olsMap_mul_self {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (Xᵀ * X).det) :
    olsMap X * X = 1 := by
  rw [olsMap, Matrix.mul_assoc, nonsing_inv_mul _ hX]

/-- A linear unbiased estimator recovers `β` plus a linear image of the noise. -/
theorem unbiased_apply {X : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    (hC : C * X = 1) (β : Fin p → ℝ) (ε : Fin n → ℝ) : C *ᵥ (X *ᵥ β + ε) = β + C *ᵥ ε := by
  rw [mulVec_add, mulVec_mulVec, hC, one_mulVec]

theorem olsMap_apply {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (Xᵀ * X).det) (β : Fin p → ℝ)
    (ε : Fin n → ℝ) : olsMap X *ᵥ (X *ᵥ β + ε) = β + olsMap X *ᵥ ε :=
  unbiased_apply (olsMap_mul_self hX) β ε

/-- `D = C - olsMap X` annihilates `X`. -/
theorem gm_D_mul_X {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (Xᵀ * X).det)
    {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1) : (C - olsMap X) * X = 0 := by
  rw [Matrix.sub_mul, hC, olsMap_mul_self hX, sub_self]

/-- `D (olsMap X)ᵀ = 0`. -/
theorem gm_D_mul_olsMapT {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (Xᵀ * X).det)
    {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1) : (C - olsMap X) * (olsMap X)ᵀ = 0 := by
  rw [olsMap, transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
  have := gm_D_mul_X hX hC
  rw [olsMap] at this
  rw [this, Matrix.zero_mul]

/-- **Gauss–Markov decomposition**: `C Cᵀ = A Aᵀ + D Dᵀ`. -/
theorem gauss_markov_decomp {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (Xᵀ * X).det)
    {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1) :
    C * Cᵀ = olsMap X * (olsMap X)ᵀ + (C - olsMap X) * (C - olsMap X)ᵀ := by
  have h1 := gm_D_mul_olsMapT hX hC
  have h2 : olsMap X * (C - olsMap X)ᵀ = 0 := by
    rw [← transpose_transpose (olsMap X * (C - olsMap X)ᵀ), transpose_mul, transpose_transpose,
      h1, transpose_zero]
  have hC' : C = olsMap X + (C - olsMap X) := by abel
  conv_lhs => rw [hC', transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2]
  abel

/-- **Gauss–Markov contrast dominance**. -/
theorem gauss_markov_contrast {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (Xᵀ * X).det)
    {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1) (v : Fin p → ℝ) {σ2 : ℝ} (hσ : 0 ≤ σ2) :
    σ2 * (v ⬝ᵥ ((olsMap X * (olsMap X)ᵀ) *ᵥ v)) ≤ σ2 * (v ⬝ᵥ ((C * Cᵀ) *ᵥ v)) := by
  apply mul_le_mul_of_nonneg_left _ hσ
  rw [gauss_markov_decomp hX hC, add_mulVec, dotProduct_add, dot_mul_transpose (C - olsMap X)]
  linarith [dot_self_nonneg (v ᵥ* (C - olsMap X))]

section Noise

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Centred, uncorrelated, homoscedastic noise: `E εᵢ = 0`, `E εᵢ εⱼ = σ² δᵢⱼ`. -/
structure WhiteNoise (μ : Measure Ω) (ε : Fin n → Ω → ℝ) (σ2 : ℝ) : Prop where
  memLp : ∀ i, MemLp (ε i) 2 μ
  mean_zero : ∀ i, ∫ ω, ε i ω ∂μ = 0
  cov : ∀ i j, ∫ ω, ε i ω * ε j ω ∂μ = if i = j then σ2 else 0

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : Fin n → Ω → ℝ} {σ2 : ℝ}

theorem integrable_dot_noise (hε : WhiteNoise μ ε σ2) (w : Fin n → ℝ) :
    Integrable (fun ω => w ⬝ᵥ (fun i => ε i ω)) μ := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun i _ => ((hε.memLp i).integrable one_le_two).const_mul _

theorem integral_dot_noise (hε : WhiteNoise μ ε σ2) (w : Fin n → ℝ) :
    ∫ ω, w ⬝ᵥ (fun i => ε i ω) ∂μ = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ => ((hε.memLp i).integrable one_le_two).const_mul (w i)]
  simp [integral_const_mul, hε.mean_zero]

omit [IsProbabilityMeasure μ] in
theorem integral_sq_dot_noise (hε : WhiteNoise μ ε σ2) (w : Fin n → ℝ) :
    ∫ ω, (w ⬝ᵥ (fun i => ε i ω)) ^ 2 ∂μ = σ2 * (w ⬝ᵥ w) := by
  have hint : ∀ i j, Integrable (fun ω => w i * ε i ω * (w j * ε j ω)) μ := by
    intro i j
    have := (hε.memLp i).integrable_mul (hε.memLp j)
    have e : (fun ω => w i * ε i ω * (w j * ε j ω)) = fun ω => (w i * w j) * (ε i * ε j) ω := by
      funext ω; simp only [Pi.mul_apply]; ring
    rw [e]; exact this.const_mul _
  have e : (fun ω => (w ⬝ᵥ (fun i => ε i ω)) ^ 2) =
      fun ω => ∑ i, ∑ j, w i * ε i ω * (w j * ε j ω) := by
    funext ω; simp only [dotProduct, sq, Finset.sum_mul_sum]
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  have h2 : ∀ i j, ∫ ω, w i * ε i ω * (w j * ε j ω) ∂μ = w i * w j * (if i = j then σ2 else 0) := by
    intro i j
    rw [← hε.cov i j, ← integral_const_mul]
    congr 1; funext ω; ring
  simp_rw [integral_finsetSum _ fun j _ => hint _ j, h2]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Unbiasedness of linear unbiased contrast estimators under centred noise. -/
theorem linear_estimator_mean (hε : WhiteNoise μ ε σ2)
    {X : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1)
    (β v : Fin p → ℝ) :
    ∫ ω, v ⬝ᵥ (C *ᵥ (X *ᵥ β + fun i => ε i ω)) ∂μ = v ⬝ᵥ β := by
  simp_rw [unbiased_apply hC, dotProduct_add, dotProduct_mulVec]
  rw [integral_add (integrable_const _) (integrable_dot_noise hε _), integral_dot_noise hε]
  simp

omit [IsProbabilityMeasure μ] in
/-- Mean-square error (= variance, by unbiasedness) of a linear unbiased contrast estimator. -/
theorem linear_estimator_mse (hε : WhiteNoise μ ε σ2)
    {X : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1)
    (β v : Fin p → ℝ) :
    ∫ ω, (v ⬝ᵥ (C *ᵥ (X *ᵥ β + fun i => ε i ω)) - v ⬝ᵥ β) ^ 2 ∂μ =
      σ2 * (v ⬝ᵥ ((C * Cᵀ) *ᵥ v)) := by
  rw [dot_mul_transpose]
  simp_rw [unbiased_apply hC, dotProduct_add, add_sub_cancel_left, dotProduct_mulVec]
  rw [integral_sq_dot_noise hε]

/-- **Variance of a linear unbiased contrast estimator**: `σ² v ⬝ᵥ (C Cᵀ v)`. -/
theorem linear_estimator_variance (hε : WhiteNoise μ ε σ2)
    {X : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1)
    (β v : Fin p → ℝ) :
    variance (fun ω => v ⬝ᵥ (C *ᵥ (X *ᵥ β + fun i => ε i ω))) μ =
      σ2 * (v ⬝ᵥ ((C * Cᵀ) *ᵥ v)) := by
  have hm : AEMeasurable (fun ω => v ⬝ᵥ (C *ᵥ (X *ᵥ β + fun i => ε i ω))) μ := by
    simp_rw [unbiased_apply hC, dotProduct_add, dotProduct_mulVec]
    exact aemeasurable_const.add (integrable_dot_noise hε _).aemeasurable
  rw [variance_eq_integral hm, linear_estimator_mean hε hC β v, linear_estimator_mse hε hC β v]

/-- **Gauss–Markov (BLUE)**: OLS has the smallest variance among linear unbiased estimators
of every contrast `v ⬝ᵥ β`. -/
theorem gauss_markov_variance (hε : WhiteNoise μ ε σ2) (hσ : 0 ≤ σ2)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (Xᵀ * X).det) {C : Matrix (Fin p) (Fin n) ℝ}
    (hC : C * X = 1) (β v : Fin p → ℝ) :
    variance (fun ω => v ⬝ᵥ (olsMap X *ᵥ (X *ᵥ β + fun i => ε i ω))) μ ≤
      variance (fun ω => v ⬝ᵥ (C *ᵥ (X *ᵥ β + fun i => ε i ω))) μ := by
  rw [linear_estimator_variance hε (olsMap_mul_self hX), linear_estimator_variance hε hC]
  exact gauss_markov_contrast hX hC v hσ

end Noise

/-! ## 3. Ridge regression -/

/-- Ridge objective `rss + lam ‖β‖²`. -/
def ridgeLoss (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ) (β : Fin p → ℝ) : ℝ :=
  rss X y β + lam * ∑ j, β j ^ 2

theorem ridge_quad (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (v : Fin p → ℝ) :
    v ⬝ᵥ ((Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ v) =
      (X *ᵥ v) ⬝ᵥ (X *ᵥ v) + lam * (v ⬝ᵥ v) := by
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- **Ridge positive definiteness**: `Xᵀ X + lam • 1` is strictly positive definite. -/
theorem ridge_posDef (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam)
    {v : Fin p → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ ((Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ v) := by
  rw [ridge_quad]
  have := dot_self_pos hv
  have := dot_self_nonneg (X *ᵥ v)
  positivity

/-- **Ridge invertibility**: `Xᵀ X + lam • 1` is always invertible for `lam > 0`. -/
theorem ridge_det_isUnit (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 h0
  have := ridge_posDef X hlam hv
  rw [hMv, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- The ridge estimator. -/
noncomputable def ridgeHat (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ) :
    Fin p → ℝ :=
  (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ (Xᵀ *ᵥ y)

theorem ridgeHat_normal (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ ridgeHat X y lam = Xᵀ *ᵥ y := by
  rw [ridgeHat, mulVec_mulVec, mul_nonsing_inv _ (ridge_det_isUnit X hlam), one_mulVec]

theorem ridge_resid_dot {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {lam : ℝ}
    {b : Fin p → ℝ} (hne : (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ b = Xᵀ *ᵥ y)
    (d : Fin p → ℝ) : (y - X *ᵥ b) ⬝ᵥ (X *ᵥ d) = lam * (b ⬝ᵥ d) := by
  rw [resid_dot_eq]
  rw [add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at hne
  have : Xᵀ *ᵥ y - Xᵀ *ᵥ (X *ᵥ b) = lam • b := by rw [← hne]; abel
  rw [this, smul_dotProduct, smul_eq_mul]

/-- **Exact ridge optimality decomposition**. -/
theorem ridgeLoss_decomp {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {lam : ℝ}
    {bh : Fin p → ℝ} (hne : (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ bh = Xᵀ *ᵥ y)
    (β : Fin p → ℝ) :
    ridgeLoss X y lam β = ridgeLoss X y lam bh + ∑ i, (X *ᵥ (bh - β)) i ^ 2 +
      lam * ∑ j, (bh j - β j) ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, β = bh - d := ⟨bh - β, by abel⟩
  have h := ridge_resid_dot hne d
  have e1 : y - X *ᵥ (bh - d) = (y - X *ᵥ bh) + X *ᵥ d := by rw [mulVec_sub]; abel
  have e3 : ∑ j, (bh j - (bh - d) j) ^ 2 = d ⬝ᵥ d := by rw [← sumsq_eq_dot]; simp
  have e4 : ∑ j, (bh - d) j ^ 2 = (bh - d) ⬝ᵥ (bh - d) := sumsq_eq_dot _
  unfold ridgeLoss
  rw [e3, e4, sumsq_eq_dot bh, sumsq_eq_dot (X *ᵥ (bh - (bh - d))), sub_sub_cancel, rss_eq_dot,
    rss_eq_dot, e1, dot_add_self, dot_sub_self bh d, h]
  ring

theorem ridgeLoss_le {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {bh : Fin p → ℝ} (hne : (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ bh = Xᵀ *ᵥ y)
    (β : Fin p → ℝ) : ridgeLoss X y lam bh ≤ ridgeLoss X y lam β := by
  rw [ridgeLoss_decomp hne β, sumsq_eq_dot]
  have h1 := dot_self_nonneg (X *ᵥ (bh - β))
  have h2 : 0 ≤ ∑ j, (bh j - β j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith

/-- **Ridge shrinkage**: `‖bhat_lam‖² ≤ ‖bhat_OLS‖²`. -/
theorem ridge_shrinkage {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {bh bl : Fin p → ℝ} (hols : Xᵀ *ᵥ (X *ᵥ bh) = Xᵀ *ᵥ y)
    (hridge : (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ bl = Xᵀ *ᵥ y) :
    ∑ j, bl j ^ 2 ≤ ∑ j, bh j ^ 2 := by
  have h1 := ridgeLoss_le hlam.le hridge bh
  have h2 := rss_le_of_normal hols bl
  unfold ridgeLoss at h1
  have : lam * ∑ j, bl j ^ 2 ≤ lam * ∑ j, bh j ^ 2 := by linarith
  exact le_of_mul_le_mul_left this hlam

/-! ## 4. SST = SSR + SSE -/

/-- Sample mean of the response. -/
noncomputable def ybar (y : Fin n → ℝ) : ℝ := (∑ i, y i) / n

/-- Total sum of squares. -/
noncomputable def sst (y : Fin n → ℝ) : ℝ := ∑ i, (y i - ybar y) ^ 2

/-- Regression (explained) sum of squares. -/
noncomputable def ssr (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ i, ((X *ᵥ β) i - ybar y) ^ 2

/-- Coefficient of determination. -/
noncomputable def rsq (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) : ℝ :=
  ssr X y β / sst y

/-- **ANOVA decomposition** `SST = SSR + SSE` with an intercept in the column space. -/
theorem sst_eq_ssr_add_rss {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {bh : Fin p → ℝ}
    (hne : Xᵀ *ᵥ (X *ᵥ bh) = Xᵀ *ᵥ y) {c : Fin p → ℝ} (hc : X *ᵥ c = fun _ => 1) :
    sst y = ssr X y bh + rss X y bh := by
  have h := resid_orth hne (bh - ybar y • c)
  have hfit : X *ᵥ (bh - ybar y • c) = fun i => (X *ᵥ bh) i - ybar y := by
    rw [mulVec_sub, mulVec_smul, hc]; funext i; simp
  have e : (fun i => y i - ybar y) = (y - X *ᵥ bh) + X *ᵥ (bh - ybar y • c) := by
    rw [hfit]; funext i; simp
  have e1 : sst y = (fun i => y i - ybar y) ⬝ᵥ (fun i => y i - ybar y) := by
    rw [sst, ← sumsq_eq_dot]
  have e2 : ssr X y bh = (X *ᵥ (bh - ybar y • c)) ⬝ᵥ (X *ᵥ (bh - ybar y • c)) := by
    rw [ssr, ← sumsq_eq_dot, hfit]
  rw [e1, e2, rss_eq_dot, e, dot_add_self, h]
  ring

theorem rsq_nonneg (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) :
    0 ≤ rsq X y β :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem rsq_le_one {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {bh : Fin p → ℝ}
    (hne : Xᵀ *ᵥ (X *ᵥ bh) = Xᵀ *ᵥ y) {c : Fin p → ℝ} (hc : X *ᵥ c = fun _ => 1) :
    rsq X y bh ≤ 1 := by
  unfold rsq
  have h := sst_eq_ssr_add_rss hne hc
  exact div_le_one_of_le₀ (by linarith [rss_nonneg X y bh])
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem rsq_eq_one_sub {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {bh : Fin p → ℝ}
    (hne : Xᵀ *ᵥ (X *ᵥ bh) = Xᵀ *ᵥ y) {c : Fin p → ℝ} (hc : X *ᵥ c = fun _ => 1)
    (hpos : 0 < sst y) : rsq X y bh = 1 - rss X y bh / sst y := by
  unfold rsq
  have h := sst_eq_ssr_add_rss hne hc
  field_simp
  linarith

/-! ## 5. Example: `(0,1), (1,2), (2,2)` with intercept and slope -/

/-- Design matrix with an intercept column. -/
def exX : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 1, 2]

/-- Responses. -/
def exY : Fin 3 → ℝ := ![1, 2, 2]

/-- The OLS fit `(7/6, 1/2)`. -/
noncomputable def exBeta : Fin 2 → ℝ := ![7 / 6, 1 / 2]

theorem ex_normal : exXᵀ *ᵥ (exX *ᵥ exBeta) = exXᵀ *ᵥ exY := by
  ext i; fin_cases i <;>
    simp [exX, exY, exBeta, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num

theorem ex_det : IsUnit (exXᵀ * exX).det := by
  rw [isUnit_iff_ne_zero, det_fin_two]
  simp [exX, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

theorem ex_closed_form : olsHat exX exY = exBeta :=
  (eq_closed_form_of_normal ex_det ex_normal).symm

theorem ex_isMin_iff (β : Fin 2 → ℝ) : (∀ β', rss exX exY β ≤ rss exX exY β') ↔ β = exBeta := by
  rw [isMin_iff_eq_closed_form ex_det, ex_closed_form]

theorem ex_rss : rss exX exY exBeta = 1 / 6 := by
  simp [rss, exX, exY, exBeta, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  norm_num

theorem ex_intercept : exX *ᵥ ![1, 0] = fun _ => 1 := by
  funext i; fin_cases i <;> simp [exX, mulVec, dotProduct, Fin.sum_univ_two]

theorem ex_ybar : ybar exY = 5 / 3 := by
  simp [ybar, exY, Fin.sum_univ_three]; norm_num

theorem ex_sst : sst exY = 2 / 3 := by
  rw [sst, ex_ybar]; simp [exY, Fin.sum_univ_three]; norm_num

theorem ex_ssr : ssr exX exY exBeta = 1 / 2 := by
  rw [ssr, ex_ybar]
  simp [exX, exBeta, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  norm_num

theorem ex_rsq : rsq exX exY exBeta = 3 / 4 := by
  rw [rsq, ex_ssr, ex_sst]; norm_num

theorem ex_anova : sst exY = ssr exX exY exBeta + rss exX exY exBeta :=
  sst_eq_ssr_add_rss ex_normal ex_intercept

end StatKit.LinearRegression
