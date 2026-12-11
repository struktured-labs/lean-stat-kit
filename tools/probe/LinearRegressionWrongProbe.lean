/- NEGATIVE PROBE (must FAIL to compile): wrong regression claims.
   True: for (0,1), (1,2), (2,2) the OLS fit is (7/6, 1/2) with R² = 3/4; Gauss–Markov says
   A Aᵀ ≼ C Cᵀ for every linear unbiased C; ridge shrinks: ‖β̂_lam‖² ≤ ‖β̂_OLS‖².
   Each claim below is intentionally false. -/
import StatKit.LinearRegression
open Matrix StatKit.LinearRegression

/-- Wrong slope `1/3`. -/
theorem wrong_slope : exXᵀ *ᵥ (exX *ᵥ ![7 / 6, 1 / 3]) = exXᵀ *ᵥ exY := by
  ext i; fin_cases i <;>
    simp [exX, exY, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num

/-- Wrong intercept `1`. -/
theorem wrong_intercept : exXᵀ *ᵥ (exX *ᵥ ![1, 1 / 2]) = exXᵀ *ᵥ exY := by
  ext i; fin_cases i <;>
    simp [exX, exY, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num

/-- Wrong Gauss–Markov direction: `v ⬝ᵥ C Cᵀ v ≤ v ⬝ᵥ A Aᵀ v`. -/
theorem wrong_gauss_markov {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (Xᵀ * X).det)
    {C : Matrix (Fin p) (Fin n) ℝ} (hC : C * X = 1) (v : Fin p → ℝ) {σ2 : ℝ} (hσ : 0 ≤ σ2) :
    σ2 * (v ⬝ᵥ ((C * Cᵀ) *ᵥ v)) ≤ σ2 * (v ⬝ᵥ ((olsMap X * (olsMap X)ᵀ) *ᵥ v)) :=
  gauss_markov_contrast hX hC v hσ

/-- Wrong ridge shrinkage direction: `‖β̂_OLS‖² ≤ ‖β̂_lam‖²`. -/
theorem wrong_ridge {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ} {lam : ℝ}
    (hlam : 0 < lam) {bh bl : Fin p → ℝ} (hols : Xᵀ *ᵥ (X *ᵥ bh) = Xᵀ *ᵥ y)
    (hridge : (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ bl = Xᵀ *ᵥ y) :
    ∑ j, bh j ^ 2 ≤ ∑ j, bl j ^ 2 :=
  ridge_shrinkage hlam hols hridge

/-- Wrong R² for the example: `1/2` instead of `3/4`. -/
theorem wrong_rsq : rsq exX exY exBeta = 1 / 2 := by
  rw [ex_rsq]; norm_num
