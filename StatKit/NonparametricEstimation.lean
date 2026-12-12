import Mathlib

/-!
# StatKit.NonparametricEstimation: kernels, AMISE bandwidths, histograms, KDE, local regression

Everything here is exact real arithmetic (no approximation, no probability measure needed).

* Kernels on `ℝ`: boxcar, triangular, Epanechnikov, quartic (biweight): nonnegativity, symmetry,
  compact support, boundedness by `K 0`, continuity, and the exact integrals on `[-1, 1]` (mass,
  zero first moment, second moment `μ₂`, roughness `R`). The AMISE efficiency constant `R² μ₂`
  (equivalently `(R^4 μ₂²)^{1/2}`) is computed exactly and Epanechnikov is strictly best of the four.
* AMISE bandwidth selection `A h^p + B/(n h)` for `p = 2` (histogram) and `p = 4` (second-order KDE):
  exact algebraic excess factorizations, strict uniqueness of the minimizer, exact optimal value, the
  bias/variance ratio at the optimum, `Real.rpow` optimal bandwidths and the exact `n^(-2/3)` /
  `n^(-4/5)` rate identities.
* Finite-sample histogram and KDE: mass one, binomial bin variance, MSE decomposition, shift / scale /
  reflection equivariance, the bound `kde ≤ K 0 / h`, mixture representation, unit mass of one bump.
* Nadaraya-Watson: exact weighted least-squares optimality, convex-combination bounds, equivariances,
  normalized weights (uniform weights minimize the variance factor), finite bias-variance MSE identity.
* Local linear regression: weighted moments, determinant via the Lagrange identity, closed form,
  normal equations, exact quadratic excess, uniqueness, exact reproduction of linear functions, reduction to
  Nadaraya-Watson for symmetric designs, and a concrete boundary example (NW bias `+2`, local linear exact).
-/

namespace StatKit.NonparametricEstimation

open Finset

noncomputable section

/-! ## Compactly supported kernels -/

/-- The boxcar (uniform) kernel `(1/2) 1{|u| ≤ 1}`. -/
def boxcarKernel (u : ℝ) : ℝ := if |u| ≤ 1 then 1 / 2 else 0

/-- The triangular kernel `(1 - |u|)₊`. -/
def triangularKernel (u : ℝ) : ℝ := max 0 (1 - |u|)

/-- The Epanechnikov kernel `(3/4)(1 - u²)₊`. -/
def epanechnikovKernel (u : ℝ) : ℝ := 3 / 4 * max 0 (1 - u ^ 2)

/-- The quartic (biweight) kernel `(15/16)((1 - u²)₊)²`. -/
def quarticKernel (u : ℝ) : ℝ := 15 / 16 * (max 0 (1 - u ^ 2)) ^ 2

theorem one_sub_sq_nonneg_of_abs_le {u : ℝ} (h : |u| ≤ 1) : 0 ≤ 1 - u ^ 2 := by
  have := (sq_le_one_iff_abs_le_one u).mpr h
  linarith

theorem one_sub_sq_neg_of_one_lt {u : ℝ} (h : 1 < |u|) : 1 - u ^ 2 < 0 := by
  have := (one_lt_sq_iff_one_lt_abs u).mpr h
  linarith

theorem boxcar_of_abs_le {u : ℝ} (h : |u| ≤ 1) : boxcarKernel u = 1 / 2 := by
  simp [boxcarKernel, h]

theorem triangular_of_abs_le {u : ℝ} (h : |u| ≤ 1) : triangularKernel u = 1 - |u| := by
  unfold triangularKernel; exact max_eq_right (by linarith)

theorem epanechnikov_of_abs_le {u : ℝ} (h : |u| ≤ 1) :
    epanechnikovKernel u = 3 / 4 * (1 - u ^ 2) := by
  unfold epanechnikovKernel; rw [max_eq_right (one_sub_sq_nonneg_of_abs_le h)]

theorem quartic_of_abs_le {u : ℝ} (h : |u| ≤ 1) :
    quarticKernel u = 15 / 16 * (1 - u ^ 2) ^ 2 := by
  unfold quarticKernel; rw [max_eq_right (one_sub_sq_nonneg_of_abs_le h)]

/-! ### Nonnegativity -/

theorem boxcar_nonneg (u : ℝ) : 0 ≤ boxcarKernel u := by
  unfold boxcarKernel; split_ifs <;> norm_num

theorem triangular_nonneg (u : ℝ) : 0 ≤ triangularKernel u := le_max_left _ _

theorem epanechnikov_nonneg (u : ℝ) : 0 ≤ epanechnikovKernel u :=
  mul_nonneg (by norm_num) (le_max_left _ _)

theorem quartic_nonneg (u : ℝ) : 0 ≤ quarticKernel u :=
  mul_nonneg (by norm_num) (pow_two_nonneg _)

/-! ### Symmetry -/

theorem boxcar_neg (u : ℝ) : boxcarKernel (-u) = boxcarKernel u := by simp [boxcarKernel]

theorem triangular_neg (u : ℝ) : triangularKernel (-u) = triangularKernel u := by
  simp [triangularKernel]

theorem epanechnikov_neg (u : ℝ) : epanechnikovKernel (-u) = epanechnikovKernel u := by
  simp [epanechnikovKernel]

theorem quartic_neg (u : ℝ) : quarticKernel (-u) = quarticKernel u := by simp [quarticKernel]

/-! ### Compact support -/

theorem boxcar_support {u : ℝ} (h : 1 < |u|) : boxcarKernel u = 0 := by
  simp [boxcarKernel, not_le.mpr h]

theorem triangular_support {u : ℝ} (h : 1 < |u|) : triangularKernel u = 0 := by
  unfold triangularKernel; exact max_eq_left (by linarith)

theorem epanechnikov_support {u : ℝ} (h : 1 < |u|) : epanechnikovKernel u = 0 := by
  unfold epanechnikovKernel; rw [max_eq_left (one_sub_sq_neg_of_one_lt h).le]; norm_num

theorem quartic_support {u : ℝ} (h : 1 < |u|) : quarticKernel u = 0 := by
  unfold quarticKernel; rw [max_eq_left (one_sub_sq_neg_of_one_lt h).le]; norm_num

/-! ### Peak at the origin -/

theorem boxcar_zero : boxcarKernel 0 = 1 / 2 := by simp [boxcarKernel]
theorem triangular_zero : triangularKernel 0 = 1 := by simp [triangularKernel]
theorem epanechnikov_zero : epanechnikovKernel 0 = 3 / 4 := by simp [epanechnikovKernel]
theorem quartic_zero : quarticKernel 0 = 15 / 16 := by simp [quarticKernel]

theorem boxcar_le_zero (u : ℝ) : boxcarKernel u ≤ boxcarKernel 0 := by
  rw [boxcar_zero]; unfold boxcarKernel; split_ifs <;> norm_num

theorem triangular_le_zero (u : ℝ) : triangularKernel u ≤ triangularKernel 0 := by
  rw [triangular_zero]
  exact max_le (by norm_num) (by linarith [abs_nonneg u])

theorem epanechnikov_le_zero (u : ℝ) : epanechnikovKernel u ≤ epanechnikovKernel 0 := by
  rw [epanechnikov_zero]; unfold epanechnikovKernel
  have : max 0 (1 - u ^ 2) ≤ 1 := max_le (by norm_num) (by nlinarith [sq_nonneg u])
  linarith

theorem quartic_le_zero (u : ℝ) : quarticKernel u ≤ quarticKernel 0 := by
  rw [quartic_zero]; unfold quarticKernel
  have h : max 0 (1 - u ^ 2) ≤ 1 := max_le (by norm_num) (by nlinarith [sq_nonneg u])
  have := pow_le_one₀ (le_max_left (0 : ℝ) (1 - u ^ 2)) h (n := 2)
  linarith

/-! ### Continuity -/

theorem triangular_continuous : Continuous triangularKernel := by
  unfold triangularKernel; fun_prop

theorem epanechnikov_continuous : Continuous epanechnikovKernel := by
  unfold epanechnikovKernel; fun_prop

theorem quartic_continuous : Continuous quarticKernel := by
  unfold quarticKernel; fun_prop

/-! ### Exact integrals on `[-1, 1]` -/

/-- Mass `∫_{-1}^{1} K`. -/
def kerMass (K : ℝ → ℝ) : ℝ := ∫ u in (-1 : ℝ)..1, K u

/-- First moment `∫_{-1}^{1} u K(u)`. -/
def kerMom1 (K : ℝ → ℝ) : ℝ := ∫ u in (-1 : ℝ)..1, u * K u

/-- Second moment `μ₂(K) = ∫_{-1}^{1} u² K(u)`. -/
def kerMu2 (K : ℝ → ℝ) : ℝ := ∫ u in (-1 : ℝ)..1, u ^ 2 * K u

/-- Roughness `R(K) = ∫_{-1}^{1} K(u)²`. -/
def kerRough (K : ℝ → ℝ) : ℝ := ∫ u in (-1 : ℝ)..1, (K u) ^ 2

/-- The AMISE efficiency factor `R(K)² μ₂(K)` (the optimal AMISE is proportional to its
`2/5`-th power; smaller is better). -/
def kerEff (K : ℝ → ℝ) : ℝ := kerRough K ^ 2 * kerMu2 K

/-- The full AMISE constant `R(K)⁴ μ₂(K)²` `= kerEff K ^ 2`. -/
def kerAmise (K : ℝ → ℝ) : ℝ := kerRough K ^ 4 * kerMu2 K ^ 2

theorem kerAmise_eq (K : ℝ → ℝ) : kerAmise K = kerEff K ^ 2 := by
  unfold kerAmise kerEff; ring

theorem integral_congr_of_abs_le {f g : ℝ → ℝ} (h : ∀ u : ℝ, |u| ≤ 1 → f u = g u) :
    ∫ u in (-1 : ℝ)..1, f u = ∫ u in (-1 : ℝ)..1, g u := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by norm_num)] at hu
  exact h u (abs_le.mpr ⟨hu.1, hu.2⟩)

/-- Odd integrands integrate to zero over `[-1, 1]`. -/
theorem integral_odd_zero {f : ℝ → ℝ} (ho : ∀ u, f (-u) = -f u) :
    ∫ u in (-1 : ℝ)..1, f u = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [ho, intervalIntegral.integral_neg, neg_neg] at h
  linarith

/-- Even polynomial integral. -/
theorem integral_even_poly (a0 a2 a4 a6 a8 : ℝ) :
    ∫ u in (-1 : ℝ)..1, (a0 + a2 * u ^ 2 + a4 * u ^ 4 + a6 * u ^ 6 + a8 * u ^ 8) =
      2 * a0 + 2 / 3 * a2 + 2 / 5 * a4 + 2 / 7 * a6 + 2 / 9 * a8 := by
  have hF : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
      (fun u : ℝ => a0 * u + a2 * u ^ 3 / 3 + a4 * u ^ 5 / 5 + a6 * u ^ 7 / 7 + a8 * u ^ 9 / 9)
      (a0 + a2 * u ^ 2 + a4 * u ^ 4 + a6 * u ^ 6 + a8 * u ^ 8) u := by
    intro u _
    have h1 := (hasDerivAt_id u).const_mul a0
    have h3 := ((hasDerivAt_pow 3 u).const_mul a2).div_const 3
    have h5 := ((hasDerivAt_pow 5 u).const_mul a4).div_const 5
    have h7 := ((hasDerivAt_pow 7 u).const_mul a6).div_const 7
    have h9 := ((hasDerivAt_pow 9 u).const_mul a8).div_const 9
    convert (((h1.add h3).add h5).add h7).add h9 using 1
    · funext x; simp
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- Polynomial integral on `[0, 1]`. -/
theorem integral_unit_poly (b0 b1 b2 b3 : ℝ) :
    ∫ u in (0 : ℝ)..1, (b0 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3) =
      b0 + b1 / 2 + b2 / 3 + b3 / 4 := by
  have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun u : ℝ => b0 * u + b1 * u ^ 2 / 2 + b2 * u ^ 3 / 3 + b3 * u ^ 4 / 4)
      (b0 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3) u := by
    intro u _
    have h1 := (hasDerivAt_id u).const_mul b0
    have h2 := ((hasDerivAt_pow 2 u).const_mul b1).div_const 2
    have h3 := ((hasDerivAt_pow 3 u).const_mul b2).div_const 3
    have h4 := ((hasDerivAt_pow 4 u).const_mul b3).div_const 4
    convert ((h1.add h2).add h3).add h4 using 1
    · funext x; simp
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- Continuous even integrands: `∫_{-1}^{1} f = 2 ∫_0^1 f`. -/
theorem integral_even_two_mul {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ u, f (-u) = f u) :
    ∫ u in (-1 : ℝ)..1, f u = 2 * ∫ u in (0 : ℝ)..1, f u := by
  have h1 : ∫ u in (-1 : ℝ)..0, f u = ∫ u in (0 : ℝ)..1, f u := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f
    simp only [he, neg_zero] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), h1]
  ring

theorem kerMom1_eq_zero_of_symm {K : ℝ → ℝ} (hK : ∀ u, K (-u) = K u) : kerMom1 K = 0 := by
  unfold kerMom1
  apply integral_odd_zero
  intro u; rw [hK]; ring

/-! #### Boxcar -/

theorem boxcar_mass : kerMass boxcarKernel = 1 := by
  unfold kerMass
  rw [integral_congr_of_abs_le (g := fun u => (1 / 2 : ℝ) + 0 * u ^ 2 + 0 * u ^ 4 + 0 * u ^ 6 + 0 * u ^ 8)
    (fun u hu => by rw [boxcar_of_abs_le hu]; ring), integral_even_poly]
  norm_num

theorem boxcar_mom1 : kerMom1 boxcarKernel = 0 := kerMom1_eq_zero_of_symm boxcar_neg

theorem boxcar_mu2 : kerMu2 boxcarKernel = 1 / 3 := by
  unfold kerMu2
  rw [integral_congr_of_abs_le (g := fun u => (0 : ℝ) + (1 / 2) * u ^ 2 + 0 * u ^ 4 + 0 * u ^ 6 + 0 * u ^ 8)
    (fun u hu => by rw [boxcar_of_abs_le hu]; ring), integral_even_poly]
  norm_num

theorem boxcar_rough : kerRough boxcarKernel = 1 / 2 := by
  unfold kerRough
  rw [integral_congr_of_abs_le (g := fun u => (1 / 4 : ℝ) + 0 * u ^ 2 + 0 * u ^ 4 + 0 * u ^ 6 + 0 * u ^ 8)
    (fun u hu => by rw [boxcar_of_abs_le hu]; ring), integral_even_poly]
  norm_num

/-! #### Epanechnikov -/

theorem epanechnikov_mass : kerMass epanechnikovKernel = 1 := by
  unfold kerMass
  rw [integral_congr_of_abs_le (g := fun u => (3 / 4 : ℝ) + (-3 / 4) * u ^ 2 + 0 * u ^ 4 + 0 * u ^ 6 + 0 * u ^ 8)
    (fun u hu => by rw [epanechnikov_of_abs_le hu]; ring), integral_even_poly]
  norm_num

theorem epanechnikov_mom1 : kerMom1 epanechnikovKernel = 0 :=
  kerMom1_eq_zero_of_symm epanechnikov_neg

theorem epanechnikov_mu2 : kerMu2 epanechnikovKernel = 1 / 5 := by
  unfold kerMu2
  rw [integral_congr_of_abs_le
    (g := fun u => (0 : ℝ) + (3 / 4) * u ^ 2 + (-3 / 4) * u ^ 4 + 0 * u ^ 6 + 0 * u ^ 8)
    (fun u hu => by rw [epanechnikov_of_abs_le hu]; ring), integral_even_poly]
  norm_num

theorem epanechnikov_rough : kerRough epanechnikovKernel = 3 / 5 := by
  unfold kerRough
  rw [integral_congr_of_abs_le
    (g := fun u => (9 / 16 : ℝ) + (-9 / 8) * u ^ 2 + (9 / 16) * u ^ 4 + 0 * u ^ 6 + 0 * u ^ 8)
    (fun u hu => by rw [epanechnikov_of_abs_le hu]; ring), integral_even_poly]
  norm_num

/-! #### Quartic -/

theorem quartic_mass : kerMass quarticKernel = 1 := by
  unfold kerMass
  rw [integral_congr_of_abs_le
    (g := fun u => (15 / 16 : ℝ) + (-15 / 8) * u ^ 2 + (15 / 16) * u ^ 4 + 0 * u ^ 6 + 0 * u ^ 8)
    (fun u hu => by rw [quartic_of_abs_le hu]; ring), integral_even_poly]
  norm_num

theorem quartic_mom1 : kerMom1 quarticKernel = 0 := kerMom1_eq_zero_of_symm quartic_neg

theorem quartic_mu2 : kerMu2 quarticKernel = 1 / 7 := by
  unfold kerMu2
  rw [integral_congr_of_abs_le
    (g := fun u => (0 : ℝ) + (15 / 16) * u ^ 2 + (-15 / 8) * u ^ 4 + (15 / 16) * u ^ 6 + 0 * u ^ 8)
    (fun u hu => by rw [quartic_of_abs_le hu]; ring), integral_even_poly]
  norm_num

theorem quartic_rough : kerRough quarticKernel = 5 / 7 := by
  unfold kerRough
  rw [integral_congr_of_abs_le
    (g := fun u => (225 / 256 : ℝ) + (-225 / 64) * u ^ 2 + (675 / 128) * u ^ 4
      + (-225 / 64) * u ^ 6 + (225 / 256) * u ^ 8)
    (fun u hu => by rw [quartic_of_abs_le hu]; ring), integral_even_poly]
  norm_num

/-! #### Triangular (via evenness and the polynomial integral on `[0, 1]`) -/

theorem triangular_mass : kerMass triangularKernel = 1 := by
  unfold kerMass
  rw [integral_even_two_mul triangular_continuous triangular_neg]
  rw [intervalIntegral.integral_congr (g := fun u => (1 : ℝ) + (-1) * u + 0 * u ^ 2 + 0 * u ^ 3)
    (fun u hu => by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      rw [triangular_of_abs_le (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩), abs_of_nonneg hu.1]; ring),
    integral_unit_poly]
  norm_num


theorem triangular_mom1 : kerMom1 triangularKernel = 0 := kerMom1_eq_zero_of_symm triangular_neg

theorem triangular_mu2 : kerMu2 triangularKernel = 1 / 6 := by
  unfold kerMu2
  have hc : Continuous fun u : ℝ => u ^ 2 * triangularKernel u := by
    have := triangular_continuous; fun_prop
  rw [integral_even_two_mul hc (fun u => by rw [triangular_neg]; ring)]
  rw [intervalIntegral.integral_congr
    (g := fun u => (0 : ℝ) + 0 * u + 1 * u ^ 2 + (-1) * u ^ 3)
    (fun u hu => by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      simp only
      rw [triangular_of_abs_le (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩), abs_of_nonneg hu.1]; ring),
    integral_unit_poly]
  norm_num

theorem triangular_rough : kerRough triangularKernel = 2 / 3 := by
  unfold kerRough
  have hc : Continuous fun u : ℝ => (triangularKernel u) ^ 2 := by
    have := triangular_continuous; fun_prop
  rw [integral_even_two_mul hc (fun u => by rw [triangular_neg])]
  rw [intervalIntegral.integral_congr
    (g := fun u => (1 : ℝ) + (-2) * u + 1 * u ^ 2 + 0 * u ^ 3)
    (fun u hu => by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      simp only
      rw [triangular_of_abs_le (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩), abs_of_nonneg hu.1]; ring),
    integral_unit_poly]
  norm_num

/-! ### Exact efficiency comparison -/

theorem boxcar_eff : kerEff boxcarKernel = 1 / 12 := by
  unfold kerEff; rw [boxcar_rough, boxcar_mu2]; norm_num

theorem triangular_eff : kerEff triangularKernel = 2 / 27 := by
  unfold kerEff; rw [triangular_rough, triangular_mu2]; norm_num

theorem epanechnikov_eff : kerEff epanechnikovKernel = 9 / 125 := by
  unfold kerEff; rw [epanechnikov_rough, epanechnikov_mu2]; norm_num

theorem quartic_eff : kerEff quarticKernel = 25 / 343 := by
  unfold kerEff; rw [quartic_rough, quartic_mu2]; norm_num

theorem epanechnikov_beats_quartic : kerEff epanechnikovKernel < kerEff quarticKernel := by
  rw [epanechnikov_eff, quartic_eff]; norm_num

theorem epanechnikov_beats_triangular : kerEff epanechnikovKernel < kerEff triangularKernel := by
  rw [epanechnikov_eff, triangular_eff]; norm_num

theorem epanechnikov_beats_boxcar : kerEff epanechnikovKernel < kerEff boxcarKernel := by
  rw [epanechnikov_eff, boxcar_eff]; norm_num

/-- Epanechnikov is strictly the best of the four kernels. -/
theorem epanechnikov_best :
    kerEff epanechnikovKernel < kerEff quarticKernel ∧
    kerEff epanechnikovKernel < kerEff triangularKernel ∧
    kerEff epanechnikovKernel < kerEff boxcarKernel :=
  ⟨epanechnikov_beats_quartic, epanechnikov_beats_triangular, epanechnikov_beats_boxcar⟩

/-- The full AMISE constants `R⁴ μ₂²` order the same way. -/
theorem epanechnikov_amise_lt_quartic : kerAmise epanechnikovKernel < kerAmise quarticKernel := by
  rw [kerAmise_eq, kerAmise_eq, epanechnikov_eff, quartic_eff]; norm_num

theorem epanechnikov_amise_value : kerAmise epanechnikovKernel = 81 / 15625 := by
  rw [kerAmise_eq, epanechnikov_eff]; norm_num

/-! ## AMISE bandwidth minimization -/

/-- Histogram AMISE `A h² + B/(n h)`. -/
def amise2 (A B n h : ℝ) : ℝ := A * h ^ 2 + B / (n * h)

/-- Second-order KDE AMISE `A h⁴ + B/(n h)`. -/
def amise4 (A B n h : ℝ) : ℝ := A * h ^ 4 + B / (n * h)

/-- Exact excess of the histogram AMISE over its value at the optimal bandwidth. -/
theorem amise2_excess {A B n h hs : ℝ} (hn : 0 < n) (hh : 0 < h) (hsp : 0 < hs)
    (hB : 2 * A * n * hs ^ 3 = B) :
    amise2 A B n h - amise2 A B n hs = A * (h - hs) ^ 2 * (h + 2 * hs) / h := by
  have hs0 : hs ≠ 0 := hsp.ne'
  subst hB
  unfold amise2
  field_simp
  ring

/-- Exact excess of the second-order KDE AMISE over its value at the optimal bandwidth. -/
theorem amise4_excess {A B n h hs : ℝ} (hn : 0 < n) (hh : 0 < h) (hsp : 0 < hs)
    (hB : 4 * A * n * hs ^ 5 = B) :
    amise4 A B n h - amise4 A B n hs =
      A * (h - hs) ^ 2 * (h ^ 3 + 2 * h ^ 2 * hs + 3 * h * hs ^ 2 + 4 * hs ^ 3) / h := by
  have hs0 : hs ≠ 0 := hsp.ne'
  subst hB
  unfold amise4
  field_simp
  ring

theorem amise2_min {A B n h hs : ℝ} (hA : 0 ≤ A) (hn : 0 < n) (hh : 0 < h) (hsp : 0 < hs)
    (hB : 2 * A * n * hs ^ 3 = B) : amise2 A B n hs ≤ amise2 A B n h := by
  have := amise2_excess hn hh hsp hB
  have h0 : 0 ≤ A * (h - hs) ^ 2 * (h + 2 * hs) / h :=
    div_nonneg (mul_nonneg (mul_nonneg hA (sq_nonneg _)) (by linarith)) hh.le
  linarith

theorem amise4_min {A B n h hs : ℝ} (hA : 0 ≤ A) (hn : 0 < n) (hh : 0 < h) (hsp : 0 < hs)
    (hB : 4 * A * n * hs ^ 5 = B) : amise4 A B n hs ≤ amise4 A B n h := by
  have := amise4_excess hn hh hsp hB
  have h0 : 0 ≤ A * (h - hs) ^ 2 * (h ^ 3 + 2 * h ^ 2 * hs + 3 * h * hs ^ 2 + 4 * hs ^ 3) / h :=
    div_nonneg (mul_nonneg (mul_nonneg hA (sq_nonneg _)) (by positivity)) hh.le
  linarith

/-- Strict uniqueness for the histogram AMISE minimizer. -/
theorem amise2_eq_iff {A B n h hs : ℝ} (hA : 0 < A) (hn : 0 < n) (hh : 0 < h) (hsp : 0 < hs)
    (hB : 2 * A * n * hs ^ 3 = B) : amise2 A B n h = amise2 A B n hs ↔ h = hs := by
  constructor
  · intro he
    have h1 := amise2_excess hn hh hsp hB
    rw [he, sub_self] at h1
    have h2 : A * (h - hs) ^ 2 * (h + 2 * hs) = 0 := by
      rcases div_eq_zero_iff.mp h1.symm with h3 | h3
      · exact h3
      · exact absurd h3 hh.ne'
    have h3 : (h - hs) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h2 with h4 | h4
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd h5 hA.ne'
        · exact h5
      · linarith
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)
  · rintro rfl; rfl

/-- Strict uniqueness for the second-order KDE AMISE minimizer. -/
theorem amise4_eq_iff {A B n h hs : ℝ} (hA : 0 < A) (hn : 0 < n) (hh : 0 < h) (hsp : 0 < hs)
    (hB : 4 * A * n * hs ^ 5 = B) : amise4 A B n h = amise4 A B n hs ↔ h = hs := by
  constructor
  · intro he
    have h1 := amise4_excess hn hh hsp hB
    rw [he, sub_self] at h1
    have h2 : A * (h - hs) ^ 2 * (h ^ 3 + 2 * h ^ 2 * hs + 3 * h * hs ^ 2 + 4 * hs ^ 3) = 0 := by
      rcases div_eq_zero_iff.mp h1.symm with h3 | h3
      · exact h3
      · exact absurd h3 hh.ne'
    have h3 : (h - hs) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h2 with h4 | h4
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd h5 hA.ne'
        · exact h5
      · exfalso
        have : 0 < h ^ 3 + 2 * h ^ 2 * hs + 3 * h * hs ^ 2 + 4 * hs ^ 3 := by positivity
        linarith
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)
  · rintro rfl; rfl

theorem amise2_strict_min {A B n h hs : ℝ} (hA : 0 < A) (hn : 0 < n) (hh : 0 < h) (hsp : 0 < hs)
    (hB : 2 * A * n * hs ^ 3 = B) (hne : h ≠ hs) : amise2 A B n hs < amise2 A B n h :=
  lt_of_le_of_ne (amise2_min hA.le hn hh hsp hB)
    (fun he => hne ((amise2_eq_iff hA hn hh hsp hB).mp he.symm))

theorem amise4_strict_min {A B n h hs : ℝ} (hA : 0 < A) (hn : 0 < n) (hh : 0 < h) (hsp : 0 < hs)
    (hB : 4 * A * n * hs ^ 5 = B) (hne : h ≠ hs) : amise4 A B n hs < amise4 A B n h :=
  lt_of_le_of_ne (amise4_min hA.le hn hh hsp hB)
    (fun he => hne ((amise4_eq_iff hA hn hh hsp hB).mp he.symm))

/-- At the histogram optimum the variance term is twice the squared-bias term. -/
theorem amise2_var_eq {A B n hs : ℝ} (hn : 0 < n) (hsp : 0 < hs)
    (hB : 2 * A * n * hs ^ 3 = B) : B / (n * hs) = 2 * (A * hs ^ 2) := by
  rw [div_eq_iff (by positivity), ← hB]; ring

/-- At the KDE optimum the variance term is four times the squared-bias term. -/
theorem amise4_var_eq {A B n hs : ℝ} (hn : 0 < n) (hsp : 0 < hs)
    (hB : 4 * A * n * hs ^ 5 = B) : B / (n * hs) = 4 * (A * hs ^ 4) := by
  rw [div_eq_iff (by positivity), ← hB]; ring

theorem amise2_opt_value {A B n hs : ℝ} (hn : 0 < n) (hsp : 0 < hs)
    (hB : 2 * A * n * hs ^ 3 = B) : amise2 A B n hs = 3 * A * hs ^ 2 := by
  unfold amise2; rw [amise2_var_eq hn hsp hB]; ring

theorem amise2_opt_value_ratio {A B n hs : ℝ} (hn : 0 < n) (hsp : 0 < hs)
    (hB : 2 * A * n * hs ^ 3 = B) : amise2 A B n hs = 3 / 2 * (B / (n * hs)) := by
  rw [amise2_opt_value hn hsp hB, amise2_var_eq hn hsp hB]; ring

theorem amise4_opt_value {A B n hs : ℝ} (hn : 0 < n) (hsp : 0 < hs)
    (hB : 4 * A * n * hs ^ 5 = B) : amise4 A B n hs = 5 * A * hs ^ 4 := by
  unfold amise4; rw [amise4_var_eq hn hsp hB]; ring

theorem amise4_opt_value_ratio {A B n hs : ℝ} (hn : 0 < n) (hsp : 0 < hs)
    (hB : 4 * A * n * hs ^ 5 = B) : amise4 A B n hs = 5 / 4 * (B / (n * hs)) := by
  rw [amise4_opt_value hn hsp hB, amise4_var_eq hn hsp hB]; ring

/-- Optimal histogram bandwidth `(B / (2 A n))^{1/3}`. -/
def hOpt2 (A B n : ℝ) : ℝ := (B / (2 * A * n)) ^ ((1 : ℝ) / 3)

/-- Optimal second-order KDE bandwidth `(B / (4 A n))^{1/5}`. -/
def hOpt4 (A B n : ℝ) : ℝ := (B / (4 * A * n)) ^ ((1 : ℝ) / 5)

theorem hOpt2_pos {A B n : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) : 0 < hOpt2 A B n :=
  Real.rpow_pos_of_pos (by positivity) _

theorem hOpt4_pos {A B n : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) : 0 < hOpt4 A B n :=
  Real.rpow_pos_of_pos (by positivity) _

theorem hOpt2_cube {A B n : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) :
    hOpt2 A B n ^ 3 = B / (2 * A * n) := by
  have hx : 0 ≤ B / (2 * A * n) := by positivity
  unfold hOpt2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem hOpt4_fifth {A B n : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) :
    hOpt4 A B n ^ 5 = B / (4 * A * n) := by
  have hx : 0 ≤ B / (4 * A * n) := by positivity
  unfold hOpt4
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem hOpt2_spec {A B n : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) :
    2 * A * n * hOpt2 A B n ^ 3 = B := by
  rw [hOpt2_cube hA hB hn]; field_simp

theorem hOpt4_spec {A B n : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) :
    4 * A * n * hOpt4 A B n ^ 5 = B := by
  rw [hOpt4_fifth hA hB hn]; field_simp

/-- The `rpow` bandwidth minimizes the histogram AMISE over all `h > 0`. -/
theorem hOpt2_minimizes {A B n h : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) (hh : 0 < h) :
    amise2 A B n (hOpt2 A B n) ≤ amise2 A B n h :=
  amise2_min hA.le hn hh (hOpt2_pos hA hB hn) (hOpt2_spec hA hB hn)

theorem hOpt4_minimizes {A B n h : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) (hh : 0 < h) :
    amise4 A B n (hOpt4 A B n) ≤ amise4 A B n h :=
  amise4_min hA.le hn hh (hOpt4_pos hA hB hn) (hOpt4_spec hA hB hn)

/-- Exact `n^(-2/3)` rate: `(AMISE*)³ n² = (27/4) A B²`. -/
theorem amise2_rate {A B n : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) :
    amise2 A B n (hOpt2 A B n) ^ 3 * n ^ 2 = 27 / 4 * A * B ^ 2 := by
  rw [amise2_opt_value hn (hOpt2_pos hA hB hn) (hOpt2_spec hA hB hn)]
  have h3 := hOpt2_cube hA hB hn
  calc (3 * A * hOpt2 A B n ^ 2) ^ 3 * n ^ 2
      = 27 * A ^ 3 * (hOpt2 A B n ^ 3) ^ 2 * n ^ 2 := by ring
    _ = 27 / 4 * A * B ^ 2 := by rw [h3]; field_simp; ring

/-- Exact `n^(-4/5)` rate: `(AMISE*)⁵ n⁴ = (3125/256) A B⁴`. -/
theorem amise4_rate {A B n : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) :
    amise4 A B n (hOpt4 A B n) ^ 5 * n ^ 4 = 3125 / 256 * A * B ^ 4 := by
  rw [amise4_opt_value hn (hOpt4_pos hA hB hn) (hOpt4_spec hA hB hn)]
  have h5 := hOpt4_fifth hA hB hn
  calc (5 * A * hOpt4 A B n ^ 4) ^ 5 * n ^ 4
      = 3125 * A ^ 5 * (hOpt4 A B n ^ 5) ^ 4 * n ^ 4 := by ring
    _ = 3125 / 256 * A * B ^ 4 := by rw [h5]; field_simp; ring

/-- More data means a strictly smaller optimal histogram bandwidth. -/
theorem hOpt2_anti {A B n m : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) (hnm : n < m) :
    hOpt2 A B m < hOpt2 A B n := by
  unfold hOpt2
  apply Real.rpow_lt_rpow (by have : 0 < m := by linarith
                              positivity) _ (by norm_num)
  have : 0 < m := by linarith
  apply div_lt_div_of_pos_left hB (by positivity)
  nlinarith

theorem hOpt4_anti {A B n m : ℝ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) (hnm : n < m) :
    hOpt4 A B m < hOpt4 A B n := by
  unfold hOpt4
  apply Real.rpow_lt_rpow (by have : 0 < m := by linarith
                              positivity) _ (by norm_num)
  have : 0 < m := by linarith
  apply div_lt_div_of_pos_left hB (by positivity)
  nlinarith

/-- Concrete histogram example: `A = 1, B = 2, n = 1` has `h* = 1` and AMISE `3`. -/
theorem hist_example : 2 * (1 : ℝ) * 1 * 1 ^ 3 = 2 ∧ amise2 1 2 1 1 = 3 := by
  refine ⟨by norm_num, ?_⟩
  unfold amise2; norm_num

/-- Concrete KDE example: `A = 1, B = 4, n = 1` has `h* = 1` and AMISE `5`. -/
theorem kde_example : 4 * (1 : ℝ) * 1 * 1 ^ 5 = 4 ∧ amise4 1 4 1 1 = 5 := by
  refine ⟨by norm_num, ?_⟩
  unfold amise4; norm_num

theorem hist_example_hOpt : hOpt2 1 2 1 = 1 := by
  unfold hOpt2; norm_num

theorem kde_example_hOpt : hOpt4 1 4 1 = 1 := by
  unfold hOpt4; norm_num

theorem hist_example_worse : amise2 1 2 1 (1 / 2) = 17 / 4 := by
  unfold amise2; norm_num

/-! ## Finite-sample histogram -/

/-- Histogram density on `B` bins of width `h` with counts `c` from `n` observations. -/
def histDensity (h : ℝ) (n : ℕ) {B : ℕ} (c : Fin B → ℕ) (b : Fin B) : ℝ := (c b : ℝ) / (n * h)

theorem histDensity_nonneg {h : ℝ} (hh : 0 < h) (n : ℕ) {B : ℕ} (c : Fin B → ℕ) (b : Fin B) :
    0 ≤ histDensity h n c b := by
  unfold histDensity; positivity

/-- The histogram integrates to one. -/
theorem hist_total_mass {h : ℝ} (hh : 0 < h) {n B : ℕ} (hn : 0 < n) (c : Fin B → ℕ)
    (hc : ∑ b, c b = n) : ∑ b, h * histDensity h n c b = 1 := by
  have hs : (∑ b, (c b : ℝ)) = n := by exact_mod_cast hc
  have hn' : (n : ℝ) ≠ 0 := by positivity
  calc ∑ b, h * histDensity h n c b = (∑ b, (c b : ℝ)) / n := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro b _
        unfold histDensity
        field_simp
    _ = 1 := by rw [hs]; field_simp

/-- Mean of the histogram height from the count mean. -/
theorem hist_mean {h p : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) {Ec : ℝ} (hE : Ec = n * p) :
    Ec / (n * h) = p / h := by
  subst hE
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Variance of a histogram height from the binomial count variance `n p (1 - p)`. -/
theorem hist_var {h p : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) {Vc : ℝ}
    (hV : Vc = n * p * (1 - p)) : Vc / (n * h) ^ 2 = p * (1 - p) / (n * h ^ 2) := by
  subst hV
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Variance of a histogram height. -/
def histVar (h : ℝ) (n : ℕ) (p : ℝ) : ℝ := p * (1 - p) / (n * h ^ 2)

/-- Pointwise bias of the histogram height. -/
def histBias (h p f : ℝ) : ℝ := p / h - f

/-- Pointwise mean squared error `bias² + variance`. -/
def histMse (h : ℝ) (n : ℕ) (p f : ℝ) : ℝ := histBias h p f ^ 2 + histVar h n p

theorem histVar_nonneg {h : ℝ} (hh : 0 < h) (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ histVar h n p := by
  unfold histVar
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem histMse_nonneg {h : ℝ} (hh : 0 < h) (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ) :
    0 ≤ histMse h n p f := by
  unfold histMse
  have := histVar_nonneg hh n hp0 hp1
  positivity

/-- The MSE of `c/(n h)` computed from the count first and second moments:
`E(est - f)² = Var + (E est - f)²`. -/
theorem hist_mse_decomp {h f p : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    ((n * p * (1 - p) + (n * p) ^ 2) / (n * h) ^ 2 - 2 * f * (n * p / (n * h)) + f ^ 2)
      = histMse h n p f := by
  unfold histMse histBias histVar
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Sum of bin variances is at most `1/(n h²)` (since `∑ p_b (1 - p_b) = 1 - ∑ p_b² ≤ 1`). -/
theorem hist_total_var_le {h : ℝ} (hh : 0 < h) {n B : ℕ} (hn : 0 < n) (p : Fin B → ℝ)
    (hp : ∑ b, p b = 1) :
    ∑ b, h * histVar h n (p b) ≤ 1 / (n * h) := by
  have hsq : 0 ≤ ∑ b, p b ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : ∑ b, h * histVar h n (p b) = (1 - ∑ b, p b ^ 2) / (n * h) := by
    have : ∀ b, h * histVar h n (p b) = (p b - p b ^ 2) / (n * h) := by
      intro b; unfold histVar; field_simp
    simp_rw [this]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hp]
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-! ## Kernel density estimator -/

/-- The kernel density estimate `(1/(n h)) ∑ K((x - X_i)/h)`. -/
def kde (K : ℝ → ℝ) (h : ℝ) {n : ℕ} (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  (1 / (n * h)) * ∑ i, K ((x - X i) / h)

/-- The single-bump estimate `K((x - c)/h)/h`. -/
def kernelAt (K : ℝ → ℝ) (h c x : ℝ) : ℝ := K ((x - c) / h) / h

theorem kde_nonneg {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) {h : ℝ} (hh : 0 < h) {n : ℕ}
    (X : Fin n → ℝ) (x : ℝ) : 0 ≤ kde K h X x := by
  unfold kde
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hK _)

theorem kde_shift (K : ℝ → ℝ) (h : ℝ) {n : ℕ} (X : Fin n → ℝ) (x c : ℝ) :
    kde K h (fun i => X i + c) (x + c) = kde K h X x := by
  simp only [kde, add_sub_add_right_eq_sub]

theorem kde_scale (K : ℝ → ℝ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) {n : ℕ}
    (X : Fin n → ℝ) (x : ℝ) :
    kde K (a * h) (fun i => a * X i) (a * x) = (1 / a) * kde K h X x := by
  have e : ∀ i, (a * x - a * X i) / (a * h) = (x - X i) / h := by
    intro i; field_simp
  have e2 : 1 / ((n : ℝ) * (a * h)) = 1 / a * (1 / (n * h)) := by
    rw [one_div_mul_one_div]; congr 1; ring
  unfold kde
  simp_rw [e]
  rw [e2, mul_assoc]

theorem kde_neg {K : ℝ → ℝ} (hK : ∀ u, K (-u) = K u) (h : ℝ) {n : ℕ} (X : Fin n → ℝ) (x : ℝ) :
    kde K h (fun i => -X i) (-x) = kde K h X x := by
  have e : ∀ i, (-x - -X i) / h = -((x - X i) / h) := by intro i; ring
  unfold kde
  simp_rw [e, hK]

theorem kde_le {K : ℝ → ℝ} (hK : ∀ u, K u ≤ K 0) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (X : Fin n → ℝ) (x : ℝ) : kde K h X x ≤ K 0 / h := by
  unfold kde
  have hs : ∑ i, K ((x - X i) / h) ≤ n * K 0 := by
    calc ∑ i, K ((x - X i) / h) ≤ ∑ _i : Fin n, K 0 := Finset.sum_le_sum fun i _ => hK _
      _ = n * K 0 := by simp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  calc 1 / ((n : ℝ) * h) * ∑ i, K ((x - X i) / h) ≤ 1 / ((n : ℝ) * h) * (n * K 0) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = K 0 / h := by field_simp

/-- The KDE is the equally weighted average of single bumps. -/
theorem kde_eq_avg (K : ℝ → ℝ) (h : ℝ) {n : ℕ} (X : Fin n → ℝ) (x : ℝ) :
    kde K h X x = ∑ i, (1 / (n : ℝ)) * kernelAt K h (X i) x := by
  unfold kde kernelAt
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A one-point KDE is a single bump. -/
theorem kde_single (K : ℝ → ℝ) (h c x : ℝ) : kde K h (fun _ : Fin 1 => c) x = kernelAt K h c x := by
  simp [kde, kernelAt]; ring

/-- Mixture linearity: a pooled sample of two groups has the size-weighted mixture of the group KDEs. -/
theorem kde_append (K : ℝ → ℝ) {h : ℝ} (hh : 0 < h) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (X : Fin m → ℝ) (Y : Fin n → ℝ) (x : ℝ) :
    kde K h (Fin.append X Y) x =
      (m / ((m : ℝ) + n)) * kde K h X x + (n / ((m : ℝ) + n)) * kde K h Y x := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hmn : ((m : ℝ) + n) ≠ 0 := by positivity
  unfold kde
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Nat.cast_add]
  field_simp

/-- Each bump integrates to one whenever the kernel does. -/
theorem kernelAt_integral {K : ℝ → ℝ} (hK : kerMass K = 1) {h : ℝ} (hh : 0 < h) (c : ℝ) :
    ∫ x in (c - h)..(c + h), kernelAt K h c x = 1 := by
  unfold kernelAt
  rw [intervalIntegral.integral_div]
  have e : ∀ x : ℝ, (x - c) / h = x / h - c / h := fun x => sub_div _ _ _
  simp_rw [e]
  rw [intervalIntegral.integral_comp_div_sub (fun x => K x) hh.ne' (c / h)]
  have b1 : (c - h) / h - c / h = -1 := by field_simp; ring
  have b2 : (c + h) / h - c / h = 1 := by field_simp; ring
  rw [b1, b2, smul_eq_mul]
  have := hK
  unfold kerMass at this
  rw [this]; field_simp

theorem epanechnikov_bump_integral {h : ℝ} (hh : 0 < h) (c : ℝ) :
    ∫ x in (c - h)..(c + h), kernelAt epanechnikovKernel h c x = 1 :=
  kernelAt_integral epanechnikov_mass hh c

/-- Concrete KDE value: one Epanechnikov bump at its center. -/
theorem kde_example_single : kde epanechnikovKernel 1 (fun _ : Fin 1 => (0 : ℝ)) 0 = 3 / 4 := by
  rw [kde_single]; unfold kernelAt; simp [epanechnikov_zero]

/-- Concrete KDE value: two points `0, 2` evaluated at `1` with Epanechnikov kernel and `h = 2`. -/
theorem kde_example_two :
    kde epanechnikovKernel 2 ![(0 : ℝ), 2] 1 = 9 / 32 := by
  have e1 : epanechnikovKernel ((1 - 0) / 2) = 9 / 16 := by
    rw [epanechnikov_of_abs_le (by norm_num [abs_of_pos])]; norm_num
  have e2 : epanechnikovKernel ((1 - 2) / 2) = 9 / 16 := by
    rw [epanechnikov_of_abs_le (by norm_num [abs_of_neg])]; norm_num
  unfold kde
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
  norm_num

/-! ## Nadaraya-Watson regression -/

section Regression

variable {n : ℕ}

/-- The Nadaraya-Watson (locally weighted mean) estimator. -/
def nwEst (w Y : Fin n → ℝ) : ℝ := (∑ i, w i * Y i) / ∑ i, w i

/-- Normalized weights `w_i / ∑ w`. -/
def wNorm (w : Fin n → ℝ) (i : Fin n) : ℝ := w i / ∑ j, w j

/-- Weighted squared-error objective `∑ w_i (Y_i - c)²`. -/
def wObj (w Y : Fin n → ℝ) (c : ℝ) : ℝ := ∑ i, w i * (Y i - c) ^ 2

theorem nwEst_eq_sum_wNorm (w Y : Fin n → ℝ) : nwEst w Y = ∑ i, wNorm w i * Y i := by
  unfold nwEst wNorm
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem sum_w_mul_sub_nwEst {w : Fin n → ℝ} (Y : Fin n → ℝ) (hS : ∑ i, w i ≠ 0) :
    ∑ i, w i * (Y i - nwEst w Y) = 0 := by
  have : ∑ i, w i * (Y i - nwEst w Y) = ∑ i, w i * Y i - (∑ i, w i) * nwEst w Y := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [this, sub_eq_zero]
  unfold nwEst
  field_simp

/-- Exact weighted-least-squares excess identity. -/
theorem nw_excess {w : Fin n → ℝ} (Y : Fin n → ℝ) (hS : ∑ i, w i ≠ 0) (c : ℝ) :
    wObj w Y c = wObj w Y (nwEst w Y) + (∑ i, w i) * (c - nwEst w Y) ^ 2 := by
  set m := nwEst w Y with hm
  have key : ∀ i, w i * (Y i - c) ^ 2 =
      w i * (Y i - m) ^ 2 + 2 * (m - c) * (w i * (Y i - m)) + w i * (m - c) ^ 2 := by
    intro i; ring
  have h0 := sum_w_mul_sub_nwEst Y hS
  unfold wObj
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← hm] at h0
  rw [h0]; ring

theorem nw_min {w : Fin n → ℝ} (Y : Fin n → ℝ) (hS : 0 < ∑ i, w i) (c : ℝ) :
    wObj w Y (nwEst w Y) ≤ wObj w Y c := by
  rw [nw_excess Y hS.ne' c]
  have : 0 ≤ (∑ i, w i) * (c - nwEst w Y) ^ 2 := by positivity
  linarith

theorem nw_unique {w : Fin n → ℝ} (Y : Fin n → ℝ) (hS : 0 < ∑ i, w i) (c : ℝ)
    (h : wObj w Y c = wObj w Y (nwEst w Y)) : c = nwEst w Y := by
  rw [nw_excess Y hS.ne' c] at h
  have h1 : (∑ i, w i) * (c - nwEst w Y) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 hS.ne'
  · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)

theorem wObj_nonneg {w : Fin n → ℝ} (Y : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (c : ℝ) :
    0 ≤ wObj w Y c :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

/-! ### Range and equivariance -/

theorem nwEst_ge {w Y : Fin n → ℝ} {a : ℝ} (hw : ∀ i, 0 ≤ w i) (hS : 0 < ∑ i, w i)
    (ha : ∀ i, a ≤ Y i) : a ≤ nwEst w Y := by
  unfold nwEst
  rw [le_div_iff₀ hS, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    have := mul_le_mul_of_nonneg_left (ha i) (hw i)
    linarith

theorem nwEst_le {w Y : Fin n → ℝ} {b : ℝ} (hw : ∀ i, 0 ≤ w i) (hS : 0 < ∑ i, w i)
    (hb : ∀ i, Y i ≤ b) : nwEst w Y ≤ b := by
  unfold nwEst
  rw [div_le_iff₀ hS, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    have := mul_le_mul_of_nonneg_left (hb i) (hw i)
    linarith

theorem nwEst_const {w : Fin n → ℝ} (hS : ∑ i, w i ≠ 0) (c : ℝ) :
    nwEst w (fun _ => c) = c := by
  unfold nwEst
  rw [← Finset.sum_mul]
  field_simp

theorem nwEst_add (w Y1 Y2 : Fin n → ℝ) :
    nwEst w (fun i => Y1 i + Y2 i) = nwEst w Y1 + nwEst w Y2 := by
  unfold nwEst
  simp only [mul_add, Finset.sum_add_distrib, add_div]

theorem nwEst_smul (w Y : Fin n → ℝ) (a : ℝ) : nwEst w (fun i => a * Y i) = a * nwEst w Y := by
  unfold nwEst
  have : ∀ i, w i * (a * Y i) = a * (w i * Y i) := fun i => by ring
  simp_rw [this]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem nwEst_add_const {w : Fin n → ℝ} (Y : Fin n → ℝ) (hS : ∑ i, w i ≠ 0) (c : ℝ) :
    nwEst w (fun i => Y i + c) = nwEst w Y + c := by
  rw [nwEst_add, nwEst_const hS]

theorem nwEst_affine {w : Fin n → ℝ} (Y : Fin n → ℝ) (hS : ∑ i, w i ≠ 0) (a c : ℝ) :
    nwEst w (fun i => a * Y i + c) = a * nwEst w Y + c := by
  rw [nwEst_add_const (fun i => a * Y i) hS, nwEst_smul]

theorem nwEst_lincomb (w Y1 Y2 : Fin n → ℝ) (a b : ℝ) :
    nwEst w (fun i => a * Y1 i + b * Y2 i) = a * nwEst w Y1 + b * nwEst w Y2 := by
  rw [nwEst_add w (fun i => a * Y1 i) (fun i => b * Y2 i), nwEst_smul, nwEst_smul]

theorem nwEst_scale_weights (w Y : Fin n → ℝ) {a : ℝ} (ha : a ≠ 0) :
    nwEst (fun i => a * w i) Y = nwEst w Y := by
  unfold nwEst
  have : ∀ i, a * w i * Y i = a * (w i * Y i) := fun i => by ring
  simp_rw [this]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ ha]

/-- NW is the dot product of the normalized weights with the responses. -/
theorem nwEst_pos_range {w Y : Fin n → ℝ} {a b : ℝ} (hw : ∀ i, 0 ≤ w i) (hS : 0 < ∑ i, w i)
    (ha : ∀ i, a ≤ Y i) (hb : ∀ i, Y i ≤ b) : a ≤ nwEst w Y ∧ nwEst w Y ≤ b :=
  ⟨nwEst_ge hw hS ha, nwEst_le hw hS hb⟩

/-! ### Normalized weights -/

theorem wNorm_nonneg {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin n) : 0 ≤ wNorm w i := by
  unfold wNorm
  exact div_nonneg (hw i) (Finset.sum_nonneg fun j _ => hw j)

theorem wNorm_sum {w : Fin n → ℝ} (hS : ∑ i, w i ≠ 0) : ∑ i, wNorm w i = 1 := by
  unfold wNorm
  rw [← Finset.sum_div]; exact div_self hS

theorem wNorm_le_one {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hS : 0 < ∑ i, w i) (i : Fin n) :
    wNorm w i ≤ 1 := by
  unfold wNorm
  rw [div_le_one hS]
  exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)

theorem wNorm_sq_sum_le_one {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hS : 0 < ∑ i, w i) :
    ∑ i, wNorm w i ^ 2 ≤ 1 := by
  calc ∑ i, wNorm w i ^ 2 ≤ ∑ i, wNorm w i := by
        apply Finset.sum_le_sum
        intro i _
        have h0 := wNorm_nonneg hw i
        have h1 := wNorm_le_one hw hS i
        nlinarith
    _ = 1 := wNorm_sum hS.ne'

/-- Exact variance-excess identity: `∑ v² = 1/n + ∑ (v - 1/n)²` for weights summing to one. -/
theorem sq_sum_eq_inv_add {v : Fin n → ℝ} (hn : 0 < n) (hv : ∑ i, v i = 1) :
    ∑ i, v i ^ 2 = 1 / n + ∑ i, (v i - 1 / n) ^ 2 := by
  have key : ∀ i, (v i - 1 / (n : ℝ)) ^ 2 = v i ^ 2 - (2 * (1 / (n : ℝ))) * v i + (1 / (n : ℝ)) ^ 2 := by
    intro i; ring
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Cauchy-Schwarz: the variance factor is at least `1/n`. -/
theorem inv_le_wNorm_sq_sum {w : Fin n → ℝ} (hn : 0 < n) (hS : ∑ i, w i ≠ 0) :
    1 / (n : ℝ) ≤ ∑ i, wNorm w i ^ 2 := by
  rw [sq_sum_eq_inv_add hn (wNorm_sum hS)]
  have : 0 ≤ ∑ i, (wNorm w i - 1 / (n : ℝ)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- Equality in the bound holds exactly for uniform normalized weights. -/
theorem wNorm_sq_sum_eq_inv_iff {w : Fin n → ℝ} (hn : 0 < n) (hS : ∑ i, w i ≠ 0) :
    ∑ i, wNorm w i ^ 2 = 1 / (n : ℝ) ↔ ∀ i, wNorm w i = 1 / (n : ℝ) := by
  have h := sq_sum_eq_inv_add hn (wNorm_sum hS)
  constructor
  · intro he
    have h0 : ∑ i, (wNorm w i - 1 / (n : ℝ)) ^ 2 = 0 := by linarith
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (wNorm w i - 1 / (n : ℝ)))).mp
      h0 i (Finset.mem_univ i)
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  · intro hu
    rw [h]
    simp [hu]

theorem wNorm_const {c : ℝ} (hc : c ≠ 0) (hn : 0 < n) (i : Fin n) :
    wNorm (fun _ : Fin n => c) i = 1 / (n : ℝ) := by
  unfold wNorm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Uniform weights attain the minimal variance factor `1/n`. -/
theorem wNorm_sq_sum_const {c : ℝ} (hc : c ≠ 0) (hn : 0 < n) :
    ∑ i, wNorm (fun _ : Fin n => c) i ^ 2 = 1 / (n : ℝ) := by
  simp only [wNorm_const hc hn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- NW with uniform weights is the sample mean. -/
theorem nwEst_const_weights {c : ℝ} (hc : c ≠ 0) (hn : 0 < n) (Y : Fin n → ℝ) :
    nwEst (fun _ : Fin n => c) Y = (∑ i, Y i) / n := by
  unfold nwEst
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### Fixed-design variance and MSE -/

/-- Variance of the NW estimate under independent homoscedastic noise `σ²`. -/
def nwVar (σsq : ℝ) (w : Fin n → ℝ) : ℝ := σsq * ∑ i, wNorm w i ^ 2

/-- Bias of the NW estimate for mean function values `m` and target `θ`. -/
def nwBias (w m : Fin n → ℝ) (θ : ℝ) : ℝ := nwEst w m - θ

/-- Fixed-design MSE `bias² + variance`. -/
def nwMse (σsq : ℝ) (w m : Fin n → ℝ) (θ : ℝ) : ℝ := nwBias w m θ ^ 2 + nwVar σsq w

theorem nwVar_nonneg {σsq : ℝ} (hσ : 0 ≤ σsq) (w : Fin n → ℝ) : 0 ≤ nwVar σsq w :=
  mul_nonneg hσ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem nwVar_le {σsq : ℝ} (hσ : 0 ≤ σsq) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hS : 0 < ∑ i, w i) : nwVar σsq w ≤ σsq := by
  unfold nwVar
  calc σsq * ∑ i, wNorm w i ^ 2 ≤ σsq * 1 := mul_le_mul_of_nonneg_left (wNorm_sq_sum_le_one hw hS) hσ
    _ = σsq := mul_one _

theorem nwVar_ge {σsq : ℝ} (hσ : 0 ≤ σsq) {w : Fin n → ℝ} (hn : 0 < n) (hS : ∑ i, w i ≠ 0) :
    σsq / n ≤ nwVar σsq w := by
  unfold nwVar
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (inv_le_wNorm_sq_sum hn hS) hσ

theorem nwVar_const_weights {σsq c : ℝ} (hc : c ≠ 0) (hn : 0 < n) :
    nwVar σsq (fun _ : Fin n => c) = σsq / n := by
  unfold nwVar
  rw [wNorm_sq_sum_const hc hn]; ring

theorem nwBias_const {w : Fin n → ℝ} (hS : ∑ i, w i ≠ 0) (c θ : ℝ) :
    nwBias w (fun _ => c) θ = c - θ := by
  unfold nwBias; rw [nwEst_const hS]

theorem nwMse_nonneg {σsq : ℝ} (hσ : 0 ≤ σsq) (w m : Fin n → ℝ) (θ : ℝ) :
    0 ≤ nwMse σsq w m θ := by
  unfold nwMse
  have := nwVar_nonneg hσ w
  positivity

theorem nwMse_le {σsq : ℝ} (hσ : 0 ≤ σsq) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hS : 0 < ∑ i, w i) (m : Fin n → ℝ) (θ : ℝ) :
    nwMse σsq w m θ ≤ nwBias w m θ ^ 2 + σsq := by
  unfold nwMse
  linarith [nwVar_le hσ hw hS]

theorem nwMse_ge {σsq : ℝ} (hσ : 0 ≤ σsq) {w : Fin n → ℝ} (hn : 0 < n) (hS : ∑ i, w i ≠ 0)
    (m : Fin n → ℝ) (θ : ℝ) : nwBias w m θ ^ 2 + σsq / n ≤ nwMse σsq w m θ := by
  unfold nwMse
  linarith [nwVar_ge hσ hn hS (w := w)]

/-- Expectation over a finite probability vector. -/
def expect (q V : Fin n → ℝ) : ℝ := ∑ i, q i * V i

/-- Variance over a finite probability vector. -/
def varOf (q V : Fin n → ℝ) : ℝ := ∑ i, q i * (V i - expect q V) ^ 2

theorem expect_eq_nwEst {q : Fin n → ℝ} (hq : ∑ i, q i = 1) (V : Fin n → ℝ) :
    expect q V = nwEst q V := by
  unfold expect nwEst; rw [hq, div_one]

/-- Exact bias-variance decomposition of the mean squared error for a finite distribution. -/
theorem mse_decomp {q : Fin n → ℝ} (hq : ∑ i, q i = 1) (V : Fin n → ℝ) (θ : ℝ) :
    ∑ i, q i * (V i - θ) ^ 2 = varOf q V + (expect q V - θ) ^ 2 := by
  have h := nw_excess (w := q) V (by rw [hq]; norm_num) θ
  rw [hq, ← expect_eq_nwEst hq] at h
  unfold wObj at h
  unfold varOf
  rw [h]; ring

theorem varOf_nonneg {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) (V : Fin n → ℝ) : 0 ≤ varOf q V :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (sq_nonneg _)

/-! ### Kernel weights -/

/-- Kernel weights `K((X_i - x₀)/h)`. -/
def kerW (K : ℝ → ℝ) (h : ℝ) (X : Fin n → ℝ) (x0 : ℝ) (i : Fin n) : ℝ := K ((X i - x0) / h)

/-- Nadaraya-Watson estimate with kernel `K` and bandwidth `h`. -/
def nwKernel (K : ℝ → ℝ) (h : ℝ) (X Y : Fin n → ℝ) (x0 : ℝ) : ℝ := nwEst (kerW K h X x0) Y

theorem kerW_nonneg {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (h : ℝ) (X : Fin n → ℝ) (x0 : ℝ)
    (i : Fin n) : 0 ≤ kerW K h X x0 i := hK _

theorem kerW_eq_zero_of_far {K : ℝ → ℝ} (hK : ∀ u, 1 < |u| → K u = 0) {h : ℝ} (hh : 0 < h)
    (X : Fin n → ℝ) (x0 : ℝ) {i : Fin n} (hfar : h < |X i - x0|) : kerW K h X x0 i = 0 := by
  unfold kerW
  apply hK
  rw [abs_div, abs_of_pos hh, lt_div_iff₀ hh]
  linarith

theorem nwKernel_shift (K : ℝ → ℝ) (h : ℝ) (X Y : Fin n → ℝ) (x0 c : ℝ) :
    nwKernel K h (fun i => X i + c) Y (x0 + c) = nwKernel K h X Y x0 := by
  unfold nwKernel
  congr 1
  funext i
  simp only [kerW, add_sub_add_right_eq_sub]

theorem nwKernel_mem_Icc {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (h : ℝ) {X Y : Fin n → ℝ} (x0 : ℝ)
    (hS : 0 < ∑ i, kerW K h X x0 i) {a b : ℝ} (ha : ∀ i, a ≤ Y i) (hb : ∀ i, Y i ≤ b) :
    a ≤ nwKernel K h X Y x0 ∧ nwKernel K h X Y x0 ≤ b :=
  nwEst_pos_range (fun i => kerW_nonneg hK h X x0 i) hS ha hb

/-- An Epanechnikov NW fit: weights `3/4, 9/16, 0` at `x₀ = 0, h = 2` give `13/7`. -/
theorem nwKernel_example :
    nwKernel epanechnikovKernel 2 ![(0 : ℝ), 1, 2] ![(1 : ℝ), 3, 5] 0 = 13 / 7 := by
  have e0 : epanechnikovKernel ((0 - 0) / 2) = 3 / 4 := by norm_num [epanechnikov_zero]
  have e1 : epanechnikovKernel ((1 - 0) / 2) = 9 / 16 := by
    rw [epanechnikov_of_abs_le (by norm_num [abs_of_pos])]; norm_num
  have e2 : epanechnikovKernel ((2 - 0) / 2) = 0 := by
    norm_num [epanechnikovKernel]
  unfold nwKernel nwEst kerW
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, e0, e1, e2]
  norm_num

end Regression

/-! ## Local linear regression -/

section LocalLinear

variable {n : ℕ}

/-- `S₀ = ∑ w_i`. -/
def llS0 (w : Fin n → ℝ) : ℝ := ∑ i, w i

/-- `S₁ = ∑ w_i (X_i - x₀)`. -/
def llS1 (w X : Fin n → ℝ) (x0 : ℝ) : ℝ := ∑ i, w i * (X i - x0)

/-- `S₂ = ∑ w_i (X_i - x₀)²`. -/
def llS2 (w X : Fin n → ℝ) (x0 : ℝ) : ℝ := ∑ i, w i * (X i - x0) ^ 2

/-- `T₀ = ∑ w_i Y_i`. -/
def llT0 (w Y : Fin n → ℝ) : ℝ := ∑ i, w i * Y i

/-- `T₁ = ∑ w_i (X_i - x₀) Y_i`. -/
def llT1 (w X Y : Fin n → ℝ) (x0 : ℝ) : ℝ := ∑ i, w i * (X i - x0) * Y i

/-- `∑ w_i Y_i²`. -/
def llSyy (w Y : Fin n → ℝ) : ℝ := ∑ i, w i * Y i ^ 2

/-- Determinant `D = S₀ S₂ - S₁²` of the normal equations. -/
def llDet (w X : Fin n → ℝ) (x0 : ℝ) : ℝ := llS0 w * llS2 w X x0 - llS1 w X x0 ^ 2

/-- Local linear intercept (the estimate of the regression function at `x₀`). -/
def llIntercept (w X Y : Fin n → ℝ) (x0 : ℝ) : ℝ :=
  (llS2 w X x0 * llT0 w Y - llS1 w X x0 * llT1 w X Y x0) / llDet w X x0

/-- Local linear slope. -/
def llSlope (w X Y : Fin n → ℝ) (x0 : ℝ) : ℝ :=
  (llS0 w * llT1 w X Y x0 - llS1 w X x0 * llT0 w Y) / llDet w X x0

/-- Local weighted least-squares objective. -/
def llObj (w X Y : Fin n → ℝ) (x0 a b : ℝ) : ℝ := ∑ i, w i * (Y i - a - b * (X i - x0)) ^ 2

/-- The quadratic form `S₀ u² + 2 S₁ u v + S₂ v²`. -/
def llQuad (w X : Fin n → ℝ) (x0 u v : ℝ) : ℝ :=
  llS0 w * u ^ 2 + 2 * llS1 w X x0 * u * v + llS2 w X x0 * v ^ 2

/-- Lagrange identity for the determinant. -/
theorem llDet_two_mul (w X : Fin n → ℝ) (x0 : ℝ) :
    2 * llDet w X x0 = ∑ i, ∑ j, w i * w j * (X i - X j) ^ 2 := by
  have inner : ∀ i, ∑ j, w i * w j * (X i - X j) ^ 2 =
      llS0 w * (w i * (X i - x0) ^ 2) - 2 * llS1 w X x0 * (w i * (X i - x0))
        + llS2 w X x0 * w i := by
    intro i
    unfold llS0 llS1 llS2
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _; ring
  simp_rw [inner]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  unfold llDet llS0 llS1 llS2
  ring

theorem llDet_nonneg {w : Fin n → ℝ} (X : Fin n → ℝ) (x0 : ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ llDet w X x0 := by
  have h : 0 ≤ ∑ i, ∑ j, w i * w j * (X i - X j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  linarith [llDet_two_mul w X x0]

theorem llS0_nonneg {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ llS0 w :=
  Finset.sum_nonneg fun i _ => hw i

theorem llS2_nonneg {w : Fin n → ℝ} (X : Fin n → ℝ) (x0 : ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ llS2 w X x0 :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

/-- `D = 0` exactly when all positively weighted design points coincide. -/
theorem llDet_eq_zero_iff {w : Fin n → ℝ} (X : Fin n → ℝ) (x0 : ℝ) (hw : ∀ i, 0 ≤ w i) :
    llDet w X x0 = 0 ↔ ∃ c, ∀ i, 0 < w i → X i - x0 = c := by
  have tnn : ∀ i j, 0 ≤ w i * w j * (X i - X j) ^ 2 := fun i j =>
    mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  constructor
  · intro hD
    have h2 : ∑ i, ∑ j, w i * w j * (X i - X j) ^ 2 = 0 := by
      rw [← llDet_two_mul, hD]; ring
    have hterm : ∀ i j, w i * w j * (X i - X j) ^ 2 = 0 := by
      intro i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => tnn i j)).mp h2 i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => tnn i j)).mp hi j (Finset.mem_univ j)
    by_cases hex : ∃ i0, 0 < w i0
    · obtain ⟨i0, hi0⟩ := hex
      refine ⟨X i0 - x0, fun i hi => ?_⟩
      have h3 := hterm i0 i
      have h4 : (X i0 - X i) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h (mul_pos hi0 hi).ne'
        · exact h
      have h5 : X i0 - X i = 0 := pow_eq_zero_iff two_ne_zero |>.mp h4
      linarith
    · push Not at hex
      exact ⟨0, fun i hi => absurd hi (not_lt.mpr (hex i))⟩
  · rintro ⟨c, hc⟩
    have h : 2 * llDet w X x0 = 0 := by
      rw [llDet_two_mul]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      by_cases hi : 0 < w i
      · by_cases hj : 0 < w j
        · have h1 := hc i hi
          have h2 := hc j hj
          have : X i - X j = 0 := by linarith
          simp [this]
        · have : w j = 0 := le_antisymm (not_lt.mp hj) (hw j)
          simp [this]
      · have : w i = 0 := le_antisymm (not_lt.mp hi) (hw i)
        simp [this]
    linarith

/-- Two positively weighted distinct design points make the determinant strictly positive. -/
theorem llDet_pos_of_ne {w : Fin n → ℝ} (X : Fin n → ℝ) (x0 : ℝ) (hw : ∀ i, 0 ≤ w i)
    {i j : Fin n} (hi : 0 < w i) (hj : 0 < w j) (hne : X i ≠ X j) : 0 < llDet w X x0 := by
  refine lt_of_le_of_ne (llDet_nonneg X x0 hw) (fun h0 => ?_)
  obtain ⟨c, hc⟩ := (llDet_eq_zero_iff X x0 hw).mp h0.symm
  have := hc i hi
  have := hc j hj
  apply hne; linarith

theorem llS0_pos_of_det_pos {w : Fin n → ℝ} {X : Fin n → ℝ} {x0 : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hD : 0 < llDet w X x0) : 0 < llS0 w := by
  by_contra h
  push Not at h
  have h0 : llS0 w = 0 := le_antisymm h (llS0_nonneg hw)
  unfold llDet at hD
  rw [h0] at hD
  nlinarith [sq_nonneg (llS1 w X x0)]

theorem llS2_pos_of_det_pos {w : Fin n → ℝ} {X : Fin n → ℝ} {x0 : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hD : 0 < llDet w X x0) : 0 < llS2 w X x0 := by
  by_contra h
  push Not at h
  have h0 : llS2 w X x0 = 0 := le_antisymm h (llS2_nonneg X x0 hw)
  unfold llDet at hD
  rw [h0] at hD
  nlinarith [sq_nonneg (llS1 w X x0)]

/-- The objective expanded in the moments. -/
theorem llObj_expand (w X Y : Fin n → ℝ) (x0 a b : ℝ) :
    llObj w X Y x0 a b = llSyy w Y - 2 * (a * llT0 w Y + b * llT1 w X Y x0)
      + (llS0 w * a ^ 2 + 2 * llS1 w X x0 * a * b + llS2 w X x0 * b ^ 2) := by
  have key : ∀ i, w i * (Y i - a - b * (X i - x0)) ^ 2 =
      w i * Y i ^ 2 - (2 * a) * (w i * Y i) - (2 * b) * (w i * (X i - x0) * Y i)
        + a ^ 2 * w i + (2 * a * b) * (w i * (X i - x0)) + b ^ 2 * (w i * (X i - x0) ^ 2) := by
    intro i; ring
  unfold llObj
  simp_rw [key]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold llSyy llT0 llT1 llS0 llS1 llS2
  ring

theorem llQuad_eq_sum (w X : Fin n → ℝ) (x0 u v : ℝ) :
    llQuad w X x0 u v = ∑ i, w i * (u + v * (X i - x0)) ^ 2 := by
  have key : ∀ i, w i * (u + v * (X i - x0)) ^ 2 =
      u ^ 2 * w i + (2 * u * v) * (w i * (X i - x0)) + v ^ 2 * (w i * (X i - x0) ^ 2) := by
    intro i; ring
  simp_rw [key]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold llQuad llS0 llS1 llS2
  ring

theorem llQuad_nonneg {w : Fin n → ℝ} (X : Fin n → ℝ) (x0 u v : ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ llQuad w X x0 u v := by
  rw [llQuad_eq_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

/-- Excess identity around any solution of the normal equations. -/
theorem llObj_excess_of_normal (w X Y : Fin n → ℝ) (x0 a0 b0 : ℝ)
    (n1 : llS0 w * a0 + llS1 w X x0 * b0 = llT0 w Y)
    (n2 : llS1 w X x0 * a0 + llS2 w X x0 * b0 = llT1 w X Y x0) (a b : ℝ) :
    llObj w X Y x0 a b = llObj w X Y x0 a0 b0 + llQuad w X x0 (a - a0) (b - b0) := by
  rw [llObj_expand, llObj_expand]
  unfold llQuad
  linear_combination (2 * (a - a0)) * n1 + (2 * (b - b0)) * n2

theorem ll_normal1 {w : Fin n → ℝ} (X Y : Fin n → ℝ) (x0 : ℝ) (hD : llDet w X x0 ≠ 0) :
    llS0 w * llIntercept w X Y x0 + llS1 w X x0 * llSlope w X Y x0 = llT0 w Y := by
  unfold llIntercept llSlope
  field_simp
  unfold llDet
  ring

theorem ll_normal2 {w : Fin n → ℝ} (X Y : Fin n → ℝ) (x0 : ℝ) (hD : llDet w X x0 ≠ 0) :
    llS1 w X x0 * llIntercept w X Y x0 + llS2 w X x0 * llSlope w X Y x0 = llT1 w X Y x0 := by
  unfold llIntercept llSlope
  field_simp
  unfold llDet
  ring

/-- Exact quadratic excess of the local linear objective. -/
theorem llObj_excess {w : Fin n → ℝ} (X Y : Fin n → ℝ) (x0 : ℝ) (hD : llDet w X x0 ≠ 0) (a b : ℝ) :
    llObj w X Y x0 a b = llObj w X Y x0 (llIntercept w X Y x0) (llSlope w X Y x0)
      + (llS0 w * (a - llIntercept w X Y x0) ^ 2
        + 2 * llS1 w X x0 * (a - llIntercept w X Y x0) * (b - llSlope w X Y x0)
        + llS2 w X x0 * (b - llSlope w X Y x0) ^ 2) :=
  llObj_excess_of_normal w X Y x0 _ _ (ll_normal1 X Y x0 hD) (ll_normal2 X Y x0 hD) a b

/-- Global optimality of the closed form. -/
theorem llObj_min {w : Fin n → ℝ} (X Y : Fin n → ℝ) (x0 : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hD : llDet w X x0 ≠ 0) (a b : ℝ) :
    llObj w X Y x0 (llIntercept w X Y x0) (llSlope w X Y x0) ≤ llObj w X Y x0 a b := by
  rw [llObj_excess_of_normal w X Y x0 _ _ (ll_normal1 X Y x0 hD) (ll_normal2 X Y x0 hD) a b]
  have := llQuad_nonneg X x0 (a - llIntercept w X Y x0) (b - llSlope w X Y x0) hw
  linarith

theorem llQuad_pos {w : Fin n → ℝ} {X : Fin n → ℝ} {x0 u v : ℝ} (hS0 : 0 < llS0 w)
    (hD : 0 < llDet w X x0) (huv : u ≠ 0 ∨ v ≠ 0) : 0 < llQuad w X x0 u v := by
  by_cases hv : v = 0
  · have hu : u ≠ 0 := huv.resolve_right (not_not.mpr hv)
    subst hv
    have : llQuad w X x0 u 0 = llS0 w * u ^ 2 := by unfold llQuad; ring
    rw [this]; positivity
  · have hv2 : 0 < v ^ 2 := by positivity
    have hid : llS0 w * llQuad w X x0 u v =
        (llS0 w * u + llS1 w X x0 * v) ^ 2 + llDet w X x0 * v ^ 2 := by
      unfold llQuad llDet; ring
    have hpos : 0 < llS0 w * llQuad w X x0 u v := by
      rw [hid]; nlinarith [sq_nonneg (llS0 w * u + llS1 w X x0 * v), mul_pos hD hv2]
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hS0.le (neg_nonneg.mpr h)]

/-- Unique minimizer when `D > 0`. -/
theorem ll_unique {w : Fin n → ℝ} (X Y : Fin n → ℝ) (x0 : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hD : 0 < llDet w X x0) (a b : ℝ)
    (h : llObj w X Y x0 a b = llObj w X Y x0 (llIntercept w X Y x0) (llSlope w X Y x0)) :
    a = llIntercept w X Y x0 ∧ b = llSlope w X Y x0 := by
  have hD' : llDet w X x0 ≠ 0 := hD.ne'
  rw [llObj_excess_of_normal w X Y x0 _ _ (ll_normal1 X Y x0 hD') (ll_normal2 X Y x0 hD') a b] at h
  have h0 : llQuad w X x0 (a - llIntercept w X Y x0) (b - llSlope w X Y x0) = 0 := by linarith
  by_contra hne
  have hor : a - llIntercept w X Y x0 ≠ 0 ∨ b - llSlope w X Y x0 ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hne ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have := llQuad_pos (llS0_pos_of_det_pos hw hD) hD hor
  linarith

theorem ll_strict_min {w : Fin n → ℝ} (X Y : Fin n → ℝ) (x0 : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hD : 0 < llDet w X x0) (a b : ℝ)
    (hne : a ≠ llIntercept w X Y x0 ∨ b ≠ llSlope w X Y x0) :
    llObj w X Y x0 (llIntercept w X Y x0) (llSlope w X Y x0) < llObj w X Y x0 a b := by
  have hD' : llDet w X x0 ≠ 0 := hD.ne'
  rw [llObj_excess_of_normal w X Y x0 _ _ (ll_normal1 X Y x0 hD') (ll_normal2 X Y x0 hD') a b]
  have hor : a - llIntercept w X Y x0 ≠ 0 ∨ b - llSlope w X Y x0 ≠ 0 := by
    rcases hne with h | h
    · exact Or.inl (sub_ne_zero.mpr h)
    · exact Or.inr (sub_ne_zero.mpr h)
  have := llQuad_pos (llS0_pos_of_det_pos hw hD) hD hor
  linarith

/-! ### Exact reproduction of linear functions -/

theorem llT0_linear {w X Y : Fin n → ℝ} {α β : ℝ} (hY : ∀ i, Y i = α + β * X i) (x0 : ℝ) :
    llT0 w Y = (α + β * x0) * llS0 w + β * llS1 w X x0 := by
  have key : ∀ i, w i * (α + β * X i) =
      (α + β * x0) * w i + β * (w i * (X i - x0)) := by intro i; ring
  unfold llT0 llS0 llS1
  simp_rw [hY, key]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem llT1_linear {w X Y : Fin n → ℝ} {α β : ℝ} (hY : ∀ i, Y i = α + β * X i) (x0 : ℝ) :
    llT1 w X Y x0 = (α + β * x0) * llS1 w X x0 + β * llS2 w X x0 := by
  have key : ∀ i, w i * (X i - x0) * (α + β * X i) =
      (α + β * x0) * (w i * (X i - x0)) + β * (w i * (X i - x0) ^ 2) := by intro i; ring
  unfold llT1 llS1 llS2
  simp_rw [hY, key]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Zero bias for linear data: the local linear fit recovers `α + β x₀` and `β`. -/
theorem ll_reproduces_linear {w X Y : Fin n → ℝ} {α β : ℝ} (hY : ∀ i, Y i = α + β * X i) (x0 : ℝ)
    (hD : llDet w X x0 ≠ 0) :
    llIntercept w X Y x0 = α + β * x0 ∧ llSlope w X Y x0 = β := by
  constructor
  · unfold llIntercept
    rw [llT0_linear hY x0, llT1_linear hY x0, div_eq_iff hD]
    unfold llDet; ring
  · unfold llSlope
    rw [llT0_linear hY x0, llT1_linear hY x0, div_eq_iff hD]
    unfold llDet; ring

/-- The linear data attain objective value zero at the true line. -/
theorem llObj_linear_zero (w X Y : Fin n → ℝ) {α β : ℝ} (hY : ∀ i, Y i = α + β * X i) (x0 : ℝ) :
    llObj w X Y x0 (α + β * x0) β = 0 := by
  unfold llObj
  apply Finset.sum_eq_zero
  intro i _
  rw [hY]; ring

/-- The local linear fit of linear data has zero objective. -/
theorem ll_fit_zero_of_linear {w X Y : Fin n → ℝ} {α β : ℝ} (hY : ∀ i, Y i = α + β * X i)
    (x0 : ℝ) (hD : llDet w X x0 ≠ 0) :
    llObj w X Y x0 (llIntercept w X Y x0) (llSlope w X Y x0) = 0 := by
  obtain ⟨h1, h2⟩ := ll_reproduces_linear hY x0 hD
  rw [h1, h2]; exact llObj_linear_zero w X Y hY x0

/-- Local linear equals Nadaraya-Watson when the weighted design is balanced around `x₀`. -/
theorem ll_eq_nw_of_balanced {w X Y : Fin n → ℝ} (x0 : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hD : 0 < llDet w X x0) (hS1 : llS1 w X x0 = 0) :
    llIntercept w X Y x0 = nwEst w Y := by
  have hS0 := llS0_pos_of_det_pos hw hD
  have hS2 := llS2_pos_of_det_pos hw hD
  have e : llIntercept w X Y x0 = llT0 w Y / llS0 w := by
    unfold llIntercept llDet
    rw [hS1]
    field_simp
    ring
  rw [e]
  rfl

/-! ### Equivariances -/

theorem llT0_add_const (w Y : Fin n → ℝ) (c : ℝ) :
    llT0 w (fun i => Y i + c) = llT0 w Y + c * llS0 w := by
  unfold llT0 llS0
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring

theorem llT1_add_const (w X Y : Fin n → ℝ) (x0 c : ℝ) :
    llT1 w X (fun i => Y i + c) x0 = llT1 w X Y x0 + c * llS1 w X x0 := by
  unfold llT1 llS1
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring

theorem llT0_smul (w Y : Fin n → ℝ) (a : ℝ) : llT0 w (fun i => a * Y i) = a * llT0 w Y := by
  unfold llT0
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

theorem llT1_smul (w X Y : Fin n → ℝ) (x0 a : ℝ) :
    llT1 w X (fun i => a * Y i) x0 = a * llT1 w X Y x0 := by
  unfold llT1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

theorem llIntercept_add_const {w : Fin n → ℝ} (X Y : Fin n → ℝ) (x0 c : ℝ)
    (hD : llDet w X x0 ≠ 0) :
    llIntercept w X (fun i => Y i + c) x0 = llIntercept w X Y x0 + c := by
  unfold llIntercept
  rw [llT0_add_const, llT1_add_const]
  field_simp
  unfold llDet; ring

theorem llSlope_add_const {w : Fin n → ℝ} (X Y : Fin n → ℝ) (x0 c : ℝ)
    (hD : llDet w X x0 ≠ 0) :
    llSlope w X (fun i => Y i + c) x0 = llSlope w X Y x0 := by
  unfold llSlope
  rw [llT0_add_const, llT1_add_const]
  field_simp
  ring

theorem llIntercept_smul (w X Y : Fin n → ℝ) (x0 a : ℝ) :
    llIntercept w X (fun i => a * Y i) x0 = a * llIntercept w X Y x0 := by
  unfold llIntercept
  rw [llT0_smul, llT1_smul]
  rw [← mul_div_assoc]
  congr 1; ring

theorem llSlope_smul (w X Y : Fin n → ℝ) (x0 a : ℝ) :
    llSlope w X (fun i => a * Y i) x0 = a * llSlope w X Y x0 := by
  unfold llSlope
  rw [llT0_smul, llT1_smul]
  rw [← mul_div_assoc]
  congr 1; ring

theorem llIntercept_shift_design (w X Y : Fin n → ℝ) (x0 c : ℝ) :
    llIntercept w (fun i => X i + c) Y (x0 + c) = llIntercept w X Y x0 := by
  simp only [llIntercept, llDet, llS0, llS1, llS2, llT0, llT1, add_sub_add_right_eq_sub]

theorem llSlope_shift_design (w X Y : Fin n → ℝ) (x0 c : ℝ) :
    llSlope w (fun i => X i + c) Y (x0 + c) = llSlope w X Y x0 := by
  simp only [llSlope, llDet, llS0, llS1, llS2, llT0, llT1, add_sub_add_right_eq_sub]

theorem llIntercept_scale_weights (w X Y : Fin n → ℝ) (x0 : ℝ) {a : ℝ} (ha : a ≠ 0) :
    llIntercept (fun i => a * w i) X Y x0 = llIntercept w X Y x0 := by
  have h0 : llS0 (fun i => a * w i) = a * llS0 w := by
    unfold llS0; rw [Finset.mul_sum]
  have h1 : llS1 (fun i => a * w i) X x0 = a * llS1 w X x0 := by
    unfold llS1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have h2 : llS2 (fun i => a * w i) X x0 = a * llS2 w X x0 := by
    unfold llS2; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have t0 : llT0 (fun i => a * w i) Y = a * llT0 w Y := by
    unfold llT0; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have t1 : llT1 (fun i => a * w i) X Y x0 = a * llT1 w X Y x0 := by
    unfold llT1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  unfold llIntercept llDet
  rw [h0, h1, h2, t0, t1]
  rw [show a * llS2 w X x0 * (a * llT0 w Y) - a * llS1 w X x0 * (a * llT1 w X Y x0) =
      a ^ 2 * (llS2 w X x0 * llT0 w Y - llS1 w X x0 * llT1 w X Y x0) by ring,
    show a * llS0 w * (a * llS2 w X x0) - (a * llS1 w X x0) ^ 2 =
      a ^ 2 * (llS0 w * llS2 w X x0 - llS1 w X x0 ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

/-! ### Linear smoother form -/

/-- Equivalent-kernel weights of the local linear intercept. -/
def llWeight (w X : Fin n → ℝ) (x0 : ℝ) (i : Fin n) : ℝ :=
  w i * (llS2 w X x0 - llS1 w X x0 * (X i - x0)) / llDet w X x0

theorem llIntercept_eq_sum (w X Y : Fin n → ℝ) (x0 : ℝ) :
    llIntercept w X Y x0 = ∑ i, llWeight w X x0 i * Y i := by
  unfold llIntercept llWeight
  have key : ∀ i, w i * (llS2 w X x0 - llS1 w X x0 * (X i - x0)) / llDet w X x0 * Y i =
      (llS2 w X x0 * (w i * Y i) - llS1 w X x0 * (w i * (X i - x0) * Y i)) / llDet w X x0 := by
    intro i; ring
  simp_rw [key]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

theorem llWeight_sum {w : Fin n → ℝ} (X : Fin n → ℝ) (x0 : ℝ) (hD : llDet w X x0 ≠ 0) :
    ∑ i, llWeight w X x0 i = 1 := by
  unfold llWeight
  have key : ∀ i, w i * (llS2 w X x0 - llS1 w X x0 * (X i - x0)) / llDet w X x0 =
      (llS2 w X x0 * w i - llS1 w X x0 * (w i * (X i - x0))) / llDet w X x0 := by
    intro i; ring
  simp_rw [key]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  show (llS2 w X x0 * llS0 w - llS1 w X x0 * llS1 w X x0) / llDet w X x0 = 1
  rw [div_eq_one_iff_eq hD]
  unfold llDet; ring

theorem llWeight_moment {w : Fin n → ℝ} (X : Fin n → ℝ) (x0 : ℝ) :
    ∑ i, llWeight w X x0 i * (X i - x0) = 0 := by
  unfold llWeight
  have key : ∀ i, w i * (llS2 w X x0 - llS1 w X x0 * (X i - x0)) / llDet w X x0 * (X i - x0) =
      (llS2 w X x0 * (w i * (X i - x0)) - llS1 w X x0 * (w i * (X i - x0) ^ 2)) / llDet w X x0 := by
    intro i; ring
  simp_rw [key]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  show (llS2 w X x0 * llS1 w X x0 - llS1 w X x0 * llS2 w X x0) / llDet w X x0 = 0
  have h0 : llS2 w X x0 * llS1 w X x0 - llS1 w X x0 * llS2 w X x0 = 0 := by ring
  rw [h0, zero_div]

end LocalLinear

/-! ## Concrete boundary example -/

section Examples

/-- Design points `0, 1, 2`. -/
def exX : Fin 3 → ℝ := ![0, 1, 2]

/-- Responses `1, 3, 5` `= 1 + 2 X`. -/
def exY : Fin 3 → ℝ := ![1, 3, 5]

/-- Unit weights. -/
def exW : Fin 3 → ℝ := fun _ => 1

/-- Weights `2, 1, 1`. -/
def exW2 : Fin 3 → ℝ := ![2, 1, 1]

theorem exY_linear : ∀ i, exY i = 1 + 2 * exX i := by
  intro i; fin_cases i <;> norm_num [exX, exY]

theorem ex_moments :
    llS0 exW = 3 ∧ llS1 exW exX 0 = 3 ∧ llS2 exW exX 0 = 5 ∧ llT0 exW exY = 9 ∧
      llT1 exW exX exY 0 = 13 ∧ llDet exW exX 0 = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [llDet, llS0, llS1, llS2, llT0, llT1, exW, exX, exY, Fin.sum_univ_three]

theorem ex_moments2 :
    llS0 exW2 = 4 ∧ llS1 exW2 exX 0 = 3 ∧ llS2 exW2 exX 0 = 5 ∧ llT0 exW2 exY = 10 ∧
      llT1 exW2 exX exY 0 = 13 ∧ llDet exW2 exX 0 = 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [llDet, llS0, llS1, llS2, llT0, llT1, exW2, exX, exY, Fin.sum_univ_three]

/-- Local linear is exact at the boundary: intercept `1`. -/
theorem ex_ll_intercept : llIntercept exW exX exY 0 = 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ex_moments
  unfold llIntercept; rw [h5, h2, h3, h1, h4]; norm_num

/-- Local linear is exact at the boundary: slope `2`. -/
theorem ex_ll_slope : llSlope exW exX exY 0 = 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ex_moments
  unfold llSlope; rw [h5, h0, h4, h1, h3]; norm_num

theorem ex_ll_intercept2 : llIntercept exW2 exX exY 0 = 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ex_moments2
  unfold llIntercept; rw [h5, h2, h3, h1, h4]; norm_num

theorem ex_ll_slope2 : llSlope exW2 exX exY 0 = 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ex_moments2
  unfold llSlope; rw [h5, h0, h4, h1, h3]; norm_num

/-- Nadaraya-Watson is biased at the boundary: it returns `3` instead of `1`. -/
theorem ex_nw : nwEst exW exY = 3 := by
  unfold nwEst
  norm_num [exW, exY, Fin.sum_univ_three]

theorem ex_nw_bias : nwEst exW exY - (1 + 2 * 0) = 2 := by
  rw [ex_nw]; norm_num

theorem ex_nw2 : nwEst exW2 exY = 5 / 2 := by
  unfold nwEst
  norm_num [exW2, exY, Fin.sum_univ_three]

theorem ex_nw_ne_truth : nwEst exW exY ≠ 1 + 2 * 0 := by
  rw [ex_nw]; norm_num

/-- Structural proof of the same facts through the general reproduction theorem. -/
theorem ex_ll_exact_structural :
    llIntercept exW exX exY 0 = 1 + 2 * 0 ∧ llSlope exW exX exY 0 = 2 := by
  have hD : llDet exW exX 0 ≠ 0 := by rw [ex_moments.2.2.2.2.2]; norm_num
  exact ll_reproduces_linear exY_linear 0 hD

/-- Balanced design `-1, 0, 1`: local linear and NW agree (`7/3`). -/
theorem ex_balanced :
    llIntercept exW ![(-1 : ℝ), 0, 1] ![(1 : ℝ), 4, 2] 0 = 7 / 3 ∧
      nwEst exW ![(1 : ℝ), 4, 2] = 7 / 3 := by
  constructor
  · unfold llIntercept llDet llS0 llS1 llS2 llT0 llT1
    norm_num [exW, Fin.sum_univ_three]
  · unfold nwEst
    norm_num [exW, Fin.sum_univ_three]

/-- Epanechnikov-weighted local linear regression is also exact on the line (two positive weights). -/
theorem ex_ll_kernel : llIntercept (kerW epanechnikovKernel 2 exX 0) exX exY 0 = 1 := by
  have h0 : kerW epanechnikovKernel 2 exX 0 0 = 3 / 4 := by
    unfold kerW exX; norm_num [epanechnikov_zero]
  have h1 : kerW epanechnikovKernel 2 exX 0 1 = 9 / 16 := by
    unfold kerW exX
    simp only [Matrix.cons_val_one]
    rw [epanechnikov_of_abs_le (by norm_num [abs_of_pos])]; norm_num
  have hD := llDet_pos_of_ne (w := kerW epanechnikovKernel 2 exX 0) exX 0
    (fun i => kerW_nonneg epanechnikov_nonneg 2 exX 0 i) (i := 0) (j := 1)
    (by rw [h0]; norm_num) (by rw [h1]; norm_num) (by norm_num [exX])
  have := (ll_reproduces_linear exY_linear 0 hD.ne').1
  simpa using this

end Examples


end

end StatKit.NonparametricEstimation

