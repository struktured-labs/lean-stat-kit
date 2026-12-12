import Mathlib

/-!
# StatKit.HighDimStats: sparse estimation and high-dimensional LASSO theory

Everything is elementary finite-dimensional real analysis on `Fin p → ℝ` and design matrices
`X : Fin n → Fin p → ℝ`.

* Norms: `l1Norm`, `l2NormSq`, `lInfNorm` (the sup norm `‖v‖` of `Fin p → ℝ`), support
  restrictions `l1NormOn S`, `l2NormSqOn S`, exact Hölder / `ℓ₁`–`ℓ∞` duality, Cauchy-Schwarz
  on a support, support decomposition and the decomposability inequality of the `ℓ₁` norm.
* Soft thresholding: dead zone, oddness, sign preservation, monotonicity, 1-Lipschitz, shrinkage,
  bias `≤ lam`, subgradient (KKT) characterization, unique minimizer of
  `(1/2)(θ - z)^2 + lam |θ|` with exact strong-convexity excess, coordinatewise orthogonal-design LASSO.
* Hard thresholding (exact `ℓ₀` minimizer, zero bias) and the elastic net closed form
  `softThresh lam1 z / (1 + lam2)` with ridge and LASSO special cases.
* General-design LASSO: exact quadratic expansion, convexity, KKT sufficiency with exact excess,
  KKT necessity (directional perturbations), and the null-solution threshold.
* Oracle theory: basic inequality, noise event, cone property, compatibility condition, restricted
  eigenvalue condition, fast-rate prediction / `ℓ₁` / `ℓ₂` bounds.
* Concrete examples at `lam = 1` and a 2-dimensional LASSO with identity design.
-/

namespace StatKit.HighDimStats

open Finset

noncomputable section

variable {n p : ℕ}

/-! ## Norms on `Fin p → ℝ` -/

/-- Euclidean inner product. -/
def dot (u v : Fin p → ℝ) : ℝ := ∑ j, u j * v j

/-- The `ℓ₁` norm. -/
def l1Norm (v : Fin p → ℝ) : ℝ := ∑ j, |v j|

/-- The squared `ℓ₂` norm. -/
def l2NormSq (v : Fin p → ℝ) : ℝ := ∑ j, v j ^ 2

/-- The `ℓ∞` norm: Mathlib's sup norm on `Fin p → ℝ` (equal to `0` when `p = 0`). -/
def lInfNorm (v : Fin p → ℝ) : ℝ := ‖v‖

/-- The `ℓ₁` norm restricted to a coordinate set. -/
def l1NormOn (S : Finset (Fin p)) (v : Fin p → ℝ) : ℝ := ∑ j ∈ S, |v j|

/-- The squared `ℓ₂` norm restricted to a coordinate set. -/
def l2NormSqOn (S : Finset (Fin p)) (v : Fin p → ℝ) : ℝ := ∑ j ∈ S, v j ^ 2

theorem dot_comm (u v : Fin p → ℝ) : dot u v = dot v u := by
  unfold dot; exact sum_congr rfl fun j _ => mul_comm _ _

theorem dot_sub_left (u v w : Fin p → ℝ) : dot (u - v) w = dot u w - dot v w := by
  unfold dot; rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [Pi.sub_apply]; ring

theorem dot_smul_left (t : ℝ) (u w : Fin p → ℝ) : dot (t • u) w = t * dot u w := by
  unfold dot; rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

theorem dot_mul_right (c : ℝ) (u v : Fin p → ℝ) : dot u (fun j => c * v j) = c * dot u v := by
  unfold dot; rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem l1Norm_nonneg (v : Fin p → ℝ) : 0 ≤ l1Norm v := sum_nonneg fun _ _ => abs_nonneg _

theorem l2NormSq_nonneg (v : Fin p → ℝ) : 0 ≤ l2NormSq v := sum_nonneg fun _ _ => sq_nonneg _

theorem lInfNorm_nonneg (v : Fin p → ℝ) : 0 ≤ lInfNorm v := norm_nonneg _

theorem l1NormOn_nonneg (S : Finset (Fin p)) (v : Fin p → ℝ) : 0 ≤ l1NormOn S v :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem l2NormSqOn_nonneg (S : Finset (Fin p)) (v : Fin p → ℝ) : 0 ≤ l2NormSqOn S v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem l1Norm_smul (c : ℝ) (v : Fin p → ℝ) : l1Norm (c • v) = |c| * l1Norm v := by
  unfold l1Norm; rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, abs_mul]

theorem l2NormSq_smul (c : ℝ) (v : Fin p → ℝ) : l2NormSq (c • v) = c ^ 2 * l2NormSq v := by
  unfold l2NormSq; rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]

theorem lInfNorm_smul (c : ℝ) (v : Fin p → ℝ) : lInfNorm (c • v) = |c| * lInfNorm v := by
  unfold lInfNorm; rw [norm_smul, Real.norm_eq_abs]

theorem l1Norm_neg (v : Fin p → ℝ) : l1Norm (-v) = l1Norm v := by
  unfold l1Norm; exact sum_congr rfl fun j _ => by rw [Pi.neg_apply, abs_neg]

theorem l1Norm_add_le (u v : Fin p → ℝ) : l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  unfold l1Norm; rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => abs_add_le _ _

theorem lInfNorm_add_le (u v : Fin p → ℝ) : lInfNorm (u + v) ≤ lInfNorm u + lInfNorm v :=
  norm_add_le _ _

theorem l1Norm_eq_zero_iff (v : Fin p → ℝ) : l1Norm v = 0 ↔ v = 0 := by
  unfold l1Norm
  rw [sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg _]
  constructor
  · intro h; funext j; simpa using h j (mem_univ j)
  · rintro rfl j _; simp

theorem l2NormSq_eq_zero_iff (v : Fin p → ℝ) : l2NormSq v = 0 ↔ v = 0 := by
  unfold l2NormSq
  rw [sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _]
  constructor
  · intro h; funext j; simpa using h j (mem_univ j)
  · rintro rfl j _; simp

theorem lInfNorm_eq_zero_iff (v : Fin p → ℝ) : lInfNorm v = 0 ↔ v = 0 := norm_eq_zero

theorem abs_le_lInfNorm (v : Fin p → ℝ) (j : Fin p) : |v j| ≤ lInfNorm v := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v j

theorem lInfNorm_le_iff {B : ℝ} (hB : 0 ≤ B) (v : Fin p → ℝ) :
    lInfNorm v ≤ B ↔ ∀ j, |v j| ≤ B := by
  unfold lInfNorm; rw [pi_norm_le_iff_of_nonneg hB]; simp only [Real.norm_eq_abs]

theorem lInfNorm_le_l1Norm (v : Fin p → ℝ) : lInfNorm v ≤ l1Norm v :=
  (lInfNorm_le_iff (l1Norm_nonneg v) v).mpr fun j =>
    single_le_sum (f := fun k => |v k|) (fun _ _ => abs_nonneg _) (mem_univ j)

theorem l1Norm_le_card_mul_lInfNorm (v : Fin p → ℝ) : l1Norm v ≤ (p : ℝ) * lInfNorm v := by
  calc l1Norm v = ∑ j, |v j| := rfl
    _ ≤ ∑ _j : Fin p, lInfNorm v := sum_le_sum fun j _ => abs_le_lInfNorm v j
    _ = (p : ℝ) * lInfNorm v := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem l2NormSq_le_l1Norm_mul_lInfNorm (v : Fin p → ℝ) :
    l2NormSq v ≤ l1Norm v * lInfNorm v := by
  unfold l2NormSq l1Norm; rw [sum_mul]
  exact sum_le_sum fun j _ => by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left (abs_le_lInfNorm v j) (abs_nonneg _)

/-! ### Hölder (`ℓ₁`–`ℓ∞` duality) and Cauchy-Schwarz -/

/-- Exact Hölder inequality against any coordinatewise bound. -/
theorem abs_dot_le (u v : Fin p → ℝ) {B : ℝ} (hB : ∀ j, |v j| ≤ B) :
    |dot u v| ≤ l1Norm u * B := by
  unfold dot l1Norm; rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)

theorem dot_le (u v : Fin p → ℝ) {B : ℝ} (hB : ∀ j, |v j| ≤ B) : dot u v ≤ l1Norm u * B :=
  (le_abs_self _).trans (abs_dot_le u v hB)

theorem abs_dot_le_l1_mul_lInf (u v : Fin p → ℝ) : |dot u v| ≤ l1Norm u * lInfNorm v :=
  abs_dot_le u v (abs_le_lInfNorm v)

/-- Cauchy-Schwarz on a support: `‖v_S‖₁² ≤ |S| ‖v_S‖₂²`. -/
theorem l1NormOn_sq_le (S : Finset (Fin p)) (u : Fin p → ℝ) :
    l1NormOn S u ^ 2 ≤ (S.card : ℝ) * l2NormSqOn S u := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => |u j|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  exact h

theorem l1Norm_sq_le (u : Fin p → ℝ) : l1Norm u ^ 2 ≤ (p : ℝ) * l2NormSq u := by
  have h := l1NormOn_sq_le (univ : Finset (Fin p)) u
  rw [card_univ, Fintype.card_fin] at h
  exact h

/-! ### Support decomposition -/

theorem l1Norm_split (S : Finset (Fin p)) (v : Fin p → ℝ) :
    l1Norm v = l1NormOn S v + l1NormOn Sᶜ v :=
  (sum_add_sum_compl S _).symm

theorem l2NormSq_split (S : Finset (Fin p)) (v : Fin p → ℝ) :
    l2NormSq v = l2NormSqOn S v + l2NormSqOn Sᶜ v :=
  (sum_add_sum_compl S _).symm

theorem l1NormOn_le (S : Finset (Fin p)) (v : Fin p → ℝ) : l1NormOn S v ≤ l1Norm v := by
  rw [l1Norm_split S v]; linarith [l1NormOn_nonneg Sᶜ v]

theorem l2NormSqOn_le (S : Finset (Fin p)) (v : Fin p → ℝ) : l2NormSqOn S v ≤ l2NormSq v := by
  rw [l2NormSq_split S v]; linarith [l2NormSqOn_nonneg Sᶜ v]

/-- `βs` is supported in `S`. -/
def SupportIn (S : Finset (Fin p)) (βs : Fin p → ℝ) : Prop := ∀ j, j ∉ S → βs j = 0

theorem l1NormOn_compl_eq_zero {S : Finset (Fin p)} {βs : Fin p → ℝ} (h : SupportIn S βs) :
    l1NormOn Sᶜ βs = 0 :=
  sum_eq_zero fun j hj => by rw [h j (mem_compl.mp hj), abs_zero]

/-- Decomposability of the `ℓ₁` norm: the key inequality behind the LASSO cone. -/
theorem l1_decomp {S : Finset (Fin p)} {βs : Fin p → ℝ} (hsupp : SupportIn S βs)
    (βh : Fin p → ℝ) :
    l1Norm βs - l1Norm βh ≤ l1NormOn S (βh - βs) - l1NormOn Sᶜ (βh - βs) := by
  rw [l1Norm_split S βs, l1Norm_split S βh]
  have h1 := l1NormOn_compl_eq_zero hsupp
  have h2 : l1NormOn Sᶜ βh = l1NormOn Sᶜ (βh - βs) :=
    sum_congr rfl fun j hj => by rw [Pi.sub_apply, hsupp j (mem_compl.mp hj), sub_zero]
  have h3 : l1NormOn S βs - l1NormOn S βh ≤ l1NormOn S (βh - βs) := by
    unfold l1NormOn; rw [← sum_sub_distrib]
    exact sum_le_sum fun j _ => by
      rw [Pi.sub_apply, abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  linarith

/-! ## Soft thresholding -/

/-- Soft thresholding at level `lam`. -/
def softThresh (lam z : ℝ) : ℝ := if lam < z then z - lam else if z < -lam then z + lam else 0

theorem softThresh_of_gt {lam z : ℝ} (h : lam < z) : softThresh lam z = z - lam := ite_eq_left h

theorem softThresh_of_lt_neg {lam z : ℝ} (hlam : 0 ≤ lam) (h : z < -lam) :
    softThresh lam z = z + lam := by
  unfold softThresh; rw [ite_eq_right (by linarith), ite_eq_left h]

/-- Dead zone. -/
theorem softThresh_eq_zero {lam z : ℝ} (h : |z| ≤ lam) : softThresh lam z = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold softThresh; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

theorem softThresh_eq_zero_iff {lam z : ℝ} :
    softThresh lam z = 0 ↔ |z| ≤ lam := by
  refine ⟨fun h => ?_, softThresh_eq_zero⟩
  unfold softThresh at h; rw [abs_le]
  split_ifs at h <;> constructor <;> linarith

theorem softThresh_zero_lam (z : ℝ) : softThresh 0 z = z := by
  unfold softThresh; split_ifs <;> linarith

/-- Oddness. -/
theorem softThresh_neg {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ) :
    softThresh lam (-z) = -softThresh lam z := by
  unfold softThresh; split_ifs <;> linarith

theorem softThresh_nonneg {lam z : ℝ} (hlam : 0 ≤ lam) (hz : 0 ≤ z) : 0 ≤ softThresh lam z := by
  unfold softThresh; split_ifs <;> linarith

theorem softThresh_nonpos {lam z : ℝ} (hlam : 0 ≤ lam) (hz : z ≤ 0) : softThresh lam z ≤ 0 := by
  unfold softThresh; split_ifs <;> linarith

/-- Sign preservation. -/
theorem softThresh_mul_self_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ) :
    0 ≤ softThresh lam z * z := by
  rcases le_total 0 z with h | h
  · exact mul_nonneg (softThresh_nonneg hlam h) h
  · exact mul_nonneg_of_nonpos_of_nonpos (softThresh_nonpos hlam h) h

/-- Monotonicity. -/
theorem softThresh_mono {lam : ℝ} {z1 z2 : ℝ} (h : z1 ≤ z2) :
    softThresh lam z1 ≤ softThresh lam z2 := by
  unfold softThresh; split_ifs <;> linarith

/-- 1-Lipschitz. -/
theorem softThresh_lipschitz {lam : ℝ} (hlam : 0 ≤ lam) (z1 z2 : ℝ) :
    |softThresh lam z1 - softThresh lam z2| ≤ |z1 - z2| := by
  have a1 := le_abs_self (z1 - z2)
  have a2 := neg_le_abs (z1 - z2)
  unfold softThresh; rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-- Shrinkage. -/
theorem abs_softThresh_le {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ) : |softThresh lam z| ≤ |z| := by
  have a1 := le_abs_self z
  have a2 := neg_le_abs z
  have a3 := abs_nonneg z
  unfold softThresh; rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-- The bias of soft thresholding is at most `lam`. -/
theorem abs_softThresh_sub_le {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ) :
    |softThresh lam z - z| ≤ lam := by
  unfold softThresh; rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-- Outside the dead zone the bias is exactly `lam`. -/
theorem abs_softThresh_sub_eq {lam z : ℝ} (hlam : 0 ≤ lam) (h : lam < |z|) :
    |softThresh lam z - z| = lam := by
  rcases lt_abs.mp h with h1 | h1
  · rw [softThresh_of_gt h1, show z - lam - z = -lam by ring, abs_neg, abs_of_nonneg hlam]
  · rw [softThresh_of_lt_neg hlam (by linarith), show z + lam - z = lam by ring,
      abs_of_nonneg hlam]

/-- Subgradient optimality: `z - θ* ∈ lam ∂|θ*|`. -/
theorem softThresh_subgrad {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ) :
    |z - softThresh lam z| ≤ lam ∧
      (z - softThresh lam z) * softThresh lam z = lam * |softThresh lam z| := by
  unfold softThresh
  split_ifs with h1 h2
  · refine ⟨?_, ?_⟩
    · rw [show z - (z - lam) = lam by ring, abs_of_nonneg hlam]
    · rw [abs_of_pos (by linarith : (0 : ℝ) < z - lam)]; ring
  · refine ⟨?_, ?_⟩
    · rw [show z - (z + lam) = -lam by ring, abs_neg, abs_of_nonneg hlam]
    · rw [abs_of_neg (by linarith : z + lam < 0)]; ring
  · refine ⟨?_, by simp⟩
    rw [sub_zero, abs_le]; constructor <;> linarith

/-- The generic excess identity for a penalized quadratic with curvature `c`: if
`g = z - c θs` is a subgradient of `lam |·|` at `θs`, the excess is at least `(c/2)(θ - θs)²`. -/
theorem pen_excess (c lam z θs θ : ℝ) (hg : |z - c * θs| ≤ lam)
    (hc : (z - c * θs) * θs = lam * |θs|) :
    c / 2 * (θ - θs) ^ 2 ≤
      (c / 2 * θ ^ 2 - z * θ + lam * |θ|) - (c / 2 * θs ^ 2 - z * θs + lam * |θs|) := by
  have h1 : (z - c * θs) * θ ≤ lam * |θ| := by
    calc (z - c * θs) * θ ≤ |(z - c * θs) * θ| := le_abs_self _
      _ = |z - c * θs| * |θ| := abs_mul _ _
      _ ≤ lam * |θ| := mul_le_mul_of_nonneg_right hg (abs_nonneg _)
  nlinarith [h1, hc]

/-- The `ℓ₁`-penalized scalar quadratic. -/
def softObj (lam z θ : ℝ) : ℝ := 1 / 2 * (θ - z) ^ 2 + lam * |θ|

theorem softObj_eq (lam z θ : ℝ) :
    softObj lam z θ = (1 / 2 * θ ^ 2 - z * θ + lam * |θ|) + z ^ 2 / 2 := by
  unfold softObj; ring

/-- Exact strong convexity at the soft-thresholding point. -/
theorem softObj_excess {lam : ℝ} (hlam : 0 ≤ lam) (z θ : ℝ) :
    1 / 2 * (θ - softThresh lam z) ^ 2 ≤ softObj lam z θ - softObj lam z (softThresh lam z) := by
  have hs := softThresh_subgrad hlam z
  have e := pen_excess 1 lam z (softThresh lam z) θ (by rw [one_mul]; exact hs.1)
    (by rw [one_mul]; exact hs.2)
  rw [softObj_eq, softObj_eq]; linarith

theorem softObj_min {lam : ℝ} (hlam : 0 ≤ lam) (z θ : ℝ) :
    softObj lam z (softThresh lam z) ≤ softObj lam z θ := by
  have := softObj_excess hlam z θ
  nlinarith [sq_nonneg (θ - softThresh lam z)]

theorem eq_of_sq_le_zero {a b : ℝ} (h : (a - b) ^ 2 ≤ 0) : a = b := by
  have h0 : (a - b) ^ 2 = 0 := le_antisymm h (sq_nonneg _)
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)

/-- Uniqueness of the minimizer. -/
theorem softObj_unique {lam : ℝ} (hlam : 0 ≤ lam) {z θ : ℝ}
    (h : softObj lam z θ ≤ softObj lam z (softThresh lam z)) : θ = softThresh lam z := by
  have := softObj_excess hlam z θ
  exact eq_of_sq_le_zero (by linarith)

theorem softObj_isMin_iff {lam : ℝ} (hlam : 0 ≤ lam) (z θ : ℝ) :
    (∀ θ', softObj lam z θ ≤ softObj lam z θ') ↔ θ = softThresh lam z := by
  constructor
  · intro h; exact softObj_unique hlam (h _)
  · rintro rfl θ'; exact softObj_min hlam z θ'

/-- KKT characterization: the subgradient condition holds exactly at the soft-thresholding point. -/
theorem subgrad_iff_softThresh {lam : ℝ} (hlam : 0 ≤ lam) (z θ : ℝ) :
    (|z - θ| ≤ lam ∧ (z - θ) * θ = lam * |θ|) ↔ θ = softThresh lam z := by
  constructor
  · rintro ⟨h1, h2⟩
    have e := pen_excess 1 lam z θ (softThresh lam z) (by rw [one_mul]; exact h1)
      (by rw [one_mul]; exact h2)
    have := softObj_excess hlam z θ
    rw [softObj_eq, softObj_eq] at this
    exact eq_of_sq_le_zero (by nlinarith)
  · rintro rfl; exact softThresh_subgrad hlam z

/-! ### Coordinatewise soft thresholding: orthogonal-design LASSO -/

/-- Coordinatewise soft thresholding. -/
def softVec (lam : ℝ) (y : Fin p → ℝ) : Fin p → ℝ := fun j => softThresh lam (y j)

/-- Orthogonal-design LASSO objective `(1/2) ‖y - θ‖₂² + lam ‖θ‖₁`. -/
def orthObj (lam : ℝ) (y θ : Fin p → ℝ) : ℝ := 1 / 2 * l2NormSq (y - θ) + lam * l1Norm θ

theorem orthObj_eq_sum (lam : ℝ) (y θ : Fin p → ℝ) :
    orthObj lam y θ = ∑ j, softObj lam (y j) (θ j) := by
  unfold orthObj l2NormSq l1Norm softObj
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [Pi.sub_apply]; ring

theorem orthObj_excess {lam : ℝ} (hlam : 0 ≤ lam) (y θ : Fin p → ℝ) :
    1 / 2 * l2NormSq (θ - softVec lam y) ≤ orthObj lam y θ - orthObj lam y (softVec lam y) := by
  rw [orthObj_eq_sum, orthObj_eq_sum, ← sum_sub_distrib]
  unfold l2NormSq; rw [mul_sum]
  exact sum_le_sum fun j _ => by
    rw [Pi.sub_apply]; exact softObj_excess hlam (y j) (θ j)

theorem orthObj_min {lam : ℝ} (hlam : 0 ≤ lam) (y θ : Fin p → ℝ) :
    orthObj lam y (softVec lam y) ≤ orthObj lam y θ := by
  have := orthObj_excess hlam y θ
  have := l2NormSq_nonneg (θ - softVec lam y)
  linarith

theorem orthObj_unique {lam : ℝ} (hlam : 0 ≤ lam) {y θ : Fin p → ℝ}
    (h : orthObj lam y θ ≤ orthObj lam y (softVec lam y)) : θ = softVec lam y := by
  have h1 := orthObj_excess hlam y θ
  have h2 := l2NormSq_nonneg (θ - softVec lam y)
  have h3 : l2NormSq (θ - softVec lam y) = 0 := by linarith
  exact sub_eq_zero.mp ((l2NormSq_eq_zero_iff _).mp h3)

/-! ## Hard thresholding -/

/-- Hard thresholding at level `lam`. -/
def hardThresh (lam z : ℝ) : ℝ := if lam ≤ |z| then z else 0

/-- The `ℓ₀`-penalized scalar quadratic. -/
def hardObj (lam z θ : ℝ) : ℝ := 1 / 2 * (θ - z) ^ 2 + lam ^ 2 / 2 * (if θ = 0 then 0 else 1)

theorem hardThresh_of_le {lam z : ℝ} (h : lam ≤ |z|) : hardThresh lam z = z := ite_eq_left h

theorem hardThresh_of_lt {lam z : ℝ} (h : |z| < lam) : hardThresh lam z = 0 :=
  ite_eq_right (not_le.mpr h)

/-- Hard thresholding has zero bias outside the dead zone. -/
theorem hardThresh_bias_zero {lam z : ℝ} (h : lam ≤ |z|) : hardThresh lam z - z = 0 := by
  rw [hardThresh_of_le h, sub_self]

/-- Hard thresholding exactly minimizes the `ℓ₀`-penalized objective. -/
theorem hardObj_min {lam : ℝ} (hlam : 0 ≤ lam) (z θ : ℝ) :
    hardObj lam z (hardThresh lam z) ≤ hardObj lam z θ := by
  have hz := sq_abs z
  by_cases h : lam ≤ |z|
  · rw [hardThresh_of_le h]
    have h1 : hardObj lam z z ≤ lam ^ 2 / 2 := by
      unfold hardObj; split_ifs <;> nlinarith [sq_nonneg lam]
    have h2 : lam ^ 2 / 2 ≤ hardObj lam z θ := by
      unfold hardObj; split_ifs with hθ
      · subst hθ; nlinarith [mul_le_mul h h hlam (abs_nonneg z)]
      · nlinarith [sq_nonneg (θ - z)]
    linarith
  · push Not at h
    rw [hardThresh_of_lt h]
    have hz2 := mul_self_lt_mul_self (abs_nonneg z) h
    unfold hardObj
    by_cases hθ : θ = 0
    · subst hθ; exact le_refl _
    · simp only [hθ, ↓reduceIte]
      nlinarith [sq_nonneg (θ - z)]

theorem abs_softThresh_le_abs_hardThresh {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ) :
    |softThresh lam z| ≤ |hardThresh lam z| := by
  by_cases h : lam ≤ |z|
  · rw [hardThresh_of_le h]; exact abs_softThresh_le hlam z
  · push Not at h
    rw [softThresh_eq_zero h.le, abs_zero]; exact abs_nonneg _

/-! ## Elastic net -/

/-- The elastic-net scalar objective. -/
def enetObj (lam1 lam2 z θ : ℝ) : ℝ := 1 / 2 * (θ - z) ^ 2 + lam1 * |θ| + lam2 / 2 * θ ^ 2

/-- The elastic-net closed form `softThresh lam1 z / (1 + lam2)`. -/
def elasticNetThresh (lam1 lam2 z : ℝ) : ℝ := softThresh lam1 z / (1 + lam2)

theorem enetObj_eq (lam1 lam2 z θ : ℝ) :
    enetObj lam1 lam2 z θ = ((1 + lam2) / 2 * θ ^ 2 - z * θ + lam1 * |θ|) + z ^ 2 / 2 := by
  unfold enetObj; ring

theorem enet_subgrad {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (z : ℝ) :
    |z - (1 + lam2) * elasticNetThresh lam1 lam2 z| ≤ lam1 ∧
      (z - (1 + lam2) * elasticNetThresh lam1 lam2 z) * elasticNetThresh lam1 lam2 z =
        lam1 * |elasticNetThresh lam1 lam2 z| := by
  have hpos : 0 < 1 + lam2 := by linarith
  have hne : 1 + lam2 ≠ 0 := hpos.ne'
  have hs := softThresh_subgrad hlam1 z
  have e : (1 + lam2) * elasticNetThresh lam1 lam2 z = softThresh lam1 z := by
    unfold elasticNetThresh; field_simp
  rw [e]
  refine ⟨hs.1, ?_⟩
  unfold elasticNetThresh
  rw [abs_div, abs_of_pos hpos, ← mul_div_assoc, ← mul_div_assoc, hs.2]

/-- Exact strong convexity of the elastic net with curvature `1 + lam2`. -/
theorem enetObj_excess {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (z θ : ℝ) :
    (1 + lam2) / 2 * (θ - elasticNetThresh lam1 lam2 z) ^ 2 ≤
      enetObj lam1 lam2 z θ - enetObj lam1 lam2 z (elasticNetThresh lam1 lam2 z) := by
  have hs := enet_subgrad hlam1 hlam2 z
  have e := pen_excess (1 + lam2) lam1 z (elasticNetThresh lam1 lam2 z) θ hs.1 hs.2
  rw [enetObj_eq, enetObj_eq]; linarith

theorem enetObj_min {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (z θ : ℝ) :
    enetObj lam1 lam2 z (elasticNetThresh lam1 lam2 z) ≤ enetObj lam1 lam2 z θ := by
  have := enetObj_excess hlam1 hlam2 z θ
  have : 0 ≤ (1 + lam2) / 2 * (θ - elasticNetThresh lam1 lam2 z) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

theorem enetObj_unique {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) {z θ : ℝ}
    (h : enetObj lam1 lam2 z θ ≤ enetObj lam1 lam2 z (elasticNetThresh lam1 lam2 z)) :
    θ = elasticNetThresh lam1 lam2 z := by
  have h1 := enetObj_excess hlam1 hlam2 z θ
  have hpos : 0 < (1 + lam2) / 2 := by linarith
  refine eq_of_sq_le_zero ?_
  by_contra hc; push Not at hc
  have := mul_pos hpos hc
  linarith

/-- Ridge special case. -/
theorem elasticNetThresh_ridge (lam2 z : ℝ) : elasticNetThresh 0 lam2 z = z / (1 + lam2) := by
  unfold elasticNetThresh; rw [softThresh_zero_lam]

/-- LASSO special case. -/
theorem elasticNetThresh_lasso (lam1 z : ℝ) : elasticNetThresh lam1 0 z = softThresh lam1 z := by
  unfold elasticNetThresh; rw [add_zero, div_one]

theorem enetObj_lasso (lam1 z θ : ℝ) : enetObj lam1 0 z θ = softObj lam1 z θ := by
  unfold enetObj softObj; ring

/-! ## General-design LASSO -/

/-- `X β`. -/
def matVec (X : Fin n → Fin p → ℝ) (β : Fin p → ℝ) : Fin n → ℝ := fun i => ∑ j, X i j * β j

/-- Residual `y - X β`. -/
def resid (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) : Fin n → ℝ :=
  fun i => y i - matVec X β i

/-- `Xᵀ r`. -/
def corr (X : Fin n → Fin p → ℝ) (r : Fin n → ℝ) : Fin p → ℝ := fun j => ∑ i, X i j * r i

/-- Squared prediction error `‖y - X β‖₂²`. -/
def predErrSq (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) : ℝ :=
  l2NormSq (resid X y β)

/-- The LASSO objective `(1/(2n)) ‖y - X β‖₂² + lam ‖β‖₁`. -/
def lassoObj (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (lam : ℝ) (β : Fin p → ℝ) : ℝ :=
  1 / (2 * (n : ℝ)) * predErrSq X y β + lam * l1Norm β

/-- Negative gradient of the smooth part: `(1/n) Xᵀ (y - X β)`. -/
def grad (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) : Fin p → ℝ :=
  fun j => 1 / (n : ℝ) * corr X (resid X y β) j

/-- LASSO KKT conditions. -/
def IsLassoKKT (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (lam : ℝ) (β : Fin p → ℝ) : Prop :=
  (∀ j, |grad X y β j| ≤ lam) ∧ ∀ j, grad X y β j * β j = lam * |β j|

/-- Global minimizer of the LASSO objective. -/
def IsLassoMin (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (lam : ℝ) (β : Fin p → ℝ) : Prop :=
  ∀ β', lassoObj X y lam β ≤ lassoObj X y lam β'

theorem matVec_add (X : Fin n → Fin p → ℝ) (β δ : Fin p → ℝ) :
    matVec X (β + δ) = matVec X β + matVec X δ := by
  funext i; simp only [matVec, Pi.add_apply, mul_add, sum_add_distrib]

theorem matVec_sub (X : Fin n → Fin p → ℝ) (β δ : Fin p → ℝ) :
    matVec X (β - δ) = matVec X β - matVec X δ := by
  funext i; simp only [matVec, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem matVec_smul (X : Fin n → Fin p → ℝ) (t : ℝ) (d : Fin p → ℝ) :
    matVec X (t • d) = t • matVec X d := by
  funext i; simp only [matVec, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem matVec_zero (X : Fin n → Fin p → ℝ) : matVec X (0 : Fin p → ℝ) = 0 := by
  funext i; simp [matVec]

theorem dot_matVec (X : Fin n → Fin p → ℝ) (r : Fin n → ℝ) (δ : Fin p → ℝ) :
    dot r (matVec X δ) = dot δ (corr X r) := by
  simp only [dot, matVec, corr, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem dot_resid_grad (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (β δ : Fin p → ℝ) :
    1 / (n : ℝ) * dot (resid X y β) (matVec X δ) = dot δ (grad X y β) := by
  rw [dot_matVec]; unfold grad; rw [dot_mul_right]

/-- Exact quadratic expansion of the prediction error. -/
theorem predErrSq_add (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (β δ : Fin p → ℝ) :
    predErrSq X y (β + δ) =
      predErrSq X y β - 2 * dot (resid X y β) (matVec X δ) + l2NormSq (matVec X δ) := by
  simp only [predErrSq, l2NormSq, dot, resid, matVec_add, Pi.add_apply]
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Exact change of the LASSO objective along `δ`. -/
theorem lassoObj_add (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (lam : ℝ) (β δ : Fin p → ℝ) :
    lassoObj X y lam (β + δ) - lassoObj X y lam β =
      -dot δ (grad X y β) + 1 / (2 * (n : ℝ)) * l2NormSq (matVec X δ) +
        lam * (l1Norm (β + δ) - l1Norm β) := by
  have h := dot_resid_grad X y β δ
  unfold lassoObj; rw [predErrSq_add]
  linear_combination (-1 : ℝ) * h

theorem l1Norm_convex {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (u v : Fin p → ℝ) :
    l1Norm (a • u + (1 - a) • v) ≤ a * l1Norm u + (1 - a) * l1Norm v := by
  calc l1Norm (a • u + (1 - a) • v) ≤ l1Norm (a • u) + l1Norm ((1 - a) • v) :=
        l1Norm_add_le _ _
    _ = a * l1Norm u + (1 - a) * l1Norm v := by
      rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg (by linarith)]

theorem predErrSq_convex {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (X : Fin n → Fin p → ℝ)
    (y : Fin n → ℝ) (u v : Fin p → ℝ) :
    predErrSq X y (a • u + (1 - a) • v) ≤ a * predErrSq X y u + (1 - a) * predErrSq X y v := by
  simp only [predErrSq, l2NormSq, resid, matVec_add, matVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    nlinarith [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha1))
      (sq_nonneg (matVec X u i - matVec X v i))]

/-- Convexity of the LASSO objective. -/
theorem lassoObj_convex {lam : ℝ} (hlam : 0 ≤ lam) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (u v : Fin p → ℝ) :
    lassoObj X y lam (a • u + (1 - a) • v) ≤
      a * lassoObj X y lam u + (1 - a) * lassoObj X y lam v := by
  have h1 := mul_le_mul_of_nonneg_left (predErrSq_convex ha ha1 X y u v)
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)))
  have h2 := mul_le_mul_of_nonneg_left (l1Norm_convex ha ha1 u v) hlam
  unfold lassoObj; nlinarith [h1, h2]

theorem dot_eq_of_kkt {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam : ℝ} {βh : Fin p → ℝ}
    (h : IsLassoKKT X y lam βh) : dot βh (grad X y βh) = lam * l1Norm βh := by
  unfold dot l1Norm; rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [mul_comm]; exact h.2 j

/-- KKT sufficiency with exact excess `(1/(2n)) ‖X(β - βh)‖₂²`. -/
theorem kkt_excess {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam : ℝ} {βh : Fin p → ℝ}
    (h : IsLassoKKT X y lam βh) (β : Fin p → ℝ) :
    1 / (2 * (n : ℝ)) * l2NormSq (matVec X (β - βh)) ≤
      lassoObj X y lam β - lassoObj X y lam βh := by
  have e := lassoObj_add X y lam βh (β - βh)
  have hb : βh + (β - βh) = β := by abel
  rw [hb, dot_sub_left, dot_eq_of_kkt h] at e
  have hd := dot_le β (grad X y βh) h.1
  rw [e]; linarith

theorem isLassoMin_of_kkt {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam : ℝ} {βh : Fin p → ℝ}
    (h : IsLassoKKT X y lam βh) : IsLassoMin X y lam βh := fun β => by
  have h1 := kkt_excess h β
  have h2 : 0 ≤ 1 / (2 * (n : ℝ)) * l2NormSq (matVec X (β - βh)) :=
    mul_nonneg (by positivity) (l2NormSq_nonneg _)
  linarith

/-- All LASSO minimizers share the fitted values of a KKT point. -/
theorem fitted_unique {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam : ℝ} {βh β : Fin p → ℝ}
    (hn : 0 < n) (h : IsLassoKKT X y lam βh) (hb : IsLassoMin X y lam β) :
    matVec X β = matVec X βh := by
  have h1 := kkt_excess h β
  have h2 := hb βh
  have hc : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have h3 := l2NormSq_nonneg (matVec X (β - βh))
  have h4 : l2NormSq (matVec X (β - βh)) = 0 := by
    by_contra hne
    have := mul_pos hc (lt_of_le_of_ne h3 (Ne.symm hne))
    linarith
  rw [l2NormSq_eq_zero_iff, matVec_sub] at h4
  exact sub_eq_zero.mp h4

/-- Change of the objective along the ray `βh + t d` at a minimizer. -/
theorem lasso_dir {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam : ℝ} {βh : Fin p → ℝ}
    (h : IsLassoMin X y lam βh) (d : Fin p → ℝ) (t : ℝ) :
    0 ≤ -(t * dot d (grad X y βh)) + t ^ 2 * (1 / (2 * (n : ℝ)) * l2NormSq (matVec X d)) +
      lam * (l1Norm (βh + t • d) - l1Norm βh) := by
  have e := lassoObj_add X y lam βh (t • d)
  rw [dot_smul_left, matVec_smul, l2NormSq_smul] at e
  have := h (βh + t • d)
  linarith

/-- A one-sided first-order limit: `g t ≤ lam t + a t²` on `(0, 1]` forces `g ≤ lam`. -/
theorem le_of_forall_small {g lam a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → g * t ≤ lam * t + a * t ^ 2) : g ≤ lam := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hpos : 0 < a + ε + 1 := by linarith
  have hne : a + ε + 1 ≠ 0 := hpos.ne'
  have ht : 0 < ε / (a + ε + 1) := div_pos hε hpos
  have h1 : ε / (a + ε + 1) * (a + ε + 1) = ε := by field_simp
  generalize ε / (a + ε + 1) = t at ht h1
  have ht1 : t ≤ 1 := by nlinarith
  have h2 := h t ht ht1
  have h3 : g ≤ lam + a * t := by
    by_contra hc; push Not at hc; nlinarith
  nlinarith [mul_pos ht hε]

/-- Standard basis vector. -/
def unitVec (j : Fin p) : Fin p → ℝ := fun k => if k = j then 1 else 0

theorem dot_unitVec (j : Fin p) (v : Fin p → ℝ) : dot (unitVec j) v = v j := by
  simp only [dot, unitVec]
  rw [sum_eq_single j (fun k _ hk => by rw [ite_eq_right hk, zero_mul])
    (fun h => absurd (mem_univ j) h), ite_eq_left rfl, one_mul]

theorem l1Norm_unitVec (j : Fin p) : l1Norm (unitVec j) = 1 := by
  simp only [l1Norm, unitVec]
  rw [sum_eq_single j (fun k _ hk => by rw [ite_eq_right hk, abs_zero])
    (fun h => absurd (mem_univ j) h), ite_eq_left rfl, abs_one]

/-- KKT necessity: every global LASSO minimizer satisfies the KKT conditions. -/
theorem kkt_of_isLassoMin {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam : ℝ} {βh : Fin p → ℝ}
    (hlam : 0 ≤ lam) (h : IsLassoMin X y lam βh) : IsLassoKKT X y lam βh := by
  have hc : ∀ d : Fin p → ℝ, 0 ≤ 1 / (2 * (n : ℝ)) * l2NormSq (matVec X d) :=
    fun d => mul_nonneg (by positivity) (l2NormSq_nonneg _)
  have tri : ∀ (j : Fin p) (t : ℝ), l1Norm (βh + t • unitVec j) ≤ l1Norm βh + |t| := by
    intro j t
    have := l1Norm_add_le βh (t • unitVec j)
    rwa [l1Norm_smul, l1Norm_unitVec, mul_one] at this
  have habs : ∀ j, |grad X y βh j| ≤ lam := by
    intro j
    rw [abs_le]; constructor
    · have : -grad X y βh j ≤ lam := by
        refine le_of_forall_small (hc (unitVec j)) fun s hs _ => ?_
        have h1 := lasso_dir h (unitVec j) (-s)
        have h2 := tri j (-s)
        rw [dot_unitVec] at h1
        rw [abs_neg, abs_of_pos hs] at h2
        nlinarith [mul_le_mul_of_nonneg_left h2 hlam]
      linarith
    · refine le_of_forall_small (hc (unitVec j)) fun s hs _ => ?_
      have h1 := lasso_dir h (unitVec j) s
      have h2 := tri j s
      rw [dot_unitVec] at h1
      rw [abs_of_pos hs] at h2
      nlinarith [mul_le_mul_of_nonneg_left h2 hlam]
  have hdot : lam * l1Norm βh ≤ dot βh (grad X y βh) := by
    refine le_of_forall_small (hc βh) fun s hs hs1 => ?_
    have h1 := lasso_dir h βh (-s)
    have e : βh + (-s) • βh = (1 - s) • βh := by
      funext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, l1Norm_smul, abs_of_nonneg (by linarith)] at h1
    nlinarith [h1]
  refine ⟨habs, ?_⟩
  have hle : ∀ j ∈ (univ : Finset (Fin p)), grad X y βh j * βh j ≤ lam * |βh j| :=
    fun j _ => by
      calc grad X y βh j * βh j ≤ |grad X y βh j * βh j| := le_abs_self _
        _ = |grad X y βh j| * |βh j| := abs_mul _ _
        _ ≤ lam * |βh j| := mul_le_mul_of_nonneg_right (habs j) (abs_nonneg _)
  have hsum : ∑ j, grad X y βh j * βh j = ∑ j, lam * |βh j| := by
    apply le_antisymm (sum_le_sum hle)
    have h1 : dot βh (grad X y βh) = ∑ j, grad X y βh j * βh j :=
      sum_congr rfl fun j _ => mul_comm _ _
    rw [← mul_sum]; unfold l1Norm at hdot; linarith
  intro j
  exact (sum_eq_sum_iff_of_le hle).mp hsum j (mem_univ j)

/-- For `lam ≥ 0`, minimizers are exactly the KKT points. -/
theorem isLassoMin_iff_kkt {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam : ℝ}
    {βh : Fin p → ℝ} (hlam : 0 ≤ lam) : IsLassoMin X y lam βh ↔ IsLassoKKT X y lam βh :=
  ⟨kkt_of_isLassoMin hlam, isLassoMin_of_kkt⟩

theorem grad_zero (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    grad X y 0 = fun j => 1 / (n : ℝ) * corr X y j := by
  have hr : resid X y 0 = y := by funext i; simp [resid, matVec_zero]
  funext j; simp only [grad, hr]

/-- Null-solution threshold: `0` is a LASSO minimizer iff `‖(1/n) Xᵀ y‖∞ ≤ lam`. -/
theorem isLassoMin_zero_iff {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) :
    IsLassoMin X y lam 0 ↔ ∀ j, |1 / (n : ℝ) * corr X y j| ≤ lam := by
  rw [isLassoMin_iff_kkt hlam]
  constructor
  · intro h j; have := h.1 j; rwa [grad_zero] at this
  · intro h; exact ⟨fun j => by rw [grad_zero]; exact h j, fun j => by simp⟩

/-! ## Oracle inequalities -/

/-- The noise event `‖(1/n) Xᵀ ε‖∞ ≤ lam0`. -/
def NoiseEvent (X : Fin n → Fin p → ℝ) (eps : Fin n → ℝ) (lam0 : ℝ) : Prop :=
  ∀ j, |1 / (n : ℝ) * corr X eps j| ≤ lam0

/-- Compatibility condition on the cone `‖δ_{Sᶜ}‖₁ ≤ 3 ‖δ_S‖₁`. -/
def CompatibilityCond (X : Fin n → Fin p → ℝ) (S : Finset (Fin p)) (phi : ℝ) : Prop :=
  0 < phi ∧ ∀ δ : Fin p → ℝ, l1NormOn Sᶜ δ ≤ 3 * l1NormOn S δ →
    phi ^ 2 * l1NormOn S δ ^ 2 ≤ (S.card : ℝ) * (1 / (n : ℝ) * l2NormSq (matVec X δ))

/-- Restricted eigenvalue condition on the same cone. -/
def RECond (X : Fin n → Fin p → ℝ) (S : Finset (Fin p)) (kappa : ℝ) : Prop :=
  0 < kappa ∧ ∀ δ : Fin p → ℝ, l1NormOn Sᶜ δ ≤ 3 * l1NormOn S δ →
    kappa ^ 2 * l2NormSq δ ≤ 1 / (n : ℝ) * l2NormSq (matVec X δ)

variable {X : Fin n → Fin p → ℝ} {y eps : Fin n → ℝ} {lam lam0 : ℝ} {βh βs : Fin p → ℝ}
  {S : Finset (Fin p)}

/-- Basic inequality. -/
theorem basic_ineq (hy : ∀ i, y i = matVec X βs i + eps i) (h : IsLassoMin X y lam βh) :
    1 / (2 * (n : ℝ)) * l2NormSq (matVec X (βh - βs)) + lam * l1Norm βh ≤
      1 / (n : ℝ) * dot (matVec X (βh - βs)) eps + lam * l1Norm βs := by
  have hres : resid X y βs = eps := by funext i; simp only [resid, hy i]; ring
  have e := predErrSq_add X y βs (βh - βs)
  have hb : βs + (βh - βs) = βh := by abel
  rw [hb, hres, dot_comm] at e
  have h1 := h βs
  unfold lassoObj at h1
  rw [e] at h1
  have : 1 / (2 * (n : ℝ)) * (predErrSq X y βs - 2 * dot (matVec X (βh - βs)) eps +
      l2NormSq (matVec X (βh - βs))) = 1 / (2 * (n : ℝ)) * predErrSq X y βs -
      1 / (n : ℝ) * dot (matVec X (βh - βs)) eps +
      1 / (2 * (n : ℝ)) * l2NormSq (matVec X (βh - βs)) := by ring
  linarith

/-- On the noise event the empirical process is bounded by `lam0 ‖δ‖₁`. -/
theorem noise_bound (hnoise : NoiseEvent X eps lam0) (δ : Fin p → ℝ) :
    1 / (n : ℝ) * dot (matVec X δ) eps ≤ lam0 * l1Norm δ := by
  rw [dot_comm, dot_matVec, ← dot_mul_right]
  have := dot_le δ (fun j => 1 / (n : ℝ) * corr X eps j) hnoise
  linarith

/-- The LASSO cone property. -/
theorem lasso_cone (hy : ∀ i, y i = matVec X βs i + eps i) (h : IsLassoMin X y lam βh)
    (hsupp : SupportIn S βs) (hnoise : NoiseEvent X eps lam0) (hlam : 0 ≤ lam)
    (h2 : 2 * lam0 ≤ lam) :
    1 / (n : ℝ) * l2NormSq (matVec X (βh - βs)) + lam * l1NormOn Sᶜ (βh - βs) ≤
      3 * lam * l1NormOn S (βh - βs) := by
  have b := basic_ineq hy h
  have nb := noise_bound hnoise (βh - βs)
  have dc := l1_decomp hsupp βh
  have sp := l1Norm_split S (βh - βs)
  have m1 : lam0 * l1Norm (βh - βs) ≤ lam / 2 * l1Norm (βh - βs) :=
    mul_le_mul_of_nonneg_right (by linarith) (l1Norm_nonneg _)
  have m2 := mul_le_mul_of_nonneg_left dc hlam
  have m3 : lam / 2 * l1Norm (βh - βs) = lam / 2 * (l1NormOn S (βh - βs) + l1NormOn Sᶜ (βh - βs)) :=
    by rw [← sp]
  have m4 : 1 / (n : ℝ) * l2NormSq (matVec X (βh - βs)) =
      2 * (1 / (2 * (n : ℝ)) * l2NormSq (matVec X (βh - βs))) := by ring
  nlinarith

theorem predQ_nonneg (X : Fin n → Fin p → ℝ) (δ : Fin p → ℝ) :
    0 ≤ 1 / (n : ℝ) * l2NormSq (matVec X δ) :=
  mul_nonneg (by positivity) (l2NormSq_nonneg _)

/-- The error lies in the cone `‖δ_{Sᶜ}‖₁ ≤ 3 ‖δ_S‖₁`. -/
theorem lasso_cone_l1 (hy : ∀ i, y i = matVec X βs i + eps i) (h : IsLassoMin X y lam βh)
    (hsupp : SupportIn S βs) (hnoise : NoiseEvent X eps lam0) (hlam : 0 < lam)
    (h2 : 2 * lam0 ≤ lam) :
    l1NormOn Sᶜ (βh - βs) ≤ 3 * l1NormOn S (βh - βs) := by
  have c := lasso_cone hy h hsupp hnoise hlam.le h2
  have hQ := predQ_nonneg X (βh - βs)
  have : lam * l1NormOn Sᶜ (βh - βs) ≤ lam * (3 * l1NormOn S (βh - βs)) := by linarith
  exact le_of_mul_le_mul_left this hlam

theorem lasso_l1_le_four (hy : ∀ i, y i = matVec X βs i + eps i) (h : IsLassoMin X y lam βh)
    (hsupp : SupportIn S βs) (hnoise : NoiseEvent X eps lam0) (hlam : 0 < lam)
    (h2 : 2 * lam0 ≤ lam) :
    l1Norm (βh - βs) ≤ 4 * l1NormOn S (βh - βs) := by
  have c := lasso_cone_l1 hy h hsupp hnoise hlam h2
  rw [l1Norm_split S]; linarith

/-- Prediction plus `ℓ₁` error is controlled by the on-support error. -/
theorem lasso_pred_l1 (hy : ∀ i, y i = matVec X βs i + eps i) (h : IsLassoMin X y lam βh)
    (hsupp : SupportIn S βs) (hnoise : NoiseEvent X eps lam0) (hlam : 0 ≤ lam)
    (h2 : 2 * lam0 ≤ lam) :
    1 / (n : ℝ) * l2NormSq (matVec X (βh - βs)) + lam * l1Norm (βh - βs) ≤
      4 * lam * l1NormOn S (βh - βs) := by
  have c := lasso_cone hy h hsupp hnoise hlam h2
  rw [l1Norm_split S]; nlinarith

theorem lasso_pred_le (hy : ∀ i, y i = matVec X βs i + eps i) (h : IsLassoMin X y lam βh)
    (hsupp : SupportIn S βs) (hnoise : NoiseEvent X eps lam0) (hlam : 0 ≤ lam)
    (h2 : 2 * lam0 ≤ lam) :
    1 / (n : ℝ) * l2NormSq (matVec X (βh - βs)) ≤ 3 * lam * l1NormOn S (βh - βs) := by
  have c := lasso_cone hy h hsupp hnoise hlam h2
  have := mul_nonneg hlam (l1NormOn_nonneg Sᶜ (βh - βs))
  linarith

/-! ### Algebraic oracle lemmas -/

theorem oracle_alg_onS {Qn A s lam phi : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s) (hlam : 0 ≤ lam)
    (hphi : 0 < phi) (h1 : Qn ≤ 3 * lam * A) (h2 : phi ^ 2 * A ^ 2 ≤ s * Qn) :
    A ≤ 3 * lam * s / phi ^ 2 := by
  rw [le_div_iff₀ (pow_pos hphi 2)]
  rcases hA.eq_or_lt with h0 | h0
  · rw [← h0]; nlinarith [mul_nonneg hlam hs]
  · have h3 : phi ^ 2 * A * A ≤ 3 * lam * s * A := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hs]
    have := le_of_mul_le_mul_right h3 h0
    linarith

theorem oracle_alg_pred {Qn A s lam phi : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s) (hlam : 0 ≤ lam)
    (hphi : 0 < phi) (h1 : Qn ≤ 3 * lam * A) (h2 : phi ^ 2 * A ^ 2 ≤ s * Qn) :
    Qn ≤ 9 * lam ^ 2 * s / phi ^ 2 := by
  have hA2 := oracle_alg_onS hA hs hlam hphi h1 h2
  calc Qn ≤ 3 * lam * A := h1
    _ ≤ 3 * lam * (3 * lam * s / phi ^ 2) := mul_le_mul_of_nonneg_left hA2 (by linarith)
    _ = 9 * lam ^ 2 * s / phi ^ 2 := by ring

theorem zero_of_sq_mul_le {phi A s Qn : ℝ} (hphi : 0 < phi) (hs : s = 0)
    (h2 : phi ^ 2 * A ^ 2 ≤ s * Qn) : A = 0 := by
  subst hs
  have h3 : phi ^ 2 * A ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h (pow_pos hphi 2).ne'
  · exact pow_eq_zero_iff two_ne_zero |>.mp h

theorem oracle_alg_l1 {Qn A D s lam phi : ℝ} (hQ : 0 ≤ Qn) (hs : 0 ≤ s) (hphi : 0 < phi)
    (h1 : Qn + lam * D ≤ 4 * lam * A) (h2 : phi ^ 2 * A ^ 2 ≤ s * Qn) :
    lam * D ≤ 4 * lam ^ 2 * s / phi ^ 2 := by
  have hp2 : 0 < phi ^ 2 := pow_pos hphi 2
  rw [le_div_iff₀ hp2]
  rcases hs.eq_or_lt with h0 | h0
  · have hA := zero_of_sq_mul_le hphi h0.symm h2
    subst hA; rw [← h0]
    nlinarith [mul_le_mul_of_nonneg_left h1 hp2.le, mul_nonneg hp2.le hQ]
  · have k1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h0.le hp2.le)
    have k2 := mul_le_mul_of_nonneg_left h2 hp2.le
    have k3 := sq_nonneg (phi ^ 2 * A - 2 * lam * s)
    have : s * (lam * D * phi ^ 2) ≤ s * (4 * lam ^ 2 * s) := by nlinarith
    exact le_of_mul_le_mul_left this h0

theorem oracle_alg_total {Qn A D s lam phi : ℝ} (hQ : 0 ≤ Qn) (hs : 0 ≤ s) (hphi : 0 < phi)
    (h1 : Qn + lam * D ≤ 4 * lam * A) (h2 : phi ^ 2 * A ^ 2 ≤ s * Qn) :
    Qn / 2 + lam * D ≤ 8 * lam ^ 2 * s / phi ^ 2 := by
  have hp2 : 0 < phi ^ 2 := pow_pos hphi 2
  rw [le_div_iff₀ hp2]
  rcases hs.eq_or_lt with h0 | h0
  · have hA := zero_of_sq_mul_le hphi h0.symm h2
    subst hA; rw [← h0]
    nlinarith [mul_le_mul_of_nonneg_left h1 hp2.le, mul_nonneg hp2.le hQ]
  · have k1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h0.le hp2.le)
    have k2 := mul_le_mul_of_nonneg_left h2 hp2.le
    have k3 := sq_nonneg (phi ^ 2 * A - 4 * lam * s)
    have : s * ((Qn / 2 + lam * D) * phi ^ 2) ≤ s * (8 * lam ^ 2 * s) := by nlinarith
    exact le_of_mul_le_mul_left this h0

/-! ### Compatibility oracle inequalities -/

/-- On-support error bound `‖δ_S‖₁ ≤ 3 lam |S| / phi²`. -/
theorem lasso_onS_bound (hy : ∀ i, y i = matVec X βs i + eps i) (h : IsLassoMin X y lam βh)
    (hsupp : SupportIn S βs) (hnoise : NoiseEvent X eps lam0) (hlam : 0 < lam)
    (h2 : 2 * lam0 ≤ lam) {phi : ℝ} (hc : CompatibilityCond X S phi) :
    l1NormOn S (βh - βs) ≤ 3 * lam * S.card / phi ^ 2 :=
  oracle_alg_onS (l1NormOn_nonneg S _) (Nat.cast_nonneg _) hlam.le hc.1
    (lasso_pred_le hy h hsupp hnoise hlam.le h2)
    (hc.2 _ (lasso_cone_l1 hy h hsupp hnoise hlam h2))

/-- Fast-rate prediction bound `(1/n) ‖X δ‖₂² ≤ 9 lam² |S| / phi²`. -/
theorem lasso_pred_bound (hy : ∀ i, y i = matVec X βs i + eps i) (h : IsLassoMin X y lam βh)
    (hsupp : SupportIn S βs) (hnoise : NoiseEvent X eps lam0) (hlam : 0 < lam)
    (h2 : 2 * lam0 ≤ lam) {phi : ℝ} (hc : CompatibilityCond X S phi) :
    1 / (n : ℝ) * l2NormSq (matVec X (βh - βs)) ≤ 9 * lam ^ 2 * S.card / phi ^ 2 :=
  oracle_alg_pred (l1NormOn_nonneg S _) (Nat.cast_nonneg _) hlam.le hc.1
    (lasso_pred_le hy h hsupp hnoise hlam.le h2)
    (hc.2 _ (lasso_cone_l1 hy h hsupp hnoise hlam h2))

/-- `ℓ₁` estimation bound `‖δ‖₁ ≤ 4 lam |S| / phi²`. -/
theorem lasso_l1_bound (hy : ∀ i, y i = matVec X βs i + eps i) (h : IsLassoMin X y lam βh)
    (hsupp : SupportIn S βs) (hnoise : NoiseEvent X eps lam0) (hlam : 0 < lam)
    (h2 : 2 * lam0 ≤ lam) {phi : ℝ} (hc : CompatibilityCond X S phi) :
    l1Norm (βh - βs) ≤ 4 * lam * S.card / phi ^ 2 := by
  have k := oracle_alg_l1 (predQ_nonneg X (βh - βs)) (Nat.cast_nonneg S.card) hc.1
    (lasso_pred_l1 hy h hsupp hnoise hlam.le h2)
    (hc.2 _ (lasso_cone_l1 hy h hsupp hnoise hlam h2))
  rw [show 4 * lam ^ 2 * (S.card : ℝ) / phi ^ 2 = lam * (4 * lam * S.card / phi ^ 2) by ring] at k
  exact le_of_mul_le_mul_left k hlam

/-- Bühlmann-van de Geer oracle inequality in the `1/(2n)` scaling:
`(1/(2n)) ‖X δ‖₂² + lam ‖δ‖₁ ≤ 8 lam² |S| / phi²`. -/
theorem lasso_oracle (hy : ∀ i, y i = matVec X βs i + eps i) (h : IsLassoMin X y lam βh)
    (hsupp : SupportIn S βs) (hnoise : NoiseEvent X eps lam0) (hlam : 0 < lam)
    (h2 : 2 * lam0 ≤ lam) {phi : ℝ} (hc : CompatibilityCond X S phi) :
    1 / (n : ℝ) * l2NormSq (matVec X (βh - βs)) / 2 + lam * l1Norm (βh - βs) ≤
      8 * lam ^ 2 * S.card / phi ^ 2 :=
  oracle_alg_total (predQ_nonneg X (βh - βs)) (Nat.cast_nonneg S.card) hc.1
    (lasso_pred_l1 hy h hsupp hnoise hlam.le h2)
    (hc.2 _ (lasso_cone_l1 hy h hsupp hnoise hlam h2))

/-- Combined bound `(1/n) ‖X δ‖₂² + lam ‖δ‖₁ ≤ 12 lam² |S| / phi²`. -/
theorem lasso_oracle_sum (hy : ∀ i, y i = matVec X βs i + eps i) (h : IsLassoMin X y lam βh)
    (hsupp : SupportIn S βs) (hnoise : NoiseEvent X eps lam0) (hlam : 0 < lam)
    (h2 : 2 * lam0 ≤ lam) {phi : ℝ} (hc : CompatibilityCond X S phi) :
    1 / (n : ℝ) * l2NormSq (matVec X (βh - βs)) + lam * l1Norm (βh - βs) ≤
      12 * lam ^ 2 * S.card / phi ^ 2 := by
  have k1 := lasso_pred_l1 hy h hsupp hnoise hlam.le h2
  have k2 := lasso_onS_bound hy h hsupp hnoise hlam h2 hc
  have k3 := mul_le_mul_of_nonneg_left k2 (by linarith : (0 : ℝ) ≤ 4 * lam)
  calc _ ≤ 4 * lam * l1NormOn S (βh - βs) := k1
    _ ≤ 4 * lam * (3 * lam * S.card / phi ^ 2) := k3
    _ = 12 * lam ^ 2 * S.card / phi ^ 2 := by ring

/-! ### Restricted eigenvalues -/

/-- RE implies compatibility with the same constant. -/
theorem compat_of_RE {kappa : ℝ} (hre : RECond X S kappa) : CompatibilityCond X S kappa := by
  refine ⟨hre.1, fun δ hδ => ?_⟩
  have hs : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  calc kappa ^ 2 * l1NormOn S δ ^ 2 ≤ kappa ^ 2 * ((S.card : ℝ) * l2NormSq δ) :=
        mul_le_mul_of_nonneg_left ((l1NormOn_sq_le S δ).trans
          (mul_le_mul_of_nonneg_left (l2NormSqOn_le S δ) hs)) (sq_nonneg _)
    _ = (S.card : ℝ) * (kappa ^ 2 * l2NormSq δ) := by ring
    _ ≤ (S.card : ℝ) * (1 / (n : ℝ) * l2NormSq (matVec X δ)) :=
        mul_le_mul_of_nonneg_left (hre.2 δ hδ) hs

/-- `ℓ₂` estimation bound under RE: `‖δ‖₂² ≤ 9 lam² |S| / kappa⁴`. -/
theorem lasso_l2_bound (hy : ∀ i, y i = matVec X βs i + eps i) (h : IsLassoMin X y lam βh)
    (hsupp : SupportIn S βs) (hnoise : NoiseEvent X eps lam0) (hlam : 0 < lam)
    (h2 : 2 * lam0 ≤ lam) {kappa : ℝ} (hre : RECond X S kappa) :
    l2NormSq (βh - βs) ≤ 9 * lam ^ 2 * S.card / kappa ^ 4 := by
  have hpred := lasso_pred_bound hy h hsupp hnoise hlam h2 (compat_of_RE hre)
  have hk := hre.2 _ (lasso_cone_l1 hy h hsupp hnoise hlam h2)
  have hk2 : 0 < kappa ^ 2 := pow_pos hre.1 2
  rw [le_div_iff₀ (pow_pos hre.1 4)]
  have := le_trans hk hpred
  rw [le_div_iff₀ hk2] at this
  nlinarith [this]

/-- `‖δ‖₂ ≤ 3 lam √|S| / kappa²`. -/
theorem lasso_l2_norm_bound (hy : ∀ i, y i = matVec X βs i + eps i) (h : IsLassoMin X y lam βh)
    (hsupp : SupportIn S βs) (hnoise : NoiseEvent X eps lam0) (hlam : 0 < lam)
    (h2 : 2 * lam0 ≤ lam) {kappa : ℝ} (hre : RECond X S kappa) :
    Real.sqrt (l2NormSq (βh - βs)) ≤ 3 * lam * Real.sqrt S.card / kappa ^ 2 := by
  have hb := lasso_l2_bound hy h hsupp hnoise hlam h2 hre
  have hs : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hk2 : 0 < kappa ^ 2 := pow_pos hre.1 2
  have e : 9 * lam ^ 2 * (S.card : ℝ) / kappa ^ 4 = (3 * lam * Real.sqrt S.card / kappa ^ 2) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hs]; ring
  rw [e] at hb
  calc Real.sqrt (l2NormSq (βh - βs)) ≤ Real.sqrt ((3 * lam * Real.sqrt S.card / kappa ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt hb
    _ = 3 * lam * Real.sqrt S.card / kappa ^ 2 :=
        Real.sqrt_sq (div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hk2.le)

/-! ## Concrete examples -/

theorem softThresh_ex_three : softThresh 1 3 = 2 := by
  rw [softThresh_of_gt (by norm_num)]; norm_num

theorem softThresh_ex_half : softThresh 1 (1 / 2) = 0 :=
  softThresh_eq_zero (by rw [abs_le]; constructor <;> norm_num)

theorem softThresh_ex_neg : softThresh 1 (-5 / 2) = -3 / 2 := by
  rw [softThresh_of_lt_neg (by norm_num) (by norm_num)]; norm_num

theorem softObj_ex_excess (θ : ℝ) : 1 / 2 * (θ - 2) ^ 2 ≤ softObj 1 3 θ - softObj 1 3 2 := by
  have := softObj_excess (lam := 1) (by norm_num) 3 θ
  rwa [softThresh_ex_three] at this

theorem softObj_ex_min (θ : ℝ) : softObj 1 3 2 ≤ softObj 1 3 θ := by
  have := softObj_min (lam := 1) (by norm_num) 3 θ
  rwa [softThresh_ex_three] at this

theorem hardThresh_ex_three : hardThresh 1 3 = 3 :=
  hardThresh_of_le (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num)

theorem hardThresh_ex_half : hardThresh 1 (1 / 2) = 0 :=
  hardThresh_of_lt (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num)

/-- At `z = 3`: soft thresholding has bias `1`, hard thresholding has bias `0`. -/
theorem soft_hard_ex_bias : softThresh 1 3 - 3 = -1 ∧ hardThresh 1 3 - 3 = 0 := by
  rw [softThresh_ex_three, hardThresh_ex_three]; norm_num

theorem elasticNet_ex : elasticNetThresh 1 1 3 = 1 := by
  unfold elasticNetThresh; rw [softThresh_ex_three]; norm_num

theorem elasticNet_ex_ridge : elasticNetThresh 0 1 3 = 3 / 2 := by
  rw [elasticNetThresh_ridge]; norm_num

theorem enetObj_ex_excess (θ : ℝ) : (θ - 1) ^ 2 ≤ enetObj 1 1 3 θ - enetObj 1 1 3 1 := by
  have := enetObj_excess (lam1 := 1) (lam2 := 1) (by norm_num) (by norm_num) 3 θ
  rw [elasticNet_ex] at this; linarith

/-- Identity design on two coordinates. -/
def exX : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

def exY : Fin 2 → ℝ := ![3, 1 / 2]

def exBetaHat : Fin 2 → ℝ := ![2, 0]

def exBetaStar : Fin 2 → ℝ := ![5 / 2, 0]

def exEps : Fin 2 → ℝ := ![1 / 2, 1 / 2]

def exS : Finset (Fin 2) := {0}

theorem exX_matVec (β : Fin 2 → ℝ) : matVec exX β = β := by
  funext i; simp only [matVec, exX]
  rw [sum_eq_single i (fun k _ hk => by rw [ite_eq_right (Ne.symm hk), zero_mul])
    (fun h => absurd (mem_univ i) h), ite_eq_left rfl, one_mul]

theorem exX_corr (r : Fin 2 → ℝ) : corr exX r = r := by
  funext j; simp only [corr, exX]
  rw [sum_eq_single j (fun k _ hk => by rw [ite_eq_right hk, zero_mul])
    (fun h => absurd (mem_univ j) h), ite_eq_left rfl, one_mul]

theorem ex_grad : grad exX exY exBetaHat = ![1 / 2, 1 / 4] := by
  funext j
  simp only [grad, exX_corr, resid, exX_matVec]
  fin_cases j <;> norm_num [exY, exBetaHat]

theorem ex_kkt : IsLassoKKT exX exY (1 / 2) exBetaHat := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> rw [ex_grad] <;> fin_cases j <;>
    norm_num [exBetaHat, abs_le]

theorem ex_min : IsLassoMin exX exY (1 / 2) exBetaHat := isLassoMin_of_kkt ex_kkt

theorem ex_null_min : IsLassoMin exX exY 2 0 := by
  rw [isLassoMin_zero_iff (by norm_num), exX_corr]
  intro j; fin_cases j <;> norm_num [exY, abs_le]

theorem ex_null_not_min : ¬ IsLassoMin exX exY (1 / 2) 0 := by
  rw [isLassoMin_zero_iff (by norm_num), exX_corr]
  intro h; have := h 0; norm_num [exY, abs_le] at this

theorem ex_model : ∀ i, exY i = matVec exX exBetaStar i + exEps i := by
  intro i; rw [exX_matVec]; fin_cases i <;> norm_num [exY, exBetaStar, exEps]

theorem ex_noise : NoiseEvent exX exEps (1 / 4) := by
  intro j; rw [exX_corr]; fin_cases j <;> norm_num [exEps, abs_le]

theorem ex_supp : SupportIn exS exBetaStar := by
  intro j hj; fin_cases j <;> simp_all [exS, exBetaStar]

theorem ex_RE : RECond exX exS (1 / 2) := by
  refine ⟨by norm_num, fun δ _ => ?_⟩
  rw [exX_matVec]
  have := l2NormSq_nonneg δ
  simp only [Nat.cast_ofNat]
  linarith

theorem ex_l2_value : l2NormSq (exBetaHat - exBetaStar) = 1 / 4 := by
  simp [l2NormSq, Fin.sum_univ_two, exBetaHat, exBetaStar]; norm_num

theorem ex_cone : 1 / (2 : ℕ) * l2NormSq (matVec exX (exBetaHat - exBetaStar)) +
    1 / 2 * l1NormOn exSᶜ (exBetaHat - exBetaStar) ≤
      3 * (1 / 2) * l1NormOn exS (exBetaHat - exBetaStar) :=
  lasso_cone ex_model ex_min ex_supp ex_noise (by norm_num) (by norm_num)

theorem ex_l2_bound : l2NormSq (exBetaHat - exBetaStar) ≤
    9 * (1 / 2 : ℝ) ^ 2 * (exS.card : ℝ) / (1 / 2 : ℝ) ^ 4 :=
  lasso_l2_bound ex_model ex_min ex_supp ex_noise (by norm_num) (by norm_num) ex_RE

theorem ex_l2_bound_value : 9 * (1 / 2 : ℝ) ^ 2 * (exS.card : ℝ) / (1 / 2 : ℝ) ^ 4 = 36 := by
  simp [exS]; norm_num

theorem ex_l1_bound : l1Norm (exBetaHat - exBetaStar) ≤
    4 * (1 / 2 : ℝ) * (exS.card : ℝ) / (1 / 2 : ℝ) ^ 2 :=
  lasso_l1_bound ex_model ex_min ex_supp ex_noise (by norm_num) (by norm_num) (compat_of_RE ex_RE)

theorem ex_l1_value : l1Norm (exBetaHat - exBetaStar) = 1 / 2 := by
  simp [l1Norm, Fin.sum_univ_two, exBetaHat, exBetaStar]; norm_num [abs_of_neg]

end

end StatKit.HighDimStats
