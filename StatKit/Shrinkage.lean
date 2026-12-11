import Mathlib

/-!
# StatKit.Shrinkage: James-Stein shrinkage, SURE, linear shrinkage and diagonal ridge regression

Everything lives in `ℝ^p` represented as `Fin p → ℝ`.

* `sqNorm x = ∑ i, x i ^ 2` (nonnegative, zero iff `x = 0`);
* the radial field `x / ‖x‖²`: exact coordinate partial derivative
  `∂ᵢ (xᵢ / ‖x‖²) = (‖x‖² - 2 xᵢ²) / ‖x‖⁴` (a genuine `HasDerivAt` along the `i`-th coordinate
  line through `Function.update`) and the exact divergence identity `div (x / ‖x‖²) = (p - 2) / ‖x‖²`;
* James-Stein estimator `(1 - c / ‖x‖²) x` and its Stein unbiased risk estimate
  `sureJS σ2 c x = p σ2 - (2 (p - 2) σ2 c - c²) / ‖x‖²`, the exact SURE identity
  `p σ2 - 2 σ2 c div + ‖c x / ‖x‖²‖²`, the exact optimal constant `c* = (p - 2) σ2` with gap
  `(c - c*)² / ‖x‖²`, strict dominance of the MLE risk `p σ2` for `p ≥ 3` and `0 < c < 2 (p-2) σ2`,
  and sharpness at `p = 2` (divergence `0`, SURE `2 σ2 + c² / ‖x‖² ≥ 2 σ2`);
* positive-part James-Stein: vanishes when `‖x‖² < c` (where plain James-Stein flips the sign of
  `x`) and is strictly closer to every `θ` in the half-space `⟨θ, x⟩ ≥ 0`;
* linear shrinkage `α x`: MSE `(1-α)² ‖θ‖² + α² p σ2`, exact optimal factor
  `‖θ‖² / (‖θ‖² + p σ2)` with exact quadratic gap, optimal value and strict dominance of the MLE;
* diagonal ridge regression: bias² + variance decomposition, `λ = 0` recovers OLS, variance
  strictly decreasing, exact derivative `-2 σ2 ∑ 1 / dᵢ⁴` at `λ = 0`, and the Hoerl-Kennard
  existence theorem with an explicit `λ = σ2 / (1 + ‖β‖²)`;
* concrete numerical examples.
-/

namespace StatKit.Shrinkage
open Finset Real

variable {p : ℕ}

/-! ## Squared Euclidean norm -/

/-- Squared Euclidean norm on `Fin p → ℝ`. -/
noncomputable def sqNorm (x : Fin p → ℝ) : ℝ := ∑ i, (x i) ^ 2

theorem sqNorm_nonneg (x : Fin p → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

theorem sqNorm_eq_zero_iff (x : Fin p → ℝ) : sqNorm x = 0 ↔ x = 0 := by
  unfold sqNorm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))]
  constructor
  · intro h
    funext i
    simpa using h i (Finset.mem_univ i)
  · intro h i _
    simp [h]

theorem sqNorm_pos_iff (x : Fin p → ℝ) : 0 < sqNorm x ↔ x ≠ 0 :=
  (sqNorm_nonneg x).lt_iff_ne'.trans (sqNorm_eq_zero_iff x).not

theorem sqNorm_zero : sqNorm (0 : Fin p → ℝ) = 0 := (sqNorm_eq_zero_iff _).mpr rfl

theorem sqNorm_smul (a : ℝ) (x : Fin p → ℝ) : sqNorm (fun i => a * x i) = a ^ 2 * sqNorm x := by
  unfold sqNorm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem sqNorm_neg (x : Fin p → ℝ) : sqNorm (fun i => - x i) = sqNorm x := by
  unfold sqNorm
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Exact expansion `‖a x - θ‖² = a² ‖x‖² - 2 a ⟨θ, x⟩ + ‖θ‖²`. -/
theorem sqNorm_smul_sub (a : ℝ) (x θ : Fin p → ℝ) :
    sqNorm (fun i => a * x i - θ i) = a ^ 2 * sqNorm x - 2 * a * ∑ i, θ i * x i + sqNorm θ := by
  unfold sqNorm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Sum of squares of the other coordinates. -/
noncomputable def restSq (x : Fin p → ℝ) (i : Fin p) : ℝ := ∑ j ∈ Finset.univ.erase i, (x j) ^ 2

theorem sqNorm_split (x : Fin p → ℝ) (i : Fin p) : sqNorm x = (x i) ^ 2 + restSq x i := by
  unfold sqNorm restSq
  exact (Finset.add_sum_erase _ (fun j => x j ^ 2) (Finset.mem_univ i)).symm

theorem restSq_nonneg (x : Fin p → ℝ) (i : Fin p) : 0 ≤ restSq x i :=
  Finset.sum_nonneg (fun j _ => sq_nonneg (x j))

/-! ## The radial field `x / ‖x‖²` and its divergence -/

/-- `i`-th coordinate of the radial field `x / ‖x‖²`. -/
noncomputable def radialCoord (x : Fin p → ℝ) (i : Fin p) : ℝ := x i / sqNorm x

/-- The radial coordinate as a function of `x i` alone, the other coordinates held fixed. -/
noncomputable def radialSlice (x : Fin p → ℝ) (i : Fin p) : ℝ → ℝ :=
  fun t => t / (t ^ 2 + restSq x i)

/-- Exact partial derivative `∂ᵢ (xᵢ / ‖x‖²)`. -/
noncomputable def partialRadial (x : Fin p → ℝ) (i : Fin p) : ℝ :=
  (sqNorm x - 2 * (x i) ^ 2) / (sqNorm x) ^ 2

/-- Divergence of the radial field. -/
noncomputable def divRadial (x : Fin p → ℝ) : ℝ := ∑ i, partialRadial x i

theorem radialSlice_self (x : Fin p → ℝ) (i : Fin p) :
    radialSlice x i (x i) = radialCoord x i := by
  unfold radialSlice radialCoord
  rw [← sqNorm_split]

theorem restSq_update (x : Fin p → ℝ) (i : Fin p) (t : ℝ) :
    restSq (Function.update x i t) i = restSq x i := by
  unfold restSq
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem radialCoord_update (x : Fin p → ℝ) (i : Fin p) (t : ℝ) :
    radialCoord (Function.update x i t) i = radialSlice x i t := by
  unfold radialCoord radialSlice
  rw [sqNorm_split _ i, restSq_update, Function.update_self]

theorem hasDerivAt_radialSlice (x : Fin p → ℝ) (i : Fin p) (h : sqNorm x ≠ 0) :
    HasDerivAt (radialSlice x i) (partialRadial x i) (x i) := by
  have hs : (x i) ^ 2 + restSq x i = sqNorm x := (sqNorm_split x i).symm
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 + restSq x i) (2 * x i) (x i) := by
    have := (hasDerivAt_pow 2 (x i)).add_const (restSq x i)
    convert this using 1
    norm_num
  have hq := (hasDerivAt_id' (x i)).div hd (by rw [hs]; exact h)
  unfold radialSlice partialRadial
  convert hq using 1
  rw [hs]
  ring

/-- The coordinate partial derivative of `xᵢ / ‖x‖²`, as a genuine derivative along the
`i`-th coordinate line `t ↦ Function.update x i t`. -/
theorem hasDerivAt_radialCoord (x : Fin p → ℝ) (i : Fin p) (h : sqNorm x ≠ 0) :
    HasDerivAt (fun t => radialCoord (Function.update x i t) i) (partialRadial x i) (x i) := by
  have e : (fun t => radialCoord (Function.update x i t) i) = radialSlice x i :=
    funext (radialCoord_update x i)
  rw [e]
  exact hasDerivAt_radialSlice x i h

theorem partialRadial_eq (x : Fin p → ℝ) (i : Fin p) (h : sqNorm x ≠ 0) :
    deriv (fun t => radialCoord (Function.update x i t) i) (x i) =
      (sqNorm x - 2 * (x i) ^ 2) / (sqNorm x) ^ 2 :=
  (hasDerivAt_radialCoord x i h).deriv

/-- Exact radial divergence identity `div (x / ‖x‖²) = (p - 2) / ‖x‖²`. -/
theorem divRadial_eq (x : Fin p → ℝ) (h : sqNorm x ≠ 0) :
    divRadial x = ((p : ℝ) - 2) / sqNorm x := by
  unfold divRadial partialRadial
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (∑ i, (x i) ^ 2) = sqNorm x from rfl]
  rw [div_eq_div_iff (pow_ne_zero 2 h) h]
  ring

/-! ## James-Stein and SURE -/

/-- James-Stein estimator `(1 - c / ‖x‖²) x`. -/
noncomputable def jsEst (c : ℝ) (x : Fin p → ℝ) (i : Fin p) : ℝ := (1 - c / sqNorm x) * x i

/-- Stein's unbiased risk estimate of the James-Stein estimator with noise variance `σ2`. -/
noncomputable def sureJS (σ2 c : ℝ) (x : Fin p → ℝ) : ℝ :=
  (p : ℝ) * σ2 - (2 * ((p : ℝ) - 2) * σ2 * c - c ^ 2) / sqNorm x

theorem jsEst_sub_self (c : ℝ) (x : Fin p → ℝ) (i : Fin p) :
    jsEst c x i - x i = -(c * x i / sqNorm x) := by
  unfold jsEst
  ring

theorem sqNorm_shrink (c : ℝ) (x : Fin p → ℝ) (h : sqNorm x ≠ 0) :
    sqNorm (fun i => c * x i / sqNorm x) = c ^ 2 / sqNorm x := by
  have e : (fun i => c * x i / sqNorm x) = fun i => (c / sqNorm x) * x i := by
    funext i
    ring
  rw [e, sqNorm_smul, div_pow, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 2 h) h]
  ring

/-- Exact SURE identity: `p σ2 - 2 σ2 c · div (x/‖x‖²) + ‖c x / ‖x‖²‖²`. -/
theorem sureJS_eq_div (σ2 c : ℝ) (x : Fin p → ℝ) (h : sqNorm x ≠ 0) :
    sureJS σ2 c x =
      (p : ℝ) * σ2 - 2 * σ2 * c * divRadial x + sqNorm (fun i => c * x i / sqNorm x) := by
  rw [divRadial_eq x h, sqNorm_shrink c x h]
  unfold sureJS
  ring

/-- Exact quadratic gap to the optimal constant `c* = (p - 2) σ2`. -/
theorem sureJS_gap (σ2 c : ℝ) (x : Fin p → ℝ) :
    sureJS σ2 c x - sureJS σ2 (((p : ℝ) - 2) * σ2) x =
      (c - ((p : ℝ) - 2) * σ2) ^ 2 / sqNorm x := by
  unfold sureJS
  ring

theorem sureJS_ge_opt (σ2 c : ℝ) (x : Fin p → ℝ) (hS : 0 < sqNorm x) :
    sureJS σ2 (((p : ℝ) - 2) * σ2) x ≤ sureJS σ2 c x := by
  have := sureJS_gap σ2 c x
  have h0 : 0 ≤ (c - ((p : ℝ) - 2) * σ2) ^ 2 / sqNorm x := div_nonneg (sq_nonneg _) hS.le
  linarith

theorem sureJS_gt_opt (σ2 c : ℝ) (x : Fin p → ℝ) (hS : 0 < sqNorm x)
    (hc : c ≠ ((p : ℝ) - 2) * σ2) :
    sureJS σ2 (((p : ℝ) - 2) * σ2) x < sureJS σ2 c x := by
  have := sureJS_gap σ2 c x
  have h0 : 0 < (c - ((p : ℝ) - 2) * σ2) ^ 2 / sqNorm x :=
    div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hc)))) hS
  linarith

theorem sureJS_opt_eq (σ2 : ℝ) (x : Fin p → ℝ) :
    sureJS σ2 (((p : ℝ) - 2) * σ2) x = (p : ℝ) * σ2 - (((p : ℝ) - 2) * σ2) ^ 2 / sqNorm x := by
  unfold sureJS
  ring

theorem sureJS_zero (σ2 : ℝ) (x : Fin p → ℝ) : sureJS σ2 0 x = (p : ℝ) * σ2 := by
  unfold sureJS
  ring

/-- Strict James-Stein SURE dominance of the MLE risk `p σ2` for `p ≥ 3`. -/
theorem sureJS_lt_mle (σ2 c : ℝ) (x : Fin p → ℝ) (_hp : 3 ≤ p) (_hσ : 0 < σ2)
    (hS : 0 < sqNorm x) (hc0 : 0 < c) (hc1 : c < 2 * ((p : ℝ) - 2) * σ2) :
    sureJS σ2 c x < (p : ℝ) * σ2 := by
  unfold sureJS
  have hnum : 0 < 2 * ((p : ℝ) - 2) * σ2 * c - c ^ 2 := by
    nlinarith [mul_pos hc0 (sub_pos.mpr hc1)]
  have := div_pos hnum hS
  linarith

/-- The optimal constant is admissible in `sureJS_lt_mle` when `p ≥ 3`. -/
theorem sureJS_opt_lt_mle (σ2 : ℝ) (x : Fin p → ℝ) (hp : 3 ≤ p) (hσ : 0 < σ2)
    (hS : 0 < sqNorm x) : sureJS σ2 (((p : ℝ) - 2) * σ2) x < (p : ℝ) * σ2 := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hc0 : 0 < ((p : ℝ) - 2) * σ2 := mul_pos (by linarith) hσ
  exact sureJS_lt_mle σ2 _ x hp hσ hS hc0 (by nlinarith)

/-- At `p = 2` the radial field is divergence free. -/
theorem divRadial_two (x : Fin 2 → ℝ) (hS : 0 < sqNorm x) : divRadial x = 0 := by
  rw [divRadial_eq x hS.ne']
  norm_num

theorem sureJS_two (σ2 c : ℝ) (x : Fin 2 → ℝ) :
    sureJS σ2 c x = 2 * σ2 + c ^ 2 / sqNorm x := by
  unfold sureJS
  push_cast
  ring

/-- Sharpness at `p = 2`: no shrinkage constant beats the MLE risk `2 σ2`. -/
theorem sureJS_two_ge_mle (σ2 c : ℝ) (x : Fin 2 → ℝ) (hS : 0 < sqNorm x) :
    2 * σ2 ≤ sureJS σ2 c x := by
  rw [sureJS_two]
  have := div_nonneg (sq_nonneg c) hS.le
  linarith

theorem sureJS_two_gt_mle (σ2 c : ℝ) (x : Fin 2 → ℝ) (hS : 0 < sqNorm x) (hc : c ≠ 0) :
    2 * σ2 < sureJS σ2 c x := by
  rw [sureJS_two]
  have := div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))) hS
  linarith

/-! ## Positive-part James-Stein -/

/-- Positive-part James-Stein estimator `max 0 (1 - c / ‖x‖²) x`. -/
noncomputable def jsPosEst (c : ℝ) (x : Fin p → ℝ) (i : Fin p) : ℝ :=
  max 0 (1 - c / sqNorm x) * x i

theorem shrinkFactor_neg (c : ℝ) (x : Fin p → ℝ) (hS : 0 < sqNorm x) (hc : sqNorm x < c) :
    1 - c / sqNorm x < 0 := by
  rw [sub_neg, one_lt_div hS]
  exact hc

theorem jsPosEst_eq_zero (c : ℝ) (x : Fin p → ℝ) (hS : 0 < sqNorm x) (hc : sqNorm x < c) :
    jsPosEst c x = 0 := by
  funext i
  unfold jsPosEst
  rw [max_eq_left (shrinkFactor_neg c x hS hc).le]
  simp

theorem jsPosEst_of_le (c : ℝ) (x : Fin p → ℝ) (hS : 0 < sqNorm x) (hc : c ≤ sqNorm x) :
    jsPosEst c x = jsEst c x := by
  funext i
  unfold jsPosEst jsEst
  have : 0 ≤ 1 - c / sqNorm x := by
    rw [sub_nonneg, div_le_one hS]
    exact hc
  rw [max_eq_right this]

/-- When `‖x‖² < c` plain James-Stein reverses the direction of `x`:
it is a strictly negative multiple of `x`, with strictly negative inner product with `x`. -/
theorem jsEst_reverses (c : ℝ) (x : Fin p → ℝ) (hS : 0 < sqNorm x) (hc : sqNorm x < c) :
    (∃ k : ℝ, k < 0 ∧ jsEst c x = fun i => k * x i) ∧ ∑ i, jsEst c x i * x i < 0 := by
  have hk := shrinkFactor_neg c x hS hc
  refine ⟨⟨1 - c / sqNorm x, hk, rfl⟩, ?_⟩
  have e : ∑ i, jsEst c x i * x i = (1 - c / sqNorm x) * sqNorm x := by
    unfold jsEst sqNorm
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e]
  exact mul_neg_of_neg_of_pos hk hS

theorem sqNorm_jsPosEst_sub (c : ℝ) (x θ : Fin p → ℝ) (hS : 0 < sqNorm x) (hc : sqNorm x < c) :
    sqNorm (fun i => jsPosEst c x i - θ i) = sqNorm θ := by
  rw [jsPosEst_eq_zero c x hS hc]
  unfold sqNorm
  exact Finset.sum_congr rfl (fun i _ => by simp)

theorem sqNorm_jsEst_sub (c : ℝ) (x θ : Fin p → ℝ) :
    sqNorm (fun i => jsEst c x i - θ i) =
      (1 - c / sqNorm x) ^ 2 * sqNorm x - 2 * (1 - c / sqNorm x) * ∑ i, θ i * x i + sqNorm θ :=
  sqNorm_smul_sub _ x θ

/-- Positive-part James-Stein is strictly closer than James-Stein to every `θ` in the
half-space `⟨θ, x⟩ ≥ 0` whenever `0 < ‖x‖² < c`. -/
theorem jsPosEst_lt_jsEst (c : ℝ) (x θ : Fin p → ℝ) (hθ : 0 ≤ ∑ i, θ i * x i)
    (hS : 0 < sqNorm x) (hc : sqNorm x < c) :
    sqNorm (fun i => jsPosEst c x i - θ i) < sqNorm (fun i => jsEst c x i - θ i) := by
  rw [sqNorm_jsPosEst_sub c x θ hS hc, sqNorm_jsEst_sub]
  have hk := shrinkFactor_neg c x hS hc
  have h1 : 0 < (1 - c / sqNorm x) ^ 2 * sqNorm x := mul_pos (by nlinarith) hS
  have h2 : 0 ≤ -(2 * (1 - c / sqNorm x)) * ∑ i, θ i * x i := mul_nonneg (by linarith) hθ
  nlinarith

/-! ## Linear shrinkage `α x` -/

/-- Mean squared error of `α X` for `X ~ N(θ, σ2 I_p)`. -/
noncomputable def mseLinear (θ : Fin p → ℝ) (σ2 α : ℝ) : ℝ :=
  (1 - α) ^ 2 * sqNorm θ + α ^ 2 * ((p : ℝ) * σ2)

/-- Optimal linear shrinkage factor. -/
noncomputable def optAlpha (θ : Fin p → ℝ) (σ2 : ℝ) : ℝ := sqNorm θ / (sqNorm θ + (p : ℝ) * σ2)

theorem mseLinear_one (θ : Fin p → ℝ) (σ2 : ℝ) : mseLinear θ σ2 1 = (p : ℝ) * σ2 := by
  unfold mseLinear
  ring

theorem mseLinear_zero (θ : Fin p → ℝ) (σ2 : ℝ) : mseLinear θ σ2 0 = sqNorm θ := by
  unfold mseLinear
  ring

theorem mseLinear_nonneg (θ : Fin p → ℝ) (σ2 α : ℝ) (hσ : 0 ≤ σ2) : 0 ≤ mseLinear θ σ2 α := by
  unfold mseLinear
  have := sqNorm_nonneg θ
  have : 0 ≤ (p : ℝ) * σ2 := mul_nonneg (Nat.cast_nonneg p) hσ
  positivity

theorem mseLinear_denom_pos (θ : Fin p → ℝ) (σ2 : ℝ) (hp : 0 < p) (hσ : 0 < σ2) :
    0 < sqNorm θ + (p : ℝ) * σ2 :=
  add_pos_of_nonneg_of_pos (sqNorm_nonneg θ) (mul_pos (Nat.cast_pos.mpr hp) hσ)

/-- Exact quadratic gap to the optimal factor. -/
theorem mseLinear_gap (θ : Fin p → ℝ) (σ2 α : ℝ) (h : sqNorm θ + (p : ℝ) * σ2 ≠ 0) :
    mseLinear θ σ2 α - mseLinear θ σ2 (optAlpha θ σ2) =
      (sqNorm θ + (p : ℝ) * σ2) * (α - optAlpha θ σ2) ^ 2 := by
  unfold mseLinear optAlpha
  field_simp
  ring

theorem mseLinear_ge_opt (θ : Fin p → ℝ) (σ2 α : ℝ) (hp : 0 < p) (hσ : 0 < σ2) :
    mseLinear θ σ2 (optAlpha θ σ2) ≤ mseLinear θ σ2 α := by
  have hD := mseLinear_denom_pos θ σ2 hp hσ
  have := mseLinear_gap θ σ2 α hD.ne'
  have : 0 ≤ (sqNorm θ + (p : ℝ) * σ2) * (α - optAlpha θ σ2) ^ 2 :=
    mul_nonneg hD.le (sq_nonneg _)
  linarith

theorem mseLinear_opt_eq (θ : Fin p → ℝ) (σ2 : ℝ) (h : sqNorm θ + (p : ℝ) * σ2 ≠ 0) :
    mseLinear θ σ2 (optAlpha θ σ2) =
      (sqNorm θ * ((p : ℝ) * σ2)) / (sqNorm θ + (p : ℝ) * σ2) := by
  unfold mseLinear optAlpha
  field_simp
  ring

/-- Strict dominance of the MLE risk by optimal linear shrinkage. -/
theorem mseLinear_opt_lt_mle (θ : Fin p → ℝ) (σ2 : ℝ) (hp : 0 < p) (hσ : 0 < σ2) :
    mseLinear θ σ2 (optAlpha θ σ2) < (p : ℝ) * σ2 := by
  have hD := mseLinear_denom_pos θ σ2 hp hσ
  have hV : 0 < (p : ℝ) * σ2 := mul_pos (Nat.cast_pos.mpr hp) hσ
  rw [mseLinear_opt_eq θ σ2 hD.ne', div_lt_iff₀ hD]
  nlinarith [sqNorm_nonneg θ]

theorem optAlpha_mem (θ : Fin p → ℝ) (σ2 : ℝ) (hp : 0 < p) (hσ : 0 < σ2) :
    0 ≤ optAlpha θ σ2 ∧ optAlpha θ σ2 < 1 := by
  have hD := mseLinear_denom_pos θ σ2 hp hσ
  have hV : 0 < (p : ℝ) * σ2 := mul_pos (Nat.cast_pos.mpr hp) hσ
  unfold optAlpha
  refine ⟨div_nonneg (sqNorm_nonneg θ) hD.le, ?_⟩
  rw [div_lt_one hD]
  linarith

/-! ## Diagonal ridge regression -/

/-- OLS risk with singular values `d`. -/
noncomputable def mseOLS (d : Fin p → ℝ) (σ2 : ℝ) : ℝ := ∑ i, σ2 / (d i) ^ 2

/-- Ridge risk in the diagonal (canonical) design. -/
noncomputable def mseDiagRidge (d β : Fin p → ℝ) (σ2 lam : ℝ) : ℝ :=
  ∑ i, (lam ^ 2 * (β i) ^ 2 + σ2 * (d i) ^ 2) / ((d i) ^ 2 + lam) ^ 2

/-- Squared bias of diagonal ridge. -/
noncomputable def ridgeBiasSq (d β : Fin p → ℝ) (lam : ℝ) : ℝ :=
  ∑ i, lam ^ 2 * (β i) ^ 2 / ((d i) ^ 2 + lam) ^ 2

/-- Variance of diagonal ridge. -/
noncomputable def ridgeVar (d : Fin p → ℝ) (σ2 lam : ℝ) : ℝ :=
  ∑ i, σ2 * (d i) ^ 2 / ((d i) ^ 2 + lam) ^ 2

theorem mseDiagRidge_decomp (d β : Fin p → ℝ) (σ2 lam : ℝ) :
    ridgeBiasSq d β lam + ridgeVar d σ2 lam = mseDiagRidge d β σ2 lam := by
  unfold ridgeBiasSq ridgeVar mseDiagRidge
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem ridgeBiasSq_nonneg (d β : Fin p → ℝ) (lam : ℝ) : 0 ≤ ridgeBiasSq d β lam :=
  Finset.sum_nonneg (fun _ _ =>
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

theorem ridgeVar_nonneg (d : Fin p → ℝ) (σ2 lam : ℝ) (hσ : 0 ≤ σ2) : 0 ≤ ridgeVar d σ2 lam :=
  Finset.sum_nonneg (fun _ _ => div_nonneg (mul_nonneg hσ (sq_nonneg _)) (sq_nonneg _))

theorem ridgeBiasSq_zero (d β : Fin p → ℝ) : ridgeBiasSq d β 0 = 0 := by
  unfold ridgeBiasSq
  simp

theorem ridgeVar_zero (d : Fin p → ℝ) (σ2 : ℝ) (hd : ∀ i, 0 < d i) :
    ridgeVar d σ2 0 = mseOLS d σ2 := by
  unfold ridgeVar mseOLS
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h2 : d i ^ 2 ≠ 0 := pow_ne_zero 2 (hd i).ne'
  rw [add_zero, div_eq_div_iff (pow_ne_zero 2 h2) h2]
  ring

theorem mseDiagRidge_zero (d β : Fin p → ℝ) (σ2 : ℝ) (hd : ∀ i, 0 < d i) :
    mseDiagRidge d β σ2 0 = mseOLS d σ2 := by
  rw [← mseDiagRidge_decomp, ridgeBiasSq_zero, ridgeVar_zero d σ2 hd, zero_add]

theorem mseOLS_pos (d : Fin p → ℝ) (σ2 : ℝ) (hp : 0 < p) (hσ : 0 < σ2) (hd : ∀ i, 0 < d i) :
    0 < mseOLS d σ2 :=
  Finset.sum_pos (fun i _ => div_pos hσ (pow_pos (hd i) 2)) ⟨⟨0, hp⟩, Finset.mem_univ _⟩

/-- The ridge variance is strictly decreasing in the penalty on `λ ≥ 0`. -/
theorem ridgeVar_strictAntiOn (d : Fin p → ℝ) (σ2 : ℝ) (hp : 0 < p) (hσ : 0 < σ2)
    (hd : ∀ i, 0 < d i) : StrictAntiOn (ridgeVar d σ2) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  unfold ridgeVar
  refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i _ => ?_)
  have he : 0 < d i ^ 2 := pow_pos (hd i) 2
  have hA : 0 < (d i ^ 2 + a) ^ 2 := pow_pos (by linarith) 2
  have hB : 0 < (d i ^ 2 + b) ^ 2 := pow_pos (by linarith) 2
  rw [div_lt_div_iff₀ hB hA]
  have hsq : (d i ^ 2 + a) ^ 2 < (d i ^ 2 + b) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hab) (by linarith : 0 < 2 * d i ^ 2 + a + b)]
  exact mul_lt_mul_of_pos_left hsq (mul_pos hσ he)

theorem ridgeBiasSq_monotoneOn (d β : Fin p → ℝ) (hd : ∀ i, 0 < d i) :
    MonotoneOn (ridgeBiasSq d β) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  unfold ridgeBiasSq
  refine Finset.sum_le_sum (fun i _ => ?_)
  have he : 0 < d i ^ 2 := pow_pos (hd i) 2
  have hA : 0 < (d i ^ 2 + a) ^ 2 := pow_pos (by linarith) 2
  have hB : 0 < (d i ^ 2 + b) ^ 2 := pow_pos (by linarith) 2
  rw [div_le_div_iff₀ hA hB]
  -- a² (e + b)² ≤ b² (e + a)²  ⟸  a (e + b) ≤ b (e + a)
  have h1 : a * (d i ^ 2 + b) ≤ b * (d i ^ 2 + a) := by nlinarith
  have h2 : 0 ≤ a * (d i ^ 2 + b) := by positivity
  have h3 : (a * (d i ^ 2 + b)) ^ 2 ≤ (b * (d i ^ 2 + a)) ^ 2 := by nlinarith
  have hb2 := sq_nonneg (β i)
  nlinarith [mul_le_mul_of_nonneg_left h3 hb2]

/-- Derivative of one ridge term `(t² b + s) / (e + t)²`. -/
theorem hasDerivAt_ridgeTerm (b s e l : ℝ) (hel : e + l ≠ 0) :
    HasDerivAt (fun t : ℝ => (t ^ 2 * b + s) / (e + t) ^ 2)
      (2 * (l * b * e - s) / (e + l) ^ 3) l := by
  have hN : HasDerivAt (fun t : ℝ => t ^ 2 * b + s) (2 * l * b) l := by
    have := ((hasDerivAt_pow 2 l).mul_const b).add_const s
    convert this using 1
    norm_num
  have hD : HasDerivAt (fun t : ℝ => (e + t) ^ 2) (2 * (e + l)) l := by
    have := ((hasDerivAt_id' l).const_add e).pow 2
    convert this using 1
    norm_num
  have h := hN.div hD (pow_ne_zero 2 hel)
  convert h using 1
  rw [div_eq_div_iff (pow_ne_zero 3 hel) (pow_ne_zero 2 (pow_ne_zero 2 hel))]
  ring

/-- Exact derivative of the ridge risk at any `λ ≥ 0`. -/
theorem hasDerivAt_mseDiagRidge (d β : Fin p → ℝ) (σ2 : ℝ) (hd : ∀ i, 0 < d i) (l : ℝ)
    (hl : 0 ≤ l) :
    HasDerivAt (mseDiagRidge d β σ2)
      (∑ i, 2 * (l * (β i) ^ 2 * (d i) ^ 2 - σ2 * (d i) ^ 2) / ((d i) ^ 2 + l) ^ 3) l := by
  have e : mseDiagRidge d β σ2 =
      fun t => ∑ i, (t ^ 2 * (β i) ^ 2 + σ2 * (d i) ^ 2) / ((d i) ^ 2 + t) ^ 2 := rfl
  rw [e]
  have h := HasDerivAt.sum (u := Finset.univ) (fun i _ => hasDerivAt_ridgeTerm ((β i) ^ 2)
    (σ2 * (d i) ^ 2) ((d i) ^ 2) l (ne_of_gt (add_pos_of_pos_of_nonneg (pow_pos (hd i) 2) hl)))
  convert h using 1
  funext t
  simp only [Finset.sum_apply]

/-- Exact derivative at `λ = 0`: `-2 σ2 ∑ 1 / dᵢ⁴`. -/
theorem hasDerivAt_mseDiagRidge_zero (d β : Fin p → ℝ) (σ2 : ℝ) (hd : ∀ i, 0 < d i) :
    HasDerivAt (mseDiagRidge d β σ2) (-2 * σ2 * ∑ i, 1 / (d i) ^ 4) 0 := by
  convert hasDerivAt_mseDiagRidge d β σ2 hd 0 le_rfl using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := (hd i).ne'
  rw [add_zero, zero_mul, zero_mul, zero_sub, mul_one_div,
    div_eq_div_iff (pow_ne_zero 4 h) (pow_ne_zero 3 (pow_ne_zero 2 h))]
  ring

theorem deriv_mseDiagRidge_zero_neg (d β : Fin p → ℝ) (σ2 : ℝ) (hp : 0 < p) (hσ : 0 < σ2)
    (hd : ∀ i, 0 < d i) : deriv (mseDiagRidge d β σ2) 0 < 0 := by
  rw [(hasDerivAt_mseDiagRidge_zero d β σ2 hd).deriv]
  have : 0 < ∑ i, 1 / (d i) ^ 4 :=
    Finset.sum_pos (fun i _ => one_div_pos.mpr (pow_pos (hd i) 4)) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  nlinarith

/-- Explicit Hoerl-Kennard penalty `σ2 / (1 + ‖β‖²)`. -/
noncomputable def hkLambda (β : Fin p → ℝ) (σ2 : ℝ) : ℝ := σ2 / (1 + sqNorm β)

theorem hkLambda_pos (β : Fin p → ℝ) (σ2 : ℝ) (hσ : 0 < σ2) : 0 < hkLambda β σ2 :=
  div_pos hσ (by linarith [sqNorm_nonneg β])

/-- One ridge term beats OLS as soon as `0 < λ` and `λ βᵢ² < 2 σ2`. -/
theorem ridgeTerm_lt (b e σ2 l : ℝ) (_hb : 0 ≤ b) (he : 0 < e) (hσ : 0 < σ2) (hl : 0 < l)
    (hlb : l * b < 2 * σ2) : (l ^ 2 * b + σ2 * e) / (e + l) ^ 2 < σ2 / e := by
  rw [div_lt_div_iff₀ (pow_pos (by linarith) 2) he]
  nlinarith [mul_lt_mul_of_pos_left hlb (mul_pos hl he), mul_pos hσ (mul_pos hl hl)]

/-- Explicit Hoerl-Kennard dominance: ridge with `λ = σ2 / (1 + ‖β‖²)` strictly beats OLS. -/
theorem hkLambda_lt_ols (d β : Fin p → ℝ) (σ2 : ℝ) (hp : 0 < p) (hσ : 0 < σ2)
    (hd : ∀ i, 0 < d i) : mseDiagRidge d β σ2 (hkLambda β σ2) < mseOLS d σ2 := by
  unfold mseDiagRidge mseOLS
  refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i _ => ?_)
  have hd2 : 0 < d i ^ 2 := pow_pos (hd i) 2
  have hB := sqNorm_nonneg β
  have hbi : (β i) ^ 2 ≤ sqNorm β :=
    Finset.single_le_sum (f := fun j => (β j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hlb : hkLambda β σ2 * (β i) ^ 2 < 2 * σ2 := by
    unfold hkLambda
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hbi hσ.le]
  exact ridgeTerm_lt ((β i) ^ 2) (d i ^ 2) σ2 (hkLambda β σ2) (sq_nonneg _) hd2 hσ
    (hkLambda_pos β σ2 hσ) hlb

/-- **Hoerl-Kennard existence theorem**: for any `β`, some `λ > 0` strictly beats OLS. -/
theorem exists_ridge_lt_ols (d β : Fin p → ℝ) (σ2 : ℝ) (hp : 0 < p) (hσ : 0 < σ2)
    (hd : ∀ i, 0 < d i) : ∃ lam : ℝ, 0 < lam ∧ mseDiagRidge d β σ2 lam < mseOLS d σ2 :=
  ⟨hkLambda β σ2, hkLambda_pos β σ2 hσ, hkLambda_lt_ols d β σ2 hp hσ hd⟩

/-! ## Concrete examples -/

/-- `x3 = (1, 1, 1)`. -/
noncomputable def x3 : Fin 3 → ℝ := ![1, 1, 1]

/-- `x2 = (1, 1)`. -/
noncomputable def x2 : Fin 2 → ℝ := ![1, 1]

theorem sqNorm_x3 : sqNorm x3 = 3 := by
  norm_num [sqNorm, x3, Fin.sum_univ_three]

theorem sqNorm_x2 : sqNorm x2 = 2 := by
  norm_num [sqNorm, x2, Fin.sum_univ_two]

theorem divRadial_x3 : divRadial x3 = 1 / 3 := by
  rw [divRadial_eq x3 (by rw [sqNorm_x3]; norm_num), sqNorm_x3]
  norm_num

theorem sureJS_x3 : sureJS 1 1 x3 = 8 / 3 := by
  unfold sureJS
  rw [sqNorm_x3]
  norm_num

theorem sureJS_x3_lt : sureJS 1 1 x3 < 3 := by
  rw [sureJS_x3]
  norm_num

theorem divRadial_x2 : divRadial x2 = 0 := by
  rw [divRadial_eq x2 (by rw [sqNorm_x2]; norm_num)]
  norm_num

theorem sureJS_x2 : sureJS 1 1 x2 = 5 / 2 := by
  unfold sureJS
  rw [sqNorm_x2]
  norm_num

theorem sureJS_x2_gt : 2 < sureJS 1 1 x2 := by
  rw [sureJS_x2]
  norm_num

theorem mseLinear_x3 : mseLinear x3 1 (optAlpha x3 1) = 3 / 2 := by
  unfold mseLinear optAlpha
  rw [sqNorm_x3]
  norm_num

/-- `xh = (1/2, 0, 0)` with `‖xh‖² = 1/4 < 1 = c`. -/
noncomputable def xh : Fin 3 → ℝ := ![1 / 2, 0, 0]

/-- `θ0 = (0, 0, 0)`. -/
noncomputable def θ0 : Fin 3 → ℝ := ![0, 0, 0]

theorem sqNorm_xh : sqNorm xh = 1 / 4 := by
  norm_num [sqNorm, xh, Fin.sum_univ_three]

theorem ex_jsPos_err : sqNorm (fun i => jsPosEst 1 xh i - θ0 i) = 0 := by
  rw [jsPosEst_eq_zero 1 xh (by rw [sqNorm_xh]; norm_num) (by rw [sqNorm_xh]; norm_num)]
  norm_num [sqNorm, θ0, Fin.sum_univ_three]

theorem ex_js_err : sqNorm (fun i => jsEst 1 xh i - θ0 i) = 9 / 4 := by
  simp only [jsEst, sqNorm_xh]
  norm_num [sqNorm, xh, θ0, Fin.sum_univ_three]

theorem ex_jsPos_lt_js :
    sqNorm (fun i => jsPosEst 1 xh i - θ0 i) < sqNorm (fun i => jsEst 1 xh i - θ0 i) := by
  rw [ex_jsPos_err, ex_js_err]
  norm_num

/-- `dEx = (1, 2)`, `βEx = (1, 1)`. -/
noncomputable def dEx : Fin 2 → ℝ := ![1, 2]

noncomputable def βEx : Fin 2 → ℝ := ![1, 1]

theorem mseOLS_ex : mseOLS dEx 1 = 5 / 4 := by
  norm_num [mseOLS, dEx, Fin.sum_univ_two]

theorem mseDiagRidge_ex : mseDiagRidge dEx βEx 1 (1 / 2) = 62 / 81 := by
  norm_num [mseDiagRidge, dEx, βEx, Fin.sum_univ_two]

theorem ridge_ex_lt_ols : mseDiagRidge dEx βEx 1 (1 / 2) < mseOLS dEx 1 := by
  rw [mseDiagRidge_ex, mseOLS_ex]
  norm_num

end StatKit.Shrinkage
