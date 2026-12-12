import Mathlib

/-!
# StatKit.KernelMethods: PSD kernels, kernel MMD, and the kernel ridge representer theorem

Exact, finite (sample-level) kernel theory on an arbitrary type α:

* symmetric and positive-semidefinite (PSD) kernels, diagonal non-negativity and the exact kernel
  Cauchy-Schwarz inequality K(x,y)^2 ≤ K(x,x) K(y,y);
* closure: nonnegative constants, finite feature-map inner products, nonnegative combinations,
  pullbacks, diagonal rescalings, cosine normalization (unit diagonal, |K| ≤ 1), products and sums
  of finite feature maps, and hence the polynomial kernel (⟨φ x, φ y⟩ + c)^m for every m;
* the kernel distance K(x,x) - 2 K(x,y) + K(y,y): non-negativity, symmetry, zero diagonal and the
  relaxed triangle inequality;
* the biased two-sample MMD^2: non-negativity for every symmetric PSD kernel (via the PSD form on
  the concatenated sample), symmetry, zero on identical samples, permutation invariance, and the
  exact mean-embedding identity for feature-map kernels;
* kernel ridge regression on Fin d → ℝ: the orthogonal-decomposition (representer) theorem with
  strict improvement, and the exact dual Gram-matrix form of the objective;
* concrete numerical examples.
-/

namespace StatKit.KernelMethods

open Finset

noncomputable section

variable {α β : Type*}

/-! ## Symmetric and PSD kernels -/

/-- A symmetric kernel. -/
def IsSymKernel (K : α → α → ℝ) : Prop := ∀ x y, K x y = K y x

/-- A positive-semidefinite kernel: every finite Gram quadratic form is nonnegative. -/
def IsPSDKernel (K : α → α → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → α) (c : Fin n → ℝ), 0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i) (x j)

variable {K K₁ K₂ : α → α → ℝ}

/-- Diagonal non-negativity (the PSD form with n = 1). -/
theorem psd_diag_nonneg (hK : IsPSDKernel K) (x : α) : 0 ≤ K x x := by
  have h := hK 1 (fun _ => x) (fun _ => 1)
  simpa using h

/-- The two-point PSD form. -/
theorem psd_two (hK : IsPSDKernel K) (x y : α) (a b : ℝ) :
    0 ≤ a * a * K x x + a * b * K x y + (b * a * K y x + b * b * K y y) := by
  have h := hK 2 ![x, y] ![a, b]
  simpa [Fin.sum_univ_two] using h

/-- The two-point PSD form of a symmetric kernel. -/
theorem psd_quad (hS : IsSymKernel K) (hK : IsPSDKernel K) (x y : α) (a b : ℝ) :
    0 ≤ a ^ 2 * K x x + 2 * a * b * K x y + b ^ 2 * K y y := by
  have h := psd_two hK x y a b
  rw [hS y x] at h
  nlinarith [h]

/-- The three-point PSD form of a symmetric kernel. -/
theorem psd_three (hS : IsSymKernel K) (hK : IsPSDKernel K) (x y z : α) (a b c : ℝ) :
    0 ≤ a ^ 2 * K x x + b ^ 2 * K y y + c ^ 2 * K z z + 2 * a * b * K x y + 2 * b * c * K y z
      + 2 * a * c * K x z := by
  have h := hK 3 ![x, y, z] ![a, b, c]
  simp [Fin.sum_univ_three] at h
  rw [hS y x, hS z x, hS z y] at h
  nlinarith [h]

/-- Exact kernel Cauchy-Schwarz: K(x,y)^2 ≤ K(x,x) K(y,y). -/
theorem psd_cauchy_schwarz (hS : IsSymKernel K) (hK : IsPSDKernel K) (x y : α) :
    (K x y) ^ 2 ≤ K x x * K y y := by
  have h1 := psd_quad hS hK x y (K y y) (-K x y)
  have h2 := psd_quad hS hK x y (K x y) (-K x x)
  have h3 := psd_quad hS hK x y 1 (-K x y)
  have hx := psd_diag_nonneg hK x
  have hy := psd_diag_nonneg hK y
  rcases hx.lt_or_eq with hx | hx
  · have e : 0 ≤ K x x * (K x x * K y y - K x y ^ 2) := by nlinarith [h2]
    have := (mul_nonneg_iff_of_pos_left hx).mp e
    linarith
  · rcases hy.lt_or_eq with hy | hy
    · have e : 0 ≤ K y y * (K x x * K y y - K x y ^ 2) := by nlinarith [h1]
      have := (mul_nonneg_iff_of_pos_left hy).mp e
      linarith
    · rw [← hx, ← hy] at h3
      rw [← hx, ← hy]
      nlinarith [h3, sq_nonneg (K x y)]

/-- Cauchy-Schwarz in absolute-value form. -/
theorem psd_abs_le_sqrt (hS : IsSymKernel K) (hK : IsPSDKernel K) (x y : α) :
    |K x y| ≤ Real.sqrt (K x x * K y y) :=
  Real.abs_le_sqrt (psd_cauchy_schwarz hS hK x y)

/-- A PSD kernel with zero diagonal at x vanishes against x. -/
theorem psd_zero_diag (hS : IsSymKernel K) (hK : IsPSDKernel K) (x y : α) (hx : K x x = 0) :
    K x y = 0 := by
  have h := psd_cauchy_schwarz hS hK x y
  rw [hx, zero_mul] at h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h (sq_nonneg _))

/-! ## Closure theorems -/

/-- Nonnegative constant kernels are symmetric. -/
theorem const_sym (c : ℝ) : IsSymKernel (fun _ _ : α => c) := fun _ _ => rfl

/-- The constant kernel quadratic form is (∑ c_i)^2 · a. -/
theorem const_quad {n : ℕ} (c : Fin n → ℝ) (a : ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, c i * c j * a = (∑ i, c i) ^ 2 * a := by
  rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun i _ => by rw [Finset.sum_mul]

/-- Nonnegative constant kernels are PSD. -/
theorem const_psd {a : ℝ} (ha : 0 ≤ a) : IsPSDKernel (fun _ _ : α => a) := by
  intro n x c
  rw [const_quad]
  positivity

/-- Finite feature-map inner-product kernel. -/
def featKernel {ι : Type*} [Fintype ι] (φ : α → ι → ℝ) (x y : α) : ℝ := ∑ k, φ x k * φ y k

theorem featKernel_sym {ι : Type*} [Fintype ι] (φ : α → ι → ℝ) : IsSymKernel (featKernel φ) :=
  fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

/-- Exact sum-of-squares form of the feature-map Gram quadratic form. -/
theorem featKernel_quad {ι : Type*} [Fintype ι] (φ : α → ι → ℝ) {n : ℕ} (x : Fin n → α)
    (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * featKernel φ (x i) (x j) = ∑ k, (∑ i, c i * φ (x i) k) ^ 2 := by
  calc ∑ i, ∑ j, c i * c j * featKernel φ (x i) (x j)
      = ∑ i, ∑ j, ∑ k, (c i * φ (x i) k) * (c j * φ (x j) k) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [featKernel, Finset.mul_sum]
        exact sum_congr rfl fun k _ => by ring
    _ = ∑ i, ∑ k, ∑ j, (c i * φ (x i) k) * (c j * φ (x j) k) :=
        sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, (c i * φ (x i) k) * (c j * φ (x j) k) := Finset.sum_comm
    _ = ∑ k, (∑ i, c i * φ (x i) k) ^ 2 :=
        sum_congr rfl fun k _ => by rw [sq, Finset.sum_mul_sum]

theorem featKernel_psd {ι : Type*} [Fintype ι] (φ : α → ι → ℝ) : IsPSDKernel (featKernel φ) := by
  intro n x c
  rw [featKernel_quad]
  positivity

theorem featKernel_self_nonneg {ι : Type*} [Fintype ι] (φ : α → ι → ℝ) (x : α) :
    0 ≤ featKernel φ x x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

/-- Nonnegative linear combinations of symmetric kernels are symmetric. -/
theorem smul_add_sym (h1 : IsSymKernel K₁) (h2 : IsSymKernel K₂) (a b : ℝ) :
    IsSymKernel (a • K₁ + b • K₂) := by
  intro x y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1 x y, h2 x y]

/-- Nonnegative linear combinations of PSD kernels are PSD. -/
theorem smul_add_psd (h1 : IsPSDKernel K₁) (h2 : IsPSDKernel K₂) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IsPSDKernel (a • K₁ + b • K₂) := by
  intro n x c
  have e : ∑ i, ∑ j, c i * c j * (a • K₁ + b • K₂) (x i) (x j) =
      a * ∑ i, ∑ j, c i * c j * K₁ (x i) (x j) + b * ∑ i, ∑ j, c i * c j * K₂ (x i) (x j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  have := h1 n x c
  have := h2 n x c
  positivity

/-- Sums of PSD kernels are PSD. -/
theorem add_psd (h1 : IsPSDKernel K₁) (h2 : IsPSDKernel K₂) :
    IsPSDKernel (fun x y => K₁ x y + K₂ x y) := by
  have h := smul_add_psd h1 h2 zero_le_one zero_le_one
  intro n x c
  have := h n x c
  simpa using this

/-- Pullback of a symmetric kernel is symmetric. -/
theorem pullback_sym (hS : IsSymKernel K) (f : β → α) : IsSymKernel (fun x y => K (f x) (f y)) :=
  fun x y => hS (f x) (f y)

/-- Pullback of a PSD kernel is PSD. -/
theorem pullback_psd (hK : IsPSDKernel K) (f : β → α) : IsPSDKernel (fun x y => K (f x) (f y)) :=
  fun n x c => hK n (fun i => f (x i)) c

/-- Diagonal rescaling of a symmetric kernel is symmetric. -/
theorem rescale_sym (hS : IsSymKernel K) (g : α → ℝ) : IsSymKernel (fun x y => g x * g y * K x y) :=
  fun x y => by simp only [hS x y]; ring

/-- Diagonal rescaling of a PSD kernel is PSD. -/
theorem rescale_psd (hK : IsPSDKernel K) (g : α → ℝ) : IsPSDKernel (fun x y => g x * g y * K x y) := by
  intro n x c
  refine le_of_le_of_eq (hK n x fun i => c i * g (x i)) ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Cosine-normalized kernel. -/
def normKernel (K : α → α → ℝ) (x y : α) : ℝ := K x y / Real.sqrt (K x x * K y y)

theorem normKernel_eq_rescale (hpos : ∀ x, 0 < K x x) :
    normKernel K = fun x y => (1 / Real.sqrt (K x x)) * (1 / Real.sqrt (K y y)) * K x y := by
  funext x y
  rw [normKernel, Real.sqrt_mul (hpos x).le]
  ring

theorem normKernel_sym (hS : IsSymKernel K) : IsSymKernel (normKernel K) := by
  intro x y
  rw [normKernel, normKernel, hS x y, mul_comm (K x x)]

theorem normKernel_psd (hK : IsPSDKernel K) (hpos : ∀ x, 0 < K x x) :
    IsPSDKernel (normKernel K) := by
  rw [normKernel_eq_rescale hpos]
  exact rescale_psd hK (fun x => 1 / Real.sqrt (K x x))

theorem normKernel_diag (hpos : ∀ x, 0 < K x x) (x : α) : normKernel K x x = 1 := by
  rw [normKernel, Real.sqrt_mul_self (hpos x).le]
  exact div_self (hpos x).ne'

theorem normKernel_abs_le_one (hS : IsSymKernel K) (hK : IsPSDKernel K) (hpos : ∀ x, 0 < K x x)
    (x y : α) : |normKernel K x y| ≤ 1 := by
  have hs : 0 < Real.sqrt (K x x * K y y) := Real.sqrt_pos.mpr (mul_pos (hpos x) (hpos y))
  rw [normKernel, abs_div, abs_of_pos hs, div_le_one hs]
  exact psd_abs_le_sqrt hS hK x y

theorem normKernel_le_one (hS : IsSymKernel K) (hK : IsPSDKernel K) (hpos : ∀ x, 0 < K x x)
    (x y : α) : normKernel K x y ≤ 1 :=
  (le_abs_self _).trans (normKernel_abs_le_one hS hK hpos x y)

theorem neg_one_le_normKernel (hS : IsSymKernel K) (hK : IsPSDKernel K) (hpos : ∀ x, 0 < K x x)
    (x y : α) : -1 ≤ normKernel K x y :=
  (abs_le.mp (normKernel_abs_le_one hS hK hpos x y)).1

/-! ## Finite feature maps: products, sums, polynomial kernels -/

/-- K has a finite-dimensional feature map. -/
def HasFeatureMap (K : α → α → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (φ : α → ι → ℝ), ∀ x y, K x y = ∑ k, φ x k * φ y k

theorem HasFeatureMap.eq_featKernel (h : HasFeatureMap K) :
    ∃ (ι : Type) (_ : Fintype ι) (φ : α → ι → ℝ), K = featKernel φ := by
  obtain ⟨ι, _, φ, hφ⟩ := h
  exact ⟨ι, inferInstance, φ, funext fun x => funext fun y => hφ x y⟩

theorem HasFeatureMap.isSym (h : HasFeatureMap K) : IsSymKernel K := by
  obtain ⟨ι, _, φ, rfl⟩ := h.eq_featKernel
  exact featKernel_sym φ

theorem HasFeatureMap.isPSD (h : HasFeatureMap K) : IsPSDKernel K := by
  obtain ⟨ι, _, φ, rfl⟩ := h.eq_featKernel
  exact featKernel_psd φ

theorem hasFeatureMap_featKernel {ι : Type} [Fintype ι] (φ : α → ι → ℝ) :
    HasFeatureMap (featKernel φ) :=
  ⟨ι, inferInstance, φ, fun _ _ => rfl⟩

theorem hasFeatureMap_const {a : ℝ} (ha : 0 ≤ a) : HasFeatureMap (fun _ _ : α => a) :=
  ⟨Unit, inferInstance, fun _ _ => Real.sqrt a, fun _ _ => by simp [Real.mul_self_sqrt ha]⟩

theorem HasFeatureMap.add (h1 : HasFeatureMap K₁) (h2 : HasFeatureMap K₂) :
    HasFeatureMap (fun x y => K₁ x y + K₂ x y) := by
  obtain ⟨ι₁, _, φ₁, h₁⟩ := h1
  obtain ⟨ι₂, _, φ₂, h₂⟩ := h2
  refine ⟨ι₁ ⊕ ι₂, inferInstance, fun x => Sum.elim (φ₁ x) (φ₂ x), fun x y => ?_⟩
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h₁, h₂]

theorem HasFeatureMap.mul (h1 : HasFeatureMap K₁) (h2 : HasFeatureMap K₂) :
    HasFeatureMap (fun x y => K₁ x y * K₂ x y) := by
  obtain ⟨ι₁, _, φ₁, h₁⟩ := h1
  obtain ⟨ι₂, _, φ₂, h₂⟩ := h2
  refine ⟨ι₁ × ι₂, inferInstance, fun x k => φ₁ x k.1 * φ₂ x k.2, fun x y => ?_⟩
  show K₁ x y * K₂ x y = _
  rw [h₁, h₂, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem HasFeatureMap.smul (h : HasFeatureMap K) {a : ℝ} (ha : 0 ≤ a) :
    HasFeatureMap (fun x y => a * K x y) :=
  (hasFeatureMap_const ha).mul h

theorem HasFeatureMap.pow (h : HasFeatureMap K) : ∀ m : ℕ, HasFeatureMap (fun x y => K x y ^ m)
  | 0 => by
      have e : (fun x y => K x y ^ 0) = fun _ _ : α => (1 : ℝ) := by funext x y; simp
      rw [e]
      exact hasFeatureMap_const zero_le_one
  | m + 1 => by
      have e : (fun x y => K x y ^ (m + 1)) = fun x y => K x y ^ m * K x y := by
        funext x y; ring
      rw [e]
      exact (h.pow m).mul h

/-- Products of PSD feature-map kernels are PSD (Schur product, finite feature maps). -/
theorem featKernel_mul_psd {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (φ₁ : α → ι₁ → ℝ)
    (φ₂ : α → ι₂ → ℝ) : IsPSDKernel (fun x y => featKernel φ₁ x y * featKernel φ₂ x y) :=
  ((hasFeatureMap_featKernel φ₁).mul (hasFeatureMap_featKernel φ₂)).isPSD

/-- Polynomial kernel (⟨φ x, φ y⟩ + c)^m. -/
def polyKernel {d : ℕ} (φ : α → Fin d → ℝ) (c : ℝ) (m : ℕ) (x y : α) : ℝ :=
  (featKernel φ x y + c) ^ m

theorem polyKernel_hasFeatureMap {d : ℕ} (φ : α → Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    HasFeatureMap (polyKernel φ c m) :=
  ((hasFeatureMap_featKernel φ).add (hasFeatureMap_const hc)).pow m

theorem polyKernel_sym {d : ℕ} (φ : α → Fin d → ℝ) (c : ℝ) (m : ℕ) :
    IsSymKernel (polyKernel φ c m) := by
  intro x y
  rw [polyKernel, polyKernel, featKernel_sym φ x y]

theorem polyKernel_psd {d : ℕ} (φ : α → Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    IsPSDKernel (polyKernel φ c m) :=
  (polyKernel_hasFeatureMap φ hc m).isPSD

theorem polyKernel_zero {d : ℕ} (φ : α → Fin d → ℝ) (c : ℝ) (x y : α) :
    polyKernel φ c 0 x y = 1 := by
  simp [polyKernel]

theorem polyKernel_succ {d : ℕ} (φ : α → Fin d → ℝ) (c : ℝ) (m : ℕ) (x y : α) :
    polyKernel φ c (m + 1) x y = polyKernel φ c m x y * (featKernel φ x y + c) := by
  simp [polyKernel, pow_succ]

/-! ## Kernel distance -/

/-- Squared kernel (feature-space) distance. -/
def kernelDistSq (K : α → α → ℝ) (x y : α) : ℝ := K x x - 2 * K x y + K y y

theorem kernelDistSq_nonneg (hS : IsSymKernel K) (hK : IsPSDKernel K) (x y : α) :
    0 ≤ kernelDistSq K x y := by
  have h := psd_quad hS hK x y 1 (-1)
  rw [kernelDistSq]
  linarith

theorem kernelDistSq_symm (hS : IsSymKernel K) (x y : α) : kernelDistSq K x y = kernelDistSq K y x := by
  rw [kernelDistSq, kernelDistSq, hS x y]
  ring

theorem kernelDistSq_self (x : α) : kernelDistSq K x x = 0 := by
  rw [kernelDistSq]
  ring

/-- Relaxed triangle inequality (the PSD form at weights 1, -2, 1). -/
theorem kernelDistSq_triangle (hS : IsSymKernel K) (hK : IsPSDKernel K) (x y z : α) :
    kernelDistSq K x z ≤ 2 * (kernelDistSq K x y + kernelDistSq K y z) := by
  have h := psd_three hS hK x y z 1 (-2) 1
  simp only [kernelDistSq]
  linarith

theorem featKernel_distSq {ι : Type*} [Fintype ι] (φ : α → ι → ℝ) (x y : α) :
    kernelDistSq (featKernel φ) x y = ∑ k, (φ x k - φ y k) ^ 2 := by
  simp only [kernelDistSq, featKernel, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-! ## Biased two-sample MMD^2 -/

/-- Biased (V-statistic) squared maximum mean discrepancy. -/
def mmdSq (K : α → α → ℝ) {m n : ℕ} (x : Fin m → α) (y : Fin n → α) : ℝ :=
  (∑ i, ∑ j, K (x i) (x j)) / (m : ℝ) ^ 2 - 2 * (∑ i, ∑ j, K (x i) (y j)) / ((m : ℝ) * (n : ℝ))
    + (∑ i, ∑ j, K (y i) (y j)) / (n : ℝ) ^ 2

theorem cross_sum_swap (hS : IsSymKernel K) {m n : ℕ} (x : Fin m → α) (y : Fin n → α) :
    ∑ i, ∑ j, K (y i) (x j) = ∑ i, ∑ j, K (x i) (y j) := by
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hS _ _

/-- MMD^2 is nonnegative for every symmetric PSD kernel (PSD form on the concatenated sample). -/
theorem mmdSq_nonneg (hS : IsSymKernel K) (hK : IsPSDKernel K) {m n : ℕ} (x : Fin m → α)
    (y : Fin n → α) : 0 ≤ mmdSq K x y := by
  have h := hK (m + n) (Fin.append x y)
    (Fin.append (fun _ => 1 / (m : ℝ)) (fun _ => -(1 / (n : ℝ))))
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_add_distrib,
    ← Finset.mul_sum] at h
  rw [cross_sum_swap hS x y] at h
  unfold mmdSq
  convert h using 1
  ring

/-- MMD^2 is nonnegative (statement with positive sample sizes). -/
theorem mmdSq_nonneg_of_pos (hS : IsSymKernel K) (hK : IsPSDKernel K) {m n : ℕ} (_hm : 0 < m)
    (_hn : 0 < n) (x : Fin m → α) (y : Fin n → α) : 0 ≤ mmdSq K x y :=
  mmdSq_nonneg hS hK x y

theorem mmdSq_symm (hS : IsSymKernel K) {m n : ℕ} (x : Fin m → α) (y : Fin n → α) :
    mmdSq K x y = mmdSq K y x := by
  unfold mmdSq
  rw [cross_sum_swap hS x y]
  ring

theorem mmdSq_self {m : ℕ} (x : Fin m → α) : mmdSq K x x = 0 := by
  unfold mmdSq
  ring

theorem dsum_perm {m n : ℕ} (f : Fin m → Fin n → ℝ) (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin n)) : ∑ i, ∑ j, f (σ i) (τ j) = ∑ i, ∑ j, f i j := by
  calc ∑ i, ∑ j, f (σ i) (τ j) = ∑ i, ∑ j, f i (τ j) :=
        Equiv.sum_comp σ (fun i => ∑ j, f i (τ j))
    _ = ∑ i, ∑ j, f i j := sum_congr rfl fun i _ => Equiv.sum_comp τ (fun j => f i j)

/-- MMD^2 is invariant under relabelling either sample. -/
theorem mmdSq_perm {m n : ℕ} (x : Fin m → α) (y : Fin n → α) (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin n)) : mmdSq K (x ∘ σ) (y ∘ τ) = mmdSq K x y := by
  unfold mmdSq
  simp only [Function.comp]
  rw [dsum_perm (fun i j => K (x i) (x j)) σ σ, dsum_perm (fun i j => K (x i) (y j)) σ τ,
    dsum_perm (fun i j => K (y i) (y j)) τ τ]

/-- Feature-map double sums factor through the sample sums. -/
theorem featKernel_dsum {ι : Type*} [Fintype ι] (φ : α → ι → ℝ) {m n : ℕ} (u : Fin m → α)
    (v : Fin n → α) :
    ∑ i, ∑ j, featKernel φ (u i) (v j) = ∑ k, (∑ i, φ (u i) k) * (∑ j, φ (v j) k) := by
  calc ∑ i, ∑ j, featKernel φ (u i) (v j) = ∑ i, ∑ j, ∑ k, φ (u i) k * φ (v j) k := rfl
    _ = ∑ i, ∑ k, ∑ j, φ (u i) k * φ (v j) k := sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, φ (u i) k * φ (v j) k := Finset.sum_comm
    _ = ∑ k, (∑ i, φ (u i) k) * (∑ j, φ (v j) k) :=
        sum_congr rfl fun k _ => (Finset.sum_mul_sum _ _ _ _).symm

/-- Mean-embedding witness identity: MMD^2 of a feature-map kernel is the squared distance of the
sample mean embeddings. -/
theorem mmdSq_featKernel {d : ℕ} (φ : α → Fin d → ℝ) {m n : ℕ} (x : Fin m → α) (y : Fin n → α) :
    mmdSq (featKernel φ) x y =
      ∑ k : Fin d, ((∑ i, φ (x i) k) / m - (∑ j, φ (y j) k) / n) ^ 2 := by
  unfold mmdSq
  rw [featKernel_dsum, featKernel_dsum, featKernel_dsum]
  have e : ∀ k : Fin d, ((∑ i, φ (x i) k) / m - (∑ j, φ (y j) k) / n) ^ 2 =
      (∑ i, φ (x i) k) * (∑ i, φ (x i) k) / (m : ℝ) ^ 2
        - 2 * ((∑ i, φ (x i) k) * (∑ j, φ (y j) k)) / ((m : ℝ) * (n : ℝ))
        + (∑ j, φ (y j) k) * (∑ j, φ (y j) k) / (n : ℝ) ^ 2 := fun k => by ring
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]

theorem mmdSq_featKernel_eq_zero_iff {d : ℕ} (φ : α → Fin d → ℝ) {m n : ℕ} (x : Fin m → α)
    (y : Fin n → α) :
    mmdSq (featKernel φ) x y = 0 ↔ ∀ k, (∑ i, φ (x i) k) / m = (∑ j, φ (y j) k) / n := by
  rw [mmdSq_featKernel, Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero]

/-! ## Kernel ridge regression: representer theorem -/

section KRR

variable {d n : ℕ}

/-- Euclidean inner product on Fin d → ℝ. -/
def dot (u v : Fin d → ℝ) : ℝ := ∑ k, u k * v k

/-- Squared Euclidean norm. -/
def sqNorm (v : Fin d → ℝ) : ℝ := dot v v

/-- Kernel ridge regression objective (primal, finite features). -/
def krrObj (φ : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (lam : ℝ) (w : Fin d → ℝ) : ℝ :=
  ∑ i, (dot w (φ i) - y i) ^ 2 + lam * sqNorm w

/-- Gram matrix of the data features. -/
def gram (φ : Fin n → Fin d → ℝ) (i j : Fin n) : ℝ := dot (φ i) (φ j)

theorem dot_comm (u v : Fin d → ℝ) : dot u v = dot v u :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_add_left (u v w : Fin d → ℝ) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_add_right (u v w : Fin d → ℝ) : dot u (v + w) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v, dot_comm w]

theorem dot_smul_left (a : ℝ) (u v : Fin d → ℝ) : dot (a • u) v = a * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem sqNorm_nonneg (v : Fin d → ℝ) : 0 ≤ sqNorm v := by
  unfold sqNorm dot
  exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem sqNorm_pos {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < sqNorm v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨k, Finset.mem_univ _, mul_self_pos.mpr hk⟩

theorem sqNorm_add_orth {u v : Fin d → ℝ} (h : dot u v = 0) : sqNorm (u + v) = sqNorm u + sqNorm v := by
  unfold sqNorm
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm v u, h]
  ring

/-- Inner product against a linear combination of the data features. -/
theorem dot_lincomb (φ : Fin n → Fin d → ℝ) (a : Fin n → ℝ) (w : Fin d → ℝ) :
    dot (∑ i, a i • φ i) w = ∑ i, a i * dot (φ i) w := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

/-- A span vector is orthogonal to any vector orthogonal to every data feature. -/
theorem dot_span_orth (φ : Fin n → Fin d → ℝ) (a : Fin n → ℝ) {wp : Fin d → ℝ}
    (hp : ∀ i, dot wp (φ i) = 0) : dot (∑ i, a i • φ i) wp = 0 := by
  rw [dot_lincomb]
  exact sum_eq_zero fun i _ => by rw [dot_comm, hp i, mul_zero]

/-- Exact orthogonal decomposition of the KRR objective. -/
theorem krrObj_add_orth (φ : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (lam : ℝ) (a : Fin n → ℝ)
    {wp : Fin d → ℝ} (hp : ∀ i, dot wp (φ i) = 0) :
    krrObj φ y lam ((∑ i, a i • φ i) + wp) = krrObj φ y lam (∑ i, a i • φ i) + lam * sqNorm wp := by
  have h1 : ∀ i, dot ((∑ i, a i • φ i) + wp) (φ i) = dot (∑ i, a i • φ i) (φ i) := fun i => by
    rw [dot_add_left, hp i, add_zero]
  have h2 := sqNorm_add_orth (dot_span_orth φ a hp)
  simp only [krrObj, h1, h2]
  ring

/-- Representer theorem: dropping the orthogonal component never increases the objective. -/
theorem krrObj_span_le (φ : Fin n → Fin d → ℝ) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (a : Fin n → ℝ) {wp : Fin d → ℝ} (hp : ∀ i, dot wp (φ i) = 0) :
    krrObj φ y lam (∑ i, a i • φ i) ≤ krrObj φ y lam ((∑ i, a i • φ i) + wp) := by
  rw [krrObj_add_orth φ y lam a hp]
  have := sqNorm_nonneg wp
  nlinarith

/-- Representer theorem, strict form: a nonzero orthogonal component strictly increases it. -/
theorem krrObj_span_lt (φ : Fin n → Fin d → ℝ) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (a : Fin n → ℝ) {wp : Fin d → ℝ} (hp : ∀ i, dot wp (φ i) = 0) (hw : wp ≠ 0) :
    krrObj φ y lam (∑ i, a i • φ i) < krrObj φ y lam ((∑ i, a i • φ i) + wp) := by
  rw [krrObj_add_orth φ y lam a hp]
  have := mul_pos hlam (sqNorm_pos hw)
  linarith

/-- Dual form: predictions are Gram-matrix products. -/
theorem dot_dual_gram (φ : Fin n → Fin d → ℝ) (a : Fin n → ℝ) (i : Fin n) :
    dot (fun k => ∑ j, a j * φ j k) (φ i) = ∑ j, gram φ i j * a j := by
  simp only [dot, gram, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- Dual form: the penalty is the Gram quadratic form. -/
theorem sqNorm_dual_gram (φ : Fin n → Fin d → ℝ) (a : Fin n → ℝ) :
    sqNorm (fun k => ∑ i, a i * φ i k) = ∑ i, ∑ j, a i * a j * gram φ i j := by
  have h := featKernel_quad φ (fun i => i) a
  have e : sqNorm (fun k => ∑ i, a i * φ i k) = ∑ k, (∑ i, a i * φ i k) ^ 2 := by
    unfold sqNorm dot
    exact sum_congr rfl fun _ _ => (sq _).symm
  rw [e, ← h]
  rfl

/-- Exact dual Gram-matrix representation of the KRR objective. -/
theorem krrObj_dual_gram (φ : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (lam : ℝ) (a : Fin n → ℝ) :
    krrObj φ y lam (fun k => ∑ i, a i * φ i k) =
      ∑ i, ((∑ j, gram φ i j * a j) - y i) ^ 2 + lam * ∑ i, ∑ j, a i * a j * gram φ i j := by
  simp only [krrObj, dot_dual_gram, sqNorm_dual_gram]

theorem gram_symm (φ : Fin n → Fin d → ℝ) (i j : Fin n) : gram φ i j = gram φ j i :=
  dot_comm _ _

theorem gram_quad_nonneg (φ : Fin n → Fin d → ℝ) (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * gram φ i j := by
  rw [← sqNorm_dual_gram]
  exact sqNorm_nonneg _

theorem krrObj_nonneg (φ : Fin n → Fin d → ℝ) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (w : Fin d → ℝ) : 0 ≤ krrObj φ y lam w := by
  unfold krrObj
  have := sqNorm_nonneg w
  have : 0 ≤ ∑ i, (dot w (φ i) - y i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  positivity

end KRR

/-! ## Concrete examples -/

/-- Linear kernel on Fin d → ℝ. -/
def linKernel {d : ℕ} : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := featKernel (fun v => v)

theorem linKernel_psd {d : ℕ} : IsPSDKernel (linKernel (d := d)) := featKernel_psd _

theorem linKernel_sym {d : ℕ} : IsSymKernel (linKernel (d := d)) := featKernel_sym _

theorem ex_lin_xy : linKernel (![3, 4] : Fin 2 → ℝ) ![1, 0] = 3 := by
  simp [linKernel, featKernel, Fin.sum_univ_two]

theorem ex_lin_xx : linKernel (![3, 4] : Fin 2 → ℝ) ![3, 4] = 25 := by
  simp [linKernel, featKernel, Fin.sum_univ_two]
  norm_num

theorem ex_lin_yy : linKernel (![1, 0] : Fin 2 → ℝ) ![1, 0] = 1 := by
  simp [linKernel, featKernel, Fin.sum_univ_two]

/-- Cauchy-Schwarz on ![3, 4] and ![1, 0]: 9 ≤ 25. -/
theorem ex_cauchy_schwarz :
    (linKernel (![3, 4] : Fin 2 → ℝ) ![1, 0]) ^ 2 ≤
      linKernel (![3, 4] : Fin 2 → ℝ) ![3, 4] * linKernel (![1, 0] : Fin 2 → ℝ) ![1, 0] :=
  psd_cauchy_schwarz linKernel_sym linKernel_psd _ _

theorem ex_cauchy_schwarz_values :
    (linKernel (![3, 4] : Fin 2 → ℝ) ![1, 0]) ^ 2 = 9 ∧
      linKernel (![3, 4] : Fin 2 → ℝ) ![3, 4] * linKernel (![1, 0] : Fin 2 → ℝ) ![1, 0] = 25 := by
  rw [ex_lin_xy, ex_lin_xx, ex_lin_yy]
  norm_num

theorem ex_kdist : kernelDistSq linKernel (![3, 4] : Fin 2 → ℝ) ![1, 0] = 20 := by
  rw [kernelDistSq, ex_lin_xy, ex_lin_xx, ex_lin_yy]
  norm_num

/-- Sample x = ((0,0), (2,0)). -/
def exX : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![2, 0]]

/-- Sample y = ((4,0), (4,0)). -/
def exY : Fin 2 → Fin 2 → ℝ := ![![4, 0], ![4, 0]]

/-- MMD^2 between the concrete samples is 9 (mean embeddings (1,0) and (4,0)). -/
theorem ex_mmd : mmdSq linKernel exX exY = 9 := by
  rw [linKernel, mmdSq_featKernel]
  simp [exX, exY, Fin.sum_univ_two]
  norm_num

theorem ex_mmd_nonneg : 0 ≤ mmdSq linKernel exX exY :=
  mmdSq_nonneg linKernel_sym linKernel_psd _ _

/-- Feature map u ↦ (u) on ℝ. -/
def idFeat : ℝ → Fin 1 → ℝ := fun u _ => u

/-- The polynomial kernel (u v + 1)^2 on ℝ. -/
theorem ex_poly_eq : polyKernel idFeat 1 2 = fun u v : ℝ => (u * v + 1) ^ 2 := by
  funext u v
  simp [polyKernel, featKernel, idFeat]

theorem ex_poly_psd : IsPSDKernel (fun u v : ℝ => (u * v + 1) ^ 2) := by
  rw [← ex_poly_eq]
  exact polyKernel_psd idFeat zero_le_one 2

theorem ex_poly_sym : IsSymKernel (fun u v : ℝ => (u * v + 1) ^ 2) := by
  rw [← ex_poly_eq]
  exact polyKernel_sym idFeat 1 2

theorem ex_poly_value : polyKernel idFeat 1 2 1 2 = 9 := by
  rw [ex_poly_eq]
  norm_num

end

end StatKit.KernelMethods
