import StatKit.PCAAndLowRank

/-!
# StatKit.RandomMatrix: matrix inequalities and random-matrix spectral laws

Elementary finite-dimensional matrix analysis on `Fin d → Fin d → ℝ`, reusing `dot`, `sqNorm`,
`matVec`, `quadForm`, `IsOrthonormal`, `IsEigenbasis` from `StatKit.PCAAndLowRank`.

* Frobenius inner product `frobInner`, `frobNormSq`, `frobDiffMatSq`, `trace`: symmetry,
  bilinearity, Cauchy-Schwarz (squared and `√` forms), the polarization expansion of
  `frobNormSq (A - B)`, the triangle inequality, `(trace A)² ≤ d · ‖A‖_F²`.
* Symmetric operator-norm bounds `IsSymOpBound P M` (`|vᵀ P v| ≤ M ‖v‖²`), with the Frobenius
  bound `|vᵀ A v| ≤ ‖A‖_F ‖v‖²` and closure under sums, negation, scaling.
* Gershgorin circle theorem, strict diagonal dominance (trivial kernel, injectivity, positive
  eigenvalues) and the direct positive-definiteness bound
  `quadForm A v ≥ ∑ᵢ (Aᵢᵢ - Rᵢ) vᵢ²` for symmetric `A`.
* Loewner order `loewnerLe`: preorder, antisymmetry on symmetric matrices via polarization,
  sums, nonnegative scaling, congruence `Cᵀ A C`, diagonal and trace monotonicity; 2×2 Schur
  complement PSD/PD characterizations via completing the square.
* Courant-Fischer style test vectors (a nonzero vector in `span(F₀..F_k)` orthogonal to
  `E₀..E_{k-1}`, from a determinant-zero square system), giving the full `k`-th eigenvalue Weyl
  inequalities, eigenvalue monotonicity in the Loewner order, uniqueness of sorted spectra, and
  perturbation bounds.
* von Neumann trace inequality (the overlap matrix `(Uₐ · V_b)²` is doubly stochastic; Birkhoff
  plus the rearrangement inequality) with the reversed lower bound, and Hoffman-Wielandt in both
  directions.
* Catalan numbers (Mathlib `catalan`): values, positivity, monotonicity,
  `(n + 2) C_{n+1} = 2 (2n + 1) C_n`.
* Wigner semicircle density on `[-2, 2]`: nonnegativity, symmetry, `≤ 1/π`, and all moments:
  odd moments vanish, the even-moment recurrence `m_{2k+2} = 2 (2k + 1)/(k + 2) m_{2k}`, hence
  `m_{2k} = C_k` (via `x = 2 sin θ` and the Wallis reduction for `∫ sinⁿ`).
* Marchenko-Pastur edges `(1 ∓ √γ)²` and Narayana moments: width, product, mean, ratio, duality,
  variance `γ`, central moments, Catalan values at `γ = 1`.
* Concrete verified examples.
-/

namespace StatKit.RandomMatrix

open Finset StatKit.PCAAndLowRank

noncomputable section

variable {d : ℕ}

/-! ## Frobenius inner product and trace -/

/-- Frobenius inner product `⟨A, B⟩_F = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`. -/
def frobInner (A B : Fin d → Fin d → ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- Squared Frobenius norm. -/
def frobNormSq (A : Fin d → Fin d → ℝ) : ℝ := frobInner A A

/-- Squared Frobenius distance, entrywise. -/
def frobDiffMatSq (A B : Fin d → Fin d → ℝ) : ℝ := ∑ i, ∑ j, (A i j - B i j) ^ 2

/-- Trace. -/
def trace (A : Fin d → Fin d → ℝ) : ℝ := ∑ i, A i i

/-- Identity matrix. -/
def idMat : Fin d → Fin d → ℝ := fun i j => if i = j then 1 else 0

/-- Outer product `u wᵀ`. -/
def outer (u w : Fin d → ℝ) : Fin d → Fin d → ℝ := fun i j => u i * w j

/-- Standard basis vector. -/
def basisVec (i : Fin d) : Fin d → ℝ := fun k => if k = i then 1 else 0

theorem frobInner_comm (A B : Fin d → Fin d → ℝ) : frobInner A B = frobInner B A := by
  unfold frobInner
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

theorem frobInner_add_left (A B C : Fin d → Fin d → ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring

theorem frobInner_add_right (A B C : Fin d → Fin d → ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  rw [frobInner_comm, frobInner_add_left, frobInner_comm B, frobInner_comm C]

theorem frobInner_sub_left (A B C : Fin d → Fin d → ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  unfold frobInner
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring

theorem frobInner_sub_right (A B C : Fin d → Fin d → ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  rw [frobInner_comm, frobInner_sub_left, frobInner_comm B, frobInner_comm C]

theorem frobInner_smul_left (c : ℝ) (A B : Fin d → Fin d → ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  unfold frobInner
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem frobInner_smul_right (c : ℝ) (A B : Fin d → Fin d → ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

theorem frobNormSq_eq_sum_sq (A : Fin d → Fin d → ℝ) :
    frobNormSq A = ∑ i, ∑ j, A i j ^ 2 := by
  unfold frobNormSq frobInner
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (sq _).symm

theorem frobNormSq_nonneg (A : Fin d → Fin d → ℝ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_sq]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _

theorem frobNormSq_eq_zero_iff (A : Fin d → Fin d → ℝ) : frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_eq_sum_sq]
  constructor
  · intro h
    have h1 := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg fun j _ => sq_nonneg (A i j))).mp h
    funext i j
    have h2 := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A i j))).mp
      (h1 i (mem_univ i)) j (mem_univ j)
    exact (pow_eq_zero_iff two_ne_zero).mp h2
  · rintro rfl
    simp

theorem frobNormSq_smul (c : ℝ) (A : Fin d → Fin d → ℝ) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  unfold frobNormSq
  rw [frobInner_smul_left, frobInner_smul_right]
  ring

theorem frobNormSq_add (A B : Fin d → Fin d → ℝ) :
    frobNormSq (A + B) = frobNormSq A + frobNormSq B + 2 * frobInner A B := by
  unfold frobNormSq
  rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_comm B A]
  ring

/-- Polarization: `‖A - B‖_F² = ‖A‖_F² + ‖B‖_F² - 2 ⟨A, B⟩_F`. -/
theorem frobNormSq_sub (A B : Fin d → Fin d → ℝ) :
    frobNormSq (A - B) = frobNormSq A + frobNormSq B - 2 * frobInner A B := by
  unfold frobNormSq
  rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right, frobInner_comm B A]
  ring

theorem frobDiffMatSq_eq (A B : Fin d → Fin d → ℝ) : frobDiffMatSq A B = frobNormSq (A - B) := by
  rw [frobNormSq_eq_sum_sq]
  rfl

theorem frobDiffMatSq_comm (A B : Fin d → Fin d → ℝ) : frobDiffMatSq A B = frobDiffMatSq B A := by
  rw [frobDiffMatSq_eq, frobDiffMatSq_eq, frobNormSq_sub, frobNormSq_sub, frobInner_comm]
  ring

theorem frobDiffMatSq_self (A : Fin d → Fin d → ℝ) : frobDiffMatSq A A = 0 := by
  simp [frobDiffMatSq]

theorem frobNormSq_parallelogram (A B : Fin d → Fin d → ℝ) :
    frobNormSq (A + B) + frobNormSq (A - B) = 2 * (frobNormSq A + frobNormSq B) := by
  rw [frobNormSq_add, frobNormSq_sub]
  ring

/-- Cauchy-Schwarz for the Frobenius inner product, squared form. -/
theorem frobInner_sq_le (A B : Fin d → Fin d → ℝ) :
    (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d × Fin d))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq]
  exact h

/-- Cauchy-Schwarz: `|⟨A, B⟩_F| ≤ ‖A‖_F ‖B‖_F`. -/
theorem abs_frobInner_le (A B : Fin d → Fin d → ℝ) :
    |frobInner A B| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  rw [← Real.sqrt_mul (frobNormSq_nonneg A)]
  exact Real.abs_le_sqrt (frobInner_sq_le A B)

theorem two_frobInner_le (A B : Fin d → Fin d → ℝ) :
    2 * frobInner A B ≤ frobNormSq A + frobNormSq B := by
  have h := frobNormSq_nonneg (A - B)
  rw [frobNormSq_sub] at h
  linarith

/-- Triangle inequality for the Frobenius norm. -/
theorem sqrt_frobNormSq_add_le (A B : Fin d → Fin d → ℝ) :
    Real.sqrt (frobNormSq (A + B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  have ha := Real.sq_sqrt (frobNormSq_nonneg A)
  have hb := Real.sq_sqrt (frobNormSq_nonneg B)
  have hab := abs_frobInner_le A B
  have hle := le_abs_self (frobInner A B)
  have h : frobNormSq (A + B) ≤ (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) ^ 2 := by
    rw [frobNormSq_add]
    nlinarith
  calc Real.sqrt (frobNormSq (A + B))
      ≤ Real.sqrt ((Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) ^ 2) :=
        Real.sqrt_le_sqrt h
    _ = Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem trace_add (A B : Fin d → Fin d → ℝ) : trace (A + B) = trace A + trace B := by
  unfold trace
  rw [← sum_add_distrib]
  rfl

theorem trace_sub (A B : Fin d → Fin d → ℝ) : trace (A - B) = trace A - trace B := by
  unfold trace
  rw [← sum_sub_distrib]
  rfl

theorem trace_smul (c : ℝ) (A : Fin d → Fin d → ℝ) : trace (c • A) = c * trace A := by
  unfold trace
  rw [mul_sum]
  rfl

theorem frobInner_idMat (A : Fin d → Fin d → ℝ) : frobInner A idMat = trace A := by
  unfold frobInner trace idMat
  refine sum_congr rfl fun i _ => ?_
  simp

theorem frobNormSq_idMat : frobNormSq (idMat : Fin d → Fin d → ℝ) = d := by
  rw [frobNormSq, frobInner_idMat]
  simp [trace, idMat]

/-- `(tr A)² ≤ d ‖A‖_F²`. -/
theorem trace_sq_le (A : Fin d → Fin d → ℝ) : (trace A) ^ 2 ≤ d * frobNormSq A := by
  have h := frobInner_sq_le A idMat
  rw [frobInner_idMat, frobNormSq_idMat] at h
  rw [mul_comm]
  exact h

/-! ## Quadratic forms and operator-norm bounds -/

/-- Bilinear form `uᵀ A w`. -/
def bilin (A : Fin d → Fin d → ℝ) (u w : Fin d → ℝ) : ℝ := dot u (matVec A w)

theorem quadForm_eq_sum (A : Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    quadForm A v = ∑ i, ∑ j, A i j * v i * v j := by
  unfold quadForm dot matVec
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem bilin_eq_sum (A : Fin d → Fin d → ℝ) (u w : Fin d → ℝ) :
    bilin A u w = ∑ i, ∑ j, A i j * u i * w j := by
  unfold bilin dot matVec
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem quadForm_eq_frobInner_outer (A : Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    quadForm A v = frobInner A (outer v v) := by
  rw [quadForm_eq_sum]
  unfold frobInner outer
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem frobNormSq_outer (v : Fin d → ℝ) : frobNormSq (outer v v) = (sqNorm v) ^ 2 := by
  rw [frobNormSq_eq_sum_sq, sqNorm_eq_sum_sq, sq (∑ k, v k ^ 2), sum_mul_sum]
  unfold outer
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The Frobenius norm bounds the symmetric operator norm: `|vᵀ A v| ≤ ‖A‖_F ‖v‖²`. -/
theorem abs_quadForm_le_frob (A : Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    |quadForm A v| ≤ Real.sqrt (frobNormSq A) * sqNorm v := by
  rw [quadForm_eq_frobInner_outer]
  calc |frobInner A (outer v v)|
      ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq (outer v v)) := abs_frobInner_le _ _
    _ = Real.sqrt (frobNormSq A) * sqNorm v := by
        rw [frobNormSq_outer, Real.sqrt_sq (sqNorm_nonneg v)]

theorem quadForm_add (A B : Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    quadForm (A + B) v = quadForm A v + quadForm B v := by
  rw [quadForm_eq_sum, quadForm_eq_sum, quadForm_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring

theorem quadForm_sub (A B : Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    quadForm (A - B) v = quadForm A v - quadForm B v := by
  rw [quadForm_eq_sum, quadForm_eq_sum, quadForm_eq_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring

theorem quadForm_smul (c : ℝ) (A : Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    quadForm (c • A) v = c * quadForm A v := by
  rw [quadForm_eq_sum, quadForm_eq_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem quadForm_neg (A : Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    quadForm (-A) v = -quadForm A v := by
  rw [quadForm_eq_sum, quadForm_eq_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by simp only [Pi.neg_apply]; ring

theorem quadForm_zero_mat (v : Fin d → ℝ) : quadForm (0 : Fin d → Fin d → ℝ) v = 0 := by
  simp [quadForm_eq_sum]

theorem quadForm_smul_vec (A : Fin d → Fin d → ℝ) (c : ℝ) (v : Fin d → ℝ) :
    quadForm A (c • v) = c ^ 2 * quadForm A v := by
  rw [quadForm_eq_sum, quadForm_eq_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem quadForm_basisVec (A : Fin d → Fin d → ℝ) (i : Fin d) :
    quadForm A (basisVec i) = A i i := by
  simp [quadForm, dot, matVec, basisVec]

theorem bilin_basisVec (A : Fin d → Fin d → ℝ) (i j : Fin d) :
    bilin A (basisVec i) (basisVec j) = A i j := by
  simp [bilin, dot, matVec, basisVec]

theorem sqNorm_basisVec (i : Fin d) : sqNorm (basisVec i) = 1 := by
  simp [sqNorm, dot, basisVec]

theorem matVec_sub (A : Fin d → Fin d → ℝ) (v w : Fin d → ℝ) :
    matVec A (v - w) = matVec A v - matVec A w := by
  funext j
  simp only [matVec, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- `P` has symmetric operator-norm bound `M`: `|vᵀ P v| ≤ M ‖v‖²` for all `v`. -/
def IsSymOpBound (P : Fin d → Fin d → ℝ) (M : ℝ) : Prop := ∀ v, |quadForm P v| ≤ M * sqNorm v

theorem isSymOpBound_frob (A : Fin d → Fin d → ℝ) : IsSymOpBound A (Real.sqrt (frobNormSq A)) :=
  fun v => abs_quadForm_le_frob A v

theorem isSymOpBound_mono {P : Fin d → Fin d → ℝ} {M N : ℝ} (hP : IsSymOpBound P M) (hMN : M ≤ N) :
    IsSymOpBound P N :=
  fun v => (hP v).trans (mul_le_mul_of_nonneg_right hMN (sqNorm_nonneg v))

theorem isSymOpBound_add {P Q : Fin d → Fin d → ℝ} {M N : ℝ} (hP : IsSymOpBound P M)
    (hQ : IsSymOpBound Q N) : IsSymOpBound (P + Q) (M + N) := by
  intro v
  rw [quadForm_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hP v) (hQ v))

theorem isSymOpBound_neg {P : Fin d → Fin d → ℝ} {M : ℝ} (hP : IsSymOpBound P M) :
    IsSymOpBound (-P) M := by
  intro v
  rw [quadForm_neg, abs_neg]
  exact hP v

theorem isSymOpBound_smul {P : Fin d → Fin d → ℝ} {M : ℝ} (c : ℝ) (hP : IsSymOpBound P M) :
    IsSymOpBound (c • P) (|c| * M) := by
  intro v
  rw [quadForm_smul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP v) (abs_nonneg c)

theorem isSymOpBound_zero : IsSymOpBound (0 : Fin d → Fin d → ℝ) 0 := by
  intro v
  rw [quadForm_zero_mat, abs_zero, zero_mul]

theorem isSymOpBound_nonneg {P : Fin d → Fin d → ℝ} {M : ℝ} (hd : 0 < d) (hP : IsSymOpBound P M) :
    0 ≤ M := by
  have h := hP (basisVec ⟨0, hd⟩)
  rw [sqNorm_basisVec, mul_one] at h
  exact (abs_nonneg _).trans h

theorem isSymOpBound_diag {P : Fin d → Fin d → ℝ} {M : ℝ} (hP : IsSymOpBound P M) (i : Fin d) :
    |P i i| ≤ M := by
  have h := hP (basisVec i)
  rwa [sqNorm_basisVec, mul_one, quadForm_basisVec] at h

/-! ## Gershgorin discs and diagonal dominance -/

/-- Gershgorin radius: off-diagonal absolute row sum. -/
def gershRadius (A : Fin d → Fin d → ℝ) (i : Fin d) : ℝ := ∑ j ∈ univ.erase i, |A i j|

/-- Off-diagonal absolute entries. -/
def offAbs (A : Fin d → Fin d → ℝ) (i j : Fin d) : ℝ := if i = j then 0 else |A i j|

theorem gershRadius_nonneg (A : Fin d → Fin d → ℝ) (i : Fin d) : 0 ≤ gershRadius A i :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem gershRadius_eq_sum_offAbs (A : Fin d → Fin d → ℝ) (i : Fin d) :
    gershRadius A i = ∑ j, offAbs A i j := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  unfold offAbs
  rw [ite_eq_left rfl, zero_add]
  exact sum_congr rfl fun j hj => (ite_eq_right fun h => ne_of_mem_erase hj h.symm).symm

theorem abs_diag_add_gershRadius (A : Fin d → Fin d → ℝ) (i : Fin d) :
    |A i i| + gershRadius A i = ∑ j, |A i j| := by
  unfold gershRadius
  exact add_sum_erase univ (fun j => |A i j|) (mem_univ i)

theorem offAbs_symm {A : Fin d → Fin d → ℝ} (hs : ∀ i j, A i j = A j i) (i j : Fin d) :
    offAbs A i j = offAbs A j i := by
  unfold offAbs
  by_cases h : i = j
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hs]

/-- **Gershgorin circle theorem**: every real eigenvalue lies in some disc
`|λ - Aᵢᵢ| ≤ Rᵢ`. -/
theorem gershgorin (A : Fin d → Fin d → ℝ) {lam : ℝ} {v : Fin d → ℝ} (hv : v ≠ 0)
    (h : matVec A v = lam • v) : ∃ i, |lam - A i i| ≤ gershRadius A i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have : Nonempty (Fin d) := ⟨k⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j => |v j|)
  have hvi : 0 < |v i| := lt_of_lt_of_le (abs_pos.mpr hk) (hi k)
  refine ⟨i, ?_⟩
  have hrow : ∑ j, A i j * v j = lam * v i := by
    have := congrFun h i
    simpa [matVec] using this
  rw [← add_sum_erase _ _ (mem_univ i)] at hrow
  have hsplit : (lam - A i i) * v i = ∑ j ∈ univ.erase i, A i j * v j := by
    linear_combination -1 * hrow
  have hbound : |lam - A i i| * |v i| ≤ gershRadius A i * |v i| := by
    rw [← abs_mul, hsplit]
    unfold gershRadius
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hi j) (abs_nonneg _)
  exact le_of_mul_le_mul_right hbound hvi

theorem gershgorin_interval (A : Fin d → Fin d → ℝ) {lam : ℝ} {v : Fin d → ℝ} (hv : v ≠ 0)
    (h : matVec A v = lam • v) :
    ∃ i, A i i - gershRadius A i ≤ lam ∧ lam ≤ A i i + gershRadius A i := by
  obtain ⟨i, hi⟩ := gershgorin A hv h
  obtain ⟨h1, h2⟩ := abs_le.mp hi
  exact ⟨i, by linarith, by linarith⟩

/-- Every eigenvalue is bounded by some absolute row sum. -/
theorem gershgorin_abs_le_row_sum (A : Fin d → Fin d → ℝ) {lam : ℝ} {v : Fin d → ℝ}
    (hv : v ≠ 0) (h : matVec A v = lam • v) : ∃ i, |lam| ≤ ∑ j, |A i j| := by
  obtain ⟨i, hi⟩ := gershgorin A hv h
  refine ⟨i, ?_⟩
  rw [← abs_diag_add_gershRadius]
  calc |lam| = |(lam - A i i) + A i i| := by rw [sub_add_cancel]
    _ ≤ |lam - A i i| + |A i i| := abs_add_le _ _
    _ ≤ |A i i| + gershRadius A i := by linarith

theorem eigvec_ne_zero {A E : Fin d → Fin d → ℝ} {lam : Fin d → ℝ} (h : IsEigenbasis A E lam)
    (a : Fin d) : E a ≠ 0 := by
  intro h0
  have h1 := dot_self_eq_one h.1 a
  rw [h0] at h1
  simp [dot] at h1

/-- Gershgorin for every eigenvalue of an orthonormal eigenbasis. -/
theorem gershgorin_eigenbasis {A E : Fin d → Fin d → ℝ} {lam : Fin d → ℝ}
    (h : IsEigenbasis A E lam) (a : Fin d) : ∃ i, |lam a - A i i| ≤ gershRadius A i :=
  gershgorin A (eigvec_ne_zero h a) (h.2.1 a)

/-- Strict diagonal dominance forces a trivial kernel. -/
theorem sdd_ker_trivial {A : Fin d → Fin d → ℝ} (hA : ∀ i, gershRadius A i < |A i i|)
    {v : Fin d → ℝ} (hv : matVec A v = 0) : v = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ := gershgorin A (lam := 0) hne (by rw [hv, zero_smul])
  rw [zero_sub, abs_neg] at hi
  exact absurd (hA i) (not_lt.mpr hi)

theorem sdd_injective {A : Fin d → Fin d → ℝ} (hA : ∀ i, gershRadius A i < |A i i|)
    {v w : Fin d → ℝ} (h : matVec A v = matVec A w) : v = w :=
  sub_eq_zero.mp (sdd_ker_trivial hA (by rw [matVec_sub, h, sub_self]))

theorem sdd_eig_ne_zero {A : Fin d → Fin d → ℝ} (hA : ∀ i, gershRadius A i < |A i i|)
    {lam : ℝ} {v : Fin d → ℝ} (hv : v ≠ 0) (h : matVec A v = lam • v) : lam ≠ 0 := by
  rintro rfl
  exact hv (sdd_ker_trivial hA (by rw [h, zero_smul]))

/-- Strictly dominant positive diagonal: every real eigenvalue is strictly positive. -/
theorem sdd_eig_pos {A : Fin d → Fin d → ℝ} (hA : ∀ i, gershRadius A i < A i i)
    {lam : ℝ} {v : Fin d → ℝ} (hv : v ≠ 0) (h : matVec A v = lam • v) : 0 < lam := by
  obtain ⟨i, h1, _⟩ := gershgorin_interval A hv h
  linarith [hA i]

theorem sdd_diag_pos {A : Fin d → Fin d → ℝ} (hA : ∀ i, gershRadius A i < A i i) (i : Fin d) :
    0 < A i i :=
  lt_of_le_of_lt (gershRadius_nonneg A i) (hA i)

/-- Diagonal-dominance lower bound: `vᵀ A v ≥ ∑ᵢ (Aᵢᵢ - Rᵢ) vᵢ²` for symmetric `A`,
from `2 |vᵢ vⱼ| ≤ vᵢ² + vⱼ²`. -/
theorem quadForm_ge_gersh {A : Fin d → Fin d → ℝ} (hs : ∀ i j, A i j = A j i) (v : Fin d → ℝ) :
    ∑ i, (A i i - gershRadius A i) * v i ^ 2 ≤ quadForm A v := by
  have hpt : ∀ i j, (if i = j then A i i * v i ^ 2 else 0)
      - offAbs A i j * (v i ^ 2 + v j ^ 2) / 2 ≤ A i j * v i * v j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h0 : offAbs A i i = 0 := by simp [offAbs]
      rw [h0, ite_eq_left rfl]
      exact le_of_eq (by ring)
    · simp only [offAbs, ite_eq_right hij, zero_sub]
      have h1 : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_abs (v i), sq_abs (v j), sq_nonneg (|v i| - |v j|)]
      have h2 : -(|A i j| * |v i * v j|) ≤ A i j * v i * v j := by
        rw [← abs_mul, ← mul_assoc]
        exact neg_abs_le _
      nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (A i j))]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hpt i j
  rw [← quadForm_eq_sum] at hsum
  have e1 : ∀ i, ∑ j, (if i = j then A i i * v i ^ 2 else 0) = A i i * v i ^ 2 :=
    fun i => by simp
  have e2 : ∑ i, ∑ j, offAbs A i j * v j ^ 2 = ∑ i, gershRadius A i * v i ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, gershRadius_eq_sum_offAbs]
    congr 1
    exact sum_congr rfl fun i _ => offAbs_symm hs i j
  have e3 : ∑ i, ∑ j, offAbs A i j * v i ^ 2 = ∑ i, gershRadius A i * v i ^ 2 :=
    sum_congr rfl fun i _ => by rw [← sum_mul, gershRadius_eq_sum_offAbs]
  have e4 : ∑ i, ∑ j, ((if i = j then A i i * v i ^ 2 else 0)
        - offAbs A i j * (v i ^ 2 + v j ^ 2) / 2)
      = ∑ i, ∑ j, (if i = j then A i i * v i ^ 2 else 0)
        - (∑ i, ∑ j, offAbs A i j * v i ^ 2 + ∑ i, ∑ j, offAbs A i j * v j ^ 2) / 2 := by
    rw [← sum_add_distrib, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e4, e2, e3, sum_congr rfl fun i _ => e1 i] at hsum
  have e5 : ∑ i, (A i i - gershRadius A i) * v i ^ 2
      = ∑ i, A i i * v i ^ 2 - ∑ i, gershRadius A i * v i ^ 2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

/-- Symmetric, strictly diagonally dominant with positive diagonal ⟹ positive definite. -/
theorem sdd_quadForm_pos {A : Fin d → Fin d → ℝ} (hs : ∀ i j, A i j = A j i)
    (hA : ∀ i, gershRadius A i < A i i) {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < quadForm A v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  refine lt_of_lt_of_le ?_ (quadForm_ge_gersh hs v)
  exact sum_pos' (fun i _ => mul_nonneg (sub_nonneg.mpr (hA i).le) (sq_nonneg _))
    ⟨k, mem_univ k, mul_pos (sub_pos.mpr (hA k))
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk)))⟩

/-- Weak diagonal dominance with nonnegative diagonal ⟹ positive semidefinite. -/
theorem wdd_quadForm_nonneg {A : Fin d → Fin d → ℝ} (hs : ∀ i j, A i j = A j i)
    (hA : ∀ i, gershRadius A i ≤ A i i) (v : Fin d → ℝ) : 0 ≤ quadForm A v :=
  le_trans (sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hA i)) (sq_nonneg _))
    (quadForm_ge_gersh hs v)

/-! ## Loewner order and Schur complements -/

/-- Symmetric matrix. -/
def IsSymm (A : Fin d → Fin d → ℝ) : Prop := ∀ i j, A i j = A j i

/-- Positive semidefinite. -/
def IsPSD (A : Fin d → Fin d → ℝ) : Prop := ∀ v, 0 ≤ quadForm A v

/-- Loewner order `A ⪯ B`: `vᵀ A v ≤ vᵀ B v` for all `v`. -/
def loewnerLe (A B : Fin d → Fin d → ℝ) : Prop := ∀ v, quadForm A v ≤ quadForm B v

theorem loewnerLe_refl (A : Fin d → Fin d → ℝ) : loewnerLe A A := fun _ => le_rfl

theorem loewnerLe_trans {A B C : Fin d → Fin d → ℝ} (h1 : loewnerLe A B) (h2 : loewnerLe B C) :
    loewnerLe A C := fun v => (h1 v).trans (h2 v)

theorem loewnerLe_iff_isPSD_sub (A B : Fin d → Fin d → ℝ) : loewnerLe A B ↔ IsPSD (B - A) := by
  unfold loewnerLe IsPSD
  simp only [quadForm_sub, sub_nonneg]

theorem isPSD_iff_zero_le (A : Fin d → Fin d → ℝ) : IsPSD A ↔ loewnerLe 0 A := by
  unfold loewnerLe IsPSD
  simp only [quadForm_zero_mat]

theorem quadForm_add_vec (A : Fin d → Fin d → ℝ) (u w : Fin d → ℝ) :
    quadForm A (u + w) = quadForm A u + quadForm A w + bilin A u w + bilin A w u := by
  rw [quadForm_eq_sum, quadForm_eq_sum, quadForm_eq_sum, bilin_eq_sum, bilin_eq_sum]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring

/-- Polarization on basis vectors: `q(eᵢ + eⱼ) - q(eᵢ) - q(eⱼ) = 2 Aᵢⱼ` for symmetric `A`. -/
theorem polarization_basis {A : Fin d → Fin d → ℝ} (hA : IsSymm A) (i j : Fin d) :
    quadForm A (basisVec i + basisVec j) - quadForm A (basisVec i) - quadForm A (basisVec j)
      = 2 * A i j := by
  rw [quadForm_add_vec, bilin_basisVec, bilin_basisVec, hA j i]
  ring

/-- Symmetric matrices are determined by their quadratic forms. -/
theorem quadForm_ext {A B : Fin d → Fin d → ℝ} (hA : IsSymm A) (hB : IsSymm B)
    (h : ∀ v, quadForm A v = quadForm B v) : A = B := by
  funext i j
  have h1 := polarization_basis hA i j
  have h2 := polarization_basis hB i j
  rw [h, h, h] at h1
  linarith

theorem loewnerLe_antisymm {A B : Fin d → Fin d → ℝ} (hA : IsSymm A) (hB : IsSymm B)
    (h1 : loewnerLe A B) (h2 : loewnerLe B A) : A = B :=
  quadForm_ext hA hB fun v => le_antisymm (h1 v) (h2 v)

theorem loewnerLe_add {A B C D : Fin d → Fin d → ℝ} (h1 : loewnerLe A B) (h2 : loewnerLe C D) :
    loewnerLe (A + C) (B + D) := fun v => by
  rw [quadForm_add, quadForm_add]
  exact add_le_add (h1 v) (h2 v)

theorem loewnerLe_smul {A B : Fin d → Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : loewnerLe A B) :
    loewnerLe (c • A) (c • B) := fun v => by
  rw [quadForm_smul, quadForm_smul]
  exact mul_le_mul_of_nonneg_left (h v) hc

theorem loewnerLe_add_psd {A P : Fin d → Fin d → ℝ} (hP : IsPSD P) : loewnerLe A (A + P) :=
  fun v => by rw [quadForm_add]; linarith [hP v]

/-- Congruence `Cᵀ A C`. -/
def congrMat (C A : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => ∑ k, C k i * ∑ l, A k l * C l j

theorem matVec_congrMat (C A : Fin d → Fin d → ℝ) (v : Fin d → ℝ) (i : Fin d) :
    matVec (congrMat C A) v i = ∑ k, C k i * matVec A (matVec C v) k := by
  unfold matVec congrMat
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring

theorem dot_transpose (C : Fin d → Fin d → ℝ) (v w : Fin d → ℝ) :
    dot v (fun i => ∑ k, C k i * w k) = dot (matVec C v) w := by
  unfold dot matVec
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- `vᵀ (Cᵀ A C) v = (C v)ᵀ A (C v)`. -/
theorem quadForm_congrMat (C A : Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    quadForm (congrMat C A) v = quadForm A (matVec C v) := by
  unfold quadForm
  rw [show matVec (congrMat C A) v = fun i => ∑ k, C k i * matVec A (matVec C v) k from
    funext (matVec_congrMat C A v), dot_transpose]

/-- Congruence preserves the Loewner order. -/
theorem loewnerLe_congr {A B : Fin d → Fin d → ℝ} (C : Fin d → Fin d → ℝ) (h : loewnerLe A B) :
    loewnerLe (congrMat C A) (congrMat C B) := fun v => by
  rw [quadForm_congrMat, quadForm_congrMat]
  exact h _

theorem isPSD_congr {A : Fin d → Fin d → ℝ} (C : Fin d → Fin d → ℝ) (h : IsPSD A) :
    IsPSD (congrMat C A) := fun v => by
  rw [quadForm_congrMat]
  exact h _

theorem loewnerLe_diag {A B : Fin d → Fin d → ℝ} (h : loewnerLe A B) (i : Fin d) :
    A i i ≤ B i i := by
  have := h (basisVec i)
  rwa [quadForm_basisVec, quadForm_basisVec] at this

/-- Trace is monotone in the Loewner order. -/
theorem loewnerLe_trace {A B : Fin d → Fin d → ℝ} (h : loewnerLe A B) : trace A ≤ trace B :=
  sum_le_sum fun i _ => loewnerLe_diag h i

theorem isPSD_diag_nonneg {A : Fin d → Fin d → ℝ} (h : IsPSD A) (i : Fin d) : 0 ≤ A i i := by
  have := h (basisVec i)
  rwa [quadForm_basisVec] at this

theorem isPSD_trace_nonneg {A : Fin d → Fin d → ℝ} (h : IsPSD A) : 0 ≤ trace A :=
  sum_nonneg fun i _ => isPSD_diag_nonneg h i

theorem isPSD_of_eigenbasis {A E : Fin d → Fin d → ℝ} {lam : Fin d → ℝ}
    (h : IsEigenbasis A E lam) (hl : ∀ a, 0 ≤ lam a) : IsPSD A := fun v => by
  rw [quadForm_spectral h]
  exact sum_nonneg fun a _ => mul_nonneg (hl a) (sq_nonneg _)

theorem eig_nonneg_of_isPSD {A E : Fin d → Fin d → ℝ} {lam : Fin d → ℝ}
    (h : IsEigenbasis A E lam) (hA : IsPSD A) (a : Fin d) : 0 ≤ lam a := by
  have := hA (E a)
  rwa [quadForm_eigvec h] at this

/-- Symmetric 2×2 matrix `[[a, b], [b, c]]`. -/
def mat2 (a b c : ℝ) : Fin 2 → Fin 2 → ℝ := ![![a, b], ![b, c]]

theorem mat2_isSymm (a b c : ℝ) : IsSymm (mat2 a b c) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem quadForm_mat2 (a b c : ℝ) (v : Fin 2 → ℝ) :
    quadForm (mat2 a b c) v = a * v 0 ^ 2 + 2 * b * v 0 * v 1 + c * v 1 ^ 2 := by
  rw [quadForm_eq_sum]
  simp [mat2, Fin.sum_univ_two]
  ring

/-- Completing the square: `a x² + 2bxy + c y² = a (x + (b/a) y)² + (c - b²/a) y²`. -/
theorem complete_square {a : ℝ} (ha : a ≠ 0) (b c x y : ℝ) :
    a * x ^ 2 + 2 * b * x * y + c * y ^ 2 = a * (x + b / a * y) ^ 2 + (c - b ^ 2 / a) * y ^ 2 := by
  field_simp
  ring

/-- **2×2 Schur complement**: for `a > 0`, `[[a, b], [b, c]]` is PSD iff `c - b²/a ≥ 0`. -/
theorem schur_psd_iff {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    IsPSD (mat2 a b c) ↔ 0 ≤ c - b ^ 2 / a := by
  constructor
  · intro h
    have h1 := h ![-(b / a), 1]
    rw [quadForm_mat2] at h1
    have e : a * (![-(b / a), 1] : Fin 2 → ℝ) 0 ^ 2
        + 2 * b * (![-(b / a), 1] : Fin 2 → ℝ) 0 * (![-(b / a), 1] : Fin 2 → ℝ) 1
        + c * (![-(b / a), 1] : Fin 2 → ℝ) 1 ^ 2 = c - b ^ 2 / a := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
    linarith
  · intro h v
    rw [quadForm_mat2, complete_square ha.ne']
    exact add_nonneg (mul_nonneg ha.le (sq_nonneg _)) (mul_nonneg h (sq_nonneg _))

theorem schur_psd_iff_det {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    IsPSD (mat2 a b c) ↔ b ^ 2 ≤ a * c := by
  rw [schur_psd_iff ha, sub_nonneg, div_le_iff₀ ha, mul_comm]

/-- Strict Schur complement ⟹ positive definite. -/
theorem schur_pd {a b c : ℝ} (ha : 0 < a) (h : 0 < c - b ^ 2 / a) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < quadForm (mat2 a b c) v := by
  rw [quadForm_mat2, complete_square ha.ne']
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      funext k
      fin_cases k
      · exact h0
      · exact h1
    have hx : v 0 + b / a * v 1 = v 0 := by rw [h1]; ring
    rw [hx, h1]
    have hp : 0 < v 0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h0))
    nlinarith
  · have hp : 0 < v 1 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h1))
    have := mul_pos h hp
    nlinarith [mul_nonneg ha.le (sq_nonneg (v 0 + b / a * v 1))]

/-! ## Weyl inequalities via Courant-Fischer test vectors -/

/-- A nonzero test vector in `span(F₀, …, F_k)` orthogonal to `E₀, …, E_{k-1}`
(`k` linear conditions on `k + 1` coefficients: a square system with a zero row). -/
theorem exists_test_vector {F : Fin d → Fin d → ℝ} (hF : IsOrthonormal F)
    (E : Fin d → Fin d → ℝ) (k : Fin d) :
    ∃ v : Fin d → ℝ, 0 < sqNorm v ∧ (∀ a, a < k → dot v (E a) = 0) ∧
      (∀ b, k < b → dot v (F b) = 0) := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b =>
    if a < k then (if b ≤ k then dot (F b) (E a) else 0)
    else if k < a then (if b = a then 1 else 0) else 0
  have hdet : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero k fun j => by simp [M]
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow : ∀ a, ∑ b, M a b * c b = 0 := fun a => by
    have := congrFun hc a
    simpa [Matrix.mulVec, dotProduct] using this
  have hhigh : ∀ b, k < b → c b = 0 := by
    intro b hb
    have := hrow b
    simp only [M, Matrix.of_apply, ite_eq_right (not_lt.mpr hb.le), ite_eq_left hb] at this
    simpa using this
  have hlow : ∀ a, a < k → ∑ b, c b * dot (F b) (E a) = 0 := by
    intro a ha
    have := hrow a
    simp only [M, Matrix.of_apply, ite_eq_left ha] at this
    rw [← this]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b ≤ k
    · rw [ite_eq_left hb, mul_comm]
    · rw [ite_eq_right hb, zero_mul, hhigh b (not_le.mp hb), zero_mul]
  refine ⟨fun i => ∑ b, c b * F b i, ?_, ?_, ?_⟩
  · rw [sqNorm_lincomb hF]
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    exact sum_pos' (fun _ _ => sq_nonneg _)
      ⟨b, mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hb))⟩
  · intro a ha
    rw [dot_lincomb_left]
    exact hlow a ha
  · intro b hb
    rw [dot_lincomb_left, ortho_sum hF]
    exact hhigh b hb

/-- Orthogonal to the top `k` eigenvectors ⟹ `vᵀ A v ≤ λ_k ‖v‖²`. -/
theorem quadForm_le_of_perp {A E : Fin d → Fin d → ℝ} {lam : Fin d → ℝ}
    (h : IsEigenbasis A E lam) (hl : Antitone lam) (k : Fin d) {v : Fin d → ℝ}
    (hv : ∀ a, a < k → dot v (E a) = 0) : quadForm A v ≤ lam k * sqNorm v := by
  rw [quadForm_spectral h, parseval_sqNorm h v, mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : a < k
  · rw [hv a ha]; simp
  · exact mul_le_mul_of_nonneg_right (hl (not_lt.mp ha)) (sq_nonneg _)

/-- In the span of the top `k + 1` eigenvectors ⟹ `λ_k ‖v‖² ≤ vᵀ A v`. -/
theorem quadForm_ge_of_span {A E : Fin d → Fin d → ℝ} {lam : Fin d → ℝ}
    (h : IsEigenbasis A E lam) (hl : Antitone lam) (k : Fin d) {v : Fin d → ℝ}
    (hv : ∀ b, k < b → dot v (E b) = 0) : lam k * sqNorm v ≤ quadForm A v := by
  rw [quadForm_spectral h, parseval_sqNorm h v, mul_sum]
  refine sum_le_sum fun b _ => ?_
  by_cases hb : k < b
  · rw [hv b hb]; simp
  · exact mul_le_mul_of_nonneg_right (hl (not_lt.mp hb)) (sq_nonneg _)

/-- Core Courant-Fischer comparison: if `vᵀ B v ≤ vᵀ A v + c ‖v‖²` for all `v`, then
`μ_k ≤ λ_k + c` for every `k`. -/
theorem weyl_core {A B E F : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ}
    (hA : IsEigenbasis A E lam) (hl : Antitone lam) (hB : IsEigenbasis B F mu)
    (hm : Antitone mu) {c : ℝ} (hc : ∀ v, quadForm B v ≤ quadForm A v + c * sqNorm v)
    (k : Fin d) : mu k ≤ lam k + c := by
  obtain ⟨v, hv0, hvE, hvF⟩ := exists_test_vector hB.1 E k
  have h1 := quadForm_ge_of_span hB hm k hvF
  have h2 := quadForm_le_of_perp hA hl k hvE
  have h3 := hc v
  have h4 : mu k * sqNorm v ≤ (lam k + c) * sqNorm v := by rw [add_mul]; linarith
  exact le_of_mul_le_mul_right h4 hv0

/-- Eigenvalue monotonicity: `A ⪯ B ⟹ λ_k(A) ≤ λ_k(B)` for every `k`. -/
theorem eigvals_mono {A B E F : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ}
    (hA : IsEigenbasis A E lam) (hl : Antitone lam) (hB : IsEigenbasis B F mu)
    (hm : Antitone mu) (h : loewnerLe A B) (k : Fin d) : lam k ≤ mu k := by
  have := weyl_core hB hm hA hl (c := 0) (fun v => by rw [zero_mul, add_zero]; exact h v) k
  linarith

/-- Sorted spectra are unique. -/
theorem eigvals_unique {A E F : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ}
    (hE : IsEigenbasis A E lam) (hl : Antitone lam) (hF : IsEigenbasis A F mu)
    (hm : Antitone mu) : lam = mu :=
  funext fun k => le_antisymm (eigvals_mono hE hl hF hm (loewnerLe_refl A) k)
    (eigvals_mono hF hm hE hl (loewnerLe_refl A) k)

/-- **Weyl perturbation theorem**: `|μ_k - λ_k| ≤ ε` when `|vᵀ P v| ≤ ε ‖v‖²`. -/
theorem weyl_perturb {A P E F : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ} {ε : ℝ}
    (hA : IsEigenbasis A E lam) (hl : Antitone lam) (hAP : IsEigenbasis (A + P) F mu)
    (hm : Antitone mu) (hP : IsSymOpBound P ε) (k : Fin d) : |mu k - lam k| ≤ ε := by
  have hup := weyl_core hA hl hAP hm (c := ε) (fun v => by
    rw [quadForm_add]; linarith [(abs_le.mp (hP v)).2]) k
  have hlo := weyl_core hAP hm hA hl (c := ε) (fun v => by
    rw [quadForm_add]; linarith [(abs_le.mp (hP v)).1]) k
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Weyl with the Frobenius bound: `|μ_k - λ_k| ≤ ‖P‖_F`. -/
theorem weyl_perturb_frob {A P E F : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ}
    (hA : IsEigenbasis A E lam) (hl : Antitone lam) (hAP : IsEigenbasis (A + P) F mu)
    (hm : Antitone mu) (k : Fin d) : |mu k - lam k| ≤ Real.sqrt (frobNormSq P) :=
  weyl_perturb hA hl hAP hm (isSymOpBound_frob P) k

theorem weyl_perturb_max {A P E F : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ} {ε : ℝ}
    (hd : 0 < d) (hA : IsEigenbasis A E lam) (hl : Antitone lam)
    (hAP : IsEigenbasis (A + P) F mu) (hm : Antitone mu) (hP : IsSymOpBound P ε) :
    |mu ⟨0, hd⟩ - lam ⟨0, hd⟩| ≤ ε :=
  weyl_perturb hA hl hAP hm hP _

theorem weyl_perturb_min {A P E F : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ} {ε : ℝ}
    (hd : 0 < d) (hA : IsEigenbasis A E lam) (hl : Antitone lam)
    (hAP : IsEigenbasis (A + P) F mu) (hm : Antitone mu) (hP : IsSymOpBound P ε) :
    |mu ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ - lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩| ≤ ε :=
  weyl_perturb hA hl hAP hm hP _

theorem quadForm_le_top {B G : Fin d → Fin d → ℝ} {nu : Fin d → ℝ} (hB : IsEigenbasis B G nu)
    (hn : Antitone nu) (hd : 0 < d) (v : Fin d → ℝ) :
    quadForm B v ≤ nu ⟨0, hd⟩ * sqNorm v :=
  quadForm_le_of_perp hB hn ⟨0, hd⟩ fun _ ha => absurd (Fin.lt_def.mp ha) (Nat.not_lt_zero _)

theorem quadForm_ge_bottom {B G : Fin d → Fin d → ℝ} {nu : Fin d → ℝ} (hB : IsEigenbasis B G nu)
    (hn : Antitone nu) (hd : 0 < d) (v : Fin d → ℝ) :
    nu ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ * sqNorm v ≤ quadForm B v :=
  quadForm_ge_of_span hB hn _ fun b hb =>
    absurd hb (not_lt.mpr (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt b.isLt)))

/-- Weyl, `k`-th eigenvalue of a sum: `λ_k(A + B) ≤ λ_k(A) + λ_max(B)`. -/
theorem weyl_sum_upper {A B E F G : Fin d → Fin d → ℝ} {lam mu nu : Fin d → ℝ} (hd : 0 < d)
    (hA : IsEigenbasis A E lam) (hl : Antitone lam) (hB : IsEigenbasis B G nu)
    (hn : Antitone nu) (hAB : IsEigenbasis (A + B) F mu) (hm : Antitone mu) (k : Fin d) :
    mu k ≤ lam k + nu ⟨0, hd⟩ :=
  weyl_core hA hl hAB hm (fun v => by
    rw [quadForm_add]; linarith [quadForm_le_top hB hn hd v]) k

/-- Weyl, `k`-th eigenvalue of a sum: `λ_k(A) + λ_min(B) ≤ λ_k(A + B)`. -/
theorem weyl_sum_lower {A B E F G : Fin d → Fin d → ℝ} {lam mu nu : Fin d → ℝ} (hd : 0 < d)
    (hA : IsEigenbasis A E lam) (hl : Antitone lam) (hB : IsEigenbasis B G nu)
    (hn : Antitone nu) (hAB : IsEigenbasis (A + B) F mu) (hm : Antitone mu) (k : Fin d) :
    lam k + nu ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ≤ mu k := by
  have := weyl_core hAB hm hA hl (c := -nu ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) (fun v => by
    rw [quadForm_add, neg_mul]; linarith [quadForm_ge_bottom hB hn hd v]) k
  linarith

/-- `λ_max(A + B) ≤ λ_max(A) + λ_max(B)`. -/
theorem weyl_max_sum {A B E F G : Fin d → Fin d → ℝ} {lam mu nu : Fin d → ℝ} (hd : 0 < d)
    (hA : IsEigenbasis A E lam) (hl : Antitone lam) (hB : IsEigenbasis B G nu)
    (hn : Antitone nu) (hAB : IsEigenbasis (A + B) F mu) (hm : Antitone mu) :
    mu ⟨0, hd⟩ ≤ lam ⟨0, hd⟩ + nu ⟨0, hd⟩ :=
  weyl_sum_upper hd hA hl hB hn hAB hm _

/-- `λ_min(A) + λ_min(B) ≤ λ_min(A + B)`. -/
theorem weyl_min_sum {A B E F G : Fin d → Fin d → ℝ} {lam mu nu : Fin d → ℝ} (hd : 0 < d)
    (hA : IsEigenbasis A E lam) (hl : Antitone lam) (hB : IsEigenbasis B G nu)
    (hn : Antitone nu) (hAB : IsEigenbasis (A + B) F mu) (hm : Antitone mu) :
    lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ + nu ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
      ≤ mu ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ :=
  weyl_sum_lower hd hA hl hB hn hAB hm _

/-- Adding a PSD matrix raises every eigenvalue. -/
theorem eigvals_add_psd {A P E F : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ}
    (hA : IsEigenbasis A E lam) (hl : Antitone lam) (hAP : IsEigenbasis (A + P) F mu)
    (hm : Antitone mu) (hP : IsPSD P) (k : Fin d) : lam k ≤ mu k :=
  eigvals_mono hA hl hAP hm (loewnerLe_add_psd hP) k

/-! ## von Neumann trace inequality and Hoffman-Wielandt -/

/-- Overlap matrix `Pₐ_b = (Uₐ · V_b)²`. -/
def overlapMat (U V : Fin d → Fin d → ℝ) (a b : Fin d) : ℝ := (dot (U a) (V b)) ^ 2

theorem overlapMat_nonneg (U V : Fin d → Fin d → ℝ) (a b : Fin d) : 0 ≤ overlapMat U V a b :=
  sq_nonneg _

/-- Rows of the overlap matrix sum to one (Parseval in the basis `V`). -/
theorem overlapMat_row_sum {U B V : Fin d → Fin d → ℝ} {mu : Fin d → ℝ} (hU : IsOrthonormal U)
    (hV : IsEigenbasis B V mu) (a : Fin d) : ∑ b, overlapMat U V a b = 1 := by
  unfold overlapMat
  rw [← parseval_sqNorm hV]
  exact dot_self_eq_one hU a

/-- Columns of the overlap matrix sum to one (Parseval in the basis `U`). -/
theorem overlapMat_col_sum {A U V : Fin d → Fin d → ℝ} {lam : Fin d → ℝ}
    (hU : IsEigenbasis A U lam) (hV : IsOrthonormal V) (b : Fin d) :
    ∑ a, overlapMat U V a b = 1 := by
  unfold overlapMat
  rw [show (∑ a, (dot (U a) (V b)) ^ 2) = ∑ a, (dot (V b) (U a)) ^ 2 from
    sum_congr rfl fun a _ => by rw [dot_comm], ← parseval_sqNorm hU]
  exact dot_self_eq_one hV b

theorem overlapMat_le_one {A B U V : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ}
    (hU : IsEigenbasis A U lam) (hV : IsEigenbasis B V mu) (a b : Fin d) :
    overlapMat U V a b ≤ 1 := by
  rw [← overlapMat_row_sum hU.1 hV a]
  exact single_le_sum (fun b _ => overlapMat_nonneg U V a b) (mem_univ b)

/-- `⟨A, B⟩_F = ∑_b μ_b V_bᵀ A V_b`. -/
theorem frobInner_eq_sum_quadForm {B V : Fin d → Fin d → ℝ} {mu : Fin d → ℝ}
    (hB : IsEigenbasis B V mu) (A : Fin d → Fin d → ℝ) :
    frobInner A B = ∑ b, mu b * quadForm A (V b) := by
  unfold frobInner
  simp only [entry_spectral hB, mul_sum, quadForm_eq_sum]
  rw [sum_comm3]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Exact trace formula `⟨A, B⟩_F = ∑ₐ∑_b λₐ μ_b Pₐ_b`. -/
theorem frobInner_eq_overlap {A B U V : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ}
    (hA : IsEigenbasis A U lam) (hB : IsEigenbasis B V mu) :
    frobInner A B = ∑ a, ∑ b, lam a * mu b * overlapMat U V a b := by
  rw [frobInner_eq_sum_quadForm hB]
  simp only [quadForm_spectral hA, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    rw [overlapMat, dot_comm (U a) (V b)]; ring

/-- A linear functional bounded on permutation matrices is bounded on doubly stochastic
matrices (Birkhoff-von Neumann). -/
theorem doublyStochastic_le (lam mu : Fin d → ℝ) (c : ℝ)
    (hperm : ∀ σ : Equiv.Perm (Fin d), ∑ a, lam a * mu (σ a) ≤ c)
    (P : Fin d → Fin d → ℝ) (hnn : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b, P a b = 1)
    (hcol : ∀ b, ∑ a, P a b = 1) : ∑ a, ∑ b, lam a * mu b * P a b ≤ c := by
  have hmem : (P : Matrix (Fin d) (Fin d) ℝ) ∈ (doublyStochastic ℝ (Fin d) : Set (Matrix (Fin d) (Fin d) ℝ)) :=
    mem_doublyStochastic_iff_sum.mpr ⟨hnn, hrow, hcol⟩
  rw [doublyStochastic_eq_convexHull_permMatrix] at hmem
  have hconv : Convex ℝ {M : Matrix (Fin d) (Fin d) ℝ | ∑ a, ∑ b, lam a * mu b * M a b ≤ c} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have e : ∑ a, ∑ b, lam a * mu b * (s • x + t • y) a b
        = s * ∑ a, ∑ b, lam a * mu b * x a b + t * ∑ a, ∑ b, lam a * mu b * y a b := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    have h1 := mul_le_mul_of_nonneg_left hx hs
    have h2 := mul_le_mul_of_nonneg_left hy ht
    have h3 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    rw [e]
    linarith
  have hsub : {M | ∃ σ : Equiv.Perm (Fin d), σ.permMatrix ℝ = M} ⊆
      {M : Matrix (Fin d) (Fin d) ℝ | ∑ a, ∑ b, lam a * mu b * M a b ≤ c} := by
    rintro _ ⟨σ, rfl⟩
    simp only [Set.mem_ofPred_eq]
    convert hperm σ using 1
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  exact convexHull_min hsub hconv hmem

theorem doublyStochastic_ge (lam mu : Fin d → ℝ) (c : ℝ)
    (hperm : ∀ σ : Equiv.Perm (Fin d), c ≤ ∑ a, lam a * mu (σ a))
    (P : Fin d → Fin d → ℝ) (hnn : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b, P a b = 1)
    (hcol : ∀ b, ∑ a, P a b = 1) : c ≤ ∑ a, ∑ b, lam a * mu b * P a b := by
  have h := doublyStochastic_le (fun a => -lam a) mu (-c) (fun σ => by
    have := hperm σ
    simp only [neg_mul, sum_neg_distrib]
    linarith) P hnn hrow hcol
  simp only [neg_mul, sum_neg_distrib] at h
  linarith

/-- Rearrangement over permutations, similarly sorted sequences. -/
theorem rearrangement_perm_le {lam mu : Fin d → ℝ} (hl : Antitone lam) (hm : Antitone mu)
    (σ : Equiv.Perm (Fin d)) : ∑ a, lam a * mu (σ a) ≤ ∑ a, lam a * mu a :=
  (hl.monovary hm).sum_mul_comp_perm_le_sum_mul

/-- Rearrangement over permutations, oppositely sorted sequences. -/
theorem rearrangement_perm_ge {lam mu : Fin d → ℝ} (hl : Antitone lam) (hm : Antitone mu)
    (σ : Equiv.Perm (Fin d)) : ∑ a, lam a * mu (Fin.rev a) ≤ ∑ a, lam a * mu (σ a) := by
  have hav : Antivary lam (fun a => mu (Fin.rev a)) := by
    intro i j hij
    have hji : i < j := by
      by_contra hc
      exact absurd hij (not_lt.mpr (hm (Fin.rev_le_rev.mpr (not_lt.mp hc))))
    exact hl hji.le
  have h := hav.sum_mul_le_sum_mul_comp_perm (σ := σ.trans Fin.revPerm)
  simpa [Fin.rev_rev] using h

/-- **Doubly-stochastic rearrangement inequality.** -/
theorem doublyStochastic_rearrangement {lam mu : Fin d → ℝ} (hl : Antitone lam)
    (hm : Antitone mu) (P : Fin d → Fin d → ℝ) (hnn : ∀ a b, 0 ≤ P a b)
    (hrow : ∀ a, ∑ b, P a b = 1) (hcol : ∀ b, ∑ a, P a b = 1) :
    ∑ a, ∑ b, lam a * mu b * P a b ≤ ∑ a, lam a * mu a :=
  doublyStochastic_le lam mu _ (rearrangement_perm_le hl hm) P hnn hrow hcol

/-- **von Neumann trace inequality** for symmetric matrices with sorted spectra. -/
theorem von_neumann {A B U V : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ}
    (hA : IsEigenbasis A U lam) (hl : Antitone lam) (hB : IsEigenbasis B V mu)
    (hm : Antitone mu) : frobInner A B ≤ ∑ a, lam a * mu a := by
  rw [frobInner_eq_overlap hA hB]
  exact doublyStochastic_rearrangement hl hm _ (overlapMat_nonneg U V)
    (overlapMat_row_sum hA.1 hB) (overlapMat_col_sum hA hB.1)

/-- Reversed von Neumann bound. -/
theorem von_neumann_lower {A B U V : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ}
    (hA : IsEigenbasis A U lam) (hl : Antitone lam) (hB : IsEigenbasis B V mu)
    (hm : Antitone mu) : ∑ a, lam a * mu (Fin.rev a) ≤ frobInner A B := by
  rw [frobInner_eq_overlap hA hB]
  exact doublyStochastic_ge lam mu _ (rearrangement_perm_ge hl hm) _ (overlapMat_nonneg U V)
    (overlapMat_row_sum hA.1 hB) (overlapMat_col_sum hA hB.1)

theorem frobNormSq_eig {A E : Fin d → Fin d → ℝ} {lam : Fin d → ℝ} (h : IsEigenbasis A E lam) :
    frobNormSq A = ∑ a, lam a ^ 2 := by
  rw [frobNormSq_eq_sum_sq]
  exact frobSq_eq_sum_sq_eigvals h

theorem trace_eig {A E : Fin d → Fin d → ℝ} {lam : Fin d → ℝ} (h : IsEigenbasis A E lam) :
    trace A = ∑ a, lam a :=
  trace_eq_sum_eigvals h

theorem sum_sq_sub_expand (lam mu : Fin d → ℝ) :
    ∑ a, (lam a - mu a) ^ 2 = ∑ a, lam a ^ 2 + ∑ a, mu a ^ 2 - 2 * ∑ a, lam a * mu a := by
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by ring

/-- **Hoffman-Wielandt inequality**: `∑ₐ (λₐ - μₐ)² ≤ ‖A - B‖_F²`. -/
theorem hoffman_wielandt {A B U V : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ}
    (hA : IsEigenbasis A U lam) (hl : Antitone lam) (hB : IsEigenbasis B V mu)
    (hm : Antitone mu) : ∑ a, (lam a - mu a) ^ 2 ≤ frobNormSq (A - B) := by
  rw [frobNormSq_sub, frobNormSq_eig hA, frobNormSq_eig hB, sum_sq_sub_expand]
  linarith [von_neumann hA hl hB hm]

/-- Reversed Hoffman-Wielandt: `‖A - B‖_F² ≤ ∑ₐ (λₐ - μ_{d-1-a})²`. -/
theorem hoffman_wielandt_upper {A B U V : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ}
    (hA : IsEigenbasis A U lam) (hl : Antitone lam) (hB : IsEigenbasis B V mu)
    (hm : Antitone mu) : frobNormSq (A - B) ≤ ∑ a, (lam a - mu (Fin.rev a)) ^ 2 := by
  rw [frobNormSq_sub, frobNormSq_eig hA, frobNormSq_eig hB,
    sum_sq_sub_expand lam (fun a => mu (Fin.rev a))]
  have hrev : ∑ a, mu (Fin.rev a) ^ 2 = ∑ a, mu a ^ 2 := by
    have := Equiv.sum_comp Fin.revPerm (fun a => mu a ^ 2)
    simpa using this
  rw [hrev]
  linarith [von_neumann_lower hA hl hB hm]

theorem hoffman_wielandt_single {A B U V : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ}
    (hA : IsEigenbasis A U lam) (hl : Antitone lam) (hB : IsEigenbasis B V mu)
    (hm : Antitone mu) (a : Fin d) : (lam a - mu a) ^ 2 ≤ frobNormSq (A - B) :=
  le_trans (single_le_sum (fun b _ => sq_nonneg (lam b - mu b)) (mem_univ a))
    (hoffman_wielandt hA hl hB hm)

theorem hoffman_wielandt_abs {A B U V : Fin d → Fin d → ℝ} {lam mu : Fin d → ℝ}
    (hA : IsEigenbasis A U lam) (hl : Antitone lam) (hB : IsEigenbasis B V mu)
    (hm : Antitone mu) (a : Fin d) : |lam a - mu a| ≤ Real.sqrt (frobNormSq (A - B)) :=
  Real.abs_le_sqrt (hoffman_wielandt_single hA hl hB hm a)

/-! ## Catalan numbers -/

/-- The Catalan recurrence (Mathlib `catalan`). -/
theorem catalan_recurrence (n : ℕ) :
    catalan (n + 1) = ∑ i : Fin (n + 1), catalan i * catalan (n - i) :=
  catalan_succ n

theorem catalan_values : catalan 0 = 1 ∧ catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 :=
  ⟨catalan_zero, catalan_one, catalan_two, catalan_three⟩

/-- `(n + 2) C_{n+1} = 2 (2n + 1) C_n`, over `ℝ`. -/
theorem catalan_succ_real (n : ℕ) :
    ((n : ℝ) + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 : ((n : ℝ) + 1 + 1) * catalan (n + 1) = ((n + 1).centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 : ((n : ℝ) + 1) * catalan n = (n.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h3 : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) = 2 * (2 * n + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  linear_combination ((n : ℝ) + 1) * h1 + h3 - 2 * (2 * (n : ℝ) + 1) * h2

theorem catalan_succ_mul (n : ℕ) : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  exact_mod_cast catalan_succ_real n

theorem catalan_four : catalan 4 = 14 := by
  have h := catalan_succ_mul 3
  rw [catalan_three] at h
  norm_num at h
  omega

theorem catalan_five : catalan 5 = 42 := by
  have h := catalan_succ_mul 4
  rw [catalan_four] at h
  norm_num at h
  omega

theorem catalan_pos (n : ℕ) : 0 < catalan n := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have := succ_mul_catalan_eq_centralBinom n
  rw [h, mul_zero] at this
  exact (Nat.centralBinom_pos n).ne this

theorem catalan_le_succ (n : ℕ) : catalan n ≤ catalan (n + 1) := by
  rw [catalan_succ]
  have h := single_le_sum (f := fun i : Fin (n + 1) => catalan i * catalan (n - i))
    (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last n))
  simpa using h

theorem catalan_monotone : Monotone catalan := monotone_nat_of_le_succ catalan_le_succ

/-! ## Wigner semicircle law -/

/-- Wigner semicircle density on `[-2, 2]`. -/
def wignerDensity (x : ℝ) : ℝ := if |x| ≤ 2 then Real.sqrt (4 - x ^ 2) / (2 * Real.pi) else 0

/-- Moments `m_n = ∫_{-2}^{2} xⁿ ρ(x) dx`. -/
def wignerMoment (n : ℕ) : ℝ := ∫ x in (-2 : ℝ)..2, x ^ n * wignerDensity x

/-- Wallis integrals `∫_{-π/2}^{π/2} sinⁿ θ dθ`. -/
def sinInt (n : ℕ) : ℝ := ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.sin θ ^ n

theorem wignerDensity_nonneg (x : ℝ) : 0 ≤ wignerDensity x := by
  unfold wignerDensity
  split_ifs
  · positivity
  · exact le_rfl

theorem wignerDensity_neg (x : ℝ) : wignerDensity (-x) = wignerDensity x := by
  simp [wignerDensity, abs_neg]

theorem wignerDensity_eq_zero {x : ℝ} (hx : 2 < |x|) : wignerDensity x = 0 := by
  simp [wignerDensity, not_le.mpr hx]

theorem wignerDensity_le (x : ℝ) : wignerDensity x ≤ 1 / Real.pi := by
  unfold wignerDensity
  split_ifs
  · have hs : Real.sqrt (4 - x ^ 2) ≤ 2 := by
      calc Real.sqrt (4 - x ^ 2) ≤ Real.sqrt (2 ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
        _ = 2 := Real.sqrt_sq (by norm_num)
    rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_right hs Real.pi_pos.le]
  · positivity

theorem wignerDensity_zero : wignerDensity 0 = 1 / Real.pi := by
  rw [wignerDensity, ite_eq_left (by norm_num), show (4 : ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  rw [div_eq_div_iff (by positivity) Real.pi_pos.ne']
  ring

theorem sinInt_zero : sinInt 0 = Real.pi := by
  simp [sinInt]

/-- Wallis reduction on `[-π/2, π/2]`. -/
theorem sinInt_succ_succ (n : ℕ) : sinInt (n + 2) = (n + 1) / (n + 2) * sinInt n := by
  unfold sinInt
  rw [integral_sin_pow]
  simp only [Real.cos_neg, Real.cos_pi_div_two, mul_zero, sub_zero, zero_div, zero_add]

/-- Trigonometric substitution `x = 2 sin θ`. -/
theorem semicircle_integral (n : ℕ) :
    ∫ x in (-2 : ℝ)..2, x ^ n * Real.sqrt (4 - x ^ 2) = 2 ^ (n + 2) * (sinInt n - sinInt (n + 2)) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (f := fun θ => 2 * Real.sin θ) (f' := fun θ => 2 * Real.cos θ)
    (g := fun x => x ^ n * Real.sqrt (4 - x ^ 2))
    (fun x _ => (Real.hasDerivAt_sin x).const_mul 2)
    ((continuous_const.mul Real.continuous_cos).continuousOn)
    ((continuous_pow n).mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))
  have ha : 2 * Real.sin (-(Real.pi / 2)) = -2 := by
    rw [Real.sin_neg, Real.sin_pi_div_two]; ring
  have hb : 2 * Real.sin (Real.pi / 2) = 2 := by
    rw [Real.sin_pi_div_two]; ring
  simp only [Function.comp_apply, ha, hb] at hsub
  rw [← hsub]
  unfold sinInt
  have hi1 : IntervalIntegrable (fun θ => Real.sin θ ^ n) MeasureTheory.volume
      (-(Real.pi / 2)) (Real.pi / 2) := (Real.continuous_sin.pow n).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => Real.sin θ ^ (n + 2)) MeasureTheory.volume
      (-(Real.pi / 2)) (Real.pi / 2) := (Real.continuous_sin.pow (n + 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
  have hs : Real.sqrt (4 - (2 * Real.sin θ) ^ 2) = 2 * Real.cos θ := by
    rw [show 4 - (2 * Real.sin θ) ^ 2 = (2 * Real.cos θ) ^ 2 by
      linear_combination (-4) * Real.sin_sq_add_cos_sq θ]
    exact Real.sqrt_sq (by linarith)
  rw [hs]
  linear_combination (4 * 2 ^ n * Real.sin θ ^ n) * Real.cos_sq' θ

theorem wignerMoment_eq_div (n : ℕ) :
    wignerMoment n = (∫ x in (-2 : ℝ)..2, x ^ n * Real.sqrt (4 - x ^ 2)) / (2 * Real.pi) := by
  unfold wignerMoment
  rw [← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le (by norm_num)] at hx
  have hx2 : |x| ≤ 2 := abs_le.mpr ⟨hx.1, hx.2⟩
  simp only [wignerDensity, ite_eq_left hx2]
  ring

/-- Closed form `m_n = 2^{n+2} Iₙ / ((n + 2) 2π)` with Wallis integrals `Iₙ`. -/
theorem wignerMoment_formula (n : ℕ) :
    wignerMoment n = 2 ^ (n + 2) * sinInt n / (((n : ℝ) + 2) * (2 * Real.pi)) := by
  rw [wignerMoment_eq_div, semicircle_integral, sinInt_succ_succ]
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Odd moments vanish. -/
theorem wignerMoment_odd (k : ℕ) : wignerMoment (2 * k + 1) = 0 := by
  unfold wignerMoment
  have h := intervalIntegral.integral_comp_neg (a := (-2 : ℝ)) (b := 2)
    (f := fun x => x ^ (2 * k + 1) * wignerDensity x)
  simp only [neg_neg, wignerDensity_neg, Odd.neg_pow (odd_two_mul_add_one k), neg_mul,
    intervalIntegral.integral_neg] at h
  linarith

/-- Even-moment recurrence `m_{2k+2} = 2 (2k + 1)/(k + 2) · m_{2k}` (the Catalan recurrence). -/
theorem wignerMoment_rec (k : ℕ) :
    wignerMoment (2 * k + 2) = 2 * (2 * (k : ℝ) + 1) / ((k : ℝ) + 2) * wignerMoment (2 * k) := by
  rw [wignerMoment_formula, wignerMoment_formula, sinInt_succ_succ]
  push_cast
  have h1 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  have h3 : 2 * (k : ℝ) + 2 + 2 ≠ 0 := by positivity
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **Semicircle even moments are Catalan numbers**: `m_{2k} = C_k`. -/
theorem wignerMoment_even (k : ℕ) : wignerMoment (2 * k) = catalan k := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, wignerMoment_formula, sinInt_zero, catalan_zero]
    have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, wignerMoment_rec, ih]
    have h := catalan_succ_real k
    have h1 : (k : ℝ) + 2 ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_eq_iff h1]
    linear_combination -h

theorem wigner_total_mass : ∫ x in (-2 : ℝ)..2, wignerDensity x = 1 := by
  have h := wignerMoment_even 0
  simp only [Nat.mul_zero, catalan_zero, Nat.cast_one, wignerMoment, pow_zero, one_mul] at h
  exact h

theorem wignerMoment_zero : wignerMoment 0 = 1 := by
  have h := wignerMoment_even 0
  rwa [Nat.mul_zero, catalan_zero, Nat.cast_one] at h

theorem wignerMoment_one : wignerMoment 1 = 0 := wignerMoment_odd 0

theorem wignerMoment_two : wignerMoment 2 = 1 := by
  have h := wignerMoment_even 1
  rwa [catalan_one, Nat.cast_one] at h

theorem wignerMoment_three : wignerMoment 3 = 0 := wignerMoment_odd 1

theorem wignerMoment_four : wignerMoment 4 = 2 := by
  have h := wignerMoment_even 2
  rw [catalan_two] at h
  exact_mod_cast h

theorem wignerMoment_five : wignerMoment 5 = 0 := wignerMoment_odd 2

theorem wignerMoment_six : wignerMoment 6 = 5 := by
  have h := wignerMoment_even 3
  rw [catalan_three] at h
  exact_mod_cast h

theorem wignerMoment_eight : wignerMoment 8 = 14 := by
  have h := wignerMoment_even 4
  rw [catalan_four] at h
  exact_mod_cast h

/-- Semicircle variance is 1. -/
theorem wigner_variance : wignerMoment 2 - (wignerMoment 1) ^ 2 = 1 := by
  rw [wignerMoment_two, wignerMoment_one]; norm_num

/-- Semicircle kurtosis is 2 (excess kurtosis -1). -/
theorem wigner_kurtosis : wignerMoment 4 / (wignerMoment 2) ^ 2 = 2 := by
  rw [wignerMoment_four, wignerMoment_two]; norm_num

/-! ## Marchenko-Pastur law -/

/-- Lower Marchenko-Pastur edge `(1 - √γ)²`. -/
def mpMinus (γ : ℝ) : ℝ := (1 - Real.sqrt γ) ^ 2

/-- Upper Marchenko-Pastur edge `(1 + √γ)²`. -/
def mpPlus (γ : ℝ) : ℝ := (1 + Real.sqrt γ) ^ 2

/-- Narayana numbers `N(k, j) = C(k, j) C(k, j - 1) / k`. -/
def narayana (k j : ℕ) : ℕ := Nat.choose k j * Nat.choose k (j - 1) / k

/-- Marchenko-Pastur moments `m_k(γ) = ∑_{j=1}^{k} N(k, j) γ^{j-1}`. -/
def mpMoment (k : ℕ) (γ : ℝ) : ℝ := ∑ j ∈ range k, (narayana k (j + 1) : ℝ) * γ ^ j

theorem mpMinus_nonneg (γ : ℝ) : 0 ≤ mpMinus γ := sq_nonneg _

theorem mpPlus_pos {γ : ℝ} : 0 < mpPlus γ := by
  unfold mpPlus
  have := Real.sqrt_nonneg γ
  positivity

theorem mpMinus_pos {γ : ℝ} (hγ : 0 ≤ γ) (h1 : γ ≠ 1) : 0 < mpMinus γ := by
  have hs : Real.sqrt γ ≠ 1 := by
    intro h
    apply h1
    rw [← Real.sq_sqrt hγ, h, one_pow]
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hs))))

theorem mpMinus_eq {γ : ℝ} (hγ : 0 ≤ γ) : mpMinus γ = 1 + γ - 2 * Real.sqrt γ := by
  unfold mpMinus
  linear_combination Real.sq_sqrt hγ

theorem mpPlus_eq {γ : ℝ} (hγ : 0 ≤ γ) : mpPlus γ = 1 + γ + 2 * Real.sqrt γ := by
  unfold mpPlus
  linear_combination Real.sq_sqrt hγ

/-- Spectral width `λ₊ - λ₋ = 4 √γ`. -/
theorem mp_width (γ : ℝ) : mpPlus γ - mpMinus γ = 4 * Real.sqrt γ := by
  unfold mpPlus mpMinus
  ring

theorem mpMinus_lt_mpPlus {γ : ℝ} (hγ : 0 < γ) : mpMinus γ < mpPlus γ := by
  have := mp_width γ
  have := Real.sqrt_pos.mpr hγ
  linarith

/-- Edge product `λ₋ λ₊ = (1 - γ)²`. -/
theorem mp_product {γ : ℝ} (hγ : 0 ≤ γ) : mpMinus γ * mpPlus γ = (1 - γ) ^ 2 := by
  unfold mpMinus mpPlus
  linear_combination (γ + Real.sqrt γ ^ 2 - 2) * Real.sq_sqrt hγ

/-- Edge midpoint `(λ₊ + λ₋)/2 = 1 + γ` (the MP second moment). -/
theorem mp_mean_edges {γ : ℝ} (hγ : 0 ≤ γ) : (mpPlus γ + mpMinus γ) / 2 = 1 + γ := by
  unfold mpMinus mpPlus
  linear_combination Real.sq_sqrt hγ

/-- Condition-number limit `λ₊ / λ₋ = ((1 + √γ)/(1 - √γ))²`. -/
theorem mp_ratio (γ : ℝ) : mpPlus γ / mpMinus γ = ((1 + Real.sqrt γ) / (1 - Real.sqrt γ)) ^ 2 := by
  unfold mpPlus mpMinus
  rw [div_pow]

theorem mp_ratio_ge_one {γ : ℝ} (hγ : 0 ≤ γ) (h1 : γ ≠ 1) : 1 ≤ mpPlus γ / mpMinus γ := by
  rw [le_div_iff₀ (mpMinus_pos hγ h1), one_mul]
  linarith [mp_width γ, Real.sqrt_nonneg γ]

theorem mpMinus_le_mean {γ : ℝ} (hγ : 0 ≤ γ) : mpMinus γ ≤ 1 + γ := by
  rw [mpMinus_eq hγ]; linarith [Real.sqrt_nonneg γ]

theorem mean_le_mpPlus {γ : ℝ} (hγ : 0 ≤ γ) : 1 + γ ≤ mpPlus γ := by
  rw [mpPlus_eq hγ]; linarith [Real.sqrt_nonneg γ]

theorem mpMinus_one : mpMinus 1 = 0 := by simp [mpMinus]

theorem mpPlus_one : mpPlus 1 = 4 := by norm_num [mpPlus]

/-- Duality `γ λ₊(1/γ) = λ₊(γ)`. -/
theorem mpPlus_dual {γ : ℝ} (hγ : 0 < γ) : γ * mpPlus (1 / γ) = mpPlus γ := by
  unfold mpPlus
  rw [one_div, Real.sqrt_inv]
  have hs := Real.sq_sqrt hγ.le
  have hs0 : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  set s := Real.sqrt γ
  rw [← hs]
  field_simp
  ring

theorem mpPlus_le_four {γ : ℝ} (h1 : γ ≤ 1) : mpPlus γ ≤ 4 := by
  have hs : Real.sqrt γ ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
  unfold mpPlus
  nlinarith [Real.sqrt_nonneg γ]

theorem narayana_values :
    narayana 1 1 = 1 ∧ narayana 2 1 = 1 ∧ narayana 2 2 = 1 ∧ narayana 3 1 = 1 ∧
      narayana 3 2 = 3 ∧ narayana 3 3 = 1 ∧ narayana 4 1 = 1 ∧ narayana 4 2 = 6 ∧
      narayana 4 3 = 6 ∧ narayana 4 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem mpMoment_one (γ : ℝ) : mpMoment 1 γ = 1 := by
  simp [mpMoment, narayana_values.1]

theorem mpMoment_two (γ : ℝ) : mpMoment 2 γ = 1 + γ := by
  obtain ⟨_, h21, h22, -⟩ := narayana_values
  simp [mpMoment, sum_range_succ, h21, h22]

theorem mpMoment_three (γ : ℝ) : mpMoment 3 γ = 1 + 3 * γ + γ ^ 2 := by
  obtain ⟨_, _, _, h31, h32, h33, -⟩ := narayana_values
  simp [mpMoment, sum_range_succ, h31, h32, h33]

theorem mpMoment_four (γ : ℝ) : mpMoment 4 γ = 1 + 6 * γ + 6 * γ ^ 2 + γ ^ 3 := by
  obtain ⟨_, _, _, _, _, _, h41, h42, h43, h44⟩ := narayana_values
  simp [mpMoment, sum_range_succ, h41, h42, h43, h44]

/-- Marchenko-Pastur variance is `γ`. -/
theorem mp_variance (γ : ℝ) : mpMoment 2 γ - (mpMoment 1 γ) ^ 2 = γ := by
  rw [mpMoment_two, mpMoment_one]; ring

/-- Third central moment `γ²`. -/
theorem mp_central_three (γ : ℝ) :
    mpMoment 3 γ - 3 * mpMoment 2 γ * mpMoment 1 γ + 2 * (mpMoment 1 γ) ^ 3 = γ ^ 2 := by
  rw [mpMoment_three, mpMoment_two, mpMoment_one]; ring

/-- Fourth central moment `γ³ + 2γ²`. -/
theorem mp_central_four (γ : ℝ) :
    mpMoment 4 γ - 4 * mpMoment 3 γ + 6 * mpMoment 2 γ - 4 * mpMoment 1 γ + 1
      = γ ^ 3 + 2 * γ ^ 2 := by
  rw [mpMoment_four, mpMoment_three, mpMoment_two, mpMoment_one]; ring

/-- At `γ = 1` the Marchenko-Pastur moments are the Catalan numbers. -/
theorem mpMoment_gamma_one_catalan :
    mpMoment 1 1 = catalan 1 ∧ mpMoment 2 1 = catalan 2 ∧ mpMoment 3 1 = catalan 3 ∧
      mpMoment 4 1 = catalan 4 := by
  rw [mpMoment_one, mpMoment_two, mpMoment_three, mpMoment_four, catalan_one, catalan_two,
    catalan_three, catalan_four]
  norm_num

/-- MP moments at `γ = 1` equal the even semicircle moments (squared-semicircle law). -/
theorem mpMoment_one_eq_wigner (k : ℕ) (hk : k ∈ Finset.Icc 1 4) :
    mpMoment k 1 = wignerMoment (2 * k) := by
  rw [wignerMoment_even]
  obtain ⟨h1, h2, h3, h4⟩ := mpMoment_gamma_one_catalan
  simp only [Finset.mem_Icc] at hk
  obtain ⟨hk1, hk4⟩ := hk
  interval_cases k <;> assumption

/-! ## Concrete examples -/

/-- 3×3 symmetric, strictly diagonally dominant matrix. -/
def exA : Fin 3 → Fin 3 → ℝ := ![![5, 1 / 2, 1 / 2], ![1 / 2, 4, 1 / 2], ![1 / 2, 1 / 2, 3]]

theorem exA_symm : ∀ i j, exA i j = exA j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem exA_gershRadius (i : Fin 3) : gershRadius exA i = 1 := by
  rw [gershRadius_eq_sum_offAbs]
  fin_cases i <;> simp [offAbs, exA, Fin.sum_univ_three, abs_of_pos] <;> norm_num

theorem exA_diag : exA 0 0 = 5 ∧ exA 1 1 = 4 ∧ exA 2 2 = 3 := by
  simp [exA]

theorem exA_sdd (i : Fin 3) : gershRadius exA i < exA i i := by
  rw [exA_gershRadius]
  fin_cases i <;> simp [exA]

theorem exA_sdd_abs (i : Fin 3) : gershRadius exA i < |exA i i| :=
  lt_of_lt_of_le (exA_sdd i) (le_abs_self _)

/-- Strict positive definiteness of the example. -/
theorem exA_pd {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < quadForm exA v :=
  sdd_quadForm_pos exA_symm exA_sdd hv

theorem exA_eig_pos {lam : ℝ} {v : Fin 3 → ℝ} (hv : v ≠ 0) (h : matVec exA v = lam • v) :
    0 < lam :=
  sdd_eig_pos exA_sdd hv h

/-- Gershgorin discs `[4, 6] ∪ [3, 5] ∪ [2, 4]`: every eigenvalue lies in `[2, 6]`. -/
theorem exA_eig_bounds {lam : ℝ} {v : Fin 3 → ℝ} (hv : v ≠ 0) (h : matVec exA v = lam • v) :
    2 ≤ lam ∧ lam ≤ 6 := by
  obtain ⟨i, h1, h2⟩ := gershgorin_interval exA hv h
  rw [exA_gershRadius] at h1 h2
  fin_cases i <;> simp [exA] at h1 h2 <;> constructor <;> linarith

theorem exA_ker {v : Fin 3 → ℝ} (hv : matVec exA v = 0) : v = 0 :=
  sdd_ker_trivial exA_sdd_abs hv

theorem exA_quad_lower (v : Fin 3 → ℝ) :
    4 * v 0 ^ 2 + 3 * v 1 ^ 2 + 2 * v 2 ^ 2 ≤ quadForm exA v := by
  have h := quadForm_ge_gersh exA_symm v
  simp only [exA_gershRadius, Fin.sum_univ_three] at h
  rw [exA_diag.1, exA_diag.2.1, exA_diag.2.2] at h
  linarith

theorem exA_trace : trace exA = 12 := by
  simp [trace, exA, Fin.sum_univ_three]; norm_num

theorem exA_frobNormSq : frobNormSq exA = 103 / 2 := by
  simp [frobNormSq_eq_sum_sq, exA, Fin.sum_univ_three]; norm_num

/-- `diag(3, 1)`. -/
def exD : Fin 2 → Fin 2 → ℝ := ![![3, 0], ![0, 1]]

/-- Perturbation `diag(-1/2, 1/2)`. -/
def exP : Fin 2 → Fin 2 → ℝ := ![![-1 / 2, 0], ![0, 1 / 2]]

/-- `diag(1, 3)`, diagonalized by the swapped basis. -/
def exB : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 3]]

def exI : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

def exS : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]

def exLD : Fin 2 → ℝ := ![3, 1]

def exLDP : Fin 2 → ℝ := ![5 / 2, 3 / 2]

theorem exD_eig : IsEigenbasis exD exI exLD := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> simp [dot, exI, Fin.sum_univ_two]
  · intro a; funext k; fin_cases a <;> fin_cases k <;>
      simp [matVec, exD, exI, exLD, Fin.sum_univ_two]
  · intro v k; fin_cases k <;> simp [dot, exI, Fin.sum_univ_two]

theorem exDP_eig : IsEigenbasis (exD + exP) exI exLDP := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> simp [dot, exI, Fin.sum_univ_two]
  · intro a; funext k; fin_cases a <;> fin_cases k <;>
      simp [matVec, exD, exP, exI, exLDP, Fin.sum_univ_two] <;> norm_num
  · intro v k; fin_cases k <;> simp [dot, exI, Fin.sum_univ_two]

theorem exB_eig : IsEigenbasis exB exS exLD := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> simp [dot, exS, Fin.sum_univ_two]
  · intro a; funext k; fin_cases a <;> fin_cases k <;>
      simp [matVec, exB, exS, exLD, Fin.sum_univ_two]
  · intro v k; fin_cases k <;> simp [dot, exS, Fin.sum_univ_two]

theorem exLD_antitone : Antitone exLD := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [exLD] at hab ⊢

theorem exLDP_antitone : Antitone exLDP := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [exLDP] at hab ⊢
  norm_num

theorem exP_opBound : IsSymOpBound exP (1 / 2) := by
  intro v
  rw [quadForm_eq_sum, sqNorm_eq_sum_sq]
  simp [exP, Fin.sum_univ_two]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Weyl on the 2×2 example: every eigenvalue moves by at most `1/2`. -/
theorem ex_weyl (k : Fin 2) : |exLDP k - exLD k| ≤ 1 / 2 :=
  weyl_perturb exD_eig exLD_antitone exDP_eig exLDP_antitone exP_opBound k

/-- The Weyl bound is attained. -/
theorem ex_weyl_tight : |exLDP 0 - exLD 0| = 1 / 2 := by
  simp [exLDP, exLD]; norm_num [abs_of_neg]

theorem ex_hw_perturb : ∑ a, (exLD a - exLDP a) ^ 2 ≤ frobNormSq (exD - (exD + exP)) :=
  hoffman_wielandt exD_eig exLD_antitone exDP_eig exLDP_antitone

/-- Hoffman-Wielandt is tight for commuting perturbations: both sides equal `1/2`. -/
theorem ex_hw_perturb_values :
    ∑ a, (exLD a - exLDP a) ^ 2 = 1 / 2 ∧ frobNormSq (exD - (exD + exP)) = 1 / 2 := by
  constructor
  · simp [exLD, exLDP, Fin.sum_univ_two]; norm_num
  · simp [frobNormSq_eq_sum_sq, exD, exP, Fin.sum_univ_two]; norm_num

theorem ex_frob_diff : frobNormSq (exD - exB) = 8 := by
  simp [frobNormSq_eq_sum_sq, exD, exB, Fin.sum_univ_two]; norm_num

theorem ex_frobInner : frobInner exD exB = 6 := by
  simp [frobInner, exD, exB, Fin.sum_univ_two]; norm_num

/-- von Neumann upper bound on the swapped example: `6 ≤ 3·3 + 1·1 = 10`. -/
theorem ex_von_neumann : frobInner exD exB ≤ ∑ a, exLD a * exLD a :=
  von_neumann exD_eig exLD_antitone exB_eig exLD_antitone

theorem ex_von_neumann_value : ∑ a, exLD a * exLD a = 10 := by
  simp [exLD, Fin.sum_univ_two]; norm_num

/-- Hoffman-Wielandt on the swapped example (sorted spectra coincide): `0 ≤ 8`. -/
theorem ex_hw : ∑ a, (exLD a - exLD a) ^ 2 ≤ frobNormSq (exD - exB) :=
  hoffman_wielandt exD_eig exLD_antitone exB_eig exLD_antitone

/-- Reversed Hoffman-Wielandt on the swapped example (here an equality `8 = 8`). -/
theorem ex_hw_upper : frobNormSq (exD - exB) ≤ ∑ a, (exLD a - exLD (Fin.rev a)) ^ 2 :=
  hoffman_wielandt_upper exD_eig exLD_antitone exB_eig exLD_antitone

theorem ex_mat2_psd : IsPSD (mat2 2 1 1) := by
  rw [schur_psd_iff_det (by norm_num)]; norm_num

theorem ex_mat2_not_psd : ¬ IsPSD (mat2 1 2 1) := by
  rw [schur_psd_iff_det (by norm_num)]; norm_num

theorem sqrt_quarter : Real.sqrt (1 / 4) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem mp_quarter_minus : mpMinus (1 / 4) = 1 / 4 := by
  rw [mpMinus, sqrt_quarter]; norm_num

theorem mp_quarter_plus : mpPlus (1 / 4) = 9 / 4 := by
  rw [mpPlus, sqrt_quarter]; norm_num

theorem mp_quarter_width : mpPlus (1 / 4) - mpMinus (1 / 4) = 2 := by
  rw [mp_quarter_plus, mp_quarter_minus]; norm_num

theorem mp_quarter_product : mpMinus (1 / 4) * mpPlus (1 / 4) = 9 / 16 := by
  rw [mp_quarter_plus, mp_quarter_minus]; norm_num

theorem mp_quarter_ratio : mpPlus (1 / 4) / mpMinus (1 / 4) = 9 := by
  rw [mp_quarter_plus, mp_quarter_minus]; norm_num

theorem mp_quarter_m2 : mpMoment 2 (1 / 4) = 5 / 4 := by
  rw [mpMoment_two]; norm_num

theorem mp_quarter_m3 : mpMoment 3 (1 / 4) = 29 / 16 := by
  rw [mpMoment_three]; norm_num

theorem mp_quarter_m4 : mpMoment 4 (1 / 4) = 185 / 64 := by
  rw [mpMoment_four]; norm_num

end

end StatKit.RandomMatrix
