import Mathlib

/-!
# StatKit.PCAAndLowRank: PCA, spectral identities, Ky Fan, Eckart-Young, power iteration, Procrustes

Everything is elementary finite-dimensional linear algebra on `Fin d → ℝ`.

* `dot`, `sqNorm`, `matVec`, `quadForm`, `IsOrthonormal`.
* Data `X : Fin n → Fin d → ℝ`: `sampleMean`, `centered` (columns sum to zero), `sampleCov`
  (symmetric, PSD with the exact formula `quadForm (sampleCov X) v = (∑ i, ⟪cᵢ, v⟫²) / n`),
  `totalVar = trace (sampleCov X)`.
* Orthogonal projection `projU` / residual `residU` onto an orthonormal family: orthogonality,
  Pythagoras, Bessel's inequality, best approximation (with exact equality case), and the exact
  PCA variance-reconstruction identity `recon error = totalVar - explained variance`.
* `IsEigenbasis A E lam` (orthonormal, eigen equations, completeness): Parseval, spectral form of
  the quadratic form, entries `A j k = ∑ λ_a E_a j E_a k`, trace and Frobenius identities,
  Rayleigh-Ritz bounds, the majorization lemma `antitone_weighted_sum_le_prefix`, Ky Fan
  `r`-subspace optimality (attained by the top-`r` eigenvectors), PCA Eckart-Young optimality of
  the reconstruction error, and the proportion of variance explained `pve`.
* Chebyshev-type nonnegative sum inequality and exact monotonicity of the power-iteration
  Rayleigh quotient.
* Orthogonal Procrustes: exact expansion of `frobDiffSq`, trace bound `tr(Qᵀ M) ≤ ∑ σ` for any
  norm-preserving `Q`, attained by `Q* = ∑ U_a V_aᵀ`.
* Concrete examples on `Σ = diag(4, 1)`.
-/

namespace StatKit.PCAAndLowRank

open Finset

noncomputable section

variable {d n r : ℕ}

/-! ## Basic linear algebra on `Fin d → ℝ` -/

/-- Euclidean inner product. -/
def dot (u v : Fin d → ℝ) : ℝ := ∑ k : Fin d, u k * v k

/-- Squared Euclidean norm. -/
def sqNorm (v : Fin d → ℝ) : ℝ := dot v v

/-- Matrix-vector product. -/
def matVec (A : Fin d → Fin d → ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun j => ∑ k : Fin d, A j k * v k

/-- Quadratic form `vᵀ A v`. -/
def quadForm (A : Fin d → Fin d → ℝ) (v : Fin d → ℝ) : ℝ := dot v (matVec A v)

/-- An orthonormal family of `r` vectors in `ℝ^d`. -/
def IsOrthonormal (U : Fin r → Fin d → ℝ) : Prop :=
  ∀ a b : Fin r, dot (U a) (U b) = if a = b then 1 else 0

variable {U : Fin r → Fin d → ℝ}

theorem dot_comm (u v : Fin d → ℝ) : dot u v = dot v u := by
  unfold dot; exact sum_congr rfl fun k _ => mul_comm _ _

theorem sqNorm_nonneg (v : Fin d → ℝ) : 0 ≤ sqNorm v := by
  unfold sqNorm dot; exact sum_nonneg fun k _ => mul_self_nonneg (v k)

theorem sqNorm_eq_sum_sq (v : Fin d → ℝ) : sqNorm v = ∑ k, v k ^ 2 := by
  unfold sqNorm dot; exact sum_congr rfl fun k _ => (sq _).symm

theorem dot_sub_right (u v w : Fin d → ℝ) :
    dot u (fun k => v k - w k) = dot u v - dot u w := by
  unfold dot; rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => mul_sub _ _ _

theorem dot_smul_right (c : ℝ) (u v : Fin d → ℝ) : dot u (fun k => c * v k) = c * dot u v := by
  unfold dot; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring

theorem sqNorm_sub (x y : Fin d → ℝ) :
    sqNorm (fun k => x k - y k) = sqNorm x - 2 * dot x y + sqNorm y := by
  unfold sqNorm dot
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- Cauchy-Schwarz for unit vectors, from `0 ≤ ‖u - w‖²`. -/
theorem dot_le_one_of_unit {u w : Fin d → ℝ} (hu : sqNorm u = 1) (hw : sqNorm w = 1) :
    dot u w ≤ 1 := by
  have h := sqNorm_nonneg (fun k => u k - w k)
  rw [sqNorm_sub, hu, hw] at h
  linarith

theorem dot_lincomb_left (c : Fin r → ℝ) (U : Fin r → Fin d → ℝ) (y : Fin d → ℝ) :
    dot (fun k => ∑ a, c a * U a k) y = ∑ a, c a * dot (U a) y := by
  unfold dot
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun k _ => by ring

theorem dot_lincomb_right (c : Fin r → ℝ) (U : Fin r → Fin d → ℝ) (y : Fin d → ℝ) :
    dot y (fun k => ∑ a, c a * U a k) = ∑ a, c a * dot y (U a) := by
  rw [dot_comm, dot_lincomb_left]; exact sum_congr rfl fun a _ => by rw [dot_comm]

theorem ortho_sum (hU : IsOrthonormal U) (c : Fin r → ℝ) (b : Fin r) :
    ∑ a, c a * dot (U a) (U b) = c b := by
  have h : ∀ a b : Fin r, dot (U a) (U b) = if a = b then 1 else 0 := hU
  simp [h]

theorem dot_self_eq_one (hU : IsOrthonormal U) (a : Fin r) : dot (U a) (U a) = 1 := by
  rw [hU a a]; simp

/-- Squared norm of a linear combination of an orthonormal family. -/
theorem sqNorm_lincomb (hU : IsOrthonormal U) (c : Fin r → ℝ) :
    sqNorm (fun k => ∑ a, c a * U a k) = ∑ a, c a ^ 2 := by
  unfold sqNorm
  rw [dot_lincomb_left]
  refine sum_congr rfl fun a _ => ?_
  rw [dot_comm, dot_lincomb_left, ortho_sum hU, sq]

theorem sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := sum_comm

/-! ## Centered data, sample covariance, total variance -/

/-- Column means. -/
def sampleMean (X : Fin n → Fin d → ℝ) (k : Fin d) : ℝ := (∑ i : Fin n, X i k) / (n : ℝ)

/-- Centered data. -/
def centered (X : Fin n → Fin d → ℝ) (i : Fin n) (k : Fin d) : ℝ := X i k - sampleMean X k

/-- Sample covariance (divisor `n`). -/
def sampleCov (X : Fin n → Fin d → ℝ) (j k : Fin d) : ℝ :=
  (∑ i : Fin n, centered X i j * centered X i k) / (n : ℝ)

/-- Total variance: mean squared norm of the centered data. -/
def totalVar (X : Fin n → Fin d → ℝ) : ℝ := (∑ i : Fin n, sqNorm (centered X i)) / (n : ℝ)

theorem centered_sum_zero (X : Fin n → Fin d → ℝ) (hn : 0 < n) (k : Fin d) :
    ∑ i, centered X i k = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold centered sampleMean
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem sampleCov_symm (X : Fin n → Fin d → ℝ) (j k : Fin d) :
    sampleCov X j k = sampleCov X k j := by
  unfold sampleCov; congr 1; exact sum_congr rfl fun i _ => mul_comm _ _

theorem quadForm_sampleCov (X : Fin n → Fin d → ℝ) (v : Fin d → ℝ) :
    quadForm (sampleCov X) v = (∑ i, (dot (centered X i) v) ^ 2) / (n : ℝ) := by
  have h : ∀ i, (dot (centered X i) v) ^ 2
      = ∑ j, ∑ k, centered X i j * v j * (centered X i k * v k) := fun i => by
    rw [sq]; unfold dot; rw [sum_mul_sum]
  simp only [h]
  unfold quadForm dot matVec sampleCov
  simp only [sum_div, mul_sum, sum_mul]
  refine (sum_comm3 _).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem quadForm_sampleCov_nonneg (X : Fin n → Fin d → ℝ) (v : Fin d → ℝ) :
    0 ≤ quadForm (sampleCov X) v := by
  rw [quadForm_sampleCov]
  exact div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg n)

theorem totalVar_eq_trace (X : Fin n → Fin d → ℝ) : totalVar X = ∑ k, sampleCov X k k := by
  unfold totalVar sampleCov sqNorm dot
  rw [← sum_div, sum_comm]

theorem totalVar_nonneg (X : Fin n → Fin d → ℝ) : 0 ≤ totalVar X :=
  div_nonneg (sum_nonneg fun _ _ => sqNorm_nonneg _) (Nat.cast_nonneg n)

/-! ## Orthogonal projection onto an orthonormal family -/

/-- Orthogonal projection onto `span U`. -/
def projU (U : Fin r → Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun k => ∑ a : Fin r, dot x (U a) * U a k

/-- Residual `x - projU U x`. -/
def residU (U : Fin r → Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ := fun k => x k - projU U x k

theorem dot_projU_left (U : Fin r → Fin d → ℝ) (x y : Fin d → ℝ) :
    dot (projU U x) y = ∑ a, dot x (U a) * dot (U a) y :=
  dot_lincomb_left _ _ _

theorem dot_projU_basis (hU : IsOrthonormal U) (x : Fin d → ℝ) (b : Fin r) :
    dot (projU U x) (U b) = dot x (U b) := by
  rw [dot_projU_left, ortho_sum hU]

theorem dot_projU_self_left (x : Fin d → ℝ) :
    dot (projU U x) x = ∑ a, (dot x (U a)) ^ 2 := by
  rw [dot_projU_left]; exact sum_congr rfl fun a _ => by rw [dot_comm (U a) x, sq]

theorem sqNorm_projU (hU : IsOrthonormal U) (x : Fin d → ℝ) :
    sqNorm (projU U x) = ∑ a, (dot x (U a)) ^ 2 := by
  unfold sqNorm
  rw [dot_projU_left]
  exact sum_congr rfl fun a _ => by rw [dot_comm (U a), dot_projU_basis hU, sq]

theorem dot_projU_residU (hU : IsOrthonormal U) (x : Fin d → ℝ) :
    dot (projU U x) (residU U x) = 0 := by
  have h2 : dot (projU U x) (projU U x) = ∑ a, (dot x (U a)) ^ 2 := sqNorm_projU hU x
  unfold residU
  rw [dot_sub_right, dot_projU_self_left, h2, sub_self]

theorem sqNorm_residU (hU : IsOrthonormal U) (x : Fin d → ℝ) :
    sqNorm (residU U x) = sqNorm x - ∑ a, (dot x (U a)) ^ 2 := by
  unfold residU
  rw [sqNorm_sub, dot_comm x, dot_projU_self_left, sqNorm_projU hU]
  ring

/-- Pythagoras: `‖x‖² = ‖P x‖² + ‖x - P x‖²`. -/
theorem pythagoras_projU (hU : IsOrthonormal U) (x : Fin d → ℝ) :
    sqNorm x = sqNorm (projU U x) + sqNorm (residU U x) := by
  rw [sqNorm_projU hU, sqNorm_residU hU]; ring

/-- Bessel's inequality. -/
theorem bessel_ineq (hU : IsOrthonormal U) (x : Fin d → ℝ) :
    ∑ a, (dot x (U a)) ^ 2 ≤ sqNorm x := by
  have h1 := sqNorm_residU hU x
  have h2 := sqNorm_nonneg (residU U x)
  linarith

theorem sqNorm_projU_le (hU : IsOrthonormal U) (x : Fin d → ℝ) :
    sqNorm (projU U x) ≤ sqNorm x := by
  rw [sqNorm_projU hU]; exact bessel_ineq hU x

/-- Exact excess error of an arbitrary combination over the projection. -/
theorem sqNorm_sub_lincomb (hU : IsOrthonormal U) (x : Fin d → ℝ) (c : Fin r → ℝ) :
    sqNorm (fun k => x k - ∑ a, c a * U a k)
      = sqNorm (residU U x) + ∑ a, (c a - dot x (U a)) ^ 2 := by
  rw [sqNorm_sub, sqNorm_lincomb hU, dot_lincomb_right, sqNorm_residU hU]
  have h : ∑ a, (c a - dot x (U a)) ^ 2
      = ∑ a, c a ^ 2 - 2 * ∑ a, c a * dot x (U a) + ∑ a, (dot x (U a)) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [h]; ring

theorem sqNorm_sub_projU (x : Fin d → ℝ) : sqNorm (x - projU U x) = sqNorm (residU U x) := rfl

/-- Best approximation: the projection minimizes the squared error over `span U`. -/
theorem projU_minimizes_sqNorm (hU : IsOrthonormal U) (x : Fin d → ℝ) (c : Fin r → ℝ) :
    sqNorm (x - projU U x) ≤ sqNorm (fun k => x k - ∑ a, c a * U a k) := by
  rw [sqNorm_sub_lincomb hU, sqNorm_sub_projU]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ => sq_nonneg _)

/-- Equality case of best approximation: only the orthogonal coefficients attain it. -/
theorem projU_minimizes_sqNorm_eq_iff (hU : IsOrthonormal U) (x : Fin d → ℝ) (c : Fin r → ℝ) :
    sqNorm (x - projU U x) = sqNorm (fun k => x k - ∑ a, c a * U a k)
      ↔ ∀ a, c a = dot x (U a) := by
  rw [sqNorm_sub_lincomb hU, sqNorm_sub_projU]
  constructor
  · intro h a
    have h0 : ∑ a, (c a - dot x (U a)) ^ 2 = 0 := by linarith
    have h1 := (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (c a - dot x (U a))).mp h0 a
      (mem_univ a)
    have h2 : c a - dot x (U a) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    linarith
  · intro h
    simp [h]

/-- Exact PCA identity: mean reconstruction error = total variance - explained variance. -/
theorem pca_recon_eq_total_sub_explained (X : Fin n → Fin d → ℝ) (hU : IsOrthonormal U) :
    (∑ i : Fin n, sqNorm (residU U (centered X i))) / (n : ℝ)
      = totalVar X - ∑ a : Fin r, quadForm (sampleCov X) (U a) := by
  simp only [sqNorm_residU hU, quadForm_sampleCov, sum_sub_distrib, sub_div, totalVar]
  rw [← sum_div, sum_comm]

theorem explained_le_totalVar (X : Fin n → Fin d → ℝ) (hU : IsOrthonormal U) :
    ∑ a : Fin r, quadForm (sampleCov X) (U a) ≤ totalVar X := by
  have h := pca_recon_eq_total_sub_explained X hU
  have h0 : 0 ≤ (∑ i : Fin n, sqNorm (residU U (centered X i))) / (n : ℝ) :=
    div_nonneg (sum_nonneg fun i _ => sqNorm_nonneg _) (Nat.cast_nonneg n)
  linarith

/-! ## Spectral decomposition -/

/-- `E` is an orthonormal eigenbasis of `A` with eigenvalues `lam` (completeness included). -/
def IsEigenbasis (A : Fin d → Fin d → ℝ) (E : Fin d → Fin d → ℝ) (lam : Fin d → ℝ) : Prop :=
  IsOrthonormal E ∧ (∀ a, matVec A (E a) = fun k => lam a * E a k) ∧
    (∀ (v : Fin d → ℝ) k, v k = ∑ a : Fin d, dot v (E a) * E a k)

variable {A : Fin d → Fin d → ℝ} {E : Fin d → Fin d → ℝ} {lam : Fin d → ℝ}

theorem projU_eigenbasis (h : IsEigenbasis A E lam) (v : Fin d → ℝ) : projU E v = v :=
  funext fun k => (h.2.2 v k).symm

theorem matVec_lincomb (A : Fin d → Fin d → ℝ) (c : Fin r → ℝ) (U : Fin r → Fin d → ℝ) :
    matVec A (fun k => ∑ a, c a * U a k) = fun j => ∑ a, c a * matVec A (U a) j := by
  funext j
  unfold matVec
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem matVec_eig_expand (h : IsEigenbasis A E lam) (v : Fin d → ℝ) :
    matVec A v = fun j => ∑ a, (dot v (E a) * lam a) * E a j := by
  conv_lhs => rw [← projU_eigenbasis h v]
  unfold projU
  rw [matVec_lincomb]
  funext j
  refine sum_congr rfl fun a _ => ?_
  simp only [h.2.1 a]
  ring

/-- Parseval for the squared norm. -/
theorem parseval_sqNorm (h : IsEigenbasis A E lam) (v : Fin d → ℝ) :
    sqNorm v = ∑ a : Fin d, (dot v (E a)) ^ 2 := by
  conv_lhs => rw [← projU_eigenbasis h v]
  exact sqNorm_projU h.1 v

/-- Parseval for the inner product. -/
theorem parseval_dot (h : IsEigenbasis A E lam) (u v : Fin d → ℝ) :
    dot u v = ∑ a : Fin d, dot u (E a) * dot v (E a) := by
  conv_lhs => rw [← projU_eigenbasis h u]
  rw [dot_projU_left]
  exact sum_congr rfl fun a _ => by rw [dot_comm (E a) v]

/-- Spectral form of the quadratic form. -/
theorem quadForm_spectral (h : IsEigenbasis A E lam) (v : Fin d → ℝ) :
    quadForm A v = ∑ a : Fin d, lam a * (dot v (E a)) ^ 2 := by
  unfold quadForm
  rw [matVec_eig_expand h, dot_lincomb_right]
  exact sum_congr rfl fun _ _ => by ring

theorem quadForm_eigvec (h : IsEigenbasis A E lam) (a : Fin d) : quadForm A (E a) = lam a := by
  unfold quadForm
  rw [h.2.1 a, dot_smul_right, dot_self_eq_one h.1, mul_one]

/-- Spectral decomposition of the entries: `A j k = ∑ λ_a E_a j E_a k`. -/
theorem entry_spectral (h : IsEigenbasis A E lam) (j k : Fin d) :
    A j k = ∑ a, lam a * E a j * E a k := by
  have h1 : A j k = matVec A (fun i => if i = k then 1 else 0) j := by simp [matVec]
  rw [h1, matVec_eig_expand h]
  refine sum_congr rfl fun a _ => ?_
  have h2 : dot (fun i => if i = k then (1 : ℝ) else 0) (E a) = E a k := by simp [dot]
  simp only [h2]
  ring

/-- Symmetry `A j k = A k j` follows from the spectral form. -/
theorem symm_of_eigenbasis (h : IsEigenbasis A E lam) (j k : Fin d) : A j k = A k j := by
  rw [entry_spectral h j k, entry_spectral h k j]
  exact sum_congr rfl fun _ _ => by ring

theorem trace_eq_sum_eigvals (h : IsEigenbasis A E lam) : ∑ k : Fin d, A k k = ∑ a : Fin d, lam a := by
  simp only [entry_spectral h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  calc ∑ k, lam a * E a k * E a k = lam a * dot (E a) (E a) := by
        unfold dot; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = lam a := by rw [dot_self_eq_one h.1, mul_one]

theorem frobSq_eq_sum_sq_eigvals (h : IsEigenbasis A E lam) :
    ∑ j : Fin d, ∑ k : Fin d, (A j k) ^ 2 = ∑ a : Fin d, (lam a) ^ 2 := by
  have hcol : ∀ k, ∑ j, (A j k) ^ 2 = ∑ a, (lam a * E a k) ^ 2 := by
    intro k
    have e : (fun j => A j k) = fun j => ∑ a, (lam a * E a k) * E a j :=
      funext fun j => by rw [entry_spectral h j k]; exact sum_congr rfl fun _ _ => by ring
    calc ∑ j, (A j k) ^ 2 = sqNorm (fun j => ∑ a, (lam a * E a k) * E a j) := by
          rw [← e, sqNorm_eq_sum_sq]
      _ = ∑ a, (lam a * E a k) ^ 2 := sqNorm_lincomb h.1 _
  rw [sum_comm]
  simp only [hcol]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  calc ∑ k, (lam a * E a k) ^ 2 = lam a ^ 2 * dot (E a) (E a) := by
        unfold dot; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = lam a ^ 2 := by rw [dot_self_eq_one h.1, mul_one]

/-! ## Rayleigh-Ritz -/

theorem rayleigh_ritz_le_max (h : IsEigenbasis A E lam) (hl : Antitone lam) (hd : 0 < d)
    {v : Fin d → ℝ} (hv : sqNorm v = 1) : quadForm A v ≤ lam ⟨0, hd⟩ := by
  rw [quadForm_spectral h]
  calc ∑ a, lam a * (dot v (E a)) ^ 2 ≤ ∑ a, lam ⟨0, hd⟩ * (dot v (E a)) ^ 2 :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
          (hl (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))) (sq_nonneg _)
    _ = lam ⟨0, hd⟩ := by rw [← mul_sum, ← parseval_sqNorm h, hv, mul_one]

theorem rayleigh_ritz_ge_min (h : IsEigenbasis A E lam) (hl : Antitone lam) (hd : 0 < d)
    {v : Fin d → ℝ} (hv : sqNorm v = 1) :
    lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ≤ quadForm A v := by
  rw [quadForm_spectral h]
  calc lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
        = ∑ a, lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ * (dot v (E a)) ^ 2 := by
          rw [← mul_sum, ← parseval_sqNorm h, hv, mul_one]
    _ ≤ ∑ a, lam a * (dot v (E a)) ^ 2 :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
          (hl (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt a.isLt))) (sq_nonneg _)

theorem rayleigh_ritz_attained_max (h : IsEigenbasis A E lam) (hd : 0 < d) :
    quadForm A (E ⟨0, hd⟩) = lam ⟨0, hd⟩ ∧ sqNorm (E ⟨0, hd⟩) = 1 :=
  ⟨quadForm_eigvec h _, dot_self_eq_one h.1 _⟩

theorem rayleigh_ritz_attained_min (h : IsEigenbasis A E lam) (hd : 0 < d) :
    quadForm A (E ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) = lam ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ :=
  quadForm_eigvec h _

/-! ## Majorization and Ky Fan -/

theorem count_prefix (hr : r ≤ d) : ∑ a : Fin d, (if (a : ℕ) < r then (1 : ℝ) else 0) = r := by
  refine (Fin.sum_univ_eq_sum_range (fun i => if i < r then (1 : ℝ) else 0) d).trans ?_
  rw [sum_boole]
  have hf : (range d).filter (fun i => i < r) = range r := by
    ext i; simp only [mem_filter, mem_range]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [hf, card_range]

/-- Discrete majorization: antitone weights against `[0, 1]`-weights of total mass `r`. -/
theorem antitone_weighted_sum_le_prefix {lam w : Fin d → ℝ} (hl : Antitone lam) (hr : r ≤ d)
    (hw : ∀ a, 0 ≤ w a ∧ w a ≤ 1) (hsum : ∑ a, w a = (r : ℝ)) :
    ∑ a : Fin d, lam a * w a ≤ ∑ a : Fin d, if (a : ℕ) < r then lam a else 0 := by
  rcases hr.lt_or_eq with hlt | heq
  · have key : ∀ a : Fin d,
        (lam a - lam ⟨r, hlt⟩) * (w a - if (a : ℕ) < r then 1 else 0) ≤ 0 := by
      intro a
      by_cases ha : (a : ℕ) < r
      · rw [if_pos ha]
        have : lam ⟨r, hlt⟩ ≤ lam a := hl (Fin.le_iff_val_le_val.mpr ha.le)
        nlinarith [(hw a).2]
      · rw [if_neg ha]
        have : lam a ≤ lam ⟨r, hlt⟩ := hl (Fin.le_iff_val_le_val.mpr (not_lt.mp ha))
        nlinarith [(hw a).1]
    have e1 : ∀ a : Fin d, lam a * w a - (if (a : ℕ) < r then lam a else 0)
        = (lam a - lam ⟨r, hlt⟩) * (w a - if (a : ℕ) < r then 1 else 0)
          + (lam ⟨r, hlt⟩ * w a - lam ⟨r, hlt⟩ * (if (a : ℕ) < r then (1 : ℝ) else 0)) := by
      intro a; split_ifs <;> ring
    have e2 : ∑ a : Fin d, (lam a * w a - (if (a : ℕ) < r then lam a else 0))
        = ∑ a : Fin d, (lam a - lam ⟨r, hlt⟩) * (w a - if (a : ℕ) < r then 1 else 0)
          + (lam ⟨r, hlt⟩ * ∑ a, w a
            - lam ⟨r, hlt⟩ * ∑ a : Fin d, (if (a : ℕ) < r then (1 : ℝ) else 0)) := by
      rw [sum_congr rfl fun a _ => e1 a, sum_add_distrib, sum_sub_distrib, mul_sum, mul_sum]
    have e3 : ∑ a : Fin d, (lam a * w a - (if (a : ℕ) < r then lam a else 0))
        = ∑ a, lam a * w a - ∑ a : Fin d, (if (a : ℕ) < r then lam a else 0) := by
      rw [sum_sub_distrib]
    rw [hsum, count_prefix hr] at e2
    have hneg := sum_nonpos fun a (_ : a ∈ univ) => key a
    linarith
  · subst heq
    have h0 : ∑ a : Fin r, (1 - w a) = 0 := by rw [sum_sub_distrib, hsum]; simp
    have hw1 : ∀ a, w a = 1 := fun a => by
      have := (sum_eq_zero_iff_of_nonneg fun a _ => sub_nonneg.mpr (hw a).2).mp h0 a (mem_univ a)
      linarith
    exact le_of_eq (sum_congr rfl fun a _ => by rw [hw1, mul_one, if_pos a.isLt])

/-- Helper for prefix sums of eigenvalues indexed by `ℕ`. -/
def prefixFn (lam : Fin d → ℝ) (i : ℕ) : ℝ := if h : i < d then lam ⟨i, h⟩ else 0

theorem sum_prefix_eq (lam : Fin d → ℝ) (hr : r ≤ d) :
    ∑ b : Fin r, lam ⟨b.1, lt_of_lt_of_le b.2 hr⟩
      = ∑ a : Fin d, if (a : ℕ) < r then lam a else 0 := by
  have h1 : ∑ b : Fin r, lam ⟨b.1, lt_of_lt_of_le b.2 hr⟩ = ∑ b : Fin r, prefixFn lam b.1 :=
    sum_congr rfl fun b _ => by simp only [prefixFn, dif_pos (lt_of_lt_of_le b.2 hr)]
  have h2 : ∑ a : Fin d, (if (a : ℕ) < r then lam a else 0)
      = ∑ a : Fin d, (if (a : ℕ) < r then prefixFn lam a.1 else 0) :=
    sum_congr rfl fun a _ => by simp only [prefixFn, dif_pos a.2]
  calc ∑ b : Fin r, lam ⟨b.1, lt_of_lt_of_le b.2 hr⟩ = ∑ b : Fin r, prefixFn lam b.1 := h1
    _ = ∑ i ∈ range r, prefixFn lam i := Fin.sum_univ_eq_sum_range (prefixFn lam) r
    _ = ∑ i ∈ (range d).filter (fun i => i < r), prefixFn lam i := by
        congr 1; ext i; simp only [mem_filter, mem_range]
        exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
    _ = ∑ i ∈ range d, if i < r then prefixFn lam i else 0 := sum_filter _ _
    _ = ∑ a : Fin d, (if (a : ℕ) < r then prefixFn lam a.1 else 0) :=
        (Fin.sum_univ_eq_sum_range (fun i => if i < r then prefixFn lam i else 0) d).symm
    _ = _ := h2.symm

/-- Ky Fan: the explained variance of any orthonormal `r`-frame is at most the top-`r` sum. -/
theorem ky_fan_sum_le (h : IsEigenbasis A E lam) (hl : Antitone lam) (hU : IsOrthonormal U)
    (hr : r ≤ d) :
    ∑ b : Fin r, quadForm A (U b) ≤ ∑ a : Fin d, if (a : ℕ) < r then lam a else 0 := by
  have hq : ∑ b, quadForm A (U b) = ∑ a, lam a * ∑ b, (dot (U b) (E a)) ^ 2 := by
    simp only [quadForm_spectral h, mul_sum]; exact sum_comm
  rw [hq]
  refine antitone_weighted_sum_le_prefix hl hr
    (fun a => ⟨sum_nonneg fun _ _ => sq_nonneg _, ?_⟩) ?_
  · have hb := bessel_ineq hU (E a)
    have h1 : sqNorm (E a) = 1 := dot_self_eq_one h.1 a
    rw [h1] at hb
    calc ∑ b, (dot (U b) (E a)) ^ 2 = ∑ b, (dot (E a) (U b)) ^ 2 :=
          sum_congr rfl fun b _ => by rw [dot_comm]
      _ ≤ 1 := hb
  · rw [sum_comm]
    simp only [← parseval_sqNorm h]
    have h1 : ∀ b, sqNorm (U b) = 1 := fun b => dot_self_eq_one hU b
    simp [h1]

/-- The top-`r` eigenvectors. -/
def topU (E : Fin d → Fin d → ℝ) (hr : r ≤ d) : Fin r → Fin d → ℝ :=
  fun b => E ⟨b.1, lt_of_lt_of_le b.2 hr⟩

theorem topU_orthonormal (hE : IsOrthonormal E) (hr : r ≤ d) : IsOrthonormal (topU E hr) := by
  intro a b
  unfold topU
  rw [hE]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab, if_neg]
    intro hc; exact hab (Fin.ext (Fin.mk.inj hc))

/-- Ky Fan equality: the top-`r` eigenvectors attain the bound. -/
theorem ky_fan_attained (h : IsEigenbasis A E lam) (hr : r ≤ d) :
    ∑ b : Fin r, quadForm A (topU E hr b) = ∑ a : Fin d, if (a : ℕ) < r then lam a else 0 := by
  simp only [topU, quadForm_eigvec h]
  exact sum_prefix_eq lam hr

/-- Ky Fan PCA optimality: top-`r` eigenvectors maximize explained variance. -/
theorem ky_fan_pca_opt (h : IsEigenbasis A E lam) (hl : Antitone lam) (hU : IsOrthonormal U)
    (hr : r ≤ d) : ∑ b : Fin r, quadForm A (U b) ≤ ∑ b : Fin r, quadForm A (topU E hr b) := by
  rw [ky_fan_attained h hr]; exact ky_fan_sum_le h hl hU hr

theorem tail_eq (lam : Fin d → ℝ) (r : ℕ) :
    ∑ a : Fin d, (if r ≤ (a : ℕ) then lam a else 0)
      = ∑ a, lam a - ∑ a : Fin d, (if (a : ℕ) < r then lam a else 0) := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by split_ifs <;> first | (exfalso; omega) | ring

/-- PCA Eckart-Young: every orthonormal `r`-frame has reconstruction error at least the sum of
the trailing eigenvalues of the sample covariance. -/
theorem pca_eckart_young_opt (X : Fin n → Fin d → ℝ) (h : IsEigenbasis (sampleCov X) E lam)
    (hl : Antitone lam) (hU : IsOrthonormal U) (hr : r ≤ d) :
    ∑ a : Fin d, (if r ≤ (a : ℕ) then lam a else 0)
      ≤ (∑ i : Fin n, sqNorm (residU U (centered X i))) / (n : ℝ) := by
  rw [pca_recon_eq_total_sub_explained X hU, totalVar_eq_trace, trace_eq_sum_eigvals h, tail_eq]
  have := ky_fan_sum_le h hl hU hr
  linarith

/-- PCA Eckart-Young equality: the top-`r` principal components attain the bound. -/
theorem pca_eckart_young_attained (X : Fin n → Fin d → ℝ) (h : IsEigenbasis (sampleCov X) E lam)
    (hr : r ≤ d) :
    (∑ i : Fin n, sqNorm (residU (topU E hr) (centered X i))) / (n : ℝ)
      = ∑ a : Fin d, (if r ≤ (a : ℕ) then lam a else 0) := by
  rw [pca_recon_eq_total_sub_explained X (topU_orthonormal h.1 hr), totalVar_eq_trace,
    trace_eq_sum_eigvals h, tail_eq, ky_fan_attained h hr]

/-! ## Proportion of variance explained -/

/-- Proportion of variance explained by the first `r` components. -/
def pve (lam : Fin d → ℝ) (r : ℕ) : ℝ :=
  (∑ a : Fin d, if (a : ℕ) < r then lam a else 0) / (∑ a : Fin d, lam a)

theorem pve_nonneg (hnn : ∀ a, 0 ≤ lam a) (hpos : 0 < ∑ a, lam a) (r : ℕ) : 0 ≤ pve lam r := by
  unfold pve
  refine div_nonneg (sum_nonneg fun a _ => ?_) hpos.le
  split_ifs
  · exact hnn a
  · exact le_refl _

theorem pve_le_one (hnn : ∀ a, 0 ≤ lam a) (hpos : 0 < ∑ a, lam a) (r : ℕ) : pve lam r ≤ 1 := by
  unfold pve
  rw [div_le_one hpos]
  refine sum_le_sum fun a _ => ?_
  split_ifs
  · exact le_refl _
  · exact hnn a

theorem pve_mono (hnn : ∀ a, 0 ≤ lam a) (hpos : 0 < ∑ a, lam a) {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) :
    pve lam r₁ ≤ pve lam r₂ := by
  unfold pve
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun a _ => ?_) (inv_nonneg.mpr hpos.le)
  split_ifs with h1 h2
  · exact le_refl _
  · omega
  · exact hnn a
  · exact le_refl _

theorem pve_zero (lam : Fin d → ℝ) : pve lam 0 = 0 := by
  simp [pve]

theorem pve_full (hpos : 0 < ∑ a, lam a) : pve lam d = 1 := by
  unfold pve
  rw [show (∑ a : Fin d, if (a : ℕ) < d then lam a else 0) = ∑ a, lam a from
    sum_congr rfl fun a _ => if_pos a.isLt]
  exact div_self hpos.ne'

/-! ## Chebyshev sum inequality and power iteration -/

/-- Chebyshev-type inequality for nonnegative weights and nonnegative values. -/
theorem chebyshev_nonneg_sum (c lam : Fin d → ℝ) (hc : ∀ a, 0 ≤ c a) (hl : ∀ a, 0 ≤ lam a) :
    (∑ a, c a * lam a) * (∑ a, c a * lam a ^ 2) ≤ (∑ a, c a) * (∑ a, c a * lam a ^ 3) := by
  have hG : ∑ a, ∑ b, (c a * (c b * lam b ^ 3) - c a * lam a * (c b * lam b ^ 2))
      = (∑ a, c a) * (∑ b, c b * lam b ^ 3) - (∑ a, c a * lam a) * (∑ b, c b * lam b ^ 2) := by
    simp only [sum_sub_distrib, sum_mul_sum]
  have hswap : ∑ a, ∑ b, (c b * (c a * lam a ^ 3) - c b * lam b * (c a * lam a ^ 2))
      = ∑ a, ∑ b, (c a * (c b * lam b ^ 3) - c a * lam a * (c b * lam b ^ 2)) := sum_comm
  have hsum : ∑ a, ∑ b, c a * c b * (lam a - lam b) * (lam a ^ 2 - lam b ^ 2)
      = ∑ a, ∑ b, (c b * (c a * lam a ^ 3) - c b * lam b * (c a * lam a ^ 2))
        + ∑ a, ∑ b, (c a * (c b * lam b ^ 3) - c a * lam a * (c b * lam b ^ 2)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => by
      rw [← sum_add_distrib]; exact sum_congr rfl fun b _ => by ring
  have hS : 0 ≤ ∑ a, ∑ b, c a * c b * (lam a - lam b) * (lam a ^ 2 - lam b ^ 2) :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => by
      have e : c a * c b * (lam a - lam b) * (lam a ^ 2 - lam b ^ 2)
          = (c a * c b) * ((lam a - lam b) ^ 2 * (lam a + lam b)) := by ring
      rw [e]
      exact mul_nonneg (mul_nonneg (hc a) (hc b))
        (mul_nonneg (sq_nonneg _) (add_nonneg (hl a) (hl b)))
  linarith

theorem dot_matVec_eig (h : IsEigenbasis A E lam) (v : Fin d → ℝ) (a : Fin d) :
    dot (matVec A v) (E a) = dot v (E a) * lam a := by
  rw [matVec_eig_expand h, dot_lincomb_left, ortho_sum h.1]

/-- Power iteration never decreases the Rayleigh quotient of a PSD matrix. -/
theorem power_iter_rayleigh_mono (h : IsEigenbasis A E lam) (hnn : ∀ a, 0 ≤ lam a)
    {v : Fin d → ℝ} (hv : 0 < sqNorm v) (hAv : 0 < sqNorm (matVec A v)) :
    quadForm A v / sqNorm v ≤ quadForm A (matVec A v) / sqNorm (matVec A v) := by
  have e1 : sqNorm v = ∑ a, (dot v (E a)) ^ 2 := parseval_sqNorm h v
  have e2 : quadForm A v = ∑ a, (dot v (E a)) ^ 2 * lam a := by
    rw [quadForm_spectral h]; exact sum_congr rfl fun _ _ => mul_comm _ _
  have e3 : sqNorm (matVec A v) = ∑ a, (dot v (E a)) ^ 2 * lam a ^ 2 := by
    rw [parseval_sqNorm h (matVec A v)]
    exact sum_congr rfl fun a _ => by rw [dot_matVec_eig h]; ring
  have e4 : quadForm A (matVec A v) = ∑ a, (dot v (E a)) ^ 2 * lam a ^ 3 := by
    rw [quadForm_spectral h]
    exact sum_congr rfl fun a _ => by rw [dot_matVec_eig h]; ring
  rw [e1] at hv
  rw [e3] at hAv
  rw [e4, e3, e2, e1, div_le_div_iff₀ hv hAv]
  have hc := chebyshev_nonneg_sum (fun a => (dot v (E a)) ^ 2) lam (fun _ => sq_nonneg _) hnn
  linarith [mul_comm (∑ a, (dot v (E a)) ^ 2) (∑ a, (dot v (E a)) ^ 2 * lam a ^ 3)]

/-! ## Orthogonal Procrustes -/

/-- Squared Frobenius distance `∑ᵢ ‖Q xᵢ - yᵢ‖²`. -/
def frobDiffSq (Q : Fin d → Fin d → ℝ) (X Y : Fin n → Fin d → ℝ) : ℝ :=
  ∑ i : Fin n, sqNorm (fun k => matVec Q (X i) k - Y i k)

/-- Exact Procrustes expansion for a norm-preserving `Q`. -/
theorem procrustes_expansion (Q : Fin d → Fin d → ℝ) (X Y : Fin n → Fin d → ℝ)
    (hQ : ∀ v, sqNorm (matVec Q v) = sqNorm v) :
    frobDiffSq Q X Y = (∑ i, sqNorm (X i)) + (∑ i, sqNorm (Y i))
      - 2 * ∑ i, dot (matVec Q (X i)) (Y i) := by
  unfold frobDiffSq
  simp only [sqNorm_sub, hQ, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

theorem trace_QM_eq (Q M : Fin d → Fin d → ℝ) (σ : Fin d → ℝ) (U V : Fin d → Fin d → ℝ)
    (hM : ∀ j k, M j k = ∑ a, σ a * U a j * V a k) :
    ∑ j, ∑ k, Q j k * M j k = ∑ a, σ a * dot (U a) (matVec Q (V a)) := by
  simp only [hM, dot, matVec, mul_sum]
  exact (sum_comm3 _).trans
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

/-- SVD trace bound: `tr(Qᵀ M) ≤ ∑ σ` for every norm-preserving `Q`. -/
theorem procrustes_svd_bound (Q M : Fin d → Fin d → ℝ) (σ : Fin d → ℝ) (U V : Fin d → Fin d → ℝ)
    (hM : ∀ j k, M j k = ∑ a, σ a * U a j * V a k) (hσ : ∀ a, 0 ≤ σ a)
    (hU : IsOrthonormal U) (hV : IsOrthonormal V) (hQ : ∀ v, sqNorm (matVec Q v) = sqNorm v) :
    ∑ j, ∑ k, Q j k * M j k ≤ ∑ a, σ a := by
  rw [trace_QM_eq Q M σ U V hM]
  refine sum_le_sum fun a _ => ?_
  have h1 : dot (U a) (matVec Q (V a)) ≤ 1 :=
    dot_le_one_of_unit (dot_self_eq_one hU a) (by rw [hQ]; exact dot_self_eq_one hV a)
  calc σ a * dot (U a) (matVec Q (V a)) ≤ σ a * 1 := mul_le_mul_of_nonneg_left h1 (hσ a)
    _ = σ a := mul_one _

/-- The Procrustes maximizer `Q* = ∑ₐ Uₐ Vₐᵀ`. -/
def procrustesQ (U V : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ := fun j k => ∑ a, U a j * V a k

theorem matVec_procrustesQ (U V : Fin d → Fin d → ℝ) (w : Fin d → ℝ) :
    matVec (procrustesQ U V) w = fun j => ∑ b, dot w (V b) * U b j := by
  funext j
  simp only [matVec, procrustesQ, dot, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- `Q*` attains the SVD trace bound. -/
theorem procrustes_svd_attained (M : Fin d → Fin d → ℝ) (σ : Fin d → ℝ) (U V : Fin d → Fin d → ℝ)
    (hM : ∀ j k, M j k = ∑ a, σ a * U a j * V a k) (hU : IsOrthonormal U)
    (hV : IsOrthonormal V) :
    ∑ j, ∑ k, procrustesQ U V j k * M j k = ∑ a, σ a := by
  rw [trace_QM_eq _ M σ U V hM]
  refine sum_congr rfl fun a _ => ?_
  have hV' : ∀ a b : Fin d, dot (V a) (V b) = if a = b then 1 else 0 := hV
  have e : matVec (procrustesQ U V) (V a) = U a := by
    rw [matVec_procrustesQ]; funext j; simp [hV']
  rw [e, dot_self_eq_one hU, mul_one]

/-- `Q*` is norm preserving when `V` is a complete orthonormal basis. -/
theorem procrustesQ_preserves (U V : Fin d → Fin d → ℝ) (hU : IsOrthonormal U)
    (hV : IsOrthonormal V) (hVc : ∀ (v : Fin d → ℝ) k, v k = ∑ a, dot v (V a) * V a k)
    (v : Fin d → ℝ) : sqNorm (matVec (procrustesQ U V) v) = sqNorm v := by
  rw [matVec_procrustesQ, sqNorm_lincomb hU]
  have e : projU V v = v := funext fun k => (hVc v k).symm
  conv_rhs => rw [← e]
  rw [sqNorm_projU hV]

/-- The Procrustes cross term is the trace pairing with the cross-covariance `∑ᵢ yᵢ xᵢᵀ`. -/
theorem procrustes_cross_eq (Q : Fin d → Fin d → ℝ) (X Y : Fin n → Fin d → ℝ) :
    ∑ i, dot (matVec Q (X i)) (Y i) = ∑ j, ∑ k, Q j k * ∑ i, Y i j * X i k := by
  simp only [dot, matVec, mul_sum, sum_mul]
  refine Eq.trans ?_ (sum_comm3 _).symm
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Orthogonal Procrustes optimality: if the cross-covariance `M = ∑ᵢ yᵢ xᵢᵀ` has SVD
`∑ σₐ Uₐ Vₐᵀ` with complete orthonormal `V`, then `Q* = ∑ Uₐ Vₐᵀ` minimizes `frobDiffSq` over all
norm-preserving `Q`. -/
theorem procrustes_opt (Q : Fin d → Fin d → ℝ) (X Y : Fin n → Fin d → ℝ) (σ : Fin d → ℝ)
    (U V : Fin d → Fin d → ℝ) (hM : ∀ j k, ∑ i, Y i j * X i k = ∑ a, σ a * U a j * V a k)
    (hσ : ∀ a, 0 ≤ σ a) (hU : IsOrthonormal U) (hV : IsOrthonormal V)
    (hVc : ∀ (v : Fin d → ℝ) k, v k = ∑ a, dot v (V a) * V a k)
    (hQ : ∀ v, sqNorm (matVec Q v) = sqNorm v) :
    frobDiffSq (procrustesQ U V) X Y ≤ frobDiffSq Q X Y := by
  rw [procrustes_expansion _ X Y (procrustesQ_preserves U V hU hV hVc),
    procrustes_expansion Q X Y hQ, procrustes_cross_eq, procrustes_cross_eq,
    procrustes_svd_attained (fun j k => ∑ i, Y i j * X i k) σ U V hM hU hV]
  have := procrustes_svd_bound Q (fun j k => ∑ i, Y i j * X i k) σ U V hM hσ hU hV hQ
  linarith

/-! ## Concrete examples: `Σ = diag(4, 1)` -/

/-- `Σ = diag(4, 1)`. -/
def exSigma : Fin 2 → Fin 2 → ℝ := ![![4, 0], ![0, 1]]

/-- Standard basis of `ℝ²`. -/
def exE : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- Eigenvalues `(4, 1)`. -/
def exLam : Fin 2 → ℝ := ![4, 1]

theorem ex_isEigenbasis : IsEigenbasis exSigma exE exLam := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> simp [dot, exE, Fin.sum_univ_two]
  · intro a; funext k; fin_cases a <;> fin_cases k <;>
      simp [matVec, exSigma, exE, exLam, Fin.sum_univ_two]
  · intro v k; fin_cases k <;> simp [dot, exE, Fin.sum_univ_two]

theorem ex_antitone : Antitone exLam := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [exLam] at hab ⊢

/-- Four data points with sample covariance exactly `diag(4, 1)`. -/
def exX : Fin 4 → Fin 2 → ℝ := ![![2, 1], ![2, -1], ![-2, 1], ![-2, -1]]

theorem exX_mean (k : Fin 2) : sampleMean exX k = 0 := by
  fin_cases k <;> norm_num [sampleMean, exX, Fin.sum_univ_four]

theorem exX_cov : sampleCov exX = exSigma := by
  funext j k
  simp only [sampleCov, centered, exX_mean, sub_zero]
  fin_cases j <;> fin_cases k <;> norm_num [exX, exSigma, Fin.sum_univ_four]

theorem ex_totalVar : totalVar exX = 5 := by
  rw [totalVar_eq_trace, exX_cov]
  norm_num [exSigma, Fin.sum_univ_two]

theorem ex_sampleCov_isEigenbasis : IsEigenbasis (sampleCov exX) exE exLam := by
  rw [exX_cov]; exact ex_isEigenbasis

theorem ex_pve : pve exLam 1 = 4 / 5 := by
  norm_num [pve, exLam, Fin.sum_univ_two]

theorem ex_quad_e0 : quadForm exSigma ![1, 0] = 4 := by
  norm_num [quadForm, dot, matVec, exSigma, Fin.sum_univ_two]

theorem ex_quad_e1 : quadForm exSigma ![0, 1] = 1 := by
  norm_num [quadForm, dot, matVec, exSigma, Fin.sum_univ_two]

theorem ex_rayleigh (v : Fin 2 → ℝ) (hv : sqNorm v = 1) :
    1 ≤ quadForm exSigma v ∧ quadForm exSigma v ≤ 4 := by
  have h1 := rayleigh_ritz_ge_min ex_isEigenbasis ex_antitone (by norm_num) hv
  have h2 := rayleigh_ritz_le_max ex_isEigenbasis ex_antitone (by norm_num) hv
  have e1 : exLam ⟨2 - 1, Nat.sub_lt (by norm_num) Nat.one_pos⟩ = 1 := rfl
  have e2 : exLam ⟨0, (by norm_num : 0 < 2)⟩ = 4 := rfl
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

theorem ex_Av : matVec exSigma ![1, 1] = ![4, 1] := by
  funext k; fin_cases k <;> norm_num [matVec, exSigma, Fin.sum_univ_two]

theorem ex_AAv : matVec exSigma ![4, 1] = ![16, 1] := by
  funext k; fin_cases k <;> norm_num [matVec, exSigma, Fin.sum_univ_two]

theorem ex_rq_v : quadForm exSigma ![1, 1] / sqNorm ![1, 1] = 5 / 2 := by
  rw [quadForm, ex_Av]; norm_num [sqNorm, dot, Fin.sum_univ_two]

theorem ex_rq_Av :
    quadForm exSigma (matVec exSigma ![1, 1]) / sqNorm (matVec exSigma ![1, 1]) = 65 / 17 := by
  rw [ex_Av, quadForm, ex_AAv]; norm_num [sqNorm, dot, Fin.sum_univ_two]

/-- The intermediate ratio `‖Σ v‖² / (vᵀ Σ v) = 17 / 5` for `v = (1, 1)`. -/
theorem ex_power_ratio : sqNorm (matVec exSigma ![1, 1]) / quadForm exSigma ![1, 1] = 17 / 5 := by
  rw [quadForm, ex_Av]; norm_num [sqNorm, dot, Fin.sum_univ_two]

/-- Power iteration from `(1, 1)` strictly raises the Rayleigh quotient: `5/2 < 17/5 < 65/17`. -/
theorem ex_power_strict :
    quadForm exSigma ![1, 1] / sqNorm ![1, 1]
      < quadForm exSigma (matVec exSigma ![1, 1]) / sqNorm (matVec exSigma ![1, 1]) := by
  rw [ex_rq_v, ex_rq_Av]; norm_num

theorem ex_power_chain :
    quadForm exSigma ![1, 1] / sqNorm ![1, 1]
        < sqNorm (matVec exSigma ![1, 1]) / quadForm exSigma ![1, 1] ∧
      sqNorm (matVec exSigma ![1, 1]) / quadForm exSigma ![1, 1]
        < quadForm exSigma (matVec exSigma ![1, 1]) / sqNorm (matVec exSigma ![1, 1]) := by
  rw [ex_rq_v, ex_rq_Av, ex_power_ratio]; norm_num

theorem ex_power_mono_general :
    quadForm exSigma ![1, 1] / sqNorm ![1, 1]
      ≤ quadForm exSigma (matVec exSigma ![1, 1]) / sqNorm (matVec exSigma ![1, 1]) := by
  refine power_iter_rayleigh_mono ex_isEigenbasis (fun a => ?_) ?_ ?_
  · fin_cases a <;> norm_num [exLam]
  · norm_num [sqNorm, dot, Fin.sum_univ_two]
  · rw [ex_Av]; norm_num [sqNorm, dot, Fin.sum_univ_two]

/-- Eckart-Young on the four-point example: any single direction leaves error at least `1`. -/
theorem ex_pca_recon_lb (U : Fin 1 → Fin 2 → ℝ) (hU : IsOrthonormal U) :
    1 ≤ (∑ i : Fin 4, sqNorm (residU U (centered exX i))) / ((4 : ℕ) : ℝ) := by
  have h := pca_eckart_young_opt exX ex_sampleCov_isEigenbasis ex_antitone hU (by norm_num)
  have e : ∑ a : Fin 2, (if 1 ≤ (a : ℕ) then exLam a else 0) = 1 := by
    norm_num [exLam, Fin.sum_univ_two]
  rw [e] at h
  exact h

/-- Identity map on `ℝ²`. -/
def exQ : Fin 2 → Fin 2 → ℝ := fun j k => if j = k then 1 else 0

theorem matVec_exQ (v : Fin 2 → ℝ) : matVec exQ v = v := by
  funext j; simp [matVec, exQ]

theorem exQ_preserves (v : Fin 2 → ℝ) : sqNorm (matVec exQ v) = sqNorm v := by
  rw [matVec_exQ]

/-- One-point Procrustes example: `x = (1, 0)`, `y = (1, 1)`. -/
def exXp : Fin 1 → Fin 2 → ℝ := ![![1, 0]]

def exYp : Fin 1 → Fin 2 → ℝ := ![![1, 1]]

theorem ex_procrustes : frobDiffSq exQ exXp exYp = 1 := by
  unfold frobDiffSq
  simp only [matVec_exQ]
  norm_num [sqNorm, dot, exXp, exYp, Fin.sum_univ_two]

theorem ex_cross : ∑ i, dot (matVec exQ (exXp i)) (exYp i) = 1 := by
  simp only [matVec_exQ]
  norm_num [dot, exXp, exYp, Fin.sum_univ_two]

theorem ex_procrustes_expansion :
    frobDiffSq exQ exXp exYp = (∑ i, sqNorm (exXp i)) + (∑ i, sqNorm (exYp i))
      - 2 * ∑ i, dot (matVec exQ (exXp i)) (exYp i) :=
  procrustes_expansion _ _ _ exQ_preserves

end

end StatKit.PCAAndLowRank
