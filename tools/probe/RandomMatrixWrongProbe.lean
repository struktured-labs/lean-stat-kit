/- NEGATIVE PROBE (must FAIL to compile): wrong random-matrix claims.
   True: exA = [[5, 1/2, 1/2], [1/2, 4, 1/2], [1/2, 1/2, 3]] has Gershgorin radii 1 and all eigenvalues in
   [2, 6]; Hoffman-Wielandt gives sum (lam - mu)^2 <= ||A - B||_F^2 (0 <= 8 on diag(3,1) vs diag(1,3));
   the semicircle 4th moment is C_2 = 2; the Marchenko-Pastur upper edge at gamma = 1/4 is 9/4;
   [[1, 2], [2, 1]] is not PSD (Schur complement 1 - 4 < 0); C_4 = 14; m_3(1/4) = 29/16.
   Each claim below is intentionally false. -/
import StatKit.RandomMatrix
open StatKit.RandomMatrix StatKit.PCAAndLowRank

/-- Wrong Gershgorin radius (true: 1). -/
theorem wrong_gersh_radius : gershRadius exA 0 = 1 / 2 := by
  rw [exA_gershRadius]
  norm_num

/-- An eigenvalue outside every Gershgorin disc (true: all eigenvalues lie in [2, 6]). -/
theorem wrong_eig_outside {lam : ℝ} {v : Fin 3 → ℝ} (hv : v ≠ 0) (h : matVec exA v = lam • v) :
    6 < lam := by
  have h1 := exA_eig_bounds hv h
  linarith [h1.2]

/-- Reversed Hoffman-Wielandt on diag(3, 1) vs diag(1, 3) (true: 0 ≤ 8). -/
theorem wrong_hw_reversed : frobNormSq (exD - exB) ≤ ∑ a, (exLD a - exLD a) ^ 2 := by
  rw [ex_frob_diff]
  simp

/-- Wrong semicircle 4th moment (true: C_2 = 2). -/
theorem wrong_wigner_m4 : wignerMoment 4 = 3 := by
  rw [wignerMoment_four]
  norm_num

/-- Wrong Marchenko-Pastur upper edge at gamma = 1/4 (true: 9/4). -/
theorem wrong_mp_edge : mpPlus (1 / 4) = 2 := by
  rw [mp_quarter_plus]
  norm_num

/-- Wrong 2x2 Schur complement claim: [[1, 2], [2, 1]] is PSD (true: b^2 = 4 > a c = 1). -/
theorem wrong_schur_psd : IsPSD (mat2 1 2 1) := by
  rw [schur_psd_iff_det (by norm_num)]
  norm_num

/-- Wrong Catalan number (true: C_4 = 14). -/
theorem wrong_catalan_four : catalan 4 = 16 := by
  rw [catalan_four]

/-- Wrong Marchenko-Pastur third moment at gamma = 1/4 (true: 29/16). -/
theorem wrong_mp_m3 : mpMoment 3 (1 / 4) = 2 := by
  rw [mp_quarter_m3]
  norm_num
