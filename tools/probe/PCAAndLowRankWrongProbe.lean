/- NEGATIVE PROBE (must FAIL to compile): wrong PCA / low-rank claims.
   True: for Σ = diag(4, 1), quadForm Σ (1, 0) = 4 and quadForm Σ (0, 1) = 1 (so the Rayleigh-Ritz
   upper bound 4 is respected), pve (4, 1) 1 = 4/5, power iteration from (1, 1) raises the Rayleigh
   quotient from 5/2 to 65/17, and the Procrustes expansion carries a minus sign on the cross term.
   Each claim below is intentionally false. -/
import StatKit.PCAAndLowRank
open StatKit.PCAAndLowRank

/-- The top eigen-direction has quadratic form 1 (false: it is 4). -/
theorem wrong_quad_e0 : quadForm exSigma ![1, 0] = 1 := by
  have h := ex_quad_e0
  linarith

/-- The first component explains half the variance (false: 4/5). -/
theorem wrong_pve_half : pve exLam 1 = 1 / 2 := by
  have h := ex_pve
  linarith

/-- Power iteration lowers the Rayleigh quotient (false: 5/2 < 65/17). -/
theorem wrong_power_lowers :
    quadForm exSigma (matVec exSigma ![1, 1]) / sqNorm (matVec exSigma ![1, 1])
      < quadForm exSigma ![1, 1] / sqNorm ![1, 1] := by
  rw [ex_rq_v, ex_rq_Av]
  norm_num

/-- A unit vector beats the Rayleigh-Ritz upper bound 4 (false: its quadratic form is 1). -/
theorem wrong_rayleigh_above_max : quadForm exSigma ![0, 1] > 4 := by
  have h := ex_quad_e1
  linarith

/-- Procrustes expansion with the cross-term sign flipped (false on this example: 1 ≠ 5). -/
theorem wrong_procrustes_sign :
    frobDiffSq exQ exXp exYp = (∑ i, sqNorm (exXp i)) + (∑ i, sqNorm (exYp i))
      + 2 * ∑ i, dot (matVec exQ (exXp i)) (exYp i) := by
  rw [procrustes_expansion _ _ _ exQ_preserves]
  have h := ex_cross
  linarith
