/- NEGATIVE PROBE (must FAIL to compile): wrong scoring-rule claims.
   True: under p = 3/4 the binary Brier loss at q = 1/2 is 1/4 > 3/16 at q = 3/4; on the
   4-sample, 2-bin example ece^2 = reliability = 1/16 and brierMSE = rel - res + unc = 1/16;
   klDiv p b > 0 for p = (3/4, 1/4), b = (1/2, 1/2); and the spherical score is strictly proper.
   Each claim below is intentionally false. -/
import StatKit.ScoringRules
open StatKit.ScoringRules

/-- Reporting 1/2 beats truthful 3/4 under binary Brier (false: 1/4 > 3/16). -/
theorem wrong_brier_half_beats_truth : binExpBrier (3 / 4) (1 / 2) < binExpBrier (3 / 4) (3 / 4) := by
  rw [ex_binExpBrier_half, ex_binExpBrier_opt]
  norm_num

/-- ECE squared exceeds reliability on the example (false: both are 1/16). -/
theorem wrong_ece_sq_gt_reliability : (ece exBin exF exY) ^ 2 > reliability exBin exF exY := by
  rw [ex_ece, ex_reliability]
  norm_num

/-- The binary Murphy decomposition fails on the example (false: it holds exactly). -/
theorem wrong_murphy_fails : brierMSE exBin exF exY ≠
    reliability exBin exF exY - resolution exBin exY + uncertainty exY := by
  rw [ex_brierMSE, ex_reliability, ex_resolution, ex_uncertainty]
  norm_num

/-- KL is negative for p = (3/4, 1/4), b = (1/2, 1/2) (false: Gibbs). -/
theorem wrong_kl_neg : klDiv exP exB < 0 := by
  have h := klDiv_nonneg exP_pos exB_pos
  linarith

/-- The spherical score strictly prefers (1/2, 1/2) over the truth (false: strict propriety). -/
theorem wrong_spherical_prefers_half :
    expScore sphericalLoss exP exB < expScore sphericalLoss exP exP := by
  have h := spherical_proper (Ω := Fin 2) exP exB exP_pos.toProbDist exB_pos.toProbDist
  linarith
