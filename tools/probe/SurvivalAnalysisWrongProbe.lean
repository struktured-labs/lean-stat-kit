/- NEGATIVE PROBE (must FAIL to compile): wrong survival-analysis claims.
   True: for the uncensored cohort `n = (10, 8, 5, 4)`, `d = (2, 3, 1)`, `kmSurv = 2/5`,
   `greenwoodVar = 3/125`, and `kmSurv < fhSurv`; swapping log-rank groups negates `O - E`;
   the hypergeometric variance is at most `d/4`; KM is non-increasing.
   Each claim below is intentionally false. -/
import StatKit.SurvivalAnalysis
open StatKit.SurvivalAnalysis

/-- Fleming-Harrington below Kaplan-Meier on the cohort (false: `kmSurv < fhSurv`). -/
theorem wrong_fh_le_km : fhSurv exN exD 3 ≤ kmSurv exN exD 3 := by
  have := ex_km_lt_fh
  linarith

/-- Greenwood variance `1/10` on the cohort (false: it is `3/125`). -/
theorem wrong_greenwoodVar : greenwoodVar exN exD 3 = 1 / 10 := by
  rw [ex_greenwoodVar]
  norm_num

/-- Swapping groups leaves `O - E` unchanged (false at time 1 of the example: `-8/7` vs `8/7`). -/
theorem wrong_lrDiff_swap : lrDiff lrN1 lrN2 lrO1 lrO2 1 = lrDiff lrN2 lrN1 lrO2 lrO1 1 := by
  norm_num [lrDiff, lrExpected, lrN1, lrN2, lrO1, lrO2]

/-- Hypergeometric variance above `d/4` (false: `20/49 ≤ 1/2`). -/
theorem wrong_lrVar_gt_quarter : 2 / 4 < lrVar lrN1 lrN2 (fun j => lrO1 j + lrO2 j) 1 := by
  rw [ex_lrVar1]
  norm_num

/-- Kaplan-Meier increases (false: `2/5 < 1`). -/
theorem wrong_km_increasing : kmSurv exN exD 0 < kmSurv exN exD 3 := by
  rw [kmSurv_zero, ex_kmSurv]
  norm_num
