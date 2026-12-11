/- NEGATIVE PROBE (must FAIL to compile): wrong contingency-table claims.
   True: on `table2x2 30 10 10 30` Pearson's `χ² = 20`, `V² = 1 / 4 ≤ 1`, `OR = 9 > RR = 3`, the
   odds ratio is invariant under row rescaling, and Simpson's paradox does occur (kidney-stone
   data). Each claim below is intentionally false. -/
import StatKit.ContingencyTables
open StatKit.ContingencyTables

/-- `χ² = 10` (false: it is `20`). -/
theorem wrong_pearson : pearsonChiSq (table2x2 30 10 10 30) = 10 := by
  rw [ex_pearsonChiSq]; norm_num

/-- `OR ≤ RR` for a harmful exposure (false: `RR = 3 < OR = 9`). -/
theorem wrong_or_le_rr : oddsRatio 30 10 10 30 ≤ relRisk 30 10 10 30 := by
  rw [ex_oddsRatio, ex_relRisk]; norm_num

/-- `V² > 1` (false: it is `1 / 4`). -/
theorem wrong_cramers : 1 < cramersVSq (table2x2 30 10 10 30) := by
  rw [ex_cramersVSq]; norm_num

/-- Simpson's paradox never occurs (false: the kidney-stone data). -/
theorem wrong_no_simpson :
    ¬ (∃ sA1 nA1 sA2 nA2 sB1 nB1 sB2 nB2 : ℝ, 0 < nA1 ∧ 0 < nA2 ∧ 0 < nB1 ∧ 0 < nB2 ∧
      sA1 / nA1 > sB1 / nB1 ∧ sA2 / nA2 > sB2 / nB2 ∧
      (sA1 + sA2) / (nA1 + nA2) < (sB1 + sB2) / (nB1 + nB2)) := by
  rintro ⟨sA1, nA1, sA2, nA2, sB1, nB1, sB2, nB2, h⟩
  linarith [h.1]

/-- Row rescaling changes the odds ratio (false: Cornfield invariance, both are `9`). -/
theorem wrong_or_scale : oddsRatio (2 * 30) 10 (2 * 10) 30 ≠ oddsRatio 30 10 10 30 := by
  norm_num [oddsRatio]
