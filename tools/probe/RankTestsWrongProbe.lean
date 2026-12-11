/- NEGATIVE PROBE (must FAIL to compile): wrong rank-test claims.
   True: `mwU ![3, 5] ![1, 2, 4] = 5`, Spearman's rho of the identity against one adjacent swap
   on `n = 3` is `1 / 2`, Kendall's tau of `![1, 2, 3]` vs `![2, 1, 3]` is `1 / 3`, the sum of
   squared rank deviations at `n = 3` is `2`, and `mwUTies x x + mwUTies x x = m * m = 4`.
   Each claim below is intentionally false. -/
import StatKit.RankTests
open StatKit.RankTests

/-- `U = 4` (false: it is `5`). -/
theorem wrong_mwU : mwU (![3, 5] : Fin 2 → ℝ) (![1, 2, 4] : Fin 3 → ℝ) = 4 := by
  rw [mwU_ex]

/-- Spearman `0` (false: it is `1 / 2`). -/
theorem wrong_spearman : spearmanDiff (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1) = 0 := by
  rw [spearman_ex]; norm_num

/-- Kendall `1 / 2` (false: it is `1 / 3`). -/
theorem wrong_kendall : kendallTau (![1, 2, 3] : Fin 3 → ℝ) ![2, 1, 3] = 1 / 2 := by
  rw [kendallTau_ex]; norm_num

/-- Sum of squared rank deviations at `n = 3` is `3` (false: it is `2`). -/
theorem wrong_sum_sq_dev : ∑ i : Fin 3, ((i : ℝ) + 1 - rankMean 3) ^ 2 = 3 := by
  rw [sum_sq_dev_ranks]; norm_num

/-- Tie-aware complement total `3` (false: it is `2 * 2 = 4`). -/
theorem wrong_ties : mwUTies (![1, 2] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ)
    + mwUTies (![1, 2] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ) = 3 := by
  rw [mwUTies_add_swap]; norm_num
