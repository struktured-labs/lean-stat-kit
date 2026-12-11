/- NEGATIVE PROBE (must FAIL to compile): wrong importance-sampling / ESS claims.
   True: ESS(3,1,0,0) = 8/5, ESS ≤ n, SNIS is scale invariant, ESS(1,1,1,1) = 4.
   Each claim below is intentionally false. -/
import StatKit.ImportanceSampling
open StatKit.ImportanceSampling

/-- Wrong ESS value: claim ESS(3,1,0,0) = 2 (actually 8/5). -/
theorem wrong_ess_three_one : kishESS (![3, 1, 0, 0] : Fin 4 → ℝ) = 2 := by
  simp [kishESS, Fin.sum_univ_four]; norm_num

/-- Wrong upper bound: claim ESS ≤ n - 1 (uniform weights attain n). -/
theorem wrong_ess_le_pred : kishESS (![1, 1, 1, 1] : Fin 4 → ℝ) ≤ 3 := by
  simp [kishESS, Fin.sum_univ_four]; norm_num

/-- Wrong lower bound: claim ESS ≥ n for degenerate weights (actually 1). -/
theorem wrong_ess_ge_n : (4 : ℝ) ≤ kishESS (![4, 0, 0, 0] : Fin 4 → ℝ) := by
  simp [kishESS, Fin.sum_univ_four]; norm_num

/-- Wrong SNIS sign: claim negating the weights negates the estimate. -/
theorem wrong_snis_neg :
    snis (fun i => -1 * (![3, 1, 0, 0] : Fin 4 → ℝ) i) ![2, 6, 100, -100] = -3 := by
  simp [snis, Fin.sum_univ_four]; norm_num
