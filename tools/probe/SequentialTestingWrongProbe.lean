/- NEGATIVE PROBE (must FAIL to compile): wrong sequential-testing claims.
   True: for the biased coin P = (1/3, 2/3) against Q = (2/3, 1/3), KL(P ‖ Q) = (1/3) log 2 > 0,
   the Bhattacharyya coefficient is 2 sqrt 2 / 3 ≤ 1 and the squared Hellinger distance is
   1 - 2 sqrt 2 / 3 > 0; Wald's bound B α + β ≤ 1 fails for B = 18, α = β = 1/5 (so such error
   rates are impossible for an SPRT with B = 18); the geometric alpha-spending budget at T = 3 is
   7/8 < 1. Each claim below is intentionally false. -/
import StatKit.SequentialTesting
open StatKit.SequentialTesting

/-- KL divergence of the biased coins is negative (false: it is (1/3) log 2 > 0). -/
theorem wrong_kl_neg : klDiv coinP coinQ < 0 := by
  rw [coin_klDiv]
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Bhattacharyya coefficient above 1 (false: it is 2 sqrt 2 / 3 ≤ 1). -/
theorem wrong_bhatt_gt_one : bhattacharyya coinP coinQ > 1 := by
  rw [coin_bhattacharyya]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- Wald's inequality with B = 18 and alpha = beta = 1/5 (false: 18/5 + 1/5 > 1). -/
theorem wrong_wald_bound : (18 : ℝ) * (1 / 5) + 1 / 5 ≤ 1 := by
  norm_num

/-- Geometric alpha spending exceeds 1 at T = 3 (false: it is 7/8). -/
theorem wrong_geom_spending : ∑ t : Fin 3, (1 / 2 : ℝ) ^ ((t : ℕ) + 1) > 1 := by
  rw [geom_alpha_spending_sum]
  norm_num

/-- Squared Hellinger distance zero for distinct coins (false: it is positive). -/
theorem wrong_hellinger_zero : hellingerSq coinP coinQ = 0 := by
  rw [coin_hellingerSq]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
