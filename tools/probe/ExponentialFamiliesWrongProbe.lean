/- NEGATIVE PROBE (must FAIL to compile): wrong exponential-family claims.
   True (Bernoulli on `Bool`): `expVar 0 = 1/4`, `logPart 0 = log 2`, `expMean 0 = 1/2`,
   `expMean (log 3) = 3/4 > 1/2`, and `KL(0 ‖ log 3) = log 2 - (1/2) log 3` differs from
   `KL(log 3 ‖ 0) = (3/4) log 3 - log 2`. Each claim below is intentionally false. -/
import StatKit.ExponentialFamilies
open StatKit.ExponentialFamilies

/-- Bernoulli variance `1/2` at `θ = 0` (false: it is `1/4`). -/
theorem wrong_expVar_zero : expVar bernH bernT 0 = 1 / 2 := by
  rw [bern_expVar_zero]
  norm_num

/-- Log-partition `0` at `θ = 0` (false: it is `log 2 > 0`). -/
theorem wrong_logPart_zero : logPart bernH bernT 0 = 0 := by
  rw [bern_logPart_zero]
  norm_num

/-- KL symmetric on the example (false: `log 2 - (1/2) log 3 ≠ (3/4) log 3 - log 2`). -/
theorem wrong_bregman_symm :
    bregmanLogPart bernH bernT 0 (Real.log 3) = bregmanLogPart bernH bernT (Real.log 3) 0 := by
  rw [bern_bregman_0_log3, bern_bregman_log3_0]
  ring

/-- Mean decreasing in `θ` (false: `3/4 > 1/2`). -/
theorem wrong_mean_decreasing : expMean bernH bernT (Real.log 3) ≤ expMean bernH bernT 0 := by
  rw [bern_expMean_log3, bern_expMean_zero]
  norm_num

/-- Mean `1/3` at `θ = 0` (false: it is `1/2`). -/
theorem wrong_expMean_zero : expMean bernH bernT 0 = 1 / 3 := by
  rw [bern_expMean_zero]
  norm_num
