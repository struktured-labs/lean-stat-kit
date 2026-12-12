/- NEGATIVE PROBE (must FAIL to compile): wrong extreme-value-theory claims.
   True values: Gumbel(log 2, 1) at 0 is exp(-2) = (exp(-1))^2 (max-stability at n = 2); the GEV(0, 1, 1/2)
   quantile at exp(-1/4) is 2; GPD(2, 1/3) has mean 3, variance 27 and mean excess 3 + u/2; excesses of
   GPD(2, 1/3) over u = 6 are GPD(4, 1/3), not GPD(2, 1/3) (no memorylessness for xi /= 0); POT ES at
   xi = 1/2, q = 0.99 is 38 > VaR = 18; ES / VaR -> 1 / (1 - xi) = 2 at xi = 1/2; the Hill estimator is
   scale invariant, not scale equivariant; the ARMAX mean cluster size at rho = 1/4 is 4/3 (theta = 3/4).
   Each claim below is intentionally false. -/
import StatKit.ExtremeValueTheory
open StatKit.ExtremeValueTheory Filter Topology

/-- Wrong Gumbel max-stability value (true value exp(-2)). -/
theorem wrong_gumbel_max_stable : gumbelCDF (Real.log 2) 1 0 = Real.exp (-1) := by
  unfold gumbelCDF
  rw [show -(0 - Real.log 2) / 1 = Real.log 2 by ring, Real.exp_log two_pos]
  norm_num

/-- Wrong GEV quantile / return level (true value 2). -/
theorem wrong_gev_quantile : gevQuantile 0 1 (1 / 2) (Real.exp (-(1 / 4))) = 3 := by
  rw [example_gev_half_quantile]
  norm_num

/-- Wrong GPD mean (true value 3). -/
theorem wrong_gpd_mean : gpdMean 2 (1 / 3) = 2 := by
  unfold gpdMean
  norm_num

/-- Wrong GPD variance (true value 27). -/
theorem wrong_gpd_var : gpdVar 2 (1 / 3) = 9 := by
  unfold gpdVar
  norm_num

/-- Wrong mean-excess slope (true slope xi / (1 - xi) = 1/2). -/
theorem wrong_gpd_mef : ∀ u : ℝ, gpdMEF 2 (1 / 3) u = 3 + u / 3 := by
  intro u
  unfold gpdMEF
  ring

/-- Wrong threshold stability: claims the excess scale stays 2 (true scale 2 + 6/3 = 4). -/
theorem wrong_gpd_threshold :
    gpdSurv 2 (1 / 3) (6 + 6) / gpdSurv 2 (1 / 3) 6 = gpdSurv 2 (1 / 3) 6 := by
  rw [example_gpd_threshold]
  unfold gpdSurv
  norm_num

/-- Wrong: ES equal to VaR (true ES = 38 > VaR = 18). -/
theorem wrong_pot_es : potES 0 1 (1 / 2) 1 (99 / 100) = 18 := by
  rw [example_pot_half.2]
  norm_num

/-- Wrong ES / VaR multiplier at xi = 1/2 (true limit 2). -/
theorem wrong_pot_ratio :
    Tendsto (fun q => potES 0 1 (1 / 2) 1 q / potVaR 0 1 (1 / 2) 1 q) (𝓝[<] 1) (𝓝 (3 / 2)) := by
  have h := tendsto_potES_div_potVaR (u := 0) (σ := 1) (ξ := 1 / 2) (pu := 1) one_pos (by norm_num)
    (by norm_num) one_pos
  rwa [show (1 : ℝ) / (1 - 1 / 2) = 3 / 2 by norm_num] at h

/-- Wrong: Hill scale equivariance (true: exact scale invariance). -/
theorem wrong_hill_scale :
    hillEst 2 (fun i => 3 * ((8 : ℝ) / 2 ^ i)) = 3 * hillEst 2 (fun i => (8 : ℝ) / 2 ^ i) := by
  rw [hillEst_scale (by norm_num), example_hill]
  nlinarith [Real.log_pos one_lt_two]

/-- Wrong ARMAX mean cluster size at rho = 1/4 (true value 4/3). -/
theorem wrong_cluster_size : meanClusterSize (1 - 1 / 4) = 3 / 4 := by
  unfold meanClusterSize
  norm_num
