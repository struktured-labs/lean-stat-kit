/- NEGATIVE PROBE (must FAIL to compile): wrong state-space / Kalman claims.
   True values: at m = 0, P = 4, c = 1, R = 4, y = 6 the Kalman gain is 1/2, the filtered mean 3,
   the filtered variance 2 (precision 1/2 = 1/4 + 1/4), and the suboptimal gain K = 1 has Joseph
   variance 4 > 2; for the random walk with Q = 2, R = 4 the DARE root is 4 and K_inf = 1/2; the
   general DARE at a = 1/2, c = 1, Q = 7/4, R = 2 has contraction rate 1/8; the RTS smoother at
   a = 1, Q = 2, P_filt = 2, P_pred_next = 4, P_smooth_next = 2 gives 3/2 < 2; S = nu^2 maximises
   the innovation log-likelihood; the 3-step random-walk forecast variance is P + 3 Q.
   Each claim below is intentionally false. -/
import StatKit.StateSpaceAndKalman
open StatKit.StateSpaceAndKalman

/-- Wrong Kalman gain (true 1/2). -/
theorem wrong_gain : kalmanGain 1 4 4 = 1 / 3 := by
  rw [ex_gain]
  norm_num

/-- Wrong optimality: a suboptimal gain beats the Kalman gain (true 4 > 2). -/
theorem wrong_joseph_beats_kalman : josephVar 1 4 4 1 < updVar 1 4 4 := by
  rw [ex_joseph_subopt, ex_updVar]
  norm_num

/-- Wrong Joseph variance for K = 1 (true 4). -/
theorem wrong_joseph_value : josephVar 1 4 4 1 = 2 := by
  rw [ex_joseph_subopt]
  norm_num

/-- Wrong information filter: no precision gain (true 1/2 = 1/4 + 1/4). -/
theorem wrong_precision : 1 / updVar 1 4 4 = 1 / 4 := by
  rw [ex_updVar]
  norm_num

/-- Wrong filtered mean: the observation is trusted completely (true 3). -/
theorem wrong_updMean : updMean 1 4 0 4 6 = 6 := by
  rw [ex_updMean]
  norm_num

/-- Wrong DARE root (true 4). -/
theorem wrong_dareRoot : dareRoot 2 4 = 2 := by
  rw [ex_dareRoot]
  norm_num

/-- Wrong steady-state gain (true 1/2). -/
theorem wrong_kInf : kInf 2 4 = 1 / 4 := by
  rw [ex_kInf]
  norm_num

/-- Wrong general-DARE contraction rate (true 1/8). -/
theorem wrong_contrRate : contrRate (1 / 2) 1 (7 / 4) 2 = 1 / 4 := by
  rw [ex_contrRate]
  norm_num

/-- Wrong: smoothing increases the variance (true 3/2 < 2). -/
theorem wrong_rts_increase : 2 < rtsVar 2 (rtsGain 1 2 4) 2 4 := by
  rw [ex_rtsVar]
  norm_num

/-- Wrong: the MLE S = nu^2 = 4 is beaten by S = 1. -/
theorem wrong_loglik_mle : innovLogLik 4 2 < innovLogLik 1 2 := by
  have := ex_innovLogLik_mle
  linarith

/-- Wrong random-walk forecast variance (true P + 3 Q = 3). -/
theorem wrong_fc3 : fcVar 1 1 0 3 = 2 := by
  rw [ex_fc3]
  norm_num
