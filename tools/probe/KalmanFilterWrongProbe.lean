/- NEGATIVE PROBE (must FAIL to compile): wrong Kalman filter claims.
   True: for p = r = 4, h = 1 the gain is 1/2 and the updated variance is 2; the Kalman gain is
   the UNIQUE MSE minimiser (any other gain is strictly worse); for q = 2, r = 4 the steady-state
   posterior variance is 2 and the prior (predicted) variance is 4.
   Each claim below is intentionally false. -/
import StatKit.KalmanFilter
open StatKit.KalmanFilter

/-- Wrong gain `1/4` (true `1/2`). -/
theorem wrong_gain : kfGain 1 4 4 = 1 / 4 := by
  rw [ex_gain]; norm_num

/-- Wrong optimality: the gain `G = 1 ≠ K` does NOT give a smaller MSE (it gives 4 > 2). -/
theorem wrong_mse : linearUpdateMSE 1 4 4 1 < kfUpdateVar 1 4 4 := by
  rw [ex_var]; norm_num [linearUpdateMSE]

/-- Wrong general direction: the Kalman variance is a LOWER bound on every linear-gain MSE. -/
theorem wrong_mse_general {h r p : ℝ} (hS : 0 < h ^ 2 * p + r) (G : ℝ) :
    linearUpdateMSE h r p G ≤ kfUpdateVar h r p :=
  kfUpdateVar_le_mse hS G

/-- Wrong Riccati posterior fixed point for `q = 2, r = 4` (4 is the PRIOR fixed point). -/
theorem wrong_riccati_post : riccatiPostFixedPoint 2 4 = 4 := by
  rw [ex_q2_post]; norm_num

/-- Wrong Riccati prior fixed point for `q = 2, r = 4` (2 is the POSTERIOR fixed point). -/
theorem wrong_riccati_prior : riccatiFixedPoint 2 4 = 2 := by
  rw [ex_q2_prior]; norm_num
