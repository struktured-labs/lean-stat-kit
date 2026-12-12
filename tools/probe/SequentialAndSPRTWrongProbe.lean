/- NEGATIVE PROBE (must FAIL to compile): wrong sequential-testing / SPRT claims.
   True values: Wald (0.05, 0.10) gives A = 18 and B = 2/19; (0.01, 0.01) gives A = 99; the OC at
   h = 1 is 1 - alpha = 19/20 and at h = -1 is beta = 1/10; the Bernoulli (1/4, 3/4) slope is 1/2;
   the Gaussian (0, 1, 1) KL is 1/2; the CUSUM path for 1, -2, 3, -1, 2 is 1, 0, 3, 2, 4; the
   Shiryaev-Roberts path for 2, 1/2, 3, 1 is 2, 3/2, 15/2, 17/2; Kim-DeMets increments are
   alpha/16, 3 alpha/16, 5 alpha/16, 7 alpha/16; OBF at t = 1/4 is 2C; the e-to-p calibration of
   20 is 1/20; Poisson (1, 4) slope 3 / log 4 is about 2.164. Each claim below is intentionally
   false. -/
import StatKit.SequentialAndSPRT
open StatKit.SequentialAndSPRT

/-- Wrong upper Wald boundary (true 18). -/
theorem wrong_waldA : waldA (1 / 20) (1 / 10) = 19 := by
  rw [ex_waldA_05_10]
  norm_num

/-- Wrong lower Wald boundary: beta itself instead of beta / (1 - alpha) (true 2/19). -/
theorem wrong_waldB : waldB (1 / 20) (1 / 10) = 1 / 10 := by
  rw [ex_waldB_05_10]
  norm_num

/-- Wrong symmetric boundary at alpha = beta = 0.01 (true 99). -/
theorem wrong_wald_01 : waldA (1 / 100) (1 / 100) = 100 := by
  rw [ex_wald_01_01.1]
  norm_num

/-- Wrong OC at h = 1: alpha instead of 1 - alpha (true 19/20). -/
theorem wrong_oc_one : ocL 18 (2 / 19) 1 = 1 / 20 := by
  rw [ex_oc_one]
  norm_num

/-- Wrong OC at h = -1: 1 - beta instead of beta (true 1/10). -/
theorem wrong_oc_neg_one : ocL 18 (2 / 19) (-1) = 9 / 10 := by
  rw [ex_oc_neg_one]
  norm_num

/-- Wrong Bernoulli (1/4, 3/4) slope (true 1/2). -/
theorem wrong_bern_slope : bernSlope (1 / 4) (3 / 4) = 3 / 4 := by
  rw [ex_bern_quarter_slope]
  norm_num

/-- Wrong Gaussian KL: missing the factor 1/2 (true 1/2). -/
theorem wrong_gauss_kl : gaussKL 0 1 1 = 1 := by
  rw [ex_gauss_kl]
  norm_num

/-- Wrong CUSUM: no reset, so W_2 = -1 (true 0). -/
theorem wrong_cusum_no_reset : cusum zEx 2 = -1 := by
  rw [ex_cusum_traj.2.1]
  norm_num

/-- Wrong Shiryaev-Roberts: product instead of sum, R_4 = 3 (true 17/2). -/
theorem wrong_sr : sr lEx 4 = 3 := by
  rw [ex_sr_traj.2.2.2]
  norm_num

/-- Wrong Kim-DeMets first increment: linear alpha/4 (true alpha/16). -/
theorem wrong_kim_first : spendInc (powerSpend 1 2) tq 0 = 1 / 4 := by
  rw [(ex_kimDeMets_incs 1).1]
  norm_num

/-- Wrong OBF boundary at t = 1/4: C / 2 instead of 2C. -/
theorem wrong_obf : obfBound 1 (1 / 4) = 1 / 2 := by
  rw [(ex_obf_bounds 1).1]
  norm_num

/-- Wrong calibration: an e-value of 20 is not the p-value 1/10 (true 1/20). -/
theorem wrong_eToP : eToP 20 = 1 / 10 := by
  rw [ex_eToP]
  norm_num

/-- Wrong Poisson slope: below 2 (true 3 / log 4 > 2.16). -/
theorem wrong_pois_slope : poisSlope 1 4 < 2 := by
  have := ex_pois_slope_bounds.1
  linarith
