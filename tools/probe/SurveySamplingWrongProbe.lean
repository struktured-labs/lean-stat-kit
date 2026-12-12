/- NEGATIVE PROBE (must FAIL to compile): wrong survey-sampling claims.
   True values: SRSWOR at N = 5, n = 2 has FPC 1 - f = 3/5, pi_ij = 1/10 and SRSWOR / SRSWR
   variance ratio 3/4; the population (1, ..., 5) has Var(ybar) = 3/4 (not S^2 / n = 5/4); the
   design (1/2 on {0}, 1/2 on everything) keeps HT unbiased with E T_HT = 2; the PPS design with
   y = 4 pi has HT variance 0; Neyman allocation for W = (1/2, 1/2), S = (1, 3), n = 8 is (2, 6)
   with sum 1/2 below the proportional 5/8; Kish deff(10, 1/9) = 2 and deff_w(1, 3) = 5/4 ≥ 1;
   the optimal regression variance factor at rho = 3/5 is 16/25; the ratio estimator with R = 2
   has variance 17 < 25. Each claim below is intentionally false. -/
import StatKit.SurveySampling
open StatKit.SurveySampling

/-- Wrong FPC (true 3/5). -/
theorem wrong_fpc : 1 - samplingFrac 5 2 = 2 / 5 := by
  rw [ex_srs_fpc]
  norm_num

/-- Wrong: SRSWOR no better than SRSWR (true ratio 3/4). -/
theorem wrong_srs_ratio (y : Fin 5 → ℝ) (hs : popSigma2 y ≠ 0) :
    srsE 5 2 (fun s => (sampMean 2 y s - popMean y) ^ 2) / srswrVar 2 (popSigma2 y) = 1 := by
  rw [ex_srs_ratio y hs]
  norm_num

/-- Wrong: ignoring the finite population correction (true 3/4, not 5/4). -/
theorem wrong_pop_var : srsE 5 2 (fun s => (sampMean 2 exPop s - popMean exPop) ^ 2) = 5 / 4 := by
  rw [ex_pop_var]
  norm_num

/-- Wrong joint inclusion probability: independence pi_i pi_j = 4/25 (true 1/10). -/
theorem wrong_pi2 {i j : Fin 5} (hij : i ≠ j) :
    (pairCount 5 2 i j : ℝ) / (Nat.choose 5 2 : ℝ) = 4 / 25 := by
  rw [ex_srs_pair hij]
  norm_num

/-- Wrong: HT biased on this design (true E T_HT = 2 = Y). -/
theorem wrong_ht_biased :
    designE exHajekDesign (htTotal (incl exHajekDesign) (fun _ => 1)) = 1 := by
  rw [ex_hajek_design_ht_unbiased]
  norm_num

/-- Wrong: PPS-proportional HT has positive variance (true 0). -/
theorem wrong_syg_var : htVar exPPS (fun i => 4 * incl exPPS i) = 1 := by
  rw [ex_pps_var_zero]
  norm_num

/-- Wrong: proportional allocation beats Neyman (true 5/8 > 1/2). -/
theorem wrong_prop_beats_neyman :
    allocSum exW exS (propAlloc 8 exW) ≤ allocSum exW exS (neymanAlloc 8 exW exS) := by
  rw [ex_prop_sum, ex_neyman_sum]
  norm_num

/-- Wrong Neyman allocation n_1* = 4 (true 2). -/
theorem wrong_neyman_alloc : neymanAlloc 8 exW exS 0 = 4 := by
  rw [ex_neyman_alloc.1]
  norm_num

/-- Wrong Kish deff (true 2). -/
theorem wrong_kish_deff : kishDeff 10 (1 / 9) = 1 := by
  rw [ex_kish_deff]
  norm_num

/-- Wrong: unequal weights gain efficiency, deff_w < 1 (true 5/4 ≥ 1). -/
theorem wrong_kish_weight : kishWeightDeff (![1, 3] : Fin 2 → ℝ) < 1 := by
  rw [ex_kish_weight]
  norm_num

/-- Wrong regression variance factor rho^2 = 9/25 instead of 1 - rho^2 = 16/25. -/
theorem wrong_reg_factor : regVar 0 1 25 3 1 (bOpt 3 1) = (9 / 25) * 25 := by
  unfold regVar bOpt
  norm_num

/-- Wrong ratio threshold: the ratio estimator loses to SRSWOR here (true 17 < 25). -/
theorem wrong_ratio_threshold : 25 < regVar 0 1 25 3 1 2 := by
  rw [ex_ratio_beats_srs.1]
  norm_num
