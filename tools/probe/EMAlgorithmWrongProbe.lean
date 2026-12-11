/- NEGATIVE PROBE (must FAIL to compile): wrong EM / ELBO claims.
   True: ELBO ≤ log L with equality iff q is the posterior; for the mixture (likelihoods 3/4,
   1/4) at w = 1/2 the posterior is (1/4, 3/4), the M-step weight is the mean responsibility
   3/4, and the likelihood rises from 1/2 to 5/8. Each claim below is intentionally false. -/
import StatKit.EMAlgorithm
open StatKit.InformationTheory StatKit.EMAlgorithm

/-- ELBO strictly exceeds `log L` (false: at `q = post` they are equal). -/
theorem wrong_elbo_gt :
    Real.log (margL mixJoint (1 / 2)) < elbo mixJoint (post mixJoint (1 / 2)) (1 / 2) := by
  have := elbo_le_log_margL (joint := mixJoint) (θ := (1 / 2 : ℝ)) (mixJoint_nonneg (by norm_num) (by norm_num))
    (by rw [mix_margL]; norm_num) (post_isPMF (mixJoint_nonneg (by norm_num) (by norm_num))
      (by rw [mix_margL]; norm_num)) (post_pos_joint (joint := mixJoint) (θ := (1 / 2 : ℝ)) (by rw [mix_margL]; norm_num))
  linarith

/-- The Q-improving EM step decreases the likelihood (false: `5/8 < 1/2` fails). -/
theorem wrong_em_decreases :
    Real.log (margL mixJoint (3 / 4)) < Real.log (margL mixJoint (1 / 2)) := by
  rw [mix_margL, mix_margL]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Staying at `w = 1/2` maximizes `Q(· | 1/2)` (false: `3/4` is the unique maximizer). -/
theorem wrong_mstep_stay : emQ mixJoint (1 / 2) (3 / 4) ≤ emQ mixJoint (1 / 2) (1 / 2) := by
  have := mix_mstep_strict (w := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- ELBO is tight at the uniform `q ≠ post` (false: posterior is `(1/4, 3/4)`). -/
theorem wrong_elbo_tight_uniform :
    elbo mixJoint (bern (1 / 2)) (1 / 2) = Real.log (margL mixJoint (1 / 2)) := by
  rw [elbo_eq_log_margL_iff (mixJoint_nonneg (by norm_num) (by norm_num))
    (by rw [mix_margL]; norm_num) (bern_isPMF (by norm_num) (by norm_num))
    (fun z _ => by cases z <;> norm_num [mixJoint])]
  funext z
  cases z
  · rw [mix_estep.2]; norm_num [bern]
  · rw [mix_estep.1]; norm_num [bern]

/-- Wrong M-step weight: the larger responsibility `3/4` beats the mean `1/2` for
`r = (1/4, 3/4)` (false: the mean is the unique maximizer). -/
theorem wrong_mstep_max_resp :
    wQ (fun i : Fin 2 => if i = 0 then (1 / 4 : ℝ) else 3 / 4) (1 / 2) ≤
      wQ (fun i : Fin 2 => if i = 0 then (1 / 4 : ℝ) else 3 / 4) (3 / 4) := by
  have hs : wstar (fun i : Fin 2 => if i = 0 then (1 / 4 : ℝ) else 3 / 4) = 1 / 2 := by
    simp [wstar, Fin.sum_univ_two]; norm_num
  have h := mstep_weight_unique (r := fun i : Fin 2 => if i = 0 then (1 / 4 : ℝ) else 3 / 4)
    (by norm_num) (fun i => by fin_cases i <;> norm_num) (w := 3 / 4) (by norm_num) (by norm_num)
    (by rw [hs]; norm_num)
  rw [hs] at h
  linarith
