/- NEGATIVE PROBE (must FAIL to compile): wrong variational-inference claims.
   True: on the two-state example the ELBO is strictly below log evidence, which is strictly
   below the CUBO; the 2-sample IWAE bound is at least the ELBO; the mean-field entropy is the
   sum of the factor entropies; and KL(q ‖ posterior) is nonnegative. Each claim below is
   intentionally false. -/
import StatKit.VariationalInference
open StatKit.VariationalInference

/-- The ELBO exceeds the log evidence (false: ELBO ≤ log evidence). -/
theorem wrong_elbo_gt_log_evidence : elbo exJoint exQ > Real.log (evidence exJoint) := by
  have h := elbo_le_log_evidence exJoint_pos exQ_isPosProbDist
  linarith

/-- The CUBO is below the log evidence (false: log evidence ≤ CUBO). -/
theorem wrong_cubo_lt_log_evidence : cubo exJoint exQ < Real.log (evidence exJoint) := by
  have h := log_evidence_le_cubo exJoint_pos exQ_isPosProbDist
  linarith

/-- The 2-sample IWAE bound is below the ELBO (false: ELBO ≤ IWAE_2). -/
theorem wrong_iwae_lt_elbo : iwaeBound exQ (fun z => exJoint z / exQ z) 2 < elbo exJoint exQ := by
  have h := elbo_le_iwaeBound exJoint_pos exQ_isPosProbDist (K := 2) (by norm_num)
  linarith

/-- Mean-field entropy is not additive (false: it is exactly additive). -/
theorem wrong_entropy_not_additive :
    shannonEntropy (qProd exQb exQb) ≠ shannonEntropy exQb + shannonEntropy exQb := by
  rw [shannonEntropy_qProd exQb_isPosProbDist exQb_isPosProbDist]
  norm_num

/-- KL to the posterior is negative (false: Gibbs' inequality). -/
theorem wrong_kl_neg : klDiv exQ (posterior exJoint) < 0 := by
  have h := klDiv_nonneg exQ_isPosProbDist (posterior_isPosProbDist exJoint_pos)
  linarith
