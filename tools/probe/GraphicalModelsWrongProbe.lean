/- NEGATIVE PROBE (must FAIL to compile): wrong graphical-model claims.
   True: the XOR collider is conditionally dependent given Z = xor X Y; the conditional mutual
   information of three independent fair bits is 0; the 3-node binary chain example has partition
   function 29 + 94 = 123; the 2-node Bayesian network 0 → 1 sums to 1; and the Markov blanket of
   node 0 in the MRF chain 0 - 1 - 2 is {1}. Each claim below is intentionally false. -/
import StatKit.GraphicalModels
open StatKit.GraphicalModels

/-- The XOR collider satisfies X ⊥ Y | Z (false: P(1,1,0) P(Z=0) = 1/8 ≠ 1/16). -/
theorem wrong_xor_condIndep : CondIndep xorP Prod.fst (fun ω => ω.2.1) (fun ω => ω.2.2) := by
  intro a b c
  rw [prob3_point, prob1_thd_eq, prob2_fst_thd_eq, prob2_snd_thd_eq]
  cases a <;> cases b <;> cases c <;> simp [xorP] <;> norm_num

/-- Conditional mutual information is negative (false: it is 0 here, and always ≥ 0). -/
theorem wrong_cmi_neg : condMutInfo unifP Prod.fst (fun ω => ω.2.1) (fun ω => ω.2.2) < 0 := by
  rw [ex_unif_cmi_zero]
  norm_num

/-- The example chain has partition function 124 (false: 123). -/
theorem wrong_chain_partition : ∑ x : Fin 3 → Bool, chainWeight exPhi exPsi x = 124 := by
  rw [ex_chain_partition]
  norm_num

/-- The 2-node Bayesian network joint sums to 2 (false: 1). -/
theorem wrong_bn_sum_two : ∑ x : Fin 2 → Bool, bnJoint exCpt x = 2 := by
  rw [ex_bn_sum]
  norm_num

/-- Node 2 is in the Markov blanket of node 0 in the chain 0 - 1 - 2 (false: blanket = {1}). -/
theorem wrong_blanket : (2 : Fin 3) ∈ markovBlanket exScope 0 := by
  rw [ex_blanket0]
  decide
