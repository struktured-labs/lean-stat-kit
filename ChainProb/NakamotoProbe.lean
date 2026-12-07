/- Negative probe: every claim below is FALSE or unproved; this file MUST fail to compile
(and the `sorry` theorem must show `sorryAx` in its axioms). Not part of the library. -/
import ChainProb.Nakamoto

open BtcMining BtcNakamoto unitInterval

/-- FALSE: off-by-one exponent (true value is (q/p)^1 = 1/3 at p = 3/4). -/
theorem probe_wrong_exponent :
    (miningMeasure ⟨3 / 4, by norm_num, by norm_num⟩).real (catchUp 1) = (1 / 3) ^ 2 := by
  rw [catchUp_prob_of_honest_majority _ (by norm_num)]; norm_num

/-- FALSE: whitepaper table value is 0.0009137, not below 0.00091368. -/
theorem probe_wrong_table : nakamotoP (1 / 10) 5 < 0.00091368 := by
  have hE := Real.exp_bound (x := -(5 / 9)) (by norm_num [abs_div]) (n := 14) (by norm_num)
  rw [abs_le] at hE
  norm_num [Finset.sum_range_succ, Nat.factorial] at hE
  unfold nakamotoP poissonW
  norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [hE.1, hE.2]

/-- Planted sorry: compiles with a warning, but axioms expose `sorryAx`. -/
theorem probe_sorry : nakamotoP (1 / 10) 5 = 0 := by sorry

#print axioms probe_sorry
