/- NEGATIVE PROBE (must FAIL to compile): wrong e-value / Ville claims.
   True: Markov uses threshold 1/α; wealth after two heads is 9/4; 1/(1/16)=16.
   Each claim below is intentionally false. -/
import StatKit.EValues
open MeasureTheory StatKit.EValues

/-- Wrong wealth after two heads: claim = 16 (actually 9/4). -/
theorem wrong_wealth_two_heads :
    wealth (fun _ (_ : Bool) => bernoulliLR (1 / 2) (3 / 4) true) 2 true =
      ENNReal.ofReal 16 := by
  simp [wealth, bernoulliLR]
  norm_num

/-- Wrong: claim one head already exceeds α=1/16 threshold 16 (actually 3/2). -/
theorem wrong_one_head_crosses :
    ENNReal.ofReal 16 ≤ wealth (fun _ (_ : Bool) => bernoulliLR (1 / 2) (3 / 4) true) 1 true := by
  simp [wealth, bernoulliLR]
  norm_num

/-- Wrong alpha threshold arithmetic: claim 1/(1/16) = 8. -/
theorem wrong_alpha_threshold :
    (1 : ℝ) / (1 / 16) = 8 := by
  norm_num
