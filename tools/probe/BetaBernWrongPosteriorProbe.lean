/- NEGATIVE PROBE (must FAIL to compile): wrong Beta-Bernoulli posteriors are rejected.
   True: Beta(1,1) with data 1,0,1,1 gives Beta(4,2) (see `ex_uniform`, `ex_uniform_measure`).
   Each claim below swaps in a wrong parameter or mean and must not check. -/
import StatKit.BetaBernoulli
open StatKit.BetaBernoulli

theorem wrong_posterior_params :
    batch (⟨1, 1⟩ : Params ℚ) [true, false, true, true] = ⟨3, 2⟩ := by
  norm_num [batch]

theorem wrong_posterior_mean :
    mean (sequential (⟨1, 1⟩ : Params ℚ) [true, false, true, true]) = 3 / 4 := by
  norm_num [sequential, update, mean]

theorem wrong_predictive : predictive 1 1 [true, false, true, true] = 3 / 4 := by
  rw [predictive_eq one_pos one_pos]; norm_num
