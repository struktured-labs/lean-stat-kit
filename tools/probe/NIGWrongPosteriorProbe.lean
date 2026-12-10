/- NEGATIVE PROBE (must FAIL to compile): wrong Normal-Inverse-Gamma posteriors are rejected.
   True: NG(0, 1, 1, 1) prior, data 1,2,3 gives NG(3/2, 4, 5/2, 7/2) (`ex_std`, `ex_std_measure`).
   Each claim below uses a wrong beta_n and must not check: beta_n = 3 (hyperparameters),
   beta_n = 2 (drops the kappa0 n (xbar - m0)^2 / (2 kappa_n) term), and beta_n = 3 at the
   measure level.  Positive control: the same tactics prove the true values (7/2, 1 + 1 + 3/2). -/
import StatKit.NormalInvGamma
open StatKit.NormalInvGamma

theorem wrong_nig_beta :
    batch (⟨0, 1, 1, 1⟩ : Params ℚ) [1, 2, 3] = ⟨3 / 2, 4, 5 / 2, 3⟩ := by
  norm_num [batch, sumSq]

theorem wrong_nig_beta_no_shrinkage :
    (batch (⟨0, 1, 1, 1⟩ : Params ℚ) [1, 2, 3]).β = 1 + 2 / 2 := by
  norm_num [batch, sumSq]

theorem wrong_nig_measure :
    posterior ⟨0, 1, 1, 1⟩ [1, 2, 3] = nig ⟨3 / 2, 4, 5 / 2, 3⟩ := by
  rw [posterior_eq_nig ⟨one_pos, one_pos, one_pos⟩]
  norm_num [batch, sumSq]
