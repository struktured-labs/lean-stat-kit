/- NEGATIVE PROBE (must FAIL to compile): wrong MCMC claims.
   True: for target (1/3, 2/3) with the flip proposal, the MH kernel is
   [[0, 1], [1/2, 1/2]], its unique stationary pmf is (1/3, 2/3) (not uniform), acceptance
   probabilities lie in [0, 1], Markov kernels never expand TV, the Dobrushin coefficient is
   exactly 1/2, and the n = 1 rate from δ_false is tight at 1/2. Each claim below is false. -/
import StatKit.MCMC
open StatKit.InformationTheory StatKit.MCMC

/-- Uniform is stationary for the (1/3, 2/3) chain (false: (uniform P)(true) = 3/4). -/
theorem wrong_uniform_stationary : StatKit.MCMC.IsStationary mhEx (bern (1 / 2)) := by
  unfold StatKit.MCMC.IsStationary
  rw [mhEx_eq]
  funext b
  cases b <;> simp [pushforward, bern] <;> norm_num

/-- Acceptance probability exceeding 1 (false: `min 1 2 = 1`). -/
theorem wrong_accept_gt_one : 1 < mhAccept piEx flipQ false true := by
  simp [mhAccept, piEx, bern, flipQ]
  norm_num

/-- TV strictly expands under the MH kernel (false: `1/2 < 1`, DPI). -/
theorem wrong_tv_expands :
    tvDist (bern 1) (bern 0) < tvDist (pushforward mhEx (bern 1)) (pushforward mhEx (bern 0)) := by
  have := tvDist_dpi mhEx_isMarkovKernel (bern 1) (bern 0)
  linarith

/-- Dobrushin coefficient 1/4 (false: rows `false`, `true` are at TV 1/2). -/
theorem wrong_dobrushin_quarter (x y : Bool) : tvDist (mhEx x) (mhEx y) ≤ 1 / 4 := by
  rw [mhEx_eq]
  cases x <;> cases y <;> simp [tvDist] <;> norm_num [abs_of_pos]

/-- Geometric rate 1/4 from `δ_false` (false: `1/3 ≤ 1/6`). -/
theorem wrong_rate_quarter :
    tvDist (pushforward (iterKernel mhEx 1) (bern 0)) piEx ≤ (1 / 4) * tvDist (bern 0) piEx := by
  rw [mhEx_tight.1, mhEx_tight.2]
  norm_num
