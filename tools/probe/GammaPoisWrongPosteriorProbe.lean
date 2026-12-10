/- NEGATIVE PROBE (must FAIL to compile): wrong Gamma-Poisson / Normal-Normal posteriors are rejected.
   True: Gamma(2,1) with counts 3,1,4 gives Gamma(10,4), mean 5/2 (`ex_gamma21`, `ex_gamma21_measure`);
   N(0,1) prior, sigma^2 = 1, data 1,2,3 gives N(3/2, 1/4) (`ex_std`, `ex_std_measure`).
   Each claim below swaps in a wrong parameter or mean and must not check. -/
import StatKit.GammaPoisson
import StatKit.NormalNormal
open ProbabilityTheory

theorem wrong_gp_params :
    StatKit.GammaPoisson.batch (⟨2, 1⟩ : StatKit.GammaPoisson.Params ℚ) [3, 1, 4] = ⟨10, 3⟩ := by
  norm_num [StatKit.GammaPoisson.batch]

theorem wrong_gp_mean :
    StatKit.GammaPoisson.mean
      (StatKit.GammaPoisson.sequential (⟨2, 1⟩ : StatKit.GammaPoisson.Params ℚ) [3, 1, 4]) = 8 / 3 := by
  norm_num [StatKit.GammaPoisson.sequential, StatKit.GammaPoisson.update, StatKit.GammaPoisson.mean]

theorem wrong_gp_measure_mean :
    ∫ θ, θ ∂(StatKit.GammaPoisson.posterior 2 1 [3, 1, 4]) = 2 := by
  rw [StatKit.GammaPoisson.posterior_mean two_pos one_pos]; norm_num

theorem wrong_nn_params : StatKit.NormalNormal.batch (1 : ℚ) ⟨0, 1⟩ [1, 2, 3] = ⟨2, 3⟩ := by
  norm_num [StatKit.NormalNormal.batch]
