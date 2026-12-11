/- NEGATIVE PROBE (must FAIL to compile): wrong decision-theory / scoring claims.
   True: threshold(1,3) = 1/4; Beta(1,1) + 1 success in 5 trials has posterior mean 2/7, so with
   cFP = 1, cFN = 2 (threshold 1/3) waiting is optimal; Brier excess(3/4, 1/2) = 1/16 ≥ 0;
   KL ≥ 0. Each claim below is intentionally false. -/
import StatKit.DecisionTheory
open StatKit.DecisionTheory StatKit.BetaBernoulli

/-- Wrong Bayes action: claim acting is optimal with threshold 1/3 at posterior mean 2/7. -/
theorem wrong_act : ActOptimal 1 2 (∫ θ, θ ∂(posterior 1 1 exData)) := by
  rw [actOptimal_iff one_pos two_pos, example_posterior_mean]; unfold threshold; norm_num

/-- Wrong threshold: claim the acting threshold is cFN / (cFP + cFN) = 3/4. -/
theorem wrong_threshold : threshold 1 3 = 3 / 4 := by
  unfold threshold; norm_num

/-- Negative Brier excess. -/
theorem wrong_brier_neg : brierExcess (3 / 4) (1 / 2) = -1 / 16 := by
  rw [brierExcess_eq]; norm_num

/-- Negative KL divergence (Gibbs' inequality reversed). -/
theorem wrong_kl_neg {k : ℕ} {q p : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (hq1 : ∑ i, q i = 1) (hp1 : ∑ i, p i = 1) : klDiv q p ≤ -1 :=
  klDiv_nonneg hq hp hq1 hp1
