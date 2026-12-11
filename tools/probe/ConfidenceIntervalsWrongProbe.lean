/- NEGATIVE PROBE (must FAIL to compile): wrong confidence-interval claims.
   True: FP widening is [L̂ - ε, Û + ε]; Chebyshev Bernoulli radius at n = 10000, α = 1/20
   is 1/(2√500); Hoeffding r² at n = 10000, α = 1/20 on [0,1] is log 40 / 20000; the
   anytime CS radius uses log(2/α). Each claim below is intentionally false. -/
import StatKit.ConfidenceIntervals
open MeasureTheory StatKit.ConfidenceIntervals

/-- Wrong FP widening direction: shrink instead of widen. -/
theorem wrong_fp_shrink {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : ℝ}
    {L U Lh Uh : Ω → ℝ} {α ε : ℝ} (h : NonCoverage μ θ L U α)
    (hL : ∀ ω, |Lh ω - L ω| ≤ ε) (hU : ∀ ω, |Uh ω - U ω| ≤ ε) :
    NonCoverage μ θ (fun ω => Lh ω + ε) (fun ω => Uh ω - ε) α :=
  fp_widen h hL hU

/-- Wrong Chebyshev radius: claim 1/(2√5000) (off by √10). -/
theorem wrong_chebyshev_radius :
    chebyshevRadius (1 / 2) 10000 (1 / 20) = 1 / (2 * Real.sqrt 5000) := by
  rw [chebyshevRadius_half]; norm_num

/-- Wrong Hoeffding radius: claim r² = log 20 / 20000 (log(1/α) instead of log(2/α)). -/
theorem wrong_hoeffding_radius :
    hoeffdingRadius 0 1 10000 (1 / 20) ^ 2 = Real.log 20 / 20000 := by
  rw [hoeffdingRadius_sq _ (by norm_num) (by norm_num)]; norm_num

/-- Wrong Hoeffding tail: dropping the 2 in `2n` would make the tail exactly α. -/
theorem wrong_hoeffding_tail {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    2 * Real.exp (-n * hoeffdingRadius a b n α ^ 2 / (b - a) ^ 2) = α :=
  two_exp_hoeffdingRadius hab hn hα0 hα1
