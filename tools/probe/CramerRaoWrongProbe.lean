/- NEGATIVE PROBE (must FAIL to compile): wrong Cramér–Rao claims.
   True: `1 / I ≤ Var T` (lower bound); Bernoulli `I₁(p) = 1/(p(1-p))` (= 16/3 at p = 1/4);
   CRLB for Bernoulli(1/4), n = 100 is 3/1600; Normal(0, 4) has `I₁ = 1/4`.
   Each claim below is intentionally false. -/
import StatKit.CramerRao
open MeasureTheory ProbabilityTheory StatKit.CramerRao StatKit.MCUncertainty

/-- Wrong direction: CRLB is a LOWER bound on the variance. -/
theorem wrong_direction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T S : Ω → ℝ} (hT : MemLp T 2 μ) (hS : MemLp S 2 μ) (h0 : ∫ ω, S ω ∂μ = 0)
    (hI : 0 < fisherInfo μ S) (hg : ∫ ω, T ω * S ω ∂μ = 1) :
    variance T μ ≤ 1 / fisherInfo μ S :=
  crlb_unbiased hT hS h0 hI hg

/-- Wrong Bernoulli Fisher information `p (1 - p)` (= 3/16 at p = 1/4). -/
theorem wrong_bern_fisher :
    fisherInfo (bernoulliMeasure true false pQuarter) (fun b => bernScore pQuarter (indB b)) =
      3 / 16 := by
  rw [ex_bern_fisher]; norm_num

/-- Wrong CRLB at n = 100 (`1/1600` instead of `3/1600`). -/
theorem wrong_bern_crlb :
    1 / ((100 : ℝ) * fisherInfo (bernoulliMeasure true false pQuarter)
      (fun b => bernScore pQuarter (indB b))) = 1 / 1600 := by
  rw [ex_bern_fisher]; norm_num

/-- Wrong Normal Fisher information `σ² = 4` instead of `1/σ² = 1/4`. -/
theorem wrong_norm_fisher : fisherInfo (gaussianReal 0 (nvar 2)) (normScore 0 2) = 4 := by
  rw [ex_norm_fisher]; norm_num
