/- NEGATIVE PROBE (must FAIL to compile): wrong concentration claims.
   True: Cantelli bound at Var = t = 1 is 1/2 (Chebyshev 1); the Bernstein exponent for
   v = 10, M = 1, t = 10 is 15/4 with denominator 2 (v + M t / 3), far larger than the
   Hoeffding exponent 1/5. Each claim below is intentionally false. -/
import StatKit.Concentration
open StatKit.Concentration

/-- Wrong Cantelli denominator `Var - t²` (true value `1/2`, the wrong form gives `1/0 = 0`). -/
theorem wrong_cantelli_den : cantelliBound 1 1 = 1 / (1 - 1 ^ 2) := by
  rw [ex_cantelli]; norm_num

/-- Wrong Bernstein denominator `v - M t / 3` (true exponent `15/4`, wrong one `15/2`). -/
theorem wrong_bernstein_den : bernsteinExponent 10 1 10 = 10 ^ 2 / (2 * (10 - 1 * 10 / 3)) := by
  rw [ex_bernstein_exponent]; norm_num

/-- Wrong direction: Cantelli is NOT weaker than Chebyshev. -/
theorem wrong_cantelli_ge_chebyshev : chebyshevBound 1 1 ≤ cantelliBound 1 1 := by
  rw [ex_cantelli, ex_chebyshev]; norm_num

/-- Wrong comparison: Bernstein's exponent is NOT smaller than Hoeffding's here. -/
theorem wrong_bernstein_weaker : bernsteinExponent 10 1 10 ≤ hoeffdingExponent 1000 10 := by
  rw [ex_bernstein_exponent, ex_hoeffding_exponent]; norm_num
