/- NEGATIVE PROBE (must FAIL to compile): wrong Neyman–Pearson / MLR claims.
   True: the NP test is MOST powerful among tests of no larger size; in the 3-point example the
   NP test has power 3/5 and the non-NP test of the same size has power 1/5; for p1 < p0 the
   binomial likelihood ratio is DEcreasing in s; the NP test has size 1/5.
   Each claim below is intentionally false. -/
import StatKit.HypothesisTesting
open MeasureTheory StatKit.HypothesisTesting

/-- Wrong direction of the NP inequality. -/
theorem wrong_np_direction {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f0 f1 : Ω → ℝ} {k : ℝ}
    {phiStar phi : Ω → ℝ} (hNP : IsNPTest f0 f1 k phiStar) (hms : Measurable phiStar)
    (hphi : IsTest phi) (hm : Measurable phi) (hi0 : Integrable f0 ν) (hi1 : Integrable f1 ν)
    (hsize : testSize ν f0 phi ≤ testSize ν f0 phiStar) :
    testPower ν f1 phiStar ≤ testPower ν f1 phi :=
  np_optimal hNP hms hphi hm hi0 hi1 hsize

/-- Wrong example: the non-NP test does not beat the NP test. -/
theorem wrong_ex_power : testPower Measure.count exF1 exNP ≤ testPower Measure.count exF1 exBad := by
  rw [ex_power_np, ex_power_bad]; norm_num

/-- Wrong MLR sign: for `p1 = 1/4 < p0 = 1/2` the binomial ratio is NOT nondecreasing. -/
theorem wrong_mlr_sign (n : ℕ) : Monotone (binRatio n (1 / 2) (1 / 4)) :=
  binRatio_monotone (by norm_num) (by norm_num) (by norm_num)

/-- Wrong size of the NP test (3/5 is its power, not its size). -/
theorem wrong_ex_size : testSize Measure.count exF0 exNP = 3 / 5 := by
  rw [ex_size_np]; norm_num
