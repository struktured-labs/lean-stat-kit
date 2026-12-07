/- NEGATIVE PROBE 2 (must FAIL to compile): a wrong exact p-value claim is rejected by the kernel.
   The true value for this data is 1/10 (see `twoSample_example_33`); claiming 1/5 must not check. -/
import StatKit.PermValidity
open StatKit.PermValidity
theorem wrong_pvalue :
    StatKit.Permutation.permPValue (twoSampleStat (id : ℚ → ℚ) 3 3) ![6, 5, 3, 4, 1, 2] = 1 / 5 := by
  decide +kernel
