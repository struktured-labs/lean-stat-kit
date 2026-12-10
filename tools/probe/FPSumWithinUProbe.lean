import StatKit.FPPValue

/-! NEGATIVE PROBE (must FAIL to compile): claims that naive summation of `B` increments
`fl(1/B)` enjoys the count-then-divide bound `|ŝ - p̂| ≤ u · p̂`.  This is false in the rounding
model (`StatKit.FPPValue.naive_sum_not_within_u`).  `tools/rebuild.sh` requires a nonzero lean
exit and an error here. -/

open StatKit.FPPValue

theorem naive_sum_within_u (R : RoundModel) (b : ℕ → Bool) (B : ℕ) (hB : 0 < B) :
    |naiveSum R (R.fl (1 / B)) b B - (cnt b B : ℝ) / B| ≤ R.u * ((cnt b B : ℝ) / B) := by
  have h := naive_pvalue_err R b B hB
  have hu := R.u_nonneg
  nlinarith [abs_nonneg (naiveSum R (R.fl (1 / B)) b B - (cnt b B : ℝ) / B)]
