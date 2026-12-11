import StatKit.MCUncertainty

/-! NEGATIVE PROBE (must FAIL to compile): `B = 49999` does not meet the Chebyshev
sample size for `ε = 1/100`, `δ = 1/20` (the threshold is exactly `50000`). -/

theorem wrong_sample_size : 1 / (4 * 49999 * (1 / 100 : ℚ) ^ 2) ≤ 1 / 20 := by
  norm_num
