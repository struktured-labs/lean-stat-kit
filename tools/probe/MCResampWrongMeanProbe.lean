import StatKit.MCResampling

/-! NEGATIVE PROBE (must FAIL to compile): claims the resampling mean for the example data is
`1/5` instead of the exact permutation p-value `1/10`.  `tools/rebuild.sh` requires a nonzero lean
exit and an error here. -/

open MeasureTheory StatKit.MCResampling StatKit.MCUncertainty

theorem wrong_resample_mean :
    ∫ ω, pHat (resampleX exStat exData 100) ω ∂(resampleLaw (Equiv.Perm (Fin 5)) 100) = 1 / 5 := by
  exact (example_unbiased (by norm_num)).trans (by norm_num)
