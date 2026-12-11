import StatKit.MCUncertainty

/-! NEGATIVE PROBE (must FAIL to compile): wrong variance constant `p(1-p)/(2B)`
instead of `p(1-p)/B`.  `tools/rebuild.sh` requires a nonzero lean exit and an error here. -/

open StatKit.MCUncertainty unitInterval ProbabilityTheory

theorem wrong_variance_constant (B : ℕ) (hB : 0 < B) (p : I) :
    variance (pHat (bernX B)) (bernModel B p) = p * (1 - p) / (2 * B) := by
  rw [bernModel_variance B hB p]
  ring
