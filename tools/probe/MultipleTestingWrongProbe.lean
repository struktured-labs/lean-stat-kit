/- NEGATIVE PROBE (must FAIL to compile): wrong multiple-testing thresholds.
   True: Bonferroni rejects at α/m; Holm dominates Bonferroni; Šidák ≥ Bonferroni.
   Each claim below is intentionally false. -/
import StatKit.MultipleTesting
open Finset StatKit.MultipleTesting

/-- Wrong Bonferroni threshold: claim every hypothesis is rejected at α = 1/10. -/
theorem wrong_bonferroni_threshold :
    bonfSet (1 / 10 : ℝ) example_q = (univ : Finset (Fin 4)) := by
  simp [bonfSet, example_q]
  norm_num

/-- Wrong Holm dominance: claim index 2 is Bonferroni-rejected (it is not). -/
theorem wrong_holm_as_bonf :
    (2 : Fin 4) ∈ bonfSet ((1 : ℝ) / 10) example_q := by
  simp [bonfSet, example_q]
  norm_num

/-- Wrong Šidák inequality: claim Bonferroni threshold exceeds Šidák. -/
theorem wrong_sidak_order :
    sidakThreshold (1 / 20 : ℝ) 4 < (1 / 20) / 4 := by
  linarith [example_sidak_ge_bonf]
