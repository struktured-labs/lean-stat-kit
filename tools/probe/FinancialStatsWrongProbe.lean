/- NEGATIVE PROBE (must FAIL to compile): wrong financial-statistics claims.
   True: for p = 3/5, b = 1 the Kelly fraction is 1/5 and f = 2/5 grows strictly slower;
   on the 3-state bond space VaR_5% of the two-bond portfolio (1) EXCEEDS the sum of the
   individual VaRs (0 + 0); CVaR is SUBadditive. Each claim below is intentionally false. -/
import StatKit.FinancialStats
open StatKit.FinancialStats MeasureTheory

/-- Wrong Kelly fraction `2/5` (true `1/5`). -/
theorem wrong_kelly_frac : kellyFrac (3 / 5) 1 = 2 / 5 := by
  rw [ex_kellyFrac]; norm_num

/-- Wrong optimum: `f = 2/5` does NOT beat the Kelly fraction `1/5`. -/
theorem wrong_kelly_overbet : kellyGrowth (3 / 5) 1 (1 / 5) ≤ kellyGrowth (3 / 5) 1 (2 / 5) := by
  have h := ex_overbet; linarith

/-- Wrong: VaR is NOT subadditive on the bond example. -/
theorem wrong_var_subadd :
    valueAtRisk bondMeasure (1 / 20) (bondL1 + bondL2) ≤
      valueAtRisk bondMeasure (1 / 20) bondL1 + valueAtRisk bondMeasure (1 / 20) bondL2 := by
  rw [var_L1, var_L2, var_L12]; norm_num

/-- Wrong direction: CVaR is NOT superadditive in general. -/
theorem wrong_cvar_superadd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {L1 L2 : Ω → ℝ}
    (hL1 : Integrable L1 μ) (hL2 : Integrable L2 μ) :
    cvar μ α L1 + cvar μ α L2 ≤ cvar μ α (L1 + L2) :=
  cvar_subadd μ hα0 hα1 hL1 hL2
