/- NEGATIVE PROBE (must FAIL to compile): wrong bootstrap / jackknife claims.
   True: for `x4 = (1, 2, 4, 5)`, `bootVar = 5/2`, `sampleVar = 10/3`, `jackVarMean = 5/6`,
   the bootstrap variance of the mean is `bootVar/4 = 5/8`, and the jackknife bias-corrected
   plug-in variance is `10/3`; under i.i.d.-type sampling `E[bootVar] = ((n-1)/n) σ²`.
   Each claim below is intentionally false. -/
import StatKit.Bootstrap
open StatKit.Bootstrap MeasureTheory ProbabilityTheory

/-- Plug-in variance equals the Bessel-corrected variance (false: `5/2 ≠ 10/3`). -/
theorem wrong_bootVar_eq_sampleVar : bootVar x4 = sampleVar x4 := by
  rw [ex_bootVar, ex_sampleVar]
  norm_num

/-- Jackknife variance of the mean equals the plug-in `bootVar/n` (false: `5/6 ≠ 5/8`). -/
theorem wrong_jackVarMean_eq_boot : jackVarMean x4 = bootVar x4 / 4 := by
  rw [ex_jackVarMean, ex_bootVar]
  norm_num

/-- `E[bootVar] = σ²` with `σ² > 0` (false: the plug-in variance is biased by `-σ²/n`). -/
theorem wrong_bootVar_unbiased {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hL : ∀ i, MemLp (X i) 2 μ) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {mu σ2 : ℝ} (hmean : ∀ i, ∫ ω, X i ω ∂μ = mu) (hvar : ∀ i, Var[X i; μ] = σ2)
    (hσ : 0 < σ2) :
    ∫ ω, bootVar (fun i => X i ω) ∂μ = σ2 := by
  rw [expect_bootVar hn hL hind hmean hvar]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp
  nlinarith

/-- The jackknife bias correction leaves `bootVar` unchanged (false: it gives `10/3`). -/
theorem wrong_jackBiasCorrected : jackBiasCorrectedBootVar x4 = 5 / 2 := by
  rw [ex_jackBiasCorrected]
  norm_num

/-- The bootstrap variance of the mean is the classical `s²/n` (false: `5/8 ≠ 5/6`). -/
theorem wrong_boot_var_mean :
    resampleAvg (fun idx : Fin 4 → Fin 4 => (bootSampleMean x4 idx - sampleMean x4) ^ 2)
      = sampleVar x4 / 4 := by
  rw [ex_boot_var_mean, ex_sampleVar]
  norm_num
