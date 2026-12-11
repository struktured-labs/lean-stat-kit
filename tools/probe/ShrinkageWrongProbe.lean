/- NEGATIVE PROBE (must FAIL to compile): wrong shrinkage claims.
   True: `sureJS 1 1 (1,1) = 5/2 > 2`, `sureJS 1 2 (1,1,1) = 3` (boundary `c = 2 (p-2) σ2`),
   `divRadial (1,1,1) = 1/3`, optimal linear MSE at `(1,1,1)` is `3/2 < 3`, and ridge at
   `λ = 1/2` gives `62/81 < 5/4`. Each claim below is intentionally false. -/
import StatKit.Shrinkage
open StatKit.Shrinkage

/-- James-Stein beats the MLE at `p = 2` (false: `5/2 > 2`). -/
theorem wrong_js_two : sureJS 1 1 x2 < 2 := by
  rw [sureJS_x2]
  norm_num

/-- Strict dominance at the boundary `c = 2 (p-2) σ2` (false: equality `3`). -/
theorem wrong_js_boundary : sureJS 1 2 x3 < 3 := by
  unfold sureJS
  rw [sqNorm_x3]
  norm_num

/-- Divergence `1` at `(1,1,1)` (false: it is `1/3`). -/
theorem wrong_div : divRadial x3 = 1 := by
  rw [divRadial_x3]
  norm_num

/-- Optimal linear shrinkage no better than the MLE (false: `3/2 < 3`). -/
theorem wrong_linear : mseLinear x3 1 (optAlpha x3 1) ≥ 3 := by
  rw [mseLinear_x3]
  norm_num

/-- Ridge at `λ = 1/2` no better than OLS (false: `62/81 < 5/4`). -/
theorem wrong_ridge : mseDiagRidge dEx βEx 1 (1 / 2) ≥ mseOLS dEx 1 := by
  rw [mseDiagRidge_ex, mseOLS_ex]
  norm_num
