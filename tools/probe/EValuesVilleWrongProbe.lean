/- NEGATIVE PROBE (must FAIL to compile): wrong sharp-Ville / e-to-p claims.
   True: eToP 16 = 1/16, eToP 0 = 1, eToP ∞ = 0, Ville factor is exactly 1.
   Each claim below is intentionally false. -/
import StatKit.EValues
open MeasureTheory StatKit.EValues
open scoped ENNReal

/-- Wrong calibration: claim e-value 16 gives p-value 1/8 (actually 1/16). -/
theorem wrong_eToP_16 : eToP (fun _ : Unit => (16 : ℝ≥0∞)) () = 1 / 8 := by
  rw [eToP_of_pos_of_lt_top (by norm_num) (by simp)]
  norm_num

/-- Wrong: claim e-value 0 gives p-value 0 (actually 1). -/
theorem wrong_eToP_zero : eToP (fun _ : Unit => (0 : ℝ≥0∞)) () = 0 := by
  simp [eToP]

/-- Wrong: claim e-value ∞ gives p-value 1 (actually 0). -/
theorem wrong_eToP_top : eToP (fun _ : Unit => (∞ : ℝ≥0∞)) () = 1 := by
  simp [eToP]

/-- Wrong: claim the sharp Ville bound holds with factor 2 on the left. -/
theorem wrong_ville_factor_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → ℝ≥0∞}
    (h : IsAdaptedSupermartingale μ ℱ M) (c : ℝ≥0∞) (N : ℕ) :
    2 * c * μ (⋃ k ≤ N, {ω | c ≤ M k ω}) ≤ ∫⁻ ω, M 0 ω ∂μ :=
  h.ville_sharp c N
