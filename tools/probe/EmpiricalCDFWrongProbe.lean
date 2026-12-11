/- NEGATIVE PROBE (must FAIL to compile): wrong empirical-CDF / Kolmogorov-Smirnov claims.
   True: for `x = (0, 1, 2)` vs `Uniform[0, 2]` the KS distance is exactly `1/3` (attained at
   `t = 0`); the ECDF is nondecreasing; `ksDist ≤ 1` for `[0,1]`-valued functions;
   `Var F̂ₙ(t) = F(1-F)/n = 1/(4n)` at `F(t) = 1/2`; the left limit at a sample point drops by
   `1/n` (`F̂(1⁻) = 1/3 ≠ 2/3 = F̂(1)`). Each claim below is intentionally false. -/
import StatKit.EmpiricalCDF
open StatKit.EmpiricalCDF MeasureTheory ProbabilityTheory

/-- KS distance `≤ 1/4` (false: it equals `1/3`). -/
theorem wrong_ks_quarter : ksDist (ecdf x3) fUnif ≤ 1 / 4 := by
  rw [ex_ksDist]
  norm_num

/-- The ECDF is antitone (false: `F̂(0) = 1/3 > 0 = F̂(-1)`). -/
theorem wrong_ecdf_antitone : Antitone (ecdf x3) := by
  intro a b hab
  have h1 := ecdf_mono x3 hab
  have h2 := ecdf_le_one x3 a
  have h3 := ecdf_nonneg x3 b
  linarith

/-- KS distance exceeds 1 (false for `[0,1]`-valued functions). -/
theorem wrong_ks_gt_one {F G : ℝ → ℝ} (hF : UnitBounded F) (hG : UnitBounded G) :
    1 < ksDist F G := by
  have := ksDist_le_one hF hG
  have := ksDist_nonneg hF hG
  linarith

/-- Variance strictly above `1/(4n)` at `F(t) = 1/2` (false: it equals `1/(4n)`). -/
theorem wrong_variance_exceeds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (t : ℝ)
    (hF : ∀ i, μ.real {ω | X i ω ≤ t} = 1 / 2) :
    1 / (4 * n) < Var[fun ω => ecdf (fun i => X i ω) t; μ] := by
  rw [ecdf_variance (F := fun _ => 1 / 2) hn hX hind t hF]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (by positivity) this]
  nlinarith

/-- Left limit equals the right value at a sample point (false: `1/3 ≠ 2/3`). -/
theorem wrong_left_eq_right : ecdfLeft x3 1 = ecdf x3 1 := by
  rw [x3_ecdfLeft_1, x3_ecdf_1]
  norm_num
