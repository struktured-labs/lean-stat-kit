/- NEGATIVE PROBE (must FAIL to compile): wrong split conformal claims.
   True: with k = ⌈(1 - α)(n + 1)⌉₊ the k-th smallest calibration score gives coverage ≥ 1 - α;
   for n = 19, α = 1/10 (k = 18) and no ties the coverage is exactly 9/10 < 19/20, while rank
   k - 1 = 17 only gives 17/20 < 9/10; computed scores within ε need a 2ε inflation; the 2nd
   smallest of (1, 5, 3) is 3. Each claim below is intentionally false. -/
import StatKit.ConformalPrediction
open MeasureTheory StatKit.ConformalPrediction

/-- Wrong quantile index `k - 2` (one rank too small) claimed to keep `1 - α`. -/
theorem wrong_index {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Fin (n + 1) → Ω → ℝ} (hX : IsExchangeable μ S)
    (hS : ∀ i, Measurable (S i)) {α : ℝ} {k : ℕ} (hk : k = ⌈(1 - α) * (n + 1)⌉₊)
    (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ENNReal.ofReal (1 - α) ≤
      μ {ω | S (Fin.last n) ω ≤
        kthOrderStat (fun i : Fin n => S i.castSucc ω) ⟨k - 2, by omega⟩} := by
  have h := conformal_coverage hX hS hk (by omega) hkn
  refine le_trans h (le_of_eq ?_)
  congr 1

/-- Wrong index, concretely: `n = 19`, rank 17 of 19 (index 16) has exact coverage 17/20 < 9/10. -/
theorem wrong_index_example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Fin 20 → Ω → ℝ} (hX : IsExchangeable μ S)
    (hS : ∀ i, Measurable (S i)) (hinj : ∀ᵐ ω ∂μ, Function.Injective fun i => S i ω) :
    ENNReal.ofReal (9 / 10) ≤
      μ {ω | S (Fin.last 19) ω ≤
        kthOrderStat (fun i : Fin 19 => S i.castSucc ω) ⟨16, by norm_num⟩} := by
  rw [conformal_coverage_eq_of_noTies (n := 19) hX hS hinj (k := 17) (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)]
  norm_num

/-- Wrong FP inflation `+ ε` instead of `+ 2ε`. -/
theorem wrong_fp {n : ℕ} (S Ŝ : Fin (n + 1) → ℝ) {ε : ℝ} (h : ∀ i, |Ŝ i - S i| ≤ ε)
    (r : Fin n) (hc : S (Fin.last n) ≤ kthOrderStat (fun i : Fin n => S i.castSucc) r) :
    Ŝ (Fin.last n) ≤ kthOrderStat (fun i : Fin n => Ŝ i.castSucc) r + ε :=
  fp_safe_le S Ŝ h r hc

/-- Wrong no-ties coverage for `n = 19`, `α = 1/10`: claim it equals `19/20`. -/
theorem wrong_noTies {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Fin 20 → Ω → ℝ} (hX : IsExchangeable μ S) (hS : ∀ i, Measurable (S i))
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun i => S i ω) :
    μ {ω | S (Fin.last 19) ω ≤
        kthOrderStat (fun i : Fin 19 => S i.castSucc ω) ⟨17, by norm_num⟩} =
      ENNReal.ofReal (19 / 20) := by
  rw [(example_coverage_noTies hX hS hinj).1]
  norm_num

/-- Wrong order statistic: the 2nd smallest of `(1, 5, 3)` is `3`, not `5`. -/
theorem wrong_orderStat : kthOrderStat ![(1 : ℝ), 5, 3] 1 = 5 := by
  rw [test_le_cal_example.1]
