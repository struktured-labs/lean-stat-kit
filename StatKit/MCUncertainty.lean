import Mathlib
import StatKit.PermValidity

/-!
# StatKit.MCUncertainty: Monte Carlo uncertainty of an estimated p-value

A Monte Carlo p-value draws `B` resampled statistics and records the indicators
`X i = 1{T_i ≥ T_obs}`.  Conditionally on the observed data these are i.i.d. Bernoulli(`p`),
where `p` is the exact (permutation) p-value.  The MC estimate is `p̂ = (∑ X i) / B`.

Setting: a probability space `(Ω, μ)` and `X : Fin B → Ω → ℝ`, measurable, `{0,1}`-valued,
mutually independent (`iIndepFun`), each with mean `p`.  Results (all over `ℝ`):

* `integral_pHat`            : `E[p̂] = p` (unbiased).
* `variance_pHat`            : `Var[p̂] = p(1-p)/B`;  `variance_pHat_le` : `≤ 1/(4B)`.
* `chebyshev_pHat`           : `P(|p̂ - p| ≥ ε) ≤ p(1-p)/(B ε²)`;
  `chebyshev_pHat_uniform`   : `≤ 1/(4 B ε²)`.
* `hoeffding_pHat`           : `P(|p̂ - p| ≥ ε) ≤ 2 exp(-2 B ε²)` (from Mathlib's Hoeffding lemma
  `hasSubgaussianMGF_of_mem_Icc` and `measure_sum_ge_le_of_iIndepFun`).
* Sample-size corollaries `chebyshev_sample_size`, `hoeffding_sample_size`, with exact-ℚ check
  `B = 50000` for `ε = 1/100, δ = 1/20` (`chebyshev_B50000`, and `49999` is not enough), and
  `hoeffding_B20000` (`2 exp(-4) ≤ 1/20`).
* `plusOne_gap` / `mcPValue_sub_mcHat`: the +1 estimator `(1+c)/(B+1)` exceeds `c/B` by at most
  `1/(B+1)` (bridged to `StatKit.PermValidity.mcPValue`).
* `bernoulliModel_*`: the hypotheses are satisfiable for every `p ∈ [0,1]` (product of
  `bernoulliMeasure`s on `Fin B → Bool`).

Not covered: conditioning on the observed data is not formalised (the theorems are stated for
the indicator sequence directly); no claim about dependence between resamples; no
floating-point model.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal

namespace StatKit.MCUncertainty

/-! ## 1. Deterministic facts -/

section Det

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `p(1-p) ≤ 1/4`. -/
theorem bernVar_le_quarter (p : K) : p * (1 - p) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- Gap between the +1 estimator and the plain estimator: `0 ≤ (1+c)/(B+1) - c/B ≤ 1/(B+1)`. -/
theorem plusOne_gap (B c : ℕ) (hB : 0 < B) (hc : c ≤ B) :
    0 ≤ (1 + (c : K)) / ((B : K) + 1) - (c : K) / (B : K) ∧
      (1 + (c : K)) / ((B : K) + 1) - (c : K) / (B : K) ≤ 1 / ((B : K) + 1) := by
  have hB' : (0 : K) < B := by exact_mod_cast hB
  have hc' : (c : K) ≤ B := by exact_mod_cast hc
  have h0 : (0 : K) ≤ c := Nat.cast_nonneg c
  have key : (1 + (c : K)) / ((B : K) + 1) - (c : K) / (B : K)
      = ((B : K) - c) / ((B : K) * ((B : K) + 1)) := by
    field_simp
    ring
  rw [key]
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Chebyshev sample size: `B ≥ 1/(4 δ ε²)` makes `1/(4 B ε²) ≤ δ`. -/
theorem chebyshev_sample_size {B ε δ : K} (hε : 0 < ε) (hδ : 0 < δ)
    (hB : 1 / (4 * δ * ε ^ 2) ≤ B) : 1 / (4 * B * ε ^ 2) ≤ δ := by
  have h0 : 0 < 1 / (4 * δ * ε ^ 2) := by positivity
  have hBp : 0 < B := lt_of_lt_of_le h0 hB
  rw [div_le_iff₀ (by positivity)] at hB
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Exact-ℚ: for `ε = 1/100`, `δ = 1/20` the Chebyshev threshold is exactly `50000`. -/
theorem chebyshev_threshold_eq : (1 : ℚ) / (4 * (1 / 20) * (1 / 100) ^ 2) = 50000 := by
  norm_num

/-- `B = 50000` suffices (and any larger `B`). -/
theorem chebyshev_B50000 (B : ℚ) (hB : 50000 ≤ B) :
    1 / (4 * B * (1 / 100) ^ 2) ≤ (1 / 20 : ℚ) :=
  chebyshev_sample_size (by norm_num) (by norm_num) (by rw [chebyshev_threshold_eq]; exact hB)

/-- ... and `B = 49999` does not (the Chebyshev bound exceeds `δ`). -/
theorem chebyshev_B49999_insufficient : (1 / 20 : ℚ) < 1 / (4 * 49999 * (1 / 100) ^ 2) := by
  norm_num

end Det

/-- Bridge to `StatKit.PermValidity.mcPValue`: the plain MC estimate `c/B` from the same draws. -/
noncomputable def mcHat {V : Type*} [LinearOrder V] (B : ℕ) (x : Fin (B + 1) → V) : ℚ :=
  (#{b : Fin B | x 0 ≤ x b.succ} : ℚ) / (B : ℚ)

theorem mcPValue_sub_mcHat {V : Type*} [Fintype V] [LinearOrder V] (B : ℕ) (hB : 0 < B)
    (x : Fin (B + 1) → V) :
    0 ≤ StatKit.PermValidity.mcPValue B x - mcHat B x ∧
      StatKit.PermValidity.mcPValue B x - mcHat B x ≤ 1 / ((B : ℚ) + 1) := by
  have hc : #{b : Fin B | x 0 ≤ x b.succ} ≤ B := by
    simpa using card_filter_le (univ : Finset (Fin B)) (fun b => x 0 ≤ x b.succ)
  simpa [StatKit.PermValidity.mcPValue, mcHat] using plusOne_gap (K := ℚ) B _ hB hc

/-! ## 2. Hoeffding sample size and numeric check -/

theorem hoeffding_sample_size {B ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hB : Real.log (2 / δ) / (2 * ε ^ 2) ≤ B) : 2 * Real.exp (-2 * B * ε ^ 2) ≤ δ := by
  have h2 : 0 < 2 * ε ^ 2 := by positivity
  rw [div_le_iff₀ h2] at hB
  have hl : -2 * B * ε ^ 2 ≤ Real.log (δ / 2) := by
    rw [Real.log_div hδ.ne' two_ne_zero]
    rw [Real.log_div two_ne_zero hδ.ne'] at hB
    nlinarith
  have := Real.exp_le_exp.2 hl
  rw [Real.exp_log (by positivity)] at this
  linarith

/-- `B = 20000`, `ε = 1/100`: Hoeffding gives `2 exp(-4) ≤ 1/20` (vs `50000` for Chebyshev). -/
theorem hoeffding_B20000 : 2 * Real.exp (-2 * 20000 * (1 / 100 : ℝ) ^ 2) ≤ 1 / 20 := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h40 : (40 : ℝ) ≤ Real.exp 4 := by
    rw [h4]
    have : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
    nlinarith
  have hx : (-2 * 20000 * (1 / 100 : ℝ) ^ 2) = -4 := by norm_num
  rw [hx, Real.exp_neg]
  have hpos : 0 < Real.exp 4 := Real.exp_pos 4
  rw [mul_inv_le_iff₀ hpos]
  nlinarith

/-! ## 3. Probabilistic statements -/

section Prob

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℕ} {X : Fin B → Ω → ℝ} {p : ℝ}

/-- The MC count `∑ X i`. -/
def count (X : Fin B → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, X i ω

/-- The MC estimate `p̂ = count / B`. -/
noncomputable def pHat (X : Fin B → Ω → ℝ) (ω : Ω) : ℝ := count X ω / B

theorem memLp_two_of_bin (hm : Measurable (X i)) (hbin : ∀ ω, X i ω = 0 ∨ X i ω = 1) :
    MemLp (X i) 2 μ := by
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rcases hbin ω with h | h <;> simp [h]

omit [MeasurableSpace Ω] in
theorem sq_eq_self_of_bin (hbin : ∀ ω, X i ω = 0 ∨ X i ω = 1) : X i ^ 2 = X i := by
  funext ω
  rcases hbin ω with h | h <;> simp [h]

/-- Variance of a `{0,1}` variable with mean `p` is `p(1-p)`. -/
theorem variance_bin (hm : Measurable (X i)) (hbin : ∀ ω, X i ω = 0 ∨ X i ω = 1)
    (hmean : μ[X i] = p) : variance (X i) μ = p * (1 - p) := by
  rw [variance_eq_sub (memLp_two_of_bin hm hbin), sq_eq_self_of_bin hbin, hmean]
  ring

/-- **Unbiasedness**: `E[p̂] = p`. -/
theorem integral_pHat (hB : 0 < B) (hm : ∀ i, Measurable (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hmean : ∀ i, μ[X i] = p) :
    μ[pHat X] = p := by
  have hint : ∀ i ∈ (univ : Finset (Fin B)), Integrable (X i) μ :=
    fun i _ => (memLp_two_of_bin (μ := μ) (hm i) (hbin i)).integrable one_le_two
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  unfold pHat count
  rw [integral_div, integral_finsetSum _ hint]
  simp [hmean, hB']

/-- `Var[count] = B p(1-p)`. -/
theorem variance_count (hm : ∀ i, Measurable (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hmean : ∀ i, μ[X i] = p)
    (hind : iIndepFun X μ) : variance (count X) μ = B * (p * (1 - p)) := by
  have hsum : count X = ∑ i, X i := by funext ω; simp [count]
  rw [hsum, IndepFun.variance_sum (fun i _ => memLp_two_of_bin (hm i) (hbin i))
    (fun i _ j _ hij => hind.indepFun hij)]
  simp [variance_bin (hm _) (hbin _) (hmean _)]

/-- **Variance**: `Var[p̂] = p(1-p)/B`. -/
theorem variance_pHat (hB : 0 < B) (hm : ∀ i, Measurable (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hmean : ∀ i, μ[X i] = p)
    (hind : iIndepFun X μ) : variance (pHat X) μ = p * (1 - p) / B := by
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have h : pHat X = fun ω => (B : ℝ)⁻¹ * count X ω := by
    funext ω; simp [pHat, div_eq_inv_mul]
  rw [h, variance_const_mul, variance_count hm hbin hmean hind]
  field_simp

theorem variance_pHat_le (hB : 0 < B) (hm : ∀ i, Measurable (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hmean : ∀ i, μ[X i] = p)
    (hind : iIndepFun X μ) : variance (pHat X) μ ≤ 1 / (4 * B) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [variance_pHat hB hm hbin hmean hind, div_le_div_iff₀ hB' (by positivity)]
  nlinarith [bernVar_le_quarter p]

/-- **Chebyshev**: `P(|p̂ - p| ≥ ε) ≤ p(1-p)/(B ε²)`. -/
theorem chebyshev_pHat (hB : 0 < B) (hm : ∀ i, Measurable (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hmean : ∀ i, μ[X i] = p)
    (hind : iIndepFun X μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |pHat X ω - p|} ≤ p * (1 - p) / (B * ε ^ 2) := by
  have hmeasC : Measurable (count X) := by
    unfold count; exact Finset.measurable_sum _ (fun i _ => hm i)
  have hL : MemLp (pHat X) 2 μ := by
    have : pHat X = fun ω => (B : ℝ)⁻¹ * count X ω := by
      funext ω; simp [pHat, div_eq_inv_mul]
    rw [this]
    refine MemLp.const_mul ?_ _
    have hs : count X = ∑ i, X i := by funext ω; simp [count]
    rw [hs]
    exact memLp_finsetSum' _ (fun i _ => memLp_two_of_bin (hm i) (hbin i))
  have h := meas_ge_le_variance_div_sq hL hε
  rw [integral_pHat hB hm hbin hmean, variance_pHat hB hm hbin hmean hind] at h
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hnn : 0 ≤ p * (1 - p) / B / ε ^ 2 := by
    have : 0 ≤ p * (1 - p) := by
      rw [← variance_bin (μ := μ) (hm ⟨0, hB⟩) (hbin _) (hmean _)]; exact variance_nonneg _ _
    positivity
  have := ENNReal.toReal_le_of_le_ofReal hnn h
  rw [div_div] at this
  exact this

/-- **Chebyshev, uniform in `p`**: `P(|p̂ - p| ≥ ε) ≤ 1/(4 B ε²)`. -/
theorem chebyshev_pHat_uniform (hB : 0 < B) (hm : ∀ i, Measurable (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hmean : ∀ i, μ[X i] = p)
    (hind : iIndepFun X μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |pHat X ω - p|} ≤ 1 / (4 * B * ε ^ 2) := by
  refine (chebyshev_pHat hB hm hbin hmean hind hε).trans ?_
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [bernVar_le_quarter p, sq_nonneg ε, mul_pos hB' (pow_pos hε 2)]

/-- **Error probability ≤ δ** once `B ≥ 1/(4 δ ε²)` (Chebyshev). -/
theorem chebyshev_error_le (hB : 0 < B) (hm : ∀ i, Measurable (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hmean : ∀ i, μ[X i] = p)
    (hind : iIndepFun X μ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hBδ : 1 / (4 * δ * ε ^ 2) ≤ B) :
    μ.real {ω | ε ≤ |pHat X ω - p|} ≤ δ :=
  (chebyshev_pHat_uniform hB hm hbin hmean hind hε).trans (chebyshev_sample_size hε hδ hBδ)

omit [IsProbabilityMeasure μ] in
/-- One-sided Hoeffding tail for centred `{0,1}` sums. -/
theorem hoeffding_tail (hB : 0 < B) (Y : Fin B → Ω → ℝ) (hind : iIndepFun Y μ)
    (hsub : ∀ i, HasSubgaussianMGF (Y i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | B * ε ≤ ∑ i, Y i ω} ≤ Real.exp (-2 * B * ε ^ 2) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := univ) (fun i _ => hsub i)
    (mul_nonneg hB'.le hε)
  refine h.trans (le_of_eq ?_)
  congr 1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, sub_zero, norm_one,
    NNReal.coe_ofNat]
  field_simp

/-- **Hoeffding**: `P(|p̂ - p| ≥ ε) ≤ 2 exp(-2 B ε²)`. -/
theorem hoeffding_pHat (hB : 0 < B) (hm : ∀ i, Measurable (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hmean : ∀ i, μ[X i] = p)
    (hind : iIndepFun X μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |pHat X ω - p|} ≤ 2 * Real.exp (-2 * B * ε ^ 2) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hIcc : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ae_of_all _ fun ω => by rcases hbin i ω with h | h <;> simp [h]
  have hsubU : ∀ i, HasSubgaussianMGF (fun ω => X i ω - p) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro i
    have := hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (hIcc i)
    rwa [hmean i] at this
  have hsubL : ∀ i, HasSubgaussianMGF (fun ω => -(X i ω - p)) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ :=
    fun i => (hsubU i).neg
  have hindU : iIndepFun (fun i ω => X i ω - p) μ :=
    hind.comp (fun _ x => x - p) (fun _ => measurable_id.sub_const p)
  have hindL : iIndepFun (fun i ω => -(X i ω - p)) μ :=
    hind.comp (fun _ x => -(x - p)) (fun _ => (measurable_id.sub_const p).neg)
  have hU := hoeffding_tail hB _ hindU hsubU hε
  have hLo := hoeffding_tail hB _ hindL hsubL hε
  have hsumU : ∀ ω, ∑ i, (X i ω - p) = B * (pHat X ω - p) := by
    intro ω
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pHat,
      count]
    field_simp
  have hsub : {ω | ε ≤ |pHat X ω - p|} ⊆
      {ω | (B : ℝ) * ε ≤ ∑ i, (X i ω - p)} ∪ {ω | (B : ℝ) * ε ≤ ∑ i, -(X i ω - p)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, sum_neg_distrib, hsumU]
    rcases le_abs'.1 hω with h | h
    · right; nlinarith
    · left; nlinarith
  calc μ.real {ω | ε ≤ |pHat X ω - p|}
      ≤ μ.real ({ω | (B : ℝ) * ε ≤ ∑ i, (X i ω - p)} ∪
          {ω | (B : ℝ) * ε ≤ ∑ i, -(X i ω - p)}) := measureReal_mono hsub
    _ ≤ μ.real {ω | (B : ℝ) * ε ≤ ∑ i, (X i ω - p)} +
          μ.real {ω | (B : ℝ) * ε ≤ ∑ i, -(X i ω - p)} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * B * ε ^ 2) := by linarith

/-- **Error probability ≤ δ** once `B ≥ log(2/δ)/(2 ε²)` (Hoeffding). -/
theorem hoeffding_error_le (hB : 0 < B) (hm : ∀ i, Measurable (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hmean : ∀ i, μ[X i] = p)
    (hind : iIndepFun X μ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hBδ : Real.log (2 / δ) / (2 * ε ^ 2) ≤ B) :
    μ.real {ω | ε ≤ |pHat X ω - p|} ≤ δ :=
  (hoeffding_pHat hB hm hbin hmean hind hε.le).trans (hoeffding_sample_size hε hδ hBδ)

end Prob

/-! ## 4. Non-vacuity: the i.i.d. Bernoulli(`p`) model satisfies every hypothesis -/

section Model

open unitInterval

/-- `{0,1}` indicator of a Boolean outcome (`true` = resampled statistic ≥ observed). -/
def indB (b : Bool) : ℝ := if b then 1 else 0

/-- Law of `B` i.i.d. Bernoulli(`p`) indicators on `Fin B → Bool`. -/
noncomputable def bernModel (B : ℕ) (p : I) : Measure (Fin B → Bool) :=
  Measure.pi (fun _ => bernoulliMeasure true false p)

instance (B : ℕ) (p : I) : IsProbabilityMeasure (bernModel B p) := by
  unfold bernModel; infer_instance

/-- The indicators of the model. -/
def bernX (B : ℕ) : Fin B → (Fin B → Bool) → ℝ := fun i ω => indB (ω i)

theorem bernX_measurable (B : ℕ) (i : Fin B) : Measurable (bernX B i) :=
  (measurable_of_finite indB).comp (measurable_pi_apply i)

theorem bernX_bin (B : ℕ) (i : Fin B) (ω : Fin B → Bool) :
    bernX B i ω = 0 ∨ bernX B i ω = 1 := by
  unfold bernX indB; cases ω i <;> simp

theorem integral_indB_bernoulli (p : I) :
    ∫ b, indB b ∂(bernoulliMeasure true false p) = (p : ℝ) := by
  simp only [bernoulliMeasure_def]
  simp [integral_add_measure, indB, NNReal.smul_def]

theorem bernX_mean (B : ℕ) (p : I) (i : Fin B) : (bernModel B p)[bernX B i] = (p : ℝ) := by
  unfold bernModel bernX
  rw [← integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_finite indB).aestronglyMeasurable,
    (measurePreserving_eval (fun _ : Fin B => bernoulliMeasure true false p) i).map_eq]
  exact integral_indB_bernoulli p

theorem bernX_indep (B : ℕ) (p : I) : iIndepFun (bernX B) (bernModel B p) :=
  iIndepFun_pi (X := fun _ : Fin B => indB) (fun _ => (measurable_of_finite indB).aemeasurable)

/-- **Concrete Hoeffding** in the Bernoulli model: `P(|p̂ - p| ≥ ε) ≤ 2 exp(-2 B ε²)`. -/
theorem bernModel_hoeffding (B : ℕ) (hB : 0 < B) (p : I) {ε : ℝ} (hε : 0 ≤ ε) :
    (bernModel B p).real {ω | ε ≤ |pHat (bernX B) ω - p|} ≤ 2 * Real.exp (-2 * B * ε ^ 2) :=
  hoeffding_pHat hB (bernX_measurable B) (bernX_bin B) (bernX_mean B p) (bernX_indep B p) hε

/-- **Concrete Chebyshev** in the Bernoulli model: `P(|p̂ - p| ≥ ε) ≤ 1/(4 B ε²)`. -/
theorem bernModel_chebyshev (B : ℕ) (hB : 0 < B) (p : I) {ε : ℝ} (hε : 0 < ε) :
    (bernModel B p).real {ω | ε ≤ |pHat (bernX B) ω - p|} ≤ 1 / (4 * B * ε ^ 2) :=
  chebyshev_pHat_uniform hB (bernX_measurable B) (bernX_bin B) (bernX_mean B p)
    (bernX_indep B p) hε

/-- **Concrete variance** in the Bernoulli model: `Var[p̂] = p(1-p)/B`. -/
theorem bernModel_variance (B : ℕ) (hB : 0 < B) (p : I) :
    variance (pHat (bernX B)) (bernModel B p) = p * (1 - p) / B :=
  variance_pHat hB (bernX_measurable B) (bernX_bin B) (bernX_mean B p) (bernX_indep B p)

end Model

end StatKit.MCUncertainty
