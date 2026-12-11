import Mathlib
import StatKit.EValues

/-!
# StatKit.ImportanceSampling: importance sampling, SNIS, and Kish effective sample size

Setting: a proposal `P` and target `Q` (probability measures on `S`) with `Q ≪ P`, and the
importance weight `w = dQ/dP = Q.rnDeriv P`.

* **Unbiasedness**: `∫⁻ w f dP = ∫⁻ f dQ`, the Bochner form `∫ w.toReal * f dP = ∫ f dQ`,
  and weight normalisation `∫⁻ w dP = 1`, `∫ w.toReal dP = 1`.
* **Bounded IS Hoeffding**: for `n` independent draws `X i` with law `P` and weighted payoff
  `w f ∈ [a, b]`, `P(|(1/n) ∑ w(Xᵢ) f(Xᵢ) - ∫ f dQ| ≥ ε) ≤ 2 exp(-2 n ε² / (b - a)²)`
  (Mathlib's `hasSubgaussianMGF_of_mem_Icc`, `measure_sum_ge_le_of_iIndepFun`).
* **Self-normalised IS** `snis w f = (∑ wᵢ fᵢ) / ∑ wᵢ`: scale invariance (so unnormalised
  target densities suffice) and convex-combination bounds `a ≤ snis ≤ b`.
* **Kish ESS** `kishESS w = (∑ wᵢ)² / ∑ wᵢ²`: scale invariance, `kishESS ≤ n`
  (Cauchy–Schwarz), `1 ≤ kishESS` for nonnegative weights, equality at `n` (uniform) and at
  `1` (degenerate), and exact examples `(1,1,1,1) ↦ 4`, `(4,0,0,0) ↦ 1`, `(3,1,0,0) ↦ 8/5`.

Not covered: variance of SNIS / delta-method asymptotics; heavy-tailed (unbounded) weights;
floating-point evaluation of the weights.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal

namespace StatKit.ImportanceSampling

/-! ## 1. Unbiasedness of importance sampling (Radon–Nikodym) -/

section Unbiased

variable {S : Type*} [MeasurableSpace S] {P Q : Measure S}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Importance weight `w = dQ/dP`. -/
noncomputable def isWeight (Q P : Measure S) : S → ℝ≥0∞ := Q.rnDeriv P

theorem isWeight_measurable (Q P : Measure S) : Measurable (isWeight Q P) :=
  Measure.measurable_rnDeriv Q P

/-- **IS unbiasedness (lintegral)**: `∫⁻ w f dP = ∫⁻ f dQ`. -/
theorem is_lintegral_unbiased (hQP : Q ≪ P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, isWeight Q P x * f x ∂P = ∫⁻ x, f x ∂Q :=
  lintegral_rnDeriv_mul hQP hf.aemeasurable

/-- **IS unbiasedness (Bochner)**: `∫ w.toReal * f dP = ∫ f dQ`. -/
theorem is_integral_unbiased (hQP : Q ≪ P) (f : S → ℝ) :
    ∫ x, (isWeight Q P x).toReal * f x ∂P = ∫ x, f x ∂Q :=
  integral_toReal_rnDeriv_mul hQP

/-- Integrability transfers: `w.toReal * f ∈ L¹(P) ↔ f ∈ L¹(Q)`. -/
theorem is_integrable_iff (hQP : Q ≪ P) (f : S → ℝ) :
    Integrable (fun x => (isWeight Q P x).toReal * f x) P ↔ Integrable f Q :=
  integrable_toReal_rnDeriv_mul_iff hQP

/-- Weight normalisation `∫⁻ w dP = 1`. -/
theorem isWeight_lintegral (hQP : Q ≪ P) : ∫⁻ x, isWeight Q P x ∂P = 1 := by
  rw [isWeight, Measure.lintegral_rnDeriv hQP, measure_univ]

/-- Weight normalisation `∫ w.toReal dP = 1`. -/
theorem isWeight_integral (hQP : Q ≪ P) : ∫ x, (isWeight Q P x).toReal ∂P = 1 := by
  rw [isWeight, Measure.integral_toReal_rnDeriv hQP, probReal_univ]

/-- The weight is an e-value under the proposal (bridge to `StatKit.EValues`). -/
theorem isWeight_isEValue (hQP : Q ≪ P) : StatKit.EValues.IsEValue P (isWeight Q P) :=
  StatKit.EValues.rnDeriv_isEValue P Q hQP

end Unbiased

/-! ## 2. Bounded importance-sampling Hoeffding bound -/

section Hoeffding

variable {S : Type*} [MeasurableSpace S] {P Q : Measure S}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Weighted payoff `g = w.toReal * f`. -/
noncomputable def isPayoff (Q P : Measure S) (f : S → ℝ) (x : S) : ℝ :=
  (isWeight Q P x).toReal * f x

theorem isPayoff_measurable (Q P : Measure S) {f : S → ℝ} (hf : Measurable f) :
    Measurable (isPayoff Q P f) :=
  (isWeight_measurable Q P).ennreal_toReal.mul hf

/-- The IS estimate `(1/n) ∑ w(Xᵢ) f(Xᵢ)`. -/
noncomputable def isEstimate {n : ℕ} (Q P : Measure S) (f : S → ℝ) (X : Fin n → Ω → S)
    (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, isPayoff Q P f (X i ω)

omit [IsProbabilityMeasure ν] in
/-- Each draw's weighted payoff has mean `∫ f dQ`. -/
theorem integral_isPayoff_draw (hQP : Q ≪ P) {f : S → ℝ} (hf : Measurable f)
    {X : Ω → S} (hX : Measurable X) (hlaw : ν.map X = P) :
    ∫ ω, isPayoff Q P f (X ω) ∂ν = ∫ x, f x ∂Q := by
  rw [← integral_map hX.aemeasurable, hlaw]
  · exact is_integral_unbiased hQP f
  · rw [hlaw]; exact (isPayoff_measurable Q P hf).aestronglyMeasurable

omit [IsProbabilityMeasure ν] in
/-- Generic sub-Gaussian upper tail with range `b - a`. -/
theorem tail_range {n : ℕ} (hn : 0 < n) (Y : Fin n → Ω → ℝ) (hind : iIndepFun Y ν)
    {a b : ℝ} (hab : a < b)
    (hsub : ∀ i, HasSubgaussianMGF (Y i) ((‖b - a‖₊ / 2) ^ 2) ν) {ε : ℝ} (hε : 0 ≤ ε) :
    ν.real {ω | n * ε ≤ ∑ i, Y i ω} ≤ Real.exp (-2 * n * ε ^ 2 / (b - a) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := univ)
    (fun i _ => hsub i) (mul_nonneg hn'.le hε)
  refine h.trans (le_of_eq ?_)
  congr 1
  have hba : 0 < b - a := sub_pos.mpr hab
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs,
    abs_of_pos hba, NNReal.coe_ofNat]
  field_simp

/-- **Bounded IS Hoeffding**: with independent draws `X i ∼ P` and weighted payoff in
`[a, b]`, `P(|(1/n) ∑ w(Xᵢ) f(Xᵢ) - ∫ f dQ| ≥ ε) ≤ 2 exp(-2 n ε² / (b - a)²)`. -/
theorem is_hoeffding (hQP : Q ≪ P) {f : S → ℝ} (hf : Measurable f) {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, ν.map (X i) = P)
    (hind : iIndepFun X ν) {a b : ℝ} (hab : a < b)
    (hbd : ∀ x, isPayoff Q P f x ∈ Set.Icc a b) {ε : ℝ} (hε : 0 ≤ ε) :
    ν.real {ω | ε ≤ |isEstimate Q P f X ω - ∫ x, f x ∂Q|} ≤
      2 * Real.exp (-2 * n * ε ^ 2 / (b - a) ^ 2) := by
  set m := ∫ x, f x ∂Q with hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg := isPayoff_measurable Q P hf
  have hYm : ∀ i, Measurable (fun ω => isPayoff Q P f (X i ω)) := fun i => hg.comp (hX i)
  have hmean : ∀ i, ν[fun ω => isPayoff Q P f (X i ω)] = m := fun i =>
    integral_isPayoff_draw hQP hf (hX i) (hlaw i)
  have hsubU : ∀ i, HasSubgaussianMGF (fun ω => isPayoff Q P f (X i ω) - m)
      ((‖b - a‖₊ / 2) ^ 2) ν := by
    intro i
    have := hasSubgaussianMGF_of_mem_Icc (μ := ν) (hYm i).aemeasurable (ae_of_all _ fun ω => hbd (X i ω))
    rwa [hmean i] at this
  have hsubL : ∀ i, HasSubgaussianMGF (fun ω => -(isPayoff Q P f (X i ω) - m))
      ((‖b - a‖₊ / 2) ^ 2) ν := fun i => (hsubU i).neg
  have hindU : iIndepFun (fun i ω => isPayoff Q P f (X i ω) - m) ν :=
    hind.comp (fun _ x => isPayoff Q P f x - m) (fun _ => hg.sub_const m)
  have hindL : iIndepFun (fun i ω => -(isPayoff Q P f (X i ω) - m)) ν :=
    hind.comp (fun _ x => -(isPayoff Q P f x - m)) (fun _ => (hg.sub_const m).neg)
  have hU := tail_range hn _ hindU hab hsubU hε
  have hLo := tail_range hn _ hindL hab hsubL hε
  have hsumU : ∀ ω, ∑ i, (isPayoff Q P f (X i ω) - m) = n * (isEstimate Q P f X ω - m) := by
    intro ω
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      isEstimate]
    field_simp
  have hsub : {ω | ε ≤ |isEstimate Q P f X ω - m|} ⊆
      {ω | (n : ℝ) * ε ≤ ∑ i, (isPayoff Q P f (X i ω) - m)} ∪
        {ω | (n : ℝ) * ε ≤ ∑ i, -(isPayoff Q P f (X i ω) - m)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, sum_neg_distrib, hsumU]
    rcases le_abs'.1 hω with h | h
    · right; nlinarith
    · left; nlinarith
  calc ν.real {ω | ε ≤ |isEstimate Q P f X ω - m|}
      ≤ ν.real ({ω | (n : ℝ) * ε ≤ ∑ i, (isPayoff Q P f (X i ω) - m)} ∪
          {ω | (n : ℝ) * ε ≤ ∑ i, -(isPayoff Q P f (X i ω) - m)}) := measureReal_mono hsub
    _ ≤ ν.real {ω | (n : ℝ) * ε ≤ ∑ i, (isPayoff Q P f (X i ω) - m)} +
          ν.real {ω | (n : ℝ) * ε ≤ ∑ i, -(isPayoff Q P f (X i ω) - m)} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * n * ε ^ 2 / (b - a) ^ 2) := by linarith

end Hoeffding

/-! ## 3. Self-normalised IS and Kish effective sample size -/

section SNIS

variable {n : ℕ}

/-- Self-normalised IS estimate `(∑ wᵢ fᵢ) / ∑ wᵢ`. -/
noncomputable def snis (w f : Fin n → ℝ) : ℝ := (∑ i, w i * f i) / ∑ i, w i

/-- **SNIS scale invariance**: unnormalised weights give the same estimate. -/
theorem snis_smul (w f : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    snis (fun i => c * w i) f = snis w f := by
  unfold snis
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

/-- **SNIS convex-combination bounds**: `a ≤ snis w f ≤ b` for nonnegative weights. -/
theorem snis_mem_Icc (w f : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i) {a b : ℝ}
    (hf : ∀ i, a ≤ f i ∧ f i ≤ b) : a ≤ snis w f ∧ snis w f ≤ b := by
  unfold snis
  constructor
  · rw [le_div_iff₀ hW, Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_comm a]; exact mul_le_mul_of_nonneg_left (hf i).1 (hw i)
  · rw [div_le_iff₀ hW, Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_comm b]; exact mul_le_mul_of_nonneg_left (hf i).2 (hw i)

/-- SNIS of a constant payoff is that constant. -/
theorem snis_const (w : Fin n → ℝ) (hW : ∑ i, w i ≠ 0) (c : ℝ) :
    snis w (fun _ => c) = c := by
  unfold snis
  rw [← Finset.sum_mul]
  field_simp

/-- Kish effective sample size `(∑ wᵢ)² / ∑ wᵢ²`. -/
noncomputable def kishESS (w : Fin n → ℝ) : ℝ := (∑ i, w i) ^ 2 / ∑ i, w i ^ 2

/-- **ESS scale invariance**. -/
theorem kishESS_smul (w : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    kishESS (fun i => c * w i) = kishESS w := by
  unfold kishESS
  simp only [mul_pow, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- **ESS ≤ n** (Cauchy–Schwarz). -/
theorem kishESS_le_card (w : Fin n → ℝ) (hw2 : 0 < ∑ i, w i ^ 2) : kishESS w ≤ n := by
  unfold kishESS
  rw [div_le_iff₀ hw2]
  simpa [card_univ, Fintype.card_fin] using sq_sum_le_card_mul_sum_sq (s := univ) (f := w)

/-- **1 ≤ ESS** for nonnegative weights. -/
theorem one_le_kishESS (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hw2 : 0 < ∑ i, w i ^ 2) :
    1 ≤ kishESS w := by
  unfold kishESS
  rw [le_div_iff₀ hw2, one_mul]
  have h : ∑ i, w i ^ 2 ≤ ∑ i, w i * ∑ j, w j :=
    sum_le_sum fun i _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (fun j _ => hw j) (mem_univ i)) (hw i)
  rw [← Finset.sum_mul, ← sq] at h
  exact h

/-- **ESS = n** for uniform weights. -/
theorem kishESS_const {c : ℝ} (hc : c ≠ 0) : kishESS (fun _ : Fin n => c) = n := by
  unfold kishESS
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp

/-- **ESS = 1** for degenerate weights (a single nonzero entry). -/
theorem kishESS_single (j : Fin n) {c : ℝ} (hc : c ≠ 0) :
    kishESS (fun i => if i = j then c else 0) = 1 := by
  unfold kishESS
  have h2 : ∀ i : Fin n, (if i = j then c else 0) ^ 2 = if i = j then c ^ 2 else 0 := by
    intro i; split_ifs <;> simp
  simp only [h2, sum_ite_eq', mem_univ, ↓reduceIte]
  exact div_self (pow_ne_zero 2 hc)

/-- ESS lies in `[1, n]` for nonnegative, not-all-zero weights. -/
theorem kishESS_mem_Icc (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hw2 : 0 < ∑ i, w i ^ 2) :
    kishESS w ∈ Set.Icc (1 : ℝ) n :=
  ⟨one_le_kishESS w hw hw2, kishESS_le_card w hw2⟩

/-! ### Concrete examples (`n = 4`) -/

theorem example_ess_uniform : kishESS (![1, 1, 1, 1] : Fin 4 → ℝ) = 4 := by
  simp [kishESS, Fin.sum_univ_four]; norm_num

theorem example_ess_degenerate : kishESS (![4, 0, 0, 0] : Fin 4 → ℝ) = 1 := by
  simp [kishESS, Fin.sum_univ_four]

theorem example_ess_three_one : kishESS (![3, 1, 0, 0] : Fin 4 → ℝ) = 8 / 5 := by
  simp [kishESS, Fin.sum_univ_four]; norm_num

theorem example_snis : snis (![3, 1, 0, 0] : Fin 4 → ℝ) ![2, 6, 100, -100] = 3 := by
  simp [snis, Fin.sum_univ_four]; norm_num

/-- Doubling all weights leaves the ESS unchanged (`8/5`). -/
theorem example_ess_scaled : kishESS (fun i => 2 * (![3, 1, 0, 0] : Fin 4 → ℝ) i) = 8 / 5 := by
  rw [kishESS_smul _ two_ne_zero, example_ess_three_one]

end SNIS

end StatKit.ImportanceSampling
