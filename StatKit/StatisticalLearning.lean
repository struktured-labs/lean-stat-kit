import Mathlib

/-!
# StatKit.StatisticalLearning: exact finite statistical learning theory, fully verified

Finite learning problems on a finite sample space Ω with an i.i.d. sample S : Fin n → Ω:

* population and empirical risk, exact unbiasedness of the empirical risk, the ERM excess-risk
  decomposition and the uniform-deviation (2 ε) excess-risk bound;
* exact realizable PAC bounds for finite classes (exact zero-training-error probability
  (1 - R(h)) ^ n, the exp (-n ε) bound, the union bound and the log (|H| / δ) / ε sample size);
* agnostic finite-class uniform convergence via Hoeffding's lemma (constant t ^ 2 / 8, taken
  from Mathlib's sub-Gaussian theory on a finite measure) and the two-sided
  2 exp (-2 n ε ^ 2) / 2 |H| exp (-2 n ε ^ 2) tails;
* exact empirical Rademacher complexity: nonnegativity, singletons, monotonicity, shift
  invariance, |c|-homogeneity, Minkowski subadditivity, and the exact ghost-sample
  symmetrization inequality E sup (R - R_S) ≤ 2 E Rad;
* the exact Rademacher MGF (product of cosh) and Massart's finite lemma;
* the Sauer-Shelah lemma and its polynomial (n + 1) ^ d corollary;
* concrete numerical examples.
-/

namespace StatKit.StatisticalLearning

open Finset
open scoped Pointwise

noncomputable section

set_option linter.unusedSectionVars false

/-! ## 1. Risks, product measures and ERM -/

/-- A probability vector on a finite type. -/
def IsProbDist {S : Type*} [Fintype S] (P : S → ℝ) : Prop := (∀ s, 0 ≤ P s) ∧ (∑ s, P s = 1)

variable {Ω α : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The i.i.d. product probability of a sample. -/
def prodProb (P : Ω → ℝ) {n : ℕ} (S : Fin n → Ω) : ℝ := ∏ i : Fin n, P (S i)

/-- Population risk of hypothesis h. -/
def popRisk (L : α → Ω → ℝ) (P : Ω → ℝ) (h : α) : ℝ := ∑ x : Ω, P x * L h x

/-- Empirical risk of hypothesis h on the sample S. -/
def empRisk (L : α → Ω → ℝ) {n : ℕ} (S : Fin n → Ω) (h : α) : ℝ :=
  (∑ i : Fin n, L h (S i)) / (n : ℝ)

variable {P : Ω → ℝ} {n : ℕ}

theorem prodProb_nonneg (hP : IsProbDist P) (S : Fin n → Ω) : 0 ≤ prodProb P S :=
  Finset.prod_nonneg (fun i _ => hP.1 (S i))

theorem sum_prod_eq_prod_sum (g : Fin n → Ω → ℝ) :
    ∑ S : Fin n → Ω, ∏ i, g i (S i) = ∏ i, ∑ x, g i x :=
  (Fintype.prod_sum g).symm

theorem sum_prodProb_mul_prod (P : Ω → ℝ) (g : Fin n → Ω → ℝ) :
    ∑ S : Fin n → Ω, prodProb P S * ∏ i, g i (S i) = ∏ i, ∑ x, P x * g i x := by
  rw [← sum_prod_eq_prod_sum (fun i x => P x * g i x)]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [prodProb, ← Finset.prod_mul_distrib]

theorem prodProb_sum (hP : IsProbDist P) : ∑ S : Fin n → Ω, prodProb P S = 1 := by
  have h := sum_prodProb_mul_prod (n := n) P (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one, hP.2] at h
  exact h

theorem sum_prodProb_mul_coord (hP : IsProbDist P) (j : Fin n) (f : Ω → ℝ) :
    ∑ S : Fin n → Ω, prodProb P S * f (S j) = ∑ x, P x * f x := by
  have h := sum_prodProb_mul_prod P (fun i x => if i = j then f x else 1)
  have h2 : (∏ i, ∑ x, P x * (if i = j then f x else (1 : ℝ))) = ∑ x, P x * f x := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [hij, hP.2]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [h2] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  congr 1
  simp

theorem sum_prodProb_mul_sum (hP : IsProbDist P) (f : Ω → ℝ) :
    ∑ S : Fin n → Ω, prodProb P S * ∑ i, f (S i) = n * ∑ x, P x * f x := by
  calc ∑ S : Fin n → Ω, prodProb P S * ∑ i, f (S i)
      = ∑ i : Fin n, ∑ S : Fin n → Ω, prodProb P S * f (S i) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun S _ => Finset.mul_sum _ _ _)
    _ = ∑ _i : Fin n, ∑ x, P x * f x :=
        Finset.sum_congr rfl (fun i _ => sum_prodProb_mul_coord hP i f)
    _ = n * ∑ x, P x * f x := by simp

/-- Exact unbiasedness of the empirical risk. -/
theorem empRisk_unbiased (hP : IsProbDist P) (L : α → Ω → ℝ) (h : α) (hn : 0 < n) :
    ∑ S : Fin n → Ω, prodProb P S * empRisk L S h = popRisk L P h := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have key := sum_prodProb_mul_sum (n := n) hP (L h)
  unfold empRisk popRisk
  simp_rw [mul_div_assoc']
  rw [← Finset.sum_div, key]
  field_simp

/-- ERM excess-risk decomposition. -/
theorem erm_excess_risk_le_sum (L : α → Ω → ℝ) (P : Ω → ℝ) (S : Fin n → Ω) {h_hat h_star : α}
    (herm : empRisk L S h_hat ≤ empRisk L S h_star) :
    popRisk L P h_hat - popRisk L P h_star ≤
      (popRisk L P h_hat - empRisk L S h_hat) + (empRisk L S h_star - popRisk L P h_star) := by
  linarith

/-- Uniform deviation ε gives excess risk at most 2 ε. -/
theorem erm_excess_risk_le_two_eps (L : α → Ω → ℝ) (P : Ω → ℝ) (S : Fin n → Ω) (H : Finset α)
    {h_hat h_star : α} (hh : h_hat ∈ H) (hs : h_star ∈ H) {ε : ℝ}
    (herm : empRisk L S h_hat ≤ empRisk L S h_star)
    (hunif : ∀ h ∈ H, |popRisk L P h - empRisk L S h| ≤ ε) :
    popRisk L P h_hat - popRisk L P h_star ≤ 2 * ε := by
  have h1 := abs_le.mp (hunif h_hat hh)
  have h2 := abs_le.mp (hunif h_star hs)
  linarith [h1.1, h1.2, h2.1, h2.2]

theorem popRisk_nonneg (hP : IsProbDist P) {L : α → Ω → ℝ} {h : α} (hL : ∀ x, 0 ≤ L h x) :
    0 ≤ popRisk L P h :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hP.1 x) (hL x))

theorem popRisk_le_one (hP : IsProbDist P) {L : α → Ω → ℝ} {h : α} (hL : ∀ x, L h x ≤ 1) :
    popRisk L P h ≤ 1 := by
  calc popRisk L P h ≤ ∑ x, P x * 1 :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hL x) (hP.1 x))
    _ = 1 := by simp [hP.2]

theorem empRisk_nonneg {L : α → Ω → ℝ} {h : α} (hL : ∀ x, 0 ≤ L h x) (S : Fin n → Ω) :
    0 ≤ empRisk L S h :=
  div_nonneg (Finset.sum_nonneg (fun i _ => hL (S i))) (Nat.cast_nonneg n)

/-! ## 2. Finite-class PAC bounds -/

theorem zero_one_bounds {L : α → Ω → ℝ} {h : α} (h01 : ∀ x, L h x = 0 ∨ L h x = 1) (x : Ω) :
    0 ≤ L h x ∧ L h x ≤ 1 := by
  rcases h01 x with hx | hx <;> rw [hx] <;> norm_num

/-- Exact probability of zero training error for a single 0-1 hypothesis. -/
theorem pac_realizable_single (hP : IsProbDist P) (L : α → Ω → ℝ) (h : α)
    (h01 : ∀ x, L h x = 0 ∨ L h x = 1) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin n → Ω => ∀ i, L h (S i) = 0), prodProb P S
      = (1 - popRisk L P h) ^ n := by
  have hind : ∀ x, (if L h x = 0 then (1 : ℝ) else 0) = 1 - L h x := by
    intro x; rcases h01 x with hx | hx <;> simp [hx]
  rw [Finset.sum_filter]
  have e1 : ∀ S : Fin n → Ω, (if ∀ i, L h (S i) = 0 then prodProb P S else 0)
      = prodProb P S * ∏ i, (if L h (S i) = 0 then (1 : ℝ) else 0) := by
    intro S; rw [Finset.prod_boole]; simp
  rw [Finset.sum_congr rfl (fun S _ => e1 S)]
  rw [sum_prodProb_mul_prod P (fun _ x => if L h x = 0 then (1 : ℝ) else 0), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  simp only [hind, mul_sub, mul_one, Finset.sum_sub_distrib, hP.2, popRisk]

theorem one_sub_pow_le_exp {ε : ℝ} (hε1 : ε ≤ 1) (n : ℕ) :
    (1 - ε) ^ n ≤ Real.exp (-(n : ℝ) * ε) := by
  have h1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  calc (1 - ε) ^ n ≤ Real.exp (-ε) ^ n := pow_le_pow_left₀ (by linarith) h1 n
    _ = Real.exp (-(n : ℝ) * ε) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- (1 - R(h)) ^ n ≤ (1 - ε) ^ n ≤ exp (-n ε) for an ε-bad hypothesis. -/
theorem pac_realizable_pow_le (hP : IsProbDist P) {L : α → Ω → ℝ} {h : α}
    (h01 : ∀ x, L h x = 0 ∨ L h x = 1) {ε : ℝ} (_hε0 : 0 ≤ ε) (hε : ε ≤ popRisk L P h) (n : ℕ) :
    (1 - popRisk L P h) ^ n ≤ (1 - ε) ^ n ∧ (1 - ε) ^ n ≤ Real.exp (-(n : ℝ) * ε) := by
  have hle := popRisk_le_one hP (fun x => (zero_one_bounds h01 x).2)
  exact ⟨pow_le_pow_left₀ (by linarith) (by linarith) n, one_sub_pow_le_exp (by linarith) n⟩

theorem pac_realizable_single_le (hP : IsProbDist P) (L : α → Ω → ℝ) (h : α)
    (h01 : ∀ x, L h x = 0 ∨ L h x = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ popRisk L P h) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin n → Ω => ∀ i, L h (S i) = 0), prodProb P S
      ≤ Real.exp (-(n : ℝ) * ε) := by
  rw [pac_realizable_single hP L h h01]
  have := pac_realizable_pow_le hP h01 hε0 hε n
  linarith [this.1, this.2]

/-- Union bound over a finite index set (as a sum over filtered events). -/
theorem sum_filter_le_sum_sum {β γ : Type*} [Fintype γ] (w : γ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (H : Finset β) (p : γ → Prop) [DecidablePred p] (Q : β → γ → Prop)
    [∀ b, DecidablePred (Q b)] (hpq : ∀ s, p s → ∃ b ∈ H, Q b s) :
    ∑ s ∈ Finset.univ.filter p, w s ≤ ∑ b ∈ H, ∑ s ∈ Finset.univ.filter (Q b), w s := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun s _ => ?_)
  have hnn : ∀ b' ∈ H, 0 ≤ (if Q b' s then w s else 0) := fun b' _ => by
    split_ifs
    · exact hw s
    · exact le_refl 0
  by_cases hs : p s
  · obtain ⟨b, hb, hq⟩ := hpq s hs
    simp only [hs, ↓reduceIte]
    calc w s = (if Q b s then w s else 0) := by simp only [hq, ↓reduceIte]
      _ ≤ ∑ b' ∈ H, (if Q b' s then w s else 0) := Finset.single_le_sum hnn hb
  · simp only [hs, ↓reduceIte]
    exact Finset.sum_nonneg hnn

/-- Two-event union bound. -/
theorem sum_filter_le_add {γ : Type*} [Fintype γ] (w : γ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (p q r : γ → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hpqr : ∀ s, p s → q s ∨ r s) :
    ∑ s ∈ Finset.univ.filter p, w s
      ≤ ∑ s ∈ Finset.univ.filter q, w s + ∑ s ∈ Finset.univ.filter r, w s := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun s _ => ?_)
  have := hpqr s
  have hws := hw s
  split_ifs with h1 h2 h3 h3 <;> first | linarith | (exfalso; tauto)

/-- Realizable PAC union bound over a finite class. -/
theorem pac_realizable_union_bound (hP : IsProbDist P) (L : α → Ω → ℝ) (H : Finset α)
    (h01 : ∀ h ∈ H, ∀ x, L h x = 0 ∨ L h x = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ S ∈ Finset.univ.filter
        (fun S : Fin n → Ω => ∃ h ∈ H, popRisk L P h ≥ ε ∧ ∀ i, L h (S i) = 0), prodProb P S
      ≤ (H.card : ℝ) * Real.exp (-(n : ℝ) * ε) := by
  refine (sum_filter_le_sum_sum (prodProb P) (prodProb_nonneg hP) H _
    (fun h (S : Fin n → Ω) => popRisk L P h ≥ ε ∧ ∀ i, L h (S i) = 0) (fun S hS => hS)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun h hh => ?_)
  by_cases hge : popRisk L P h ≥ ε
  · have hfilt : Finset.univ.filter
          (fun S : Fin n → Ω => popRisk L P h ≥ ε ∧ ∀ i, L h (S i) = 0)
        = Finset.univ.filter (fun S : Fin n → Ω => ∀ i, L h (S i) = 0) := by
      ext S; simp [hge]
    rw [hfilt]
    exact pac_realizable_single_le hP L h (h01 h hh) hε hge
  · have hfilt : Finset.univ.filter
          (fun S : Fin n → Ω => popRisk L P h ≥ ε ∧ ∀ i, L h (S i) = 0) = ∅ := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro h'; exact absurd h' hge
    rw [hfilt, Finset.sum_empty]; exact (Real.exp_pos _).le

/-- Sample complexity of the realizable finite-class PAC bound. -/
theorem pac_realizable_sample_complexity (H : Finset α) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hk : 0 < H.card) (hn : Real.log ((H.card : ℝ) / δ) / ε ≤ (n : ℝ)) :
    (H.card : ℝ) * Real.exp (-(n : ℝ) * ε) ≤ δ := by
  have hk' : (0 : ℝ) < H.card := Nat.cast_pos.mpr hk
  have h1 : Real.log ((H.card : ℝ) / δ) ≤ n * ε := by
    rw [div_le_iff₀ hε] at hn; linarith
  have h2 : (H.card : ℝ) / δ ≤ Real.exp (n * ε) := by
    rw [← Real.log_le_iff_le_exp (div_pos hk' hδ)]; exact h1
  have h3 : (H.card : ℝ) ≤ δ * Real.exp (n * ε) := by
    rw [div_le_iff₀ hδ] at h2; linarith
  have h4 : Real.exp (-(n : ℝ) * ε) * Real.exp (n * ε) = 1 := by
    rw [← Real.exp_add]; simp
  calc (H.card : ℝ) * Real.exp (-(n : ℝ) * ε)
      ≤ δ * Real.exp (n * ε) * Real.exp (-(n : ℝ) * ε) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = δ := by rw [mul_assoc, mul_comm (Real.exp ((n : ℝ) * ε)), h4, mul_one]

/-! ### Agnostic case: Hoeffding's lemma and uniform convergence -/

/-- Hoeffding's lemma on a finite distribution (constant t ^ 2 / 8). -/
theorem hoeffding_mgf_finite (hP : IsProbDist P) (X : Ω → ℝ) (hX : ∀ x, 0 ≤ X x ∧ X x ≤ 1)
    (t : ℝ) :
    ∑ x, P x * Real.exp (t * (X x - ∑ y, P y * X y)) ≤ Real.exp (t ^ 2 / 8) := by
  let _ : MeasurableSpace Ω := ⊤
  let μ : MeasureTheory.Measure Ω := ∑ x, ENNReal.ofReal (P x) • MeasureTheory.Measure.dirac x
  have hint : ∀ f : Ω → ℝ, ∫ ω, f ω ∂μ = ∑ x, P x * f x := by
    intro f
    show ∫ ω, f ω ∂(∑ x, ENNReal.ofReal (P x) • MeasureTheory.Measure.dirac x) = _
    rw [MeasureTheory.integral_finsetSum_measure]
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
        ENNReal.toReal_ofReal (hP.1 x), smul_eq_mul]
    · intro x _
      exact (MeasureTheory.Integrable.of_finite (μ := MeasureTheory.Measure.dirac x)).smul_measure
        ENNReal.ofReal_ne_top
  have : MeasureTheory.IsProbabilityMeasure μ := by
    constructor
    simp only [μ, MeasureTheory.Measure.coe_finsetSum, Finset.sum_apply,
      MeasureTheory.Measure.smul_apply, MeasureTheory.measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hP.1 x), hP.2, ENNReal.ofReal_one]
  have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X) (a := 0) (b := 1)
    measurable_from_top.aemeasurable (Filter.Eventually.of_forall (fun x => ⟨(hX x).1, (hX x).2⟩))
  have hm := hsub.mgf_le t
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by
    simp only [sub_zero, nnnorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    norm_num
  rw [hc, ProbabilityTheory.mgf] at hm
  simp only [hint] at hm
  calc ∑ x, P x * Real.exp (t * (X x - ∑ y, P y * X y)) ≤ Real.exp (1 / 4 * t ^ 2 / 2) := hm
    _ = Real.exp (t ^ 2 / 8) := by congr 1; ring

/-- Chernoff bound on the product space. -/
theorem chernoff_prod (hP : IsProbDist P) (Y : Ω → ℝ) (a t : ℝ) (ht : 0 ≤ t) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin n → Ω => a ≤ ∑ i, Y (S i)), prodProb P S
      ≤ Real.exp (-t * a) * (∑ x, P x * Real.exp (t * Y x)) ^ n := by
  calc ∑ S ∈ Finset.univ.filter (fun S : Fin n → Ω => a ≤ ∑ i, Y (S i)), prodProb P S
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Fin n → Ω => a ≤ ∑ i, Y (S i)),
          prodProb P S * Real.exp (t * (∑ i, Y (S i) - a)) := by
        refine Finset.sum_le_sum (fun S hS => ?_)
        have hS' : a ≤ ∑ i, Y (S i) := (Finset.mem_filter.mp hS).2
        have h1 : 1 ≤ Real.exp (t * (∑ i, Y (S i) - a)) :=
          Real.one_le_exp (mul_nonneg ht (by linarith))
        nlinarith [prodProb_nonneg hP S]
    _ ≤ ∑ S : Fin n → Ω, prodProb P S * Real.exp (t * (∑ i, Y (S i) - a)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun S _ _ => mul_nonneg (prodProb_nonneg hP S) (Real.exp_pos _).le)
    _ = Real.exp (-t * a) * ∑ S : Fin n → Ω, prodProb P S * ∏ i, Real.exp (t * Y (S i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        have e : t * (∑ i, Y (S i) - a) = -t * a + ∑ i, t * Y (S i) := by
          rw [← Finset.mul_sum]; ring
        rw [e, Real.exp_add, Real.exp_sum]; ring
    _ = Real.exp (-t * a) * (∑ x, P x * Real.exp (t * Y x)) ^ n := by
        rw [sum_prodProb_mul_prod P (fun _ x => Real.exp (t * Y x)), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]

/-- Hoeffding upper tail for the sample mean of a [0, 1]-valued variable. -/
theorem hoeffding_upper (hP : IsProbDist P) (X : Ω → ℝ) (hX : ∀ x, 0 ≤ X x ∧ X x ≤ 1)
    (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ S ∈ Finset.univ.filter
        (fun S : Fin n → Ω => ε ≤ (∑ i, X (S i)) / n - ∑ x, P x * X x), prodProb P S
      ≤ Real.exp (-2 * n * ε ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfilt : Finset.univ.filter
        (fun S : Fin n → Ω => ε ≤ (∑ i, X (S i)) / n - ∑ x, P x * X x)
      = Finset.univ.filter
        (fun S : Fin n → Ω => n * ε ≤ ∑ i, (X (S i) - ∑ x, P x * X x)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      le_sub_iff_add_le, le_div_iff₀ hn']
    constructor <;> intro h <;> linarith
  rw [hfilt]
  refine (chernoff_prod hP (fun x => X x - ∑ x, P x * X x) (n * ε) (4 * ε) (by linarith)).trans ?_
  have hmgf := hoeffding_mgf_finite hP X hX (4 * ε)
  have hpow : (∑ x, P x * Real.exp (4 * ε * (X x - ∑ y, P y * X y))) ^ n
      ≤ Real.exp ((4 * ε) ^ 2 / 8) ^ n :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun x _ => mul_nonneg (hP.1 x) (Real.exp_pos _).le))
      hmgf n
  calc Real.exp (-(4 * ε) * (n * ε)) * (∑ x, P x * Real.exp (4 * ε * (X x - ∑ y, P y * X y))) ^ n
      ≤ Real.exp (-(4 * ε) * (n * ε)) * Real.exp ((4 * ε) ^ 2 / 8) ^ n :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (-2 * n * ε ^ 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- Hoeffding upper tail in risk form. -/
theorem hoeffding_risk_upper (hP : IsProbDist P) (L : α → Ω → ℝ) (h : α)
    (hL : ∀ x, 0 ≤ L h x ∧ L h x ≤ 1) (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin n → Ω => ε ≤ empRisk L S h - popRisk L P h), prodProb P S
      ≤ Real.exp (-2 * n * ε ^ 2) :=
  hoeffding_upper hP (L h) hL hn hε

/-- Hoeffding lower tail in risk form (apply the upper tail to 1 - L). -/
theorem hoeffding_risk_lower (hP : IsProbDist P) (L : α → Ω → ℝ) (h : α)
    (hL : ∀ x, 0 ≤ L h x ∧ L h x ≤ 1) (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin n → Ω => ε ≤ popRisk L P h - empRisk L S h), prodProb P S
      ≤ Real.exp (-2 * n * ε ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have key := hoeffding_upper hP (fun x => 1 - L h x)
    (fun x => ⟨by linarith [(hL x).2], by linarith [(hL x).1]⟩) hn hε
  have hfilt : Finset.univ.filter (fun S : Fin n → Ω => ε ≤ popRisk L P h - empRisk L S h)
      = Finset.univ.filter (fun S : Fin n → Ω =>
          ε ≤ (∑ i, (1 - L h (S i))) / n - ∑ x, P x * (1 - L h x)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have e : (∑ i, (1 - L h (S i))) / n - ∑ x, P x * (1 - L h x)
        = popRisk L P h - empRisk L S h := by
      simp only [Finset.sum_sub_distrib, mul_sub, mul_one, hP.2, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, popRisk, empRisk]
      field_simp
      ring
    rw [e]
  rw [hfilt]; exact key

/-- Two-sided Hoeffding tail for one hypothesis. -/
theorem hoeffding_risk_two_sided (hP : IsProbDist P) (L : α → Ω → ℝ) (h : α)
    (hL : ∀ x, 0 ≤ L h x ∧ L h x ≤ 1) (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin n → Ω => ε ≤ |popRisk L P h - empRisk L S h|),
        prodProb P S ≤ 2 * Real.exp (-2 * n * ε ^ 2) := by
  refine (sum_filter_le_add (prodProb P) (prodProb_nonneg hP) _
    (fun S : Fin n → Ω => ε ≤ empRisk L S h - popRisk L P h)
    (fun S : Fin n → Ω => ε ≤ popRisk L P h - empRisk L S h) (fun S hS => ?_)).trans ?_
  · rcases le_abs.mp hS with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (by linarith)
  · linarith [hoeffding_risk_upper hP L h hL hn hε, hoeffding_risk_lower hP L h hL hn hε]

/-- Agnostic finite-class uniform convergence. -/
theorem pac_agnostic_uniform_bound (hP : IsProbDist P) (L : α → Ω → ℝ) (H : Finset α)
    (hL : ∀ h ∈ H, ∀ x, 0 ≤ L h x ∧ L h x ≤ 1) (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ S ∈ Finset.univ.filter
        (fun S : Fin n → Ω => ∃ h ∈ H, ε ≤ |popRisk L P h - empRisk L S h|), prodProb P S
      ≤ 2 * (H.card : ℝ) * Real.exp (-2 * n * ε ^ 2) := by
  refine (sum_filter_le_sum_sum (prodProb P) (prodProb_nonneg hP) H _
    (fun h (S : Fin n → Ω) => ε ≤ |popRisk L P h - empRisk L S h|) (fun S hS => hS)).trans ?_
  calc ∑ h ∈ H, ∑ S ∈ Finset.univ.filter
          (fun S : Fin n → Ω => ε ≤ |popRisk L P h - empRisk L S h|), prodProb P S
      ≤ ∑ _h ∈ H, 2 * Real.exp (-2 * n * ε ^ 2) :=
        Finset.sum_le_sum (fun h hh => hoeffding_risk_two_sided hP L h (hL h hh) hn hε)
    _ = 2 * (H.card : ℝ) * Real.exp (-2 * n * ε ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- On the good event (all deviations below ε), ERM has excess risk at most 2 ε; the bad event
has probability at most 2 |H| exp (-2 n ε ^ 2) by pac_agnostic_uniform_bound. -/
theorem pac_agnostic_erm_good_event (L : α → Ω → ℝ) (P : Ω → ℝ) (S : Fin n → Ω) (H : Finset α)
    {h_hat h_star : α} (hh : h_hat ∈ H) (hs : h_star ∈ H) {ε : ℝ}
    (herm : empRisk L S h_hat ≤ empRisk L S h_star)
    (hgood : ¬ ∃ h ∈ H, ε ≤ |popRisk L P h - empRisk L S h|) :
    popRisk L P h_hat - popRisk L P h_star ≤ 2 * ε :=
  erm_excess_risk_le_two_eps L P S H hh hs herm (fun h hH => by
    by_contra hc
    exact hgood ⟨h, hH, (lt_of_not_ge hc).le⟩)

/-! ## 3. Empirical Rademacher complexity and symmetrization -/

/-- Rademacher sign: true ↦ 1, false ↦ -1. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

/-- Exact empirical Rademacher complexity of a finite nonempty set of vectors. -/
def empRademacher (A : Finset (Fin n → ℝ)) (hA : A.Nonempty) : ℝ :=
  (∑ σ : Fin n → Bool, A.sup' hA (fun a => (∑ i : Fin n, rademacherSign (σ i) * a i) / (n : ℝ)))
    / (2 : ℝ) ^ n

/-- Normalized Rademacher correlation. -/
def corr (σ : Fin n → Bool) (a : Fin n → ℝ) : ℝ := (∑ i : Fin n, rademacherSign (σ i) * a i) / (n : ℝ)

theorem empRademacher_eq (A : Finset (Fin n → ℝ)) (hA : A.Nonempty) :
    empRademacher A hA = (∑ σ : Fin n → Bool, A.sup' hA (corr σ)) / (2 : ℝ) ^ n := rfl

/-- Flip every sign. -/
def flipSigns (σ : Fin n → Bool) : Fin n → Bool := fun i => !σ i

theorem flipSigns_flipSigns (σ : Fin n → Bool) : flipSigns (flipSigns σ) = σ := by
  funext i; simp [flipSigns]

/-- Sign flipping as an involutive equivalence. -/
def flipEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  ⟨flipSigns, flipSigns, flipSigns_flipSigns, flipSigns_flipSigns⟩

theorem rademacherSign_not (b : Bool) : rademacherSign (!b) = -rademacherSign b := by
  cases b <;> simp [rademacherSign]

theorem rademacherSign_sq (b : Bool) : rademacherSign b ^ 2 = 1 := by
  cases b <;> simp [rademacherSign]

theorem abs_rademacherSign (b : Bool) : |rademacherSign b| = 1 := by
  cases b <;> simp [rademacherSign]

theorem corr_flip (σ : Fin n → Bool) (a : Fin n → ℝ) : corr (flipSigns σ) a = -corr σ a := by
  simp only [corr, flipSigns, rademacherSign_not, neg_mul, Finset.sum_neg_distrib, neg_div]

theorem sum_corr_eq_zero (a : Fin n → ℝ) : ∑ σ : Fin n → Bool, corr σ a = 0 := by
  have h : ∑ σ : Fin n → Bool, corr (flipSigns σ) a = ∑ σ, corr σ a :=
    Equiv.sum_comp (flipEquiv n) (fun σ => corr σ a)
  simp only [corr_flip, Finset.sum_neg_distrib] at h
  linarith

theorem sum_finsup_flip (A : Finset (Fin n → ℝ)) (hA : A.Nonempty) :
    ∑ σ : Fin n → Bool, A.sup' hA (corr (flipSigns σ)) = ∑ σ, A.sup' hA (corr σ) :=
  Equiv.sum_comp (flipEquiv n) (fun σ => A.sup' hA (corr σ))

theorem corr_add (σ : Fin n → Bool) (a b : Fin n → ℝ) : corr σ (a + b) = corr σ a + corr σ b := by
  simp only [corr, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

theorem corr_smul (σ : Fin n → Bool) (c : ℝ) (a : Fin n → ℝ) :
    corr σ (fun i => c * a i) = c * corr σ a := by
  unfold corr
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem corr_zero (σ : Fin n → Bool) : corr σ 0 = 0 := by simp [corr]

theorem card_signs : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := by simp

theorem finsup_add_const {β : Type*} (s : Finset β) (hs : s.Nonempty) (f : β → ℝ) (c : ℝ) :
    s.sup' hs (fun b => f b + c) = s.sup' hs f + c := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun b hb => by have := Finset.le_sup' f hb; linarith)
  · obtain ⟨b, hb, hmax⟩ := Finset.exists_mem_eq_sup' hs f
    rw [hmax]; exact Finset.le_sup' (fun b => f b + c) hb

theorem finsup_const_mul {β : Type*} (s : Finset β) (hs : s.Nonempty) (f : β → ℝ) {c : ℝ}
    (hc : 0 ≤ c) : s.sup' hs (fun b => c * f b) = c * s.sup' hs f := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun b hb => mul_le_mul_of_nonneg_left (Finset.le_sup' f hb) hc)
  · obtain ⟨b, hb, hmax⟩ := Finset.exists_mem_eq_sup' hs f
    rw [hmax]; exact Finset.le_sup' (fun b => c * f b) hb

theorem finsup_add_le {β : Type*} (s : Finset β) (hs : s.Nonempty) (f g : β → ℝ) :
    s.sup' hs (fun b => f b + g b) ≤ s.sup' hs f + s.sup' hs g :=
  Finset.sup'_le _ _ (fun _ hb => add_le_add (Finset.le_sup' f hb) (Finset.le_sup' g hb))

theorem finsup_sum_le {β ι : Type*} [Fintype ι] (s : Finset β) (hs : s.Nonempty) (w : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (g : β → ι → ℝ) :
    s.sup' hs (fun b => ∑ j, w j * g b j) ≤ ∑ j, w j * s.sup' hs (fun b => g b j) :=
  Finset.sup'_le _ _ (fun _ hb => Finset.sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_left (Finset.le_sup' (fun b => g b j) hb) (hw j)))

theorem empRademacher_nonneg (A : Finset (Fin n → ℝ)) (hA : A.Nonempty) :
    0 ≤ empRademacher A hA := by
  rw [empRademacher_eq]
  refine div_nonneg ?_ (by positivity)
  obtain ⟨a, ha⟩ := id hA
  calc (0 : ℝ) = ∑ σ : Fin n → Bool, corr σ a := (sum_corr_eq_zero a).symm
    _ ≤ ∑ σ, A.sup' hA (corr σ) := Finset.sum_le_sum (fun σ _ => Finset.le_sup' (corr σ) ha)

theorem empRademacher_singleton (a : Fin n → ℝ) :
    empRademacher {a} (Finset.singleton_nonempty a) = 0 := by
  rw [empRademacher_eq]
  simp only [Finset.sup'_singleton]
  rw [sum_corr_eq_zero, zero_div]

theorem empRademacher_mono {A B : Finset (Fin n → ℝ)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : A ⊆ B) : empRademacher A hA ≤ empRademacher B hB := by
  rw [empRademacher_eq, empRademacher_eq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum (fun σ _ => Finset.sup'_mono (corr σ) hAB hA)

theorem empRademacher_shift (A : Finset (Fin n → ℝ)) (hA : A.Nonempty) (c : Fin n → ℝ) :
    empRademacher (A.image (fun a => a + c)) (hA.image (fun a => a + c)) = empRademacher A hA := by
  rw [empRademacher_eq, empRademacher_eq]
  congr 1
  have h : ∀ σ : Fin n → Bool, (A.image (fun a => a + c)).sup' (hA.image (fun a => a + c)) (corr σ)
      = A.sup' hA (corr σ) + corr σ c := by
    intro σ
    rw [Finset.sup'_image]
    simp only [Function.comp_def, corr_add]
    exact finsup_add_const A hA (corr σ) (corr σ c)
  simp only [h, Finset.sum_add_distrib, sum_corr_eq_zero, add_zero]

theorem empRademacher_scale (A : Finset (Fin n → ℝ)) (hA : A.Nonempty) (c : ℝ) :
    empRademacher (A.image (fun a i => c * a i)) (hA.image (fun a i => c * a i))
      = |c| * empRademacher A hA := by
  rw [empRademacher_eq, empRademacher_eq, mul_div_assoc', Finset.mul_sum]
  congr 1
  have h : ∀ σ : Fin n → Bool,
      (A.image (fun a i => c * a i)).sup' (hA.image (fun a i => c * a i)) (corr σ)
        = A.sup' hA (fun a => c * corr σ a) := by
    intro σ; rw [Finset.sup'_image]; simp only [Function.comp_def, corr_smul]
  simp only [h]
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    exact Finset.sum_congr rfl (fun σ _ => finsup_const_mul A hA (corr σ) hc)
  · rw [abs_of_neg hc]
    have h2 : ∀ σ : Fin n → Bool,
        A.sup' hA (fun a => c * corr σ a) = -c * A.sup' hA (corr (flipSigns σ)) := by
      intro σ
      rw [← finsup_const_mul A hA (corr (flipSigns σ)) (by linarith)]
      congr 1; funext a; rw [corr_flip]; ring
    simp only [h2]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_finsup_flip]

theorem empRademacher_add_le (A B : Finset (Fin n → ℝ)) (hA : A.Nonempty) (hB : B.Nonempty) :
    empRademacher (A + B) (hA.add hB) ≤ empRademacher A hA + empRademacher B hB := by
  rw [empRademacher_eq, empRademacher_eq, empRademacher_eq, ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _ => ?_)) (by positivity)
  refine Finset.sup'_le _ _ (fun x hx => ?_)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
  rw [corr_add]
  exact add_le_add (Finset.le_sup' (corr σ) ha) (Finset.le_sup' (corr σ) hb)

/-! ### Ghost-sample symmetrization -/

/-- Coordinatewise swap of a pair of samples: keep coordinate i when σ i, swap otherwise. -/
def swapPair (σ : Fin n → Bool) (p : (Fin n → Ω) × (Fin n → Ω)) : (Fin n → Ω) × (Fin n → Ω) :=
  (fun i => if σ i then p.1 i else p.2 i, fun i => if σ i then p.2 i else p.1 i)

theorem swapPair_swapPair (σ : Fin n → Bool) (p : (Fin n → Ω) × (Fin n → Ω)) :
    swapPair σ (swapPair σ p) = p := by
  obtain ⟨S, S'⟩ := p
  simp only [swapPair, Prod.mk.injEq]
  constructor <;> funext i <;> cases h : σ i <;> simp

/-- The swap as an involutive equivalence of sample pairs. -/
def swapEquiv (σ : Fin n → Bool) : ((Fin n → Ω) × (Fin n → Ω)) ≃ ((Fin n → Ω) × (Fin n → Ω)) :=
  ⟨swapPair σ, swapPair σ, swapPair_swapPair σ, swapPair_swapPair σ⟩

/-- Product weight of a sample pair. -/
def pairProb (P : Ω → ℝ) (p : (Fin n → Ω) × (Fin n → Ω)) : ℝ := prodProb P p.1 * prodProb P p.2

theorem pairProb_nonneg (hP : IsProbDist P) (p : (Fin n → Ω) × (Fin n → Ω)) : 0 ≤ pairProb P p :=
  mul_nonneg (prodProb_nonneg hP _) (prodProb_nonneg hP _)

theorem pairProb_swap (P : Ω → ℝ) (σ : Fin n → Bool) (p : (Fin n → Ω) × (Fin n → Ω)) :
    pairProb P (swapPair σ p) = pairProb P p := by
  simp only [pairProb, prodProb, swapPair, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  cases h : σ i <;> simp [mul_comm]

/-- Supremum over the class of the ghost-minus-sample empirical gap. -/
def ghostGap (F : Finset α) (hF : F.Nonempty) (eval : α → Ω → ℝ)
    (p : (Fin n → Ω) × (Fin n → Ω)) : ℝ :=
  F.sup' hF (fun f => (∑ i, (eval f (p.2 i) - eval f (p.1 i))) / (n : ℝ))

/-- Empirical Rademacher complexity of the class restricted to a sample. -/
def sampleRad (F : Finset α) (hF : F.Nonempty) (eval : α → Ω → ℝ) (S : Fin n → Ω) : ℝ :=
  empRademacher (F.image (fun f i => eval f (S i))) (hF.image _)

theorem ghostGap_swap_le (F : Finset α) (hF : F.Nonempty) (eval : α → Ω → ℝ) (σ : Fin n → Bool)
    (p : (Fin n → Ω) × (Fin n → Ω)) :
    ghostGap F hF eval (swapPair σ p) ≤
      F.sup' hF (fun f => corr σ (fun i => eval f (p.2 i)))
        + F.sup' hF (fun f => corr (flipSigns σ) (fun i => eval f (p.1 i))) := by
  have e : ∀ f, (∑ i, (eval f ((swapPair σ p).2 i) - eval f ((swapPair σ p).1 i))) / (n : ℝ)
      = corr σ (fun i => eval f (p.2 i)) + corr (flipSigns σ) (fun i => eval f (p.1 i)) := by
    intro f
    simp only [corr, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [swapPair, flipSigns]
    cases h : σ i <;> simp [rademacherSign] <;> ring
  unfold ghostGap
  simp only [e]
  exact finsup_add_le F hF _ _

theorem sum_ghostGap_swap_le (F : Finset α) (hF : F.Nonempty) (eval : α → Ω → ℝ)
    (p : (Fin n → Ω) × (Fin n → Ω)) :
    ∑ σ : Fin n → Bool, ghostGap F hF eval (swapPair σ p)
      ≤ (2 : ℝ) ^ n * (sampleRad F hF eval p.2 + sampleRad F hF eval p.1) := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  calc ∑ σ : Fin n → Bool, ghostGap F hF eval (swapPair σ p)
      ≤ ∑ σ : Fin n → Bool, (F.sup' hF (fun f => corr σ (fun i => eval f (p.2 i)))
          + F.sup' hF (fun f => corr (flipSigns σ) (fun i => eval f (p.1 i)))) :=
        Finset.sum_le_sum (fun σ _ => ghostGap_swap_le F hF eval σ p)
    _ = ∑ σ : Fin n → Bool, (F.image (fun f i => eval f (p.2 i))).sup' (hF.image _) (corr σ)
        + ∑ σ : Fin n → Bool, (F.image (fun f i => eval f (p.1 i))).sup' (hF.image _) (corr σ) := by
        rw [Finset.sum_add_distrib,
          ← sum_finsup_flip (F.image (fun f i => eval f (p.1 i))) (hF.image _)]
        simp only [Finset.sup'_image, Function.comp_def]
    _ = (2 : ℝ) ^ n * (sampleRad F hF eval p.2 + sampleRad F hF eval p.1) := by
        simp only [sampleRad, empRademacher_eq]
        field_simp

/-- **Exact ghost-sample symmetrization**: E sup_f (R(f) - R_S(f)) ≤ 2 E Rad_S(F). -/
theorem rademacher_symmetrization (hP : IsProbDist P) (F : Finset α) (hF : F.Nonempty)
    (eval : α → Ω → ℝ) (hn : 0 < n) :
    ∑ S : Fin n → Ω, prodProb P S * F.sup' hF (fun f => popRisk eval P f - empRisk eval S f)
      ≤ 2 * ∑ S : Fin n → Ω,
          prodProb P S * empRademacher (F.image (fun f i => eval f (S i))) (hF.image _) := by
  have hstep : ∀ S : Fin n → Ω, F.sup' hF (fun f => popRisk eval P f - empRisk eval S f)
      ≤ ∑ S' : Fin n → Ω, prodProb P S' * ghostGap F hF eval (S, S') := by
    intro S
    have hA : ∀ f, popRisk eval P f - empRisk eval S f
        = ∑ S' : Fin n → Ω, prodProb P S' * ((∑ i, (eval f (S' i) - eval f (S i))) / (n : ℝ)) := by
      intro f
      have e1 : ∀ S' : Fin n → Ω, (∑ i, (eval f (S' i) - eval f (S i))) / (n : ℝ)
          = empRisk eval S' f - empRisk eval S f := by
        intro S'; simp only [empRisk, Finset.sum_sub_distrib, sub_div]
      have e2 : ∑ S' : Fin n → Ω, prodProb P S' * ((∑ i, (eval f (S' i) - eval f (S i))) / (n : ℝ))
          = ∑ S' : Fin n → Ω, (prodProb P S' * empRisk eval S' f - prodProb P S' * empRisk eval S f) := by
        refine Finset.sum_congr rfl (fun S' _ => ?_); rw [e1 S', mul_sub]
      rw [e2, Finset.sum_sub_distrib, ← Finset.sum_mul, prodProb_sum hP, one_mul,
        empRisk_unbiased hP eval f hn]
    simp only [hA]
    exact finsup_sum_le F hF (prodProb P) (prodProb_nonneg hP) _
  have h1 : ∑ S : Fin n → Ω, prodProb P S * F.sup' hF (fun f => popRisk eval P f - empRisk eval S f)
      ≤ ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * ghostGap F hF eval p := by
    calc _ ≤ ∑ S : Fin n → Ω, prodProb P S *
            ∑ S' : Fin n → Ω, prodProb P S' * ghostGap F hF eval (S, S') :=
          Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (hstep S) (prodProb_nonneg hP S))
      _ = ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * ghostGap F hF eval p := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S' _ => ?_)
          simp only [pairProb]; ring
  have hinv : ∀ σ : Fin n → Bool, ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * ghostGap F hF eval p
      = ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * ghostGap F hF eval (swapPair σ p) := by
    intro σ
    rw [← Equiv.sum_comp (swapEquiv σ) (fun p => pairProb P p * ghostGap F hF eval p)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    show pairProb P (swapPair σ p) * ghostGap F hF eval (swapPair σ p)
      = pairProb P p * ghostGap F hF eval (swapPair σ p)
    rw [pairProb_swap]
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  have h2 : (2 : ℝ) ^ n * ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * ghostGap F hF eval p
      ≤ (2 : ℝ) ^ n * ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * (sampleRad F hF eval p.2 + sampleRad F hF eval p.1) := by
    calc (2 : ℝ) ^ n * ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * ghostGap F hF eval p
        = ∑ _σ : Fin n → Bool, ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * ghostGap F hF eval p := by
          rw [Finset.sum_const, nsmul_eq_mul, card_signs]
      _ = ∑ σ : Fin n → Bool, ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * ghostGap F hF eval (swapPair σ p) :=
          Finset.sum_congr rfl (fun σ _ => hinv σ)
      _ = ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * ∑ σ : Fin n → Bool, ghostGap F hF eval (swapPair σ p) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.mul_sum]
      _ ≤ ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * ((2 : ℝ) ^ n * (sampleRad F hF eval p.2 + sampleRad F hF eval p.1)) :=
          Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left
            (sum_ghostGap_swap_le F hF eval p) (pairProb_nonneg hP p))
      _ = (2 : ℝ) ^ n * ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * (sampleRad F hF eval p.2 + sampleRad F hF eval p.1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun p _ => by ring)
  have h3 := le_of_mul_le_mul_left h2 hpow
  have h4 : ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * (sampleRad F hF eval p.2 + sampleRad F hF eval p.1)
      = 2 * ∑ S : Fin n → Ω, prodProb P S * sampleRad F hF eval S := by
    have hE1 : ∀ S : Fin n → Ω, ∑ S' : Fin n → Ω, prodProb P S * prodProb P S' * sampleRad F hF eval S'
        = prodProb P S * ∑ S' : Fin n → Ω, prodProb P S' * sampleRad F hF eval S' := by
      intro S; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun S' _ => by ring)
    have hE2 : ∀ S : Fin n → Ω, ∑ S' : Fin n → Ω, prodProb P S * prodProb P S' * sampleRad F hF eval S
        = prodProb P S * sampleRad F hF eval S := by
      intro S; rw [← Finset.sum_mul, ← Finset.mul_sum, prodProb_sum hP, mul_one]
    rw [Fintype.sum_prod_type]
    simp only [pairProb, mul_add, Finset.sum_add_distrib, hE1, hE2]
    rw [← Finset.sum_mul, prodProb_sum hP, one_mul]; ring
  calc _ ≤ ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * ghostGap F hF eval p := h1
    _ ≤ ∑ p : (Fin n → Ω) × (Fin n → Ω), pairProb P p * (sampleRad F hF eval p.2 + sampleRad F hF eval p.1) := h3
    _ = 2 * ∑ S : Fin n → Ω, prodProb P S * sampleRad F hF eval S := h4

/-! ## 4. Rademacher MGF and Massart's finite lemma -/

/-- Exact Rademacher MGF: the uniform average of exp (t ⟨σ, a⟩) is a product of cosh. -/
theorem rademacher_mgf_eq_prod_cosh (a : Fin n → ℝ) (t : ℝ) :
    (∑ σ : Fin n → Bool, Real.exp (t * ∑ i : Fin n, rademacherSign (σ i) * a i)) / (2 : ℝ) ^ n
      = ∏ i : Fin n, Real.cosh (t * a i) := by
  have h1 : ∀ σ : Fin n → Bool, Real.exp (t * ∑ i, rademacherSign (σ i) * a i)
      = ∏ i, Real.exp (t * (rademacherSign (σ i) * a i)) := by
    intro σ; rw [Finset.mul_sum, Real.exp_sum]
  have h2 := (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    Real.exp (t * (rademacherSign b * a i)))).symm
  simp only [h1]
  rw [h2, div_eq_iff (by positivity)]
  have h3 : ∀ i, ∑ b : Bool, Real.exp (t * (rademacherSign b * a i)) = 2 * Real.cosh (t * a i) := by
    intro i
    rw [Fintype.sum_bool, Real.cosh_eq]
    have e1 : t * (rademacherSign true * a i) = t * a i := by simp [rademacherSign]
    have e2 : t * (rademacherSign false * a i) = -(t * a i) := by simp [rademacherSign]
    rw [e1, e2]; ring
  simp only [h3, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem prod_cosh_le_exp (a : Fin n → ℝ) (t : ℝ) :
    ∏ i : Fin n, Real.cosh (t * a i) ≤ Real.exp (t ^ 2 * (∑ i : Fin n, (a i) ^ 2) / 2) := by
  calc ∏ i : Fin n, Real.cosh (t * a i) ≤ ∏ i : Fin n, Real.exp ((t * a i) ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
          (fun i _ => Real.cosh_le_exp_half_sq _)
    _ = Real.exp (t ^ 2 * (∑ i : Fin n, (a i) ^ 2) / 2) := by
        rw [← Real.exp_sum]; congr 1
        rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Rademacher MGF bound exp (t ^ 2 ‖a‖ ^ 2 / 2). -/
theorem rademacher_mgf_le_exp (a : Fin n → ℝ) (t : ℝ) :
    (∑ σ : Fin n → Bool, Real.exp (t * ∑ i : Fin n, rademacherSign (σ i) * a i)) / (2 : ℝ) ^ n
      ≤ Real.exp (t ^ 2 * (∑ i : Fin n, (a i) ^ 2) / 2) := by
  rw [rademacher_mgf_eq_prod_cosh]; exact prod_cosh_le_exp a t

/-- **Massart's finite lemma**. -/
theorem massart_finite_lemma (A : Finset (Fin n → ℝ)) (hA : A.Nonempty) (hn : 0 < n) {R : ℝ}
    (hR : 0 ≤ R) (hbd : ∀ a ∈ A, ∑ i : Fin n, (a i) ^ 2 ≤ R ^ 2) :
    empRademacher A hA ≤ R * Real.sqrt (2 * Real.log (A.card : ℝ)) / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  have hrhs : 0 ≤ R * Real.sqrt (2 * Real.log (A.card : ℝ)) / (n : ℝ) :=
    div_nonneg (mul_nonneg hR (Real.sqrt_nonneg _)) hn'.le
  rcases hR.eq_or_lt with hR0 | hRpos
  · have hz : ∀ a ∈ A, a = 0 := by
      intro a ha; funext i
      have h := hbd a ha
      rw [← hR0] at h
      have hsq : (a i) ^ 2 ≤ ∑ j, (a j) ^ 2 :=
        Finset.single_le_sum (f := fun j => (a j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have h0 : (a i) ^ 2 = 0 := by nlinarith [sq_nonneg (a i)]
      simpa using h0
    have hle : empRademacher A hA ≤ 0 := by
      rw [empRademacher_eq, div_le_iff₀ (by positivity), zero_mul]
      refine Finset.sum_nonpos (fun σ _ => Finset.sup'_le _ _ (fun a ha => ?_))
      rw [hz a ha, corr_zero]
    linarith
  · rcases Nat.lt_or_ge A.card 2 with hc | hc
    · have h1 : A.card = 1 := by have := Finset.card_pos.mpr hA; omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      calc empRademacher {a} hA = 0 := empRademacher_singleton a
        _ ≤ _ := hrhs
    · have hN2 : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hc
      have hNpos : (0 : ℝ) < (A.card : ℝ) := by linarith
      have hlogpos : 0 < Real.log (A.card : ℝ) := Real.log_pos (by linarith)
      obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (2 * Real.log (A.card : ℝ)) := ⟨_, rfl⟩
      have hqpos : 0 < q := by rw [hq]; exact Real.sqrt_pos.mpr (by linarith)
      have hq2 : q ^ 2 = 2 * Real.log (A.card : ℝ) := by rw [hq]; exact Real.sq_sqrt (by linarith)
      obtain ⟨s, hs⟩ : ∃ s, s = q / R := ⟨_, rfl⟩
      have hspos : 0 < s := by rw [hs]; exact div_pos hqpos hRpos
      have hkey : Real.exp (s * (n * empRademacher A hA))
          ≤ (A.card : ℝ) * Real.exp (s ^ 2 * R ^ 2 / 2) := by
        have hw : ∀ σ ∈ (Finset.univ : Finset (Fin n → Bool)), (0 : ℝ) ≤ 1 / 2 ^ n :=
          fun _ _ => by positivity
        have hw1 : ∑ _σ ∈ (Finset.univ : Finset (Fin n → Bool)), (1 : ℝ) / 2 ^ n = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, card_signs]; field_simp
        have hJ := convexOn_exp.map_sum_le hw hw1
          (p := fun σ => s * n * A.sup' hA (corr σ)) (fun σ _ => Set.mem_univ _)
        have hEeq : s * (n * empRademacher A hA)
            = ∑ σ : Fin n → Bool, (1 / 2 ^ n : ℝ) • (s * n * A.sup' hA (corr σ)) := by
          rw [empRademacher_eq, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          simp only [smul_eq_mul]; ring
        have hM : ∀ σ : Fin n → Bool, Real.exp (s * n * A.sup' hA (corr σ))
            ≤ ∑ a ∈ A, Real.exp (s * ∑ i, rademacherSign (σ i) * a i) := by
          intro σ
          obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' hA (corr σ)
          rw [hmax]
          have e : s * n * corr σ a = s * ∑ i, rademacherSign (σ i) * a i := by
            unfold corr; field_simp
          rw [e]
          exact Finset.single_le_sum (f := fun a => Real.exp (s * ∑ i, rademacherSign (σ i) * a i))
            (fun a _ => (Real.exp_pos _).le) ha
        have hsumA : ∀ a ∈ A, (∑ σ : Fin n → Bool, Real.exp (s * ∑ i, rademacherSign (σ i) * a i))
            / 2 ^ n ≤ Real.exp (s ^ 2 * R ^ 2 / 2) := by
          intro a ha
          refine (rademacher_mgf_le_exp a s).trans (Real.exp_le_exp.mpr ?_)
          have h1 := hbd a ha
          have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
          linarith
        calc Real.exp (s * (n * empRademacher A hA))
            = Real.exp (∑ σ : Fin n → Bool, (1 / 2 ^ n : ℝ) • (s * n * A.sup' hA (corr σ))) := by
              rw [hEeq]
          _ ≤ ∑ σ : Fin n → Bool, (1 / 2 ^ n : ℝ) • Real.exp (s * n * A.sup' hA (corr σ)) := hJ
          _ ≤ ∑ σ : Fin n → Bool, (1 / 2 ^ n : ℝ) •
                ∑ a ∈ A, Real.exp (s * ∑ i, rademacherSign (σ i) * a i) :=
              Finset.sum_le_sum (fun σ _ => by
                simp only [smul_eq_mul]
                exact mul_le_mul_of_nonneg_left (hM σ) (by positivity))
          _ = ∑ a ∈ A, (∑ σ : Fin n → Bool, Real.exp (s * ∑ i, rademacherSign (σ i) * a i))
                / 2 ^ n := by
              simp only [smul_eq_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun σ _ => by ring)
          _ ≤ ∑ _a ∈ A, Real.exp (s ^ 2 * R ^ 2 / 2) := Finset.sum_le_sum hsumA
          _ = (A.card : ℝ) * Real.exp (s ^ 2 * R ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hlog : s * (n * empRademacher A hA) ≤ Real.log (A.card : ℝ) + s ^ 2 * R ^ 2 / 2 := by
        have h := Real.log_le_log (Real.exp_pos _) hkey
        rw [Real.log_exp, Real.log_mul hNpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
        exact h
      have hs2 : s ^ 2 * R ^ 2 / 2 = Real.log (A.card : ℝ) := by
        rw [hs, div_pow, hq2]; field_simp
      rw [hs2] at hlog
      have h5 : R * (s * (n * empRademacher A hA)) = q * (n * empRademacher A hA) := by
        rw [hs]; field_simp
      have h6 : q * (n * empRademacher A hA) ≤ q * (q * R) := by
        have := mul_le_mul_of_nonneg_left hlog hRpos.le
        rw [h5] at this
        nlinarith
      have h7 : n * empRademacher A hA ≤ q * R := le_of_mul_le_mul_left h6 hqpos
      rw [le_div_iff₀ hn', ← hq]
      linarith

/-! ## 5. Sauer-Shelah -/

/-- C shatters I. -/
def shatters {n : ℕ} (C : Finset (Finset (Fin n))) (I : Finset (Fin n)) : Prop :=
  ∀ T ⊆ I, ∃ S ∈ C, S ∩ I = T

/-- VC dimension at most d. -/
def vcDimLe {n : ℕ} (C : Finset (Finset (Fin n))) (d : ℕ) : Prop :=
  ∀ I : Finset (Fin n), shatters C I → I.card ≤ d

theorem shatters_iff {n : ℕ} (C : Finset (Finset (Fin n))) (I : Finset (Fin n)) :
    shatters C I ↔ C.Shatters I := by
  constructor
  · intro h T hT
    obtain ⟨S, hS, hST⟩ := h T hT
    exact ⟨S, hS, by rw [Finset.inter_comm]; exact hST⟩
  · intro h T hT
    obtain ⟨S, hS, hST⟩ := h hT
    exact ⟨S, hS, by rw [Finset.inter_comm]; exact hST⟩

theorem vcDim_le_of_vcDimLe {n d : ℕ} {C : Finset (Finset (Fin n))} (h : vcDimLe C d) :
    C.vcDim ≤ d := by
  unfold Finset.vcDim
  exact Finset.sup_le (fun I hI => h I ((shatters_iff C I).2 (Finset.mem_shatterer.1 hI)))

theorem vcDimLe_vcDim {n : ℕ} (C : Finset (Finset (Fin n))) : vcDimLe C C.vcDim :=
  fun I hI => ((shatters_iff C I).1 hI).card_le_vcDim

/-- **Sauer-Shelah lemma**. -/
theorem sauer_shelah (n d : ℕ) (C : Finset (Finset (Fin n))) (h : vcDimLe C d) :
    C.card ≤ ∑ k ∈ Finset.range (d + 1), Nat.choose n k := by
  have h1 := Finset.card_le_card_shatterer C
  have h2 := Finset.card_shatterer_le_sum_vcDim (𝒜 := C)
  rw [Fintype.card_fin] at h2
  have hv := vcDim_le_of_vcDimLe h
  have h3 : ∑ k ∈ Finset.Iic C.vcDim, n.choose k ≤ ∑ k ∈ Finset.range (d + 1), n.choose k := by
    apply Finset.sum_le_sum_of_subset
    intro k hk
    simp only [Finset.mem_Iic] at hk
    simp only [Finset.mem_range]
    omega
  omega

/-- Polynomial growth: ∑_{k ≤ d} C(n, k) ≤ (n + 1) ^ d. -/
theorem sum_choose_le_pow (n d : ℕ) : ∑ k ∈ Finset.range (d + 1), Nat.choose n k ≤ (n + 1) ^ d := by
  rw [add_pow]
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 := Nat.choose_le_pow n k
  have h2 := Nat.choose_pos hk'
  simp only [one_pow, mul_one]
  calc n.choose k ≤ n ^ k := h1
    _ ≤ n ^ k * d.choose k := Nat.le_mul_of_pos_right _ h2

theorem sauer_shelah_poly (n d : ℕ) (C : Finset (Finset (Fin n))) (h : vcDimLe C d) :
    C.card ≤ (n + 1) ^ d :=
  (sauer_shelah n d C h).trans (sum_choose_le_pow n d)

theorem card_family_le_two_pow (n : ℕ) (C : Finset (Finset (Fin n))) : C.card ≤ 2 ^ n := by
  have := Finset.card_le_univ C
  rwa [Fintype.card_finset, Fintype.card_fin] at this

/-! ## 6. Concrete examples -/

/-- The two-point set {(1, 1), (-1, -1)} in ℝ ^ 2. -/
def exA : Finset (Fin 2 → ℝ) := {![1, 1], ![-1, -1]}

theorem exA_nonempty : exA.Nonempty := ⟨![1, 1], by simp [exA]⟩

theorem exA_card : exA.card = 2 := by
  unfold exA
  rw [Finset.card_pair]
  intro h
  have := congrFun h 0
  norm_num at this

theorem exA_finsup (σ : Fin 2 → Bool) :
    exA.sup' exA_nonempty (corr σ) = max ((rademacherSign (σ 0) + rademacherSign (σ 1)) / 2)
      (-(rademacherSign (σ 0) + rademacherSign (σ 1)) / 2) := by
  unfold exA
  rw [Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton]
  congr 1
  · simp [corr, Fin.sum_univ_two]
  · simp [corr, Fin.sum_univ_two]; ring

/-- Exact empirical Rademacher complexity 1 / 2. -/
theorem exA_empRademacher : empRademacher exA exA_nonempty = 1 / 2 := by
  rw [empRademacher_eq]
  simp only [exA_finsup]
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp [rademacherSign, max_def]
  norm_num

theorem sqrt_two_mul_sqrt_two_log_two :
    Real.sqrt 2 * Real.sqrt (2 * Real.log 2) / 2 = Real.sqrt (Real.log 2) := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc,
    show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Massart's bound on the example: Rad ≤ sqrt 2 * sqrt (2 log 2) / 2 = sqrt (log 2). -/
theorem exA_massart :
    empRademacher exA exA_nonempty ≤ Real.sqrt 2 * Real.sqrt (2 * Real.log 2) / 2 := by
  have h := massart_finite_lemma exA exA_nonempty (by norm_num) (Real.sqrt_nonneg 2)
    (fun a ha => by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [exA, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [Fin.sum_univ_two] <;> norm_num)
  rw [exA_card] at h
  simpa using h

theorem exA_massart_eq : Real.sqrt 2 * Real.sqrt (2 * Real.log 2) / 2 = Real.sqrt (Real.log 2) :=
  sqrt_two_mul_sqrt_two_log_two

/-- The exact value 1 / 2 is strictly below Massart's sqrt (log 2). -/
theorem exA_rad_lt_massart : empRademacher exA exA_nonempty < Real.sqrt (Real.log 2) := by
  rw [exA_empRademacher, Real.lt_sqrt (by norm_num)]
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

theorem sum_choose_four_two : ∑ k ∈ Finset.range (2 + 1), Nat.choose 4 k = 11 := by decide

/-- Sauer-Shelah for n = 4, d = 2: at most 11 sets. -/
theorem sauer_shelah_example (C : Finset (Finset (Fin 4))) (h : vcDimLe C 2) : C.card ≤ 11 := by
  have := sauer_shelah 4 2 C h
  rw [sum_choose_four_two] at this
  exact this

theorem exp_five_gt_twelve : (12 : ℝ) < Real.exp 5 := by
  have h := Real.add_one_le_exp (5 / 2 : ℝ)
  have e : Real.exp 5 = Real.exp (5 / 2) * Real.exp (5 / 2) := by
    rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith [Real.exp_pos (5 / 2 : ℝ)]

/-- Realizable PAC example: |H| = 10, ε = 1 / 2, n = 10 gives 10 exp (-5) < 1. -/
theorem pac_example : (10 : ℝ) * Real.exp (-((10 : ℕ) : ℝ) * (1 / 2)) < 1 := by
  have e2 : -((10 : ℕ) : ℝ) * (1 / 2) = -5 := by norm_num
  rw [e2, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 5)]
  linarith [exp_five_gt_twelve]

/-- Hence the bad event has probability below 1 for every 0-1 class of size 10 at n = 10. -/
theorem pac_example_bad_event_lt_one (hP : IsProbDist P) (L : α → Ω → ℝ) (H : Finset α)
    (hH : H.card = 10) (h01 : ∀ h ∈ H, ∀ x, L h x = 0 ∨ L h x = 1) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin 10 → Ω =>
        ∃ h ∈ H, popRisk L P h ≥ 1 / 2 ∧ ∀ i, L h (S i) = 0), prodProb P S < 1 := by
  have h := pac_realizable_union_bound (n := 10) hP L H h01 (ε := 1 / 2) (by norm_num)
  rw [hH] at h
  have h10 : ((10 : ℕ) : ℝ) = 10 := by norm_num
  rw [h10] at h
  calc _ ≤ (10 : ℝ) * Real.exp (-((10 : ℕ) : ℝ) * (1 / 2)) := by rw [h10]; exact h
    _ < 1 := pac_example

/-- Hoeffding lemma constant example: cosh 1 ≤ exp (1 / 2). -/
theorem cosh_one_le_exp_half : Real.cosh 1 ≤ Real.exp (1 / 2) := by
  have := Real.cosh_le_exp_half_sq 1
  norm_num at this ⊢
  exact this

end

end StatKit.StatisticalLearning

