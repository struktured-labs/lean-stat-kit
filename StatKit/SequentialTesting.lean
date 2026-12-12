import Mathlib

/-!
# StatKit.SequentialTesting: exact finite-horizon sequential analysis, fully verified

Sequential tests on a finite sample space `Ω` observed for at most `T` steps (`Fin T → Ω`):

* log-likelihood-ratio random walks, product measures, exact product likelihood-ratio identities;
* exact drift signs (KL divergence) under both hypotheses, the exact mean-one likelihood ratio,
  the Bhattacharyya coefficient, squared Hellinger distance and the Chernoff MGF bound;
* the exact finite-horizon fundamental identity of sequential analysis (stopped change of
  measure for adapted stopping times and stopped events);
* Wald's SPRT error bounds and the classical threshold guarantee;
* Wald's first identity for adapted stopping times and its SPRT corollaries;
* anytime-valid confidence sequences (union bound, validity at data-dependent stopping times),
  geometric alpha spending and the Ville-Markov bound;
* concrete numerical examples (a biased coin and a two-step stopping time).
-/

namespace StatKit.SequentialTesting

open Finset

noncomputable section

set_option linter.unusedSectionVars false

/-! ## 1. Distributions, log-likelihood ratios and product measures -/

/-- A probability vector on a finite type. -/
def IsProbDist {S : Type*} [Fintype S] (μ : S → ℝ) : Prop := (∀ s, 0 ≤ μ s) ∧ (∑ s, μ s = 1)

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A strictly positive probability vector. -/
def IsPosProbDist (P : Ω → ℝ) : Prop := (∀ x, 0 < P x) ∧ (∑ x, P x = 1)

/-- One-step log-likelihood ratio of `Q` against `P`. -/
def llr (P Q : Ω → ℝ) (x : Ω) : ℝ := Real.log (Q x / P x)

/-- The log-likelihood-ratio random walk after `T` steps. -/
def llrSum (P Q : Ω → ℝ) {T : ℕ} (ω : Fin T → Ω) : ℝ := ∑ t : Fin T, llr P Q (ω t)

/-- The i.i.d. product probability of a sample path. -/
def prodProb (P : Ω → ℝ) {T : ℕ} (ω : Fin T → Ω) : ℝ := ∏ t : Fin T, P (ω t)

variable {P Q : Ω → ℝ} {T : ℕ}

theorem IsPosProbDist.isProbDist (hP : IsPosProbDist P) : IsProbDist P :=
  ⟨fun x => (hP.1 x).le, hP.2⟩

theorem prodProb_pos (hP : IsPosProbDist P) (ω : Fin T → Ω) : 0 < prodProb P ω :=
  Finset.prod_pos (fun t _ => hP.1 (ω t))

theorem prodProb_nonneg (hP : IsProbDist P) (ω : Fin T → Ω) : 0 ≤ prodProb P ω :=
  Finset.prod_nonneg (fun t _ => hP.1 (ω t))

theorem prodProb_sum (hP : IsProbDist P) : ∑ ω : Fin T → Ω, prodProb P ω = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin T) (x : Ω) => P x)
  simp only [hP.2, Finset.prod_const_one] at h
  exact h.symm

theorem prodProb_isPosProbDist (hP : IsPosProbDist P) :
    IsPosProbDist (fun ω : Fin T → Ω => prodProb P ω) :=
  ⟨fun ω => prodProb_pos hP ω, prodProb_sum hP.isProbDist⟩

theorem prodProb_isProbDist (hP : IsProbDist P) :
    IsProbDist (fun ω : Fin T → Ω => prodProb P ω) :=
  ⟨fun ω => prodProb_nonneg hP ω, prodProb_sum hP⟩

/-! ### Exact product likelihood-ratio identities -/

theorem exp_llrSum (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) (ω : Fin T → Ω) :
    Real.exp (llrSum P Q ω) = ∏ t, (Q (ω t) / P (ω t)) := by
  unfold llrSum llr
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl (fun t _ => Real.exp_log (div_pos (hQ.1 _) (hP.1 _)))

theorem prodProb_mul_exp_llrSum (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) (ω : Fin T → Ω) :
    prodProb P ω * Real.exp (llrSum P Q ω) = prodProb Q ω := by
  rw [exp_llrSum hP hQ, prodProb, prodProb, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun t _ => mul_div_cancel₀ _ (hP.1 _).ne')

theorem llr_swap (P Q : Ω → ℝ) (x : Ω) : llr P Q x = -llr Q P x := by
  unfold llr; rw [← Real.log_inv, inv_div]

theorem llrSum_swap (P Q : Ω → ℝ) (ω : Fin T → Ω) : llrSum P Q ω = -llrSum Q P ω := by
  unfold llrSum; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun t _ => llr_swap P Q _)

/-! ### KL divergence and the exact drift signs -/

/-- Kullback-Leibler divergence `KL(P ‖ Q)`. -/
def klDiv (P Q : Ω → ℝ) : ℝ := ∑ x, P x * Real.log (P x / Q x)

theorem sum_mul_llr_eq_neg_klDiv (P Q : Ω → ℝ) : ∑ x, P x * llr P Q x = -klDiv P Q := by
  unfold klDiv; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [llr_swap, llr]; ring

theorem sum_Q_mul_llr_eq_klDiv (P Q : Ω → ℝ) : ∑ x, Q x * llr P Q x = klDiv Q P := rfl

theorem mul_llr_le (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) (x : Ω) :
    P x * llr P Q x ≤ Q x - P x := by
  have hp := hP.1 x
  have hl := Real.log_le_sub_one_of_pos (div_pos (hQ.1 x) hp)
  calc P x * llr P Q x ≤ P x * (Q x / P x - 1) := mul_le_mul_of_nonneg_left hl hp.le
    _ = Q x - P x := by field_simp

theorem mul_llr_lt (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) {x : Ω} (hx : P x ≠ Q x) :
    P x * llr P Q x < Q x - P x := by
  have hp := hP.1 x
  have h1 : Q x / P x ≠ 1 := fun h => hx ((div_eq_one_iff_eq hp.ne').mp h).symm
  have hl := Real.log_lt_sub_one_of_pos (div_pos (hQ.1 x) hp) h1
  calc P x * llr P Q x < P x * (Q x / P x - 1) := mul_lt_mul_of_pos_left hl hp
    _ = Q x - P x := by field_simp

theorem sum_sub_eq_zero (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) :
    ∑ x, (Q x - P x) = 0 := by
  rw [Finset.sum_sub_distrib, hP.2, hQ.2, sub_self]

/-- Drift under `H₀ = P` is nonpositive. -/
theorem sum_mul_llr_le_zero (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) :
    ∑ x, P x * llr P Q x ≤ 0 :=
  (Finset.sum_le_sum (fun x _ => mul_llr_le hP hQ x)).trans (sum_sub_eq_zero hP hQ).le

/-- Drift under `H₀ = P` is strictly negative when `P ≠ Q`. -/
theorem sum_mul_llr_lt_zero (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) (hne : P ≠ Q) :
    ∑ x, P x * llr P Q x < 0 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  have h := Finset.sum_lt_sum (fun x _ => mul_llr_le hP hQ x)
    ⟨x₀, Finset.mem_univ _, mul_llr_lt hP hQ hx₀⟩
  rw [sum_sub_eq_zero hP hQ] at h
  exact h

theorem klDiv_nonneg (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) : 0 ≤ klDiv P Q := by
  have := sum_mul_llr_le_zero hP hQ
  rw [sum_mul_llr_eq_neg_klDiv] at this; linarith

theorem klDiv_pos (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) (hne : P ≠ Q) :
    0 < klDiv P Q := by
  have := sum_mul_llr_lt_zero hP hQ hne
  rw [sum_mul_llr_eq_neg_klDiv] at this; linarith

theorem klDiv_self (hP : IsPosProbDist P) : klDiv P P = 0 :=
  Finset.sum_eq_zero (fun x _ => by rw [div_self (hP.1 x).ne', Real.log_one, mul_zero])

theorem klDiv_eq_zero_iff (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) :
    klDiv P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    by_contra hne
    have := klDiv_pos hP hQ hne
    linarith
  · rintro rfl
    exact klDiv_self hP

/-- Drift under `H₀`: `E_P[llr] = -KL(P ‖ Q) ≤ 0`. -/
theorem drift_P (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) :
    ∑ x, P x * llr P Q x = -klDiv P Q ∧ -klDiv P Q ≤ 0 :=
  ⟨sum_mul_llr_eq_neg_klDiv P Q, by linarith [klDiv_nonneg hP hQ]⟩

theorem drift_P_strict (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) (hne : P ≠ Q) :
    -klDiv P Q < 0 := by linarith [klDiv_pos hP hQ hne]

/-- Drift under `H₁`: `E_Q[llr] = KL(Q ‖ P) ≥ 0`. -/
theorem drift_Q (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) :
    ∑ x, Q x * llr P Q x = klDiv Q P ∧ 0 ≤ klDiv Q P :=
  ⟨rfl, klDiv_nonneg hQ hP⟩

theorem drift_Q_strict (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) (hne : P ≠ Q) :
    0 < ∑ x, Q x * llr P Q x :=
  klDiv_pos hQ hP (Ne.symm hne)

/-! ### Exact MGF, Bhattacharyya coefficient, Hellinger distance, Chernoff bound -/

/-- The likelihood ratio has mean exactly one under `P`. -/
theorem sum_mul_exp_llr (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) :
    ∑ x, P x * Real.exp (llr P Q x) = 1 := by
  refine (Finset.sum_congr rfl (fun x _ => ?_)).trans hQ.2
  rw [llr, Real.exp_log (div_pos (hQ.1 x) (hP.1 x)), mul_div_cancel₀ _ (hP.1 x).ne']

/-- Bhattacharyya coefficient. -/
def bhattacharyya (P Q : Ω → ℝ) : ℝ := ∑ x, Real.sqrt (P x * Q x)

/-- Squared Hellinger distance. -/
def hellingerSq (P Q : Ω → ℝ) : ℝ := (∑ x, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2) / 2

theorem bhattacharyya_nonneg (P Q : Ω → ℝ) : 0 ≤ bhattacharyya P Q :=
  Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)

theorem hellingerSq_nonneg (P Q : Ω → ℝ) : 0 ≤ hellingerSq P Q :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num)

theorem hellingerSq_eq_one_sub (hP : IsProbDist P) (hQ : IsProbDist Q) :
    hellingerSq P Q = 1 - bhattacharyya P Q := by
  have h : ∀ x, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2 =
      P x + Q x - 2 * Real.sqrt (P x * Q x) := fun x => by
    rw [sub_sq, Real.sq_sqrt (hP.1 x), Real.sq_sqrt (hQ.1 x), Real.sqrt_mul (hP.1 x)]; ring
  unfold hellingerSq bhattacharyya
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hP.2, hQ.2, ← Finset.mul_sum]
  ring

theorem bhattacharyya_le_one (hP : IsProbDist P) (hQ : IsProbDist Q) :
    bhattacharyya P Q ≤ 1 := by
  have := hellingerSq_nonneg P Q
  rw [hellingerSq_eq_one_sub hP hQ] at this; linarith

theorem hellingerSq_le_one (hP : IsProbDist P) (hQ : IsProbDist Q) : hellingerSq P Q ≤ 1 := by
  rw [hellingerSq_eq_one_sub hP hQ]; linarith [bhattacharyya_nonneg P Q]

theorem hellingerSq_eq_zero_iff (hP : IsProbDist P) (hQ : IsProbDist Q) :
    hellingerSq P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    have hs : ∑ x, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2 = 0 := by
      unfold hellingerSq at h; linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)] at hs
    funext x
    have h3 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (hs x (Finset.mem_univ x)))
    rw [← Real.sq_sqrt (hP.1 x), ← Real.sq_sqrt (hQ.1 x), h3]
  · rintro rfl
    simp [hellingerSq]

/-- The half-power likelihood-ratio moment is exactly the Bhattacharyya coefficient. -/
theorem sum_mul_exp_half_llr (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) :
    ∑ x, P x * Real.exp ((1 / 2 : ℝ) * llr P Q x) = bhattacharyya P Q := by
  unfold bhattacharyya
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hp := hP.1 x
  have hq := hQ.1 x
  have h1 : Real.exp ((1 / 2 : ℝ) * llr P Q x) = Real.sqrt (Q x / P x) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hq hp), llr, mul_comm]
  have h2 : P x * Q x = P x ^ 2 * (Q x / P x) := by field_simp
  rw [h1, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]

theorem sum_mul_exp_half_llr_le_one (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) :
    ∑ x, P x * Real.exp ((1 / 2 : ℝ) * llr P Q x) ≤ 1 := by
  rw [sum_mul_exp_half_llr hP hQ]
  exact bhattacharyya_le_one hP.isProbDist hQ.isProbDist

/-- Chernoff MGF bound: `E_P[exp (t * llr)] ≤ 1` for every `t ∈ [0, 1]`. -/
theorem chernoff_mgf_le_one (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ∑ x, P x * Real.exp (t * llr P Q x) ≤ 1 := by
  have key : ∀ x, P x * Real.exp (t * llr P Q x) ≤ (1 - t) * P x + t * Q x := fun x => by
    have hp := hP.1 x
    have hq := hQ.1 x
    have h1 : P x * Real.exp (t * llr P Q x) = P x ^ (1 - t) * Q x ^ t := by
      rw [llr, mul_comm t, ← Real.rpow_def_of_pos (div_pos hq hp), Real.div_rpow hq.le hp.le,
        Real.rpow_sub hp, Real.rpow_one]
      ring
    rw [h1]
    exact Real.geom_mean_le_arith_mean2_weighted (by linarith) ht0 hp.le hq.le (by ring)
  calc ∑ x, P x * Real.exp (t * llr P Q x) ≤ ∑ x, ((1 - t) * P x + t * Q x) :=
        Finset.sum_le_sum (fun x _ => key x)
    _ = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP.2, hQ.2]; ring

/-! ## 2. Change of measure, stopping times and Wald's SPRT bounds -/

/-- Change of measure on any event of the full horizon. -/
theorem prodProb_change_of_measure (hP : IsPosProbDist P) (hQ : IsPosProbDist Q)
    (E : Finset (Fin T → Ω)) :
    ∑ ω ∈ E, prodProb Q ω = ∑ ω ∈ E, prodProb P ω * Real.exp (llrSum P Q ω) :=
  Finset.sum_congr rfl (fun ω _ => (prodProb_mul_exp_llrSum hP hQ ω).symm)

/-- The log-likelihood ratio of the first `k` observations. -/
def llrPrefix (P Q : Ω → ℝ) {T : ℕ} (ω : Fin T → Ω) (k : ℕ) : ℝ :=
  ∑ t : Fin T, if (t : ℕ) < k then llr P Q (ω t) else 0

/-- An adapted stopping time: whether `τ ≤ t` depends only on the coordinates before `t`. -/
def IsAdaptedStoppingTime (τ : (Fin T → Ω) → Fin (T + 1)) : Prop :=
  ∀ (t : Fin T) (ω₁ ω₂ : Fin T → Ω), (∀ s : Fin T, (s : ℕ) < (t : ℕ) → ω₁ s = ω₂ s) →
    ((τ ω₁ : ℕ) ≤ (t : ℕ) ↔ (τ ω₂ : ℕ) ≤ (t : ℕ))

/-- An event measurable at `τ`: membership depends only on the coordinates before `τ`. -/
def IsStoppedEvent (τ : (Fin T → Ω) → Fin (T + 1)) (E : Finset (Fin T → Ω)) : Prop :=
  ∀ ω₁ ω₂ : Fin T → Ω, (∀ s : Fin T, (s : ℕ) < (τ ω₁ : ℕ) → ω₁ s = ω₂ s) → (ω₁ ∈ E ↔ ω₂ ∈ E)

variable {τ : (Fin T → Ω) → Fin (T + 1)}

theorem IsAdaptedStoppingTime.le_iff (hτ : IsAdaptedStoppingTime τ) {n : ℕ}
    {ω₁ ω₂ : Fin T → Ω} (h : ∀ s : Fin T, (s : ℕ) < n → ω₁ s = ω₂ s) :
    ((τ ω₁ : ℕ) ≤ n ↔ (τ ω₂ : ℕ) ≤ n) := by
  by_cases hn : n < T
  · exact hτ ⟨n, hn⟩ ω₁ ω₂ h
  · have h1 := (τ ω₁).isLt
    have h2 := (τ ω₂).isLt
    constructor <;> intro _ <;> omega

theorem IsAdaptedStoppingTime.val_eq_of (hτ : IsAdaptedStoppingTime τ) {k : ℕ}
    {ω₁ ω₂ : Fin T → Ω} (h : ∀ s : Fin T, (s : ℕ) < k → ω₁ s = ω₂ s)
    (e : (τ ω₁ : ℕ) = k) : (τ ω₂ : ℕ) = k := by
  have a := hτ.le_iff h
  have b := hτ.le_iff (n := k - 1) (fun s hs => h s (by omega))
  have h1 : (τ ω₂ : ℕ) ≤ k := a.mp (by omega)
  by_cases hk : k = 0
  · omega
  · have h2 : ¬ (τ ω₂ : ℕ) ≤ k - 1 := fun h' => by have := b.mpr h'; omega
    omega

/-- Equivalent form of adaptedness: `{τ = k}` depends only on the coordinates before `k`. -/
theorem IsAdaptedStoppingTime.val_eq_iff (hτ : IsAdaptedStoppingTime τ) {k : ℕ}
    {ω₁ ω₂ : Fin T → Ω} (h : ∀ s : Fin T, (s : ℕ) < k → ω₁ s = ω₂ s) :
    ((τ ω₁ : ℕ) = k ↔ (τ ω₂ : ℕ) = k) :=
  ⟨hτ.val_eq_of h, hτ.val_eq_of (fun s hs => (h s hs).symm)⟩

theorem isStoppedEvent_univ (τ : (Fin T → Ω) → Fin (T + 1)) : IsStoppedEvent τ univ :=
  fun _ _ _ => by simp

/-! ### Hybrid weights and coordinate factorization -/

/-- Hybrid path weight: `Q` on the first `k` coordinates, `P` afterwards. -/
def hybProb (P Q : Ω → ℝ) {T : ℕ} (ω : Fin T → Ω) (k : ℕ) : ℝ :=
  ∏ t : Fin T, if (t : ℕ) < k then Q (ω t) else P (ω t)

/-- The hybrid weight with coordinate `j` removed. -/
def hybRest (P Q : Ω → ℝ) {T : ℕ} (ω : Fin T → Ω) (j : Fin T) : ℝ :=
  ∏ t ∈ univ.erase j, if (t : ℕ) < (j : ℕ) then Q (ω t) else P (ω t)

/-- The product weight with coordinate `j` removed. -/
def restProb (P : Ω → ℝ) {T : ℕ} (ω : Fin T → Ω) (j : Fin T) : ℝ :=
  ∏ t ∈ univ.erase j, P (ω t)

theorem hybProb_of_le (P Q : Ω → ℝ) (ω : Fin T → Ω) {k : ℕ} (hk : T ≤ k) :
    hybProb P Q ω k = prodProb Q ω :=
  Finset.prod_congr rfl (fun t _ => if_pos (lt_of_lt_of_le t.isLt hk))

theorem hybProb_eq_mul_exp (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) (ω : Fin T → Ω)
    (k : ℕ) : hybProb P Q ω k = prodProb P ω * Real.exp (llrPrefix P Q ω k) := by
  unfold hybProb prodProb llrPrefix
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  split_ifs with h
  · rw [llr, Real.exp_log (div_pos (hQ.1 _) (hP.1 _)), mul_div_cancel₀ _ (hP.1 _).ne']
  · rw [Real.exp_zero, mul_one]

theorem hybProb_succ_sub (P Q : Ω → ℝ) (ω : Fin T → Ω) (j : Fin T) :
    hybProb P Q ω ((j : ℕ) + 1) - hybProb P Q ω j = (Q (ω j) - P (ω j)) * hybRest P Q ω j := by
  unfold hybProb hybRest
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.mul_prod_erase univ _ (mem_univ j)]
  have hrest : ∏ t ∈ univ.erase j, (if (t : ℕ) < (j : ℕ) + 1 then Q (ω t) else P (ω t)) =
      ∏ t ∈ univ.erase j, (if (t : ℕ) < (j : ℕ) then Q (ω t) else P (ω t)) := by
    refine Finset.prod_congr rfl (fun t ht => ?_)
    have hne : (t : ℕ) ≠ (j : ℕ) := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
    have hiff : (t : ℕ) < (j : ℕ) + 1 ↔ (t : ℕ) < (j : ℕ) := by omega
    simp only [hiff]
  rw [hrest, if_pos (by omega : (j : ℕ) < (j : ℕ) + 1), if_neg (lt_irrefl _)]
  ring

theorem prodProb_split (P : Ω → ℝ) (ω : Fin T → Ω) (j : Fin T) :
    prodProb P ω = P (ω j) * restProb P ω j :=
  (Finset.mul_prod_erase univ (fun t => P (ω t)) (mem_univ j)).symm

theorem update_apply_of_ne (ω : Fin T → Ω) {j t : Fin T} (x : Ω) (h : t ≠ j) :
    Function.update ω j x t = ω t :=
  Function.update_of_ne h x ω

theorem restProb_update (P : Ω → ℝ) (ω : Fin T → Ω) (j : Fin T) (x : Ω) :
    restProb P (Function.update ω j x) j = restProb P ω j :=
  Finset.prod_congr rfl (fun t ht => by
    rw [update_apply_of_ne ω x (Finset.mem_erase.mp ht).1])

theorem hybRest_update (P Q : Ω → ℝ) (ω : Fin T → Ω) (j : Fin T) (x : Ω) :
    hybRest P Q (Function.update ω j x) j = hybRest P Q ω j :=
  Finset.prod_congr rfl (fun t ht => by
    rw [update_apply_of_ne ω x (Finset.mem_erase.mp ht).1])

/-- Mass of `G` on the fiber `{ω | ω j = x}`. -/
def fiberSum (j : Fin T) (G : (Fin T → Ω) → ℝ) (x : Ω) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω : Fin T → Ω => ω j = x), G ω

theorem sum_mul_coord (j : Fin T) (G : (Fin T → Ω) → ℝ) (h : Ω → ℝ) :
    ∑ ω, G ω * h (ω j) = ∑ x, h x * fiberSum j G x := by
  rw [← Finset.sum_fiberwise univ (fun ω : Fin T → Ω => ω j) (fun ω => G ω * h (ω j))]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold fiberSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω hω => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
  rw [hω, mul_comm]

/-- If `G` ignores coordinate `j`, all its fibers over coordinate `j` have equal mass. -/
theorem fiberSum_eq (j : Fin T) (G : (Fin T → Ω) → ℝ)
    (hG : ∀ ω x, G (Function.update ω j x) = G ω) (x y : Ω) :
    fiberSum j G x = fiberSum j G y := by
  unfold fiberSum
  refine Finset.sum_nbij' (fun ω => Function.update ω j y) (fun ω => Function.update ω j x)
    ?_ ?_ ?_ ?_ ?_
  · intro ω _; simp
  · intro ω _; simp
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rw [Function.update_idem, ← hω, Function.update_eq_self]
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rw [Function.update_idem, ← hω, Function.update_eq_self]
  · intro ω _; exact (hG ω y).symm

/-- Coordinate factorization: a weight ignoring coordinate `j` decouples from it. -/
theorem coord_factor (j : Fin T) (G : (Fin T → Ω) → ℝ)
    (hG : ∀ ω x, G (Function.update ω j x) = G ω) (h k : Ω → ℝ) :
    (∑ ω, G ω * h (ω j)) * ∑ x, k x = (∑ ω, G ω * k (ω j)) * ∑ x, h x := by
  rw [sum_mul_coord j G h, sum_mul_coord j G k, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [fiberSum_eq j G hG b a]; ring

theorem coord_mean (j : Fin T) (G : (Fin T → Ω) → ℝ)
    (hG : ∀ ω x, G (Function.update ω j x) = G ω) (hP : IsProbDist P) (h : Ω → ℝ) :
    ∑ ω, G ω * h (ω j) = (∑ ω, G ω * P (ω j)) * ∑ x, h x := by
  have := coord_factor j G hG h P
  rw [hP.2, mul_one] at this
  exact this

theorem coord_sum_zero (j : Fin T) (G : (Fin T → Ω) → ℝ)
    (hG : ∀ ω x, G (Function.update ω j x) = G ω) (hP : IsProbDist P) (h : Ω → ℝ)
    (h0 : ∑ x, h x = 0) : ∑ ω, G ω * h (ω j) = 0 := by
  rw [coord_mean j G hG hP h, h0, mul_zero]

/-! ### The exact finite-horizon fundamental identity of sequential analysis -/

/-- Weight of the telescoping step at coordinate `j`. -/
def cutWeight (P Q : Ω → ℝ) (τ : (Fin T → Ω) → Fin (T + 1)) (E : Finset (Fin T → Ω))
    (j : Fin T) (ω : Fin T → Ω) : ℝ :=
  (if ω ∈ E ∧ (τ ω : ℕ) ≤ (j : ℕ) then 1 else 0) * hybRest P Q ω j

theorem cutWeight_update (hτ : IsAdaptedStoppingTime τ) {E : Finset (Fin T → Ω)}
    (hE : IsStoppedEvent τ E) (j : Fin T) (ω : Fin T → Ω) (x : Ω) :
    cutWeight P Q τ E j (Function.update ω j x) = cutWeight P Q τ E j ω := by
  have hagree : ∀ s : Fin T, (s : ℕ) < (j : ℕ) → Function.update ω j x s = ω s :=
    fun s hs => update_apply_of_ne ω x (fun h => by rw [h] at hs; exact lt_irrefl _ hs)
  have hτj := hτ j (Function.update ω j x) ω hagree
  have hiff : (Function.update ω j x ∈ E ∧ (τ (Function.update ω j x) : ℕ) ≤ (j : ℕ)) ↔
      (ω ∈ E ∧ (τ ω : ℕ) ≤ (j : ℕ)) := by
    constructor
    · rintro ⟨hm, hl⟩
      have hl2 := hτj.mp hl
      exact ⟨(hE ω (Function.update ω j x) (fun s hs => (hagree s (by omega)).symm)).mpr hm, hl2⟩
    · rintro ⟨hm, hl⟩
      exact ⟨(hE ω (Function.update ω j x) (fun s hs => (hagree s (by omega)).symm)).mp hm,
        hτj.mpr hl⟩
  unfold cutWeight
  rw [hybRest_update]
  by_cases hc : ω ∈ E ∧ (τ ω : ℕ) ≤ (j : ℕ)
  · rw [if_pos hc, if_pos (hiff.mpr hc)]
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mp h))]

theorem sum_mem_eq_sum_ite (E : Finset (Fin T → Ω)) (f : (Fin T → Ω) → ℝ) :
    ∑ ω ∈ E, f ω = ∑ ω, if ω ∈ E then f ω else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem stopped_step (hP : IsProbDist P) (hτ : IsAdaptedStoppingTime τ)
    {E : Finset (Fin T → Ω)} (hE : IsStoppedEvent τ E) (j : Fin T) (hQ : IsProbDist Q) :
    ∑ ω ∈ E, hybProb P Q ω (max (τ ω : ℕ) ((j : ℕ) + 1)) =
      ∑ ω ∈ E, hybProb P Q ω (max (τ ω : ℕ) (j : ℕ)) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, sum_mem_eq_sum_ite]
  have hpt : ∀ ω, (if ω ∈ E then hybProb P Q ω (max (τ ω : ℕ) ((j : ℕ) + 1)) -
      hybProb P Q ω (max (τ ω : ℕ) (j : ℕ)) else 0) =
      cutWeight P Q τ E j ω * (fun x => Q x - P x) (ω j) := by
    intro ω
    unfold cutWeight
    by_cases h1 : ω ∈ E
    · by_cases h2 : (τ ω : ℕ) ≤ (j : ℕ)
      · rw [if_pos h1, max_eq_right (by omega), max_eq_right h2, hybProb_succ_sub,
          if_pos (And.intro h1 h2)]
        ring
      · rw [if_pos h1, max_eq_left (by omega), max_eq_left (by omega), sub_self,
          if_neg (fun h => h2 h.2)]
        ring
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]
      ring
  rw [Finset.sum_congr rfl (fun ω _ => hpt ω)]
  exact coord_sum_zero j _ (cutWeight_update hτ hE j) hP (fun x => Q x - P x)
    (by rw [Finset.sum_sub_distrib, hP.2, hQ.2, sub_self])

theorem stopped_telescope (hP : IsProbDist P) (hQ : IsProbDist Q) (hτ : IsAdaptedStoppingTime τ)
    {E : Finset (Fin T → Ω)} (hE : IsStoppedEvent τ E) :
    ∀ n, n ≤ T → ∑ ω ∈ E, hybProb P Q ω (max (τ ω : ℕ) n) = ∑ ω ∈ E, hybProb P Q ω (τ ω : ℕ) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact Finset.sum_congr rfl (fun ω _ => by rw [max_eq_left (Nat.zero_le _)])
  | succ n ih =>
    intro hn
    exact (stopped_step hP hτ hE ⟨n, hn⟩ hQ).trans (ih (by omega))

/-- **Exact stopped change of measure** (the finite-horizon fundamental identity of sequential
analysis): for an adapted stopping time `τ` and an event `E` measurable at `τ`,
`Q(E) = E_P[1_E * exp (llr of the first τ observations)]`. -/
theorem stopped_change_of_measure (hP : IsPosProbDist P) (hQ : IsPosProbDist Q)
    (hτ : IsAdaptedStoppingTime τ) {E : Finset (Fin T → Ω)} (hE : IsStoppedEvent τ E) :
    ∑ ω ∈ E, prodProb Q ω = ∑ ω ∈ E, prodProb P ω * Real.exp (llrPrefix P Q ω (τ ω)) := by
  have h1 : ∑ ω ∈ E, prodProb Q ω = ∑ ω ∈ E, hybProb P Q ω (max (τ ω : ℕ) T) :=
    Finset.sum_congr rfl (fun ω _ => (hybProb_of_le P Q ω (le_max_right _ _)).symm)
  rw [h1, stopped_telescope hP.isProbDist hQ.isProbDist hτ hE T le_rfl]
  exact Finset.sum_congr rfl (fun ω _ => hybProb_eq_mul_exp hP hQ ω _)

/-- The stopped likelihood ratio has mean exactly one under `P`. -/
theorem stopped_lr_mean_one (hP : IsPosProbDist P) (hQ : IsPosProbDist Q)
    (hτ : IsAdaptedStoppingTime τ) :
    ∑ ω, prodProb P ω * Real.exp (llrPrefix P Q ω (τ ω)) = 1 := by
  rw [← stopped_change_of_measure hP hQ hτ (isStoppedEvent_univ τ)]
  exact prodProb_sum hQ.isProbDist

/-! ### Wald's SPRT error bounds -/

theorem sum_union_le_one (hP : IsProbDist P) {E₁ E₂ : Finset (Fin T → Ω)} (hdis : Disjoint E₁ E₂) :
    ∑ ω ∈ E₁, prodProb P ω + ∑ ω ∈ E₂, prodProb P ω ≤ 1 := by
  rw [← Finset.sum_union hdis, ← prodProb_sum (T := T) hP]
  exact Finset.sum_le_univ_sum_of_nonneg (fun ω => prodProb_nonneg hP ω)

theorem sum_prodProb_nonneg (hP : IsProbDist P) (E : Finset (Fin T → Ω)) :
    0 ≤ ∑ ω ∈ E, prodProb P ω :=
  Finset.sum_nonneg (fun ω _ => prodProb_nonneg hP ω)

/-- On the rejection region the likelihood ratio is at least `B`: `B * α ≤ Q(E_rej)`. -/
theorem sprt_rej_lower (hP : IsPosProbDist P) (hQ : IsPosProbDist Q)
    (hτ : IsAdaptedStoppingTime τ) {Erej : Finset (Fin T → Ω)} (hrej : IsStoppedEvent τ Erej)
    {B : ℝ} (hBrej : ∀ ω ∈ Erej, B ≤ Real.exp (llrPrefix P Q ω (τ ω))) :
    B * ∑ ω ∈ Erej, prodProb P ω ≤ ∑ ω ∈ Erej, prodProb Q ω := by
  rw [stopped_change_of_measure hP hQ hτ hrej, Finset.mul_sum]
  refine Finset.sum_le_sum (fun ω hω => ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hBrej ω hω) (prodProb_pos hP ω).le

/-- On the acceptance region the likelihood ratio is at most `A`: `β ≤ A * P(E_acc)`. -/
theorem sprt_acc_upper (hP : IsPosProbDist P) (hQ : IsPosProbDist Q)
    (hτ : IsAdaptedStoppingTime τ) {Eacc : Finset (Fin T → Ω)} (hacc : IsStoppedEvent τ Eacc)
    {A : ℝ} (hAacc : ∀ ω ∈ Eacc, Real.exp (llrPrefix P Q ω (τ ω)) ≤ A) :
    ∑ ω ∈ Eacc, prodProb Q ω ≤ A * ∑ ω ∈ Eacc, prodProb P ω := by
  rw [stopped_change_of_measure hP hQ hτ hacc, Finset.mul_sum]
  refine Finset.sum_le_sum (fun ω hω => ?_)
  rw [mul_comm A]
  exact mul_le_mul_of_nonneg_left (hAacc ω hω) (prodProb_pos hP ω).le

/-- **Wald's type I bound**: `B * α ≤ Q(E_rej) ≤ 1 - β`, hence `B * α + β ≤ 1` and
`α ≤ (1 - β) / B ≤ 1 / B`. -/
theorem wald_sprt_typeI_bound (hP : IsPosProbDist P) (hQ : IsPosProbDist Q)
    (hτ : IsAdaptedStoppingTime τ) {Erej Eacc : Finset (Fin T → Ω)}
    (hrej : IsStoppedEvent τ Erej) (hdis : Disjoint Erej Eacc) {B : ℝ} (hB : 0 < B)
    (hBrej : ∀ ω ∈ Erej, B ≤ Real.exp (llrPrefix P Q ω (τ ω))) :
    B * ∑ ω ∈ Erej, prodProb P ω ≤ ∑ ω ∈ Erej, prodProb Q ω ∧
      ∑ ω ∈ Erej, prodProb Q ω ≤ 1 - ∑ ω ∈ Eacc, prodProb Q ω ∧
      B * ∑ ω ∈ Erej, prodProb P ω + ∑ ω ∈ Eacc, prodProb Q ω ≤ 1 ∧
      ∑ ω ∈ Erej, prodProb P ω ≤ (1 - ∑ ω ∈ Eacc, prodProb Q ω) / B ∧
      (1 - ∑ ω ∈ Eacc, prodProb Q ω) / B ≤ 1 / B := by
  have h1 := sprt_rej_lower hP hQ hτ hrej hBrej
  have h2 := sum_union_le_one hQ.isProbDist hdis
  have hβ := sum_prodProb_nonneg hQ.isProbDist Eacc
  refine ⟨h1, by linarith, by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ hB]; linarith
  · exact div_le_div_of_nonneg_right (by linarith) hB.le

/-- **Wald's type II bound**: `β ≤ A * P(E_acc) ≤ A * (1 - α)`, hence `β + A * α ≤ A`. -/
theorem wald_sprt_typeII_bound (hP : IsPosProbDist P) (hQ : IsPosProbDist Q)
    (hτ : IsAdaptedStoppingTime τ) {Erej Eacc : Finset (Fin T → Ω)}
    (hacc : IsStoppedEvent τ Eacc) (hdis : Disjoint Erej Eacc) {A : ℝ} (hA : 0 < A)
    (hAacc : ∀ ω ∈ Eacc, Real.exp (llrPrefix P Q ω (τ ω)) ≤ A) :
    ∑ ω ∈ Eacc, prodProb Q ω ≤ A * ∑ ω ∈ Eacc, prodProb P ω ∧
      A * ∑ ω ∈ Eacc, prodProb P ω ≤ A * (1 - ∑ ω ∈ Erej, prodProb P ω) ∧
      ∑ ω ∈ Eacc, prodProb Q ω + A * ∑ ω ∈ Erej, prodProb P ω ≤ A ∧
      ∑ ω ∈ Eacc, prodProb Q ω ≤ A * (1 - ∑ ω ∈ Erej, prodProb P ω) ∧
      A * (1 - ∑ ω ∈ Erej, prodProb P ω) ≤ A := by
  have h1 := sprt_acc_upper hP hQ hτ hacc hAacc
  have h2 := sum_union_le_one hP.isProbDist hdis
  have hα := sum_prodProb_nonneg hP.isProbDist Erej
  have h3 : A * ∑ ω ∈ Eacc, prodProb P ω ≤ A * (1 - ∑ ω ∈ Erej, prodProb P ω) :=
    mul_le_mul_of_nonneg_left (by linarith) hA.le
  have h4 : A * (1 - ∑ ω ∈ Erej, prodProb P ω) ≤ A := by nlinarith
  refine ⟨h1, h3, by nlinarith, by linarith, h4⟩

/-- **Wald's combined SPRT bounds**: `B * α + β ≤ 1` and `β + A * α ≤ A`. -/
theorem wald_sprt_combined (hP : IsPosProbDist P) (hQ : IsPosProbDist Q)
    (hτ : IsAdaptedStoppingTime τ) {Erej Eacc : Finset (Fin T → Ω)}
    (hrej : IsStoppedEvent τ Erej) (hacc : IsStoppedEvent τ Eacc) (hdis : Disjoint Erej Eacc)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hBrej : ∀ ω ∈ Erej, B ≤ Real.exp (llrPrefix P Q ω (τ ω)))
    (hAacc : ∀ ω ∈ Eacc, Real.exp (llrPrefix P Q ω (τ ω)) ≤ A) :
    B * ∑ ω ∈ Erej, prodProb P ω + ∑ ω ∈ Eacc, prodProb Q ω ≤ 1 ∧
      ∑ ω ∈ Eacc, prodProb Q ω + A * ∑ ω ∈ Erej, prodProb P ω ≤ A :=
  ⟨(wald_sprt_typeI_bound hP hQ hτ hrej hdis hB hBrej).2.2.1,
    (wald_sprt_typeII_bound hP hQ hτ hacc hdis hA hAacc).2.2.1⟩

/-- Arithmetic core of Wald's threshold guarantee with `B = (1 - β₀) / α₀` and
`A = β₀ / (1 - α₀)`. -/
theorem wald_thresholds_arith {α β α₀ β₀ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hα₀ : 0 < α₀)
    (hβ₀ : 0 < β₀) (hsum : α₀ + β₀ < 1)
    (hI : (1 - β₀) / α₀ * α + β ≤ 1) (hII : β + β₀ / (1 - α₀) * α ≤ β₀ / (1 - α₀)) :
    α + β ≤ α₀ + β₀ ∧ α ≤ α₀ / (1 - β₀) ∧ β ≤ β₀ / (1 - α₀) ∧
      (β₀ ≤ β → α ≤ α₀) ∧ (α₀ ≤ α → β ≤ β₀) ∧ (α ≤ α₀ ∨ β ≤ β₀) := by
  have h1a : 0 < 1 - α₀ := by linarith
  have h1b : 0 < 1 - β₀ := by linarith
  have eB : α₀ * ((1 - β₀) / α₀ * α) = (1 - β₀) * α := by field_simp
  have eA : (1 - α₀) * (β₀ / (1 - α₀) * (1 - α)) = β₀ * (1 - α) := by field_simp
  have k1 : α₀ * ((1 - β₀) / α₀ * α) ≤ α₀ * (1 - β) :=
    mul_le_mul_of_nonneg_left (by linarith) hα₀.le
  have hII2 : β ≤ β₀ / (1 - α₀) * (1 - α) := by nlinarith
  have k2 : (1 - α₀) * β ≤ (1 - α₀) * (β₀ / (1 - α₀) * (1 - α)) :=
    mul_le_mul_of_nonneg_left hII2 h1a.le
  have c1 : (1 - β₀) * α ≤ α₀ * (1 - β) := by linarith
  have c2 : (1 - α₀) * β ≤ β₀ * (1 - α) := by linarith
  have p1 := mul_nonneg hα₀.le hβ
  have p2 := mul_nonneg hβ₀.le hα
  have hsumab : α + β ≤ α₀ + β₀ := by nlinarith
  refine ⟨hsumab, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ h1b]; nlinarith
  · rw [le_div_iff₀ h1a]; nlinarith
  · intro hb
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc h1b
    have := mul_le_mul_of_nonneg_left hb hα₀.le
    nlinarith
  · intro ha
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc h1a
    have := mul_le_mul_of_nonneg_left ha hβ₀.le
    nlinarith
  · by_contra hc
    push_neg at hc
    linarith [hc.1, hc.2]

/-- **Wald's classical threshold guarantee** for the SPRT with `B = (1 - β₀) / α₀` and
`A = β₀ / (1 - α₀)`. -/
theorem wald_thresholds_guarantee (hP : IsPosProbDist P) (hQ : IsPosProbDist Q)
    (hτ : IsAdaptedStoppingTime τ) {Erej Eacc : Finset (Fin T → Ω)}
    (hrej : IsStoppedEvent τ Erej) (hacc : IsStoppedEvent τ Eacc) (hdis : Disjoint Erej Eacc)
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hsum : α₀ + β₀ < 1)
    (hBrej : ∀ ω ∈ Erej, (1 - β₀) / α₀ ≤ Real.exp (llrPrefix P Q ω (τ ω)))
    (hAacc : ∀ ω ∈ Eacc, Real.exp (llrPrefix P Q ω (τ ω)) ≤ β₀ / (1 - α₀)) :
    let α := ∑ ω ∈ Erej, prodProb P ω
    let β := ∑ ω ∈ Eacc, prodProb Q ω
    α + β ≤ α₀ + β₀ ∧ α ≤ α₀ / (1 - β₀) ∧ β ≤ β₀ / (1 - α₀) ∧
      (β₀ ≤ β → α ≤ α₀) ∧ (α₀ ≤ α → β ≤ β₀) ∧ (α ≤ α₀ ∨ β ≤ β₀) := by
  intro α β
  have hA : 0 < β₀ / (1 - α₀) := div_pos hβ₀ (by linarith)
  have hB : 0 < (1 - β₀) / α₀ := div_pos (by linarith) hα₀
  have hc := wald_sprt_combined hP hQ hτ hrej hacc hdis hA hB hBrej hAacc
  exact wald_thresholds_arith (sum_prodProb_nonneg hP.isProbDist Erej)
    (sum_prodProb_nonneg hQ.isProbDist Eacc) hα₀ hβ₀ hsum hc.1 hc.2

/-- The one-sided implications cannot be strengthened: under Wald's two inequalities with
`α₀ = β₀ = 1/10`, `β ≤ β₀` does NOT force `α ≤ α₀` (take `α = 1/9`, `β = 0`). -/
theorem wald_one_sided_converse_fails :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      (1 - 1 / 10 : ℝ) / (1 / 10) * α + β ≤ 1 ∧
      β + (1 / 10 : ℝ) / (1 - 1 / 10) * α ≤ (1 / 10 : ℝ) / (1 - 1 / 10) ∧
      β ≤ 1 / 10 ∧ (1 / 10 : ℝ) < α :=
  ⟨1 / 9, 0, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## 3. Wald's first identity for adapted stopping times -/

/-- The stopped sum `∑_{t < τ} f (X_t)`. -/
def stoppedSum (f : Ω → ℝ) (τ : (Fin T → Ω) → Fin (T + 1)) (ω : Fin T → Ω) : ℝ :=
  ∑ t : Fin T, if (t : ℕ) < (τ ω : ℕ) then f (ω t) else 0

/-- Expected stopping time `E_P[τ]`. -/
def expTau (P : Ω → ℝ) (τ : (Fin T → Ω) → Fin (T + 1)) : ℝ :=
  ∑ ω : Fin T → Ω, prodProb P ω * ((τ ω : ℕ) : ℝ)

/-- One-step mean `E_P[f]`. -/
def meanF (P : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ x : Ω, P x * f x

theorem sum_ind_lt (T k : ℕ) (hk : k ≤ T) :
    ∑ t : Fin T, (if (t : ℕ) < k then (1 : ℝ) else 0) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (1 : ℝ) else 0)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Finset.sum_range_add]
  have h1 : ∑ i ∈ range k, (if i < k then (1 : ℝ) else 0) = k := by
    rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))]; simp
  have h2 : ∑ i ∈ range m, (if k + i < k then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero (fun i _ => if_neg (by omega))
  rw [h1, h2, add_zero]

/-- Continuation weight at time `t` (the event `t < τ` times the other coordinates). -/
def contWeight (P : Ω → ℝ) (τ : (Fin T → Ω) → Fin (T + 1)) (t : Fin T) (ω : Fin T → Ω) : ℝ :=
  (if (t : ℕ) < (τ ω : ℕ) then 1 else 0) * restProb P ω t

theorem contWeight_update (hτ : IsAdaptedStoppingTime τ) (t : Fin T) (ω : Fin T → Ω) (x : Ω) :
    contWeight P τ t (Function.update ω t x) = contWeight P τ t ω := by
  have hagree : ∀ s : Fin T, (s : ℕ) < (t : ℕ) → Function.update ω t x s = ω s :=
    fun s hs => update_apply_of_ne ω x (fun h => by rw [h] at hs; exact lt_irrefl _ hs)
  have hτt := hτ t (Function.update ω t x) ω hagree
  have hiff : (t : ℕ) < (τ (Function.update ω t x) : ℕ) ↔ (t : ℕ) < (τ ω : ℕ) := by
    rw [← not_le, ← not_le, hτt]
  unfold contWeight
  rw [restProb_update]
  by_cases hc : (t : ℕ) < (τ ω : ℕ)
  · rw [if_pos hc, if_pos (hiff.mpr hc)]
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mp h))]

theorem wald_term (hP : IsProbDist P) (hτ : IsAdaptedStoppingTime τ) (f : Ω → ℝ) (t : Fin T) :
    ∑ ω, prodProb P ω * (if (t : ℕ) < (τ ω : ℕ) then f (ω t) else 0) =
      (∑ ω, prodProb P ω * (if (t : ℕ) < (τ ω : ℕ) then 1 else 0)) * meanF P f := by
  have e1 : ∀ ω, prodProb P ω * (if (t : ℕ) < (τ ω : ℕ) then f (ω t) else 0) =
      contWeight P τ t ω * (fun x => P x * f x) (ω t) := by
    intro ω
    rw [prodProb_split P ω t]
    unfold contWeight
    split_ifs <;> ring
  have e2 : ∀ ω, prodProb P ω * (if (t : ℕ) < (τ ω : ℕ) then 1 else 0) =
      contWeight P τ t ω * P (ω t) := by
    intro ω
    rw [prodProb_split P ω t]
    unfold contWeight
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun ω _ => e1 ω), Finset.sum_congr rfl (fun ω _ => e2 ω)]
  exact coord_mean t (contWeight P τ t) (contWeight_update hτ t) hP (fun x => P x * f x)

/-- **Exact Wald's first identity**: `E_P[∑_{t < τ} f (X_t)] = E_P[τ] * E_P[f]` for every
adapted stopping time `τ`. -/
theorem wald_first_identity (hP : IsProbDist P) (hτ : IsAdaptedStoppingTime τ) (f : Ω → ℝ) :
    ∑ ω : Fin T → Ω, prodProb P ω * stoppedSum f τ ω = expTau P τ * meanF P f := by
  unfold stoppedSum expTau
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun t _ => wald_term hP hτ f t), ← Finset.sum_mul,
    Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [← Finset.mul_sum, sum_ind_lt _ _ (Nat.lt_succ_iff.mp (τ ω).isLt)]

theorem llrPrefix_eq_stoppedSum (P Q : Ω → ℝ) (τ : (Fin T → Ω) → Fin (T + 1))
    (ω : Fin T → Ω) : llrPrefix P Q ω (τ ω) = stoppedSum (llr P Q) τ ω := rfl

/-- SPRT under `H₀`: `E_P[S_τ] = -E_P[τ] * KL(P ‖ Q)`. -/
theorem wald_sprt_expected_llr_P (hP : IsPosProbDist P) (hτ : IsAdaptedStoppingTime τ) :
    ∑ ω, prodProb P ω * llrPrefix P Q ω (τ ω) = -expTau P τ * klDiv P Q := by
  have h := wald_first_identity hP.isProbDist hτ (llr P Q)
  unfold meanF at h
  rw [sum_mul_llr_eq_neg_klDiv] at h
  rw [neg_mul, ← mul_neg]
  exact h

/-- SPRT under `H₁`: `E_Q[S_τ] = E_Q[τ] * KL(Q ‖ P)`. -/
theorem wald_sprt_expected_llr_Q (hQ : IsPosProbDist Q) (hτ : IsAdaptedStoppingTime τ) :
    ∑ ω, prodProb Q ω * llrPrefix P Q ω (τ ω) = expTau Q τ * klDiv Q P :=
  wald_first_identity hQ.isProbDist hτ (llr P Q)

theorem expTau_nonneg (hP : IsProbDist P) (τ : (Fin T → Ω) → Fin (T + 1)) : 0 ≤ expTau P τ :=
  Finset.sum_nonneg (fun ω _ => mul_nonneg (prodProb_nonneg hP ω) (Nat.cast_nonneg _))

/-- The expected stopped log-likelihood ratio has the drift sign of the true hypothesis. -/
theorem wald_sprt_drift_signs (hP : IsPosProbDist P) (hQ : IsPosProbDist Q)
    (hτ : IsAdaptedStoppingTime τ) :
    ∑ ω, prodProb P ω * llrPrefix P Q ω (τ ω) ≤ 0 ∧
      0 ≤ ∑ ω, prodProb Q ω * llrPrefix P Q ω (τ ω) := by
  rw [wald_sprt_expected_llr_P hP hτ, wald_sprt_expected_llr_Q hQ hτ]
  have a := expTau_nonneg hP.isProbDist τ
  have b := expTau_nonneg hQ.isProbDist τ
  have c := klDiv_nonneg hP hQ
  have d := klDiv_nonneg hQ hP
  constructor <;> nlinarith

/-! ## 4. Anytime-valid confidence sequences, alpha spending and Ville's bound -/

section Anytime

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem sum_biUnion_le_sum {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (Bad : ι → Finset S) :
    ∑ s ∈ I.biUnion Bad, μ s ≤ ∑ t ∈ I, ∑ s ∈ Bad t, μ s := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := Bad a) (s₂ := I.biUnion Bad) (f := μ)
    have h0 : 0 ≤ ∑ s ∈ Bad a ∩ I.biUnion Bad, μ s := Finset.sum_nonneg (fun s _ => hμ s)
    linarith

/-- **Anytime coverage via the union bound**: if the per-time miscoverage masses sum to at most
`α`, the simultaneous coverage event has mass at least `1 - α`. -/
theorem anytime_coverage_union_bound {μ : S → ℝ} (hμ : IsProbDist μ) (Bad : Fin T → Finset S)
    {α : ℝ} (hα : ∑ t, ∑ s ∈ Bad t, μ s ≤ α) :
    1 - α ≤ ∑ s ∈ (Finset.univ \ Finset.univ.biUnion Bad), μ s := by
  have h := Finset.sum_sdiff (f := μ) (Finset.subset_univ (Finset.univ.biUnion Bad))
  have h2 := sum_biUnion_le_sum hμ.1 Finset.univ Bad
  rw [hμ.2] at h
  linarith

/-- **Exact validity at arbitrary data-dependent stopping times**. -/
theorem anytime_valid_at_stopping_time {μ : S → ℝ} (hμ : IsProbDist μ) (Cov : Fin T → Finset S)
    {α : ℝ} (hgood : 1 - α ≤ ∑ s ∈ Finset.univ.filter (fun s => ∀ t : Fin T, s ∈ Cov t), μ s)
    (τ : S → Fin T) :
    1 - α ≤ ∑ s ∈ Finset.univ.filter (fun s => s ∈ Cov (τ s)), μ s := by
  refine le_trans hgood (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_)
    (fun s _ _ => hμ.1 s))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact hs (τ s)

/-- Union bound plus stopping: per-time miscoverage budgets summing to `α` give coverage at
least `1 - α` at every data-dependent stopping time. -/
theorem anytime_valid_of_spending {μ : S → ℝ} (hμ : IsProbDist μ) (Cov : Fin T → Finset S)
    {α : ℝ} (hα : ∑ t, ∑ s ∈ Finset.univ \ Cov t, μ s ≤ α) (τ : S → Fin T) :
    1 - α ≤ ∑ s ∈ Finset.univ.filter (fun s => s ∈ Cov (τ s)), μ s := by
  refine anytime_valid_at_stopping_time hμ Cov ?_ τ
  refine le_trans (anytime_coverage_union_bound hμ (fun t => Finset.univ \ Cov t) hα)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun s _ _ => hμ.1 s))
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, not_exists,
    not_not, Finset.mem_filter] at hs ⊢
  exact hs

/-- **Geometric alpha spending**: `∑_{t < T} (1/2)^(t+1) = 1 - (1/2)^T`. -/
theorem geom_alpha_spending_sum (T : ℕ) :
    ∑ t : Fin T, (1 / 2 : ℝ) ^ ((t : ℕ) + 1) = 1 - (1 / 2 : ℝ) ^ T := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (i + 1)) T]
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem geom_alpha_spending_lt_one (T : ℕ) : ∑ t : Fin T, (1 / 2 : ℝ) ^ ((t : ℕ) + 1) < 1 := by
  rw [geom_alpha_spending_sum]
  have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) T
  linarith

theorem geom_alpha_spending_le (T : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∑ t : Fin T, α * (1 / 2 : ℝ) ^ ((t : ℕ) + 1) ≤ α := by
  rw [← Finset.mul_sum, geom_alpha_spending_sum]
  have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) T
  exact mul_le_of_le_one_right hα (by linarith)

/-- **Ville-Markov bound** for a nonnegative (super)martingale value of mean at most one. -/
theorem stopped_supermartingale_tail {μ : S → ℝ} (hμ : IsProbDist μ) {M : S → ℝ}
    (hM : ∀ s, 0 ≤ M s) (hE : ∑ s, μ s * M s ≤ 1) {α : ℝ} (hα : 0 < α) :
    ∑ s ∈ Finset.univ.filter (fun s => 1 / α ≤ M s), μ s ≤ α := by
  have h1 : ∑ s ∈ Finset.univ.filter (fun s => 1 / α ≤ M s), μ s * (1 / α) ≤
      ∑ s ∈ Finset.univ.filter (fun s => 1 / α ≤ M s), μ s * M s :=
    Finset.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hs).2 (hμ.1 s))
  have h2 : ∑ s ∈ Finset.univ.filter (fun s => 1 / α ≤ M s), μ s * M s ≤ ∑ s, μ s * M s :=
    Finset.sum_le_univ_sum_of_nonneg (fun s => mul_nonneg (hμ.1 s) (hM s))
  rw [← Finset.sum_mul, mul_one_div] at h1
  exact (div_le_one hα).mp (by linarith)

end Anytime

/-- Ville's inequality for the stopped SPRT likelihood ratio: under `H₀`,
`P(exp (S_τ) ≥ 1 / α) ≤ α` for every adapted stopping time. -/
theorem sprt_ville (hP : IsPosProbDist P) (hQ : IsPosProbDist Q) (hτ : IsAdaptedStoppingTime τ)
    {α : ℝ} (hα : 0 < α) :
    ∑ ω ∈ Finset.univ.filter (fun ω => 1 / α ≤ Real.exp (llrPrefix P Q ω (τ ω))),
      prodProb P ω ≤ α :=
  stopped_supermartingale_tail (prodProb_isProbDist hP.isProbDist)
    (fun _ => (Real.exp_pos _).le) (stopped_lr_mean_one hP hQ hτ).le hα

/-! ## 5. Concrete numerical examples -/

/-- Biased coin `P = (1/3, 2/3)` (probability of `false`, `true`). -/
def coinP : Bool → ℝ := fun b => if b then 2 / 3 else 1 / 3

/-- The mirrored coin `Q = (2/3, 1/3)`. -/
def coinQ : Bool → ℝ := fun b => if b then 1 / 3 else 2 / 3

theorem coinP_pos : IsPosProbDist coinP :=
  ⟨fun b => by cases b <;> norm_num [coinP], by rw [Fintype.sum_bool]; norm_num [coinP]⟩

theorem coinQ_pos : IsPosProbDist coinQ :=
  ⟨fun b => by cases b <;> norm_num [coinQ], by rw [Fintype.sum_bool]; norm_num [coinQ]⟩

theorem coinP_ne_coinQ : coinP ≠ coinQ := by
  intro h
  have := congrFun h true
  norm_num [coinP, coinQ] at this

theorem coin_klDiv : klDiv coinP coinQ = (1 / 3) * Real.log 2 := by
  unfold klDiv
  rw [Fintype.sum_bool]
  norm_num [coinP, coinQ]
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  ring

theorem coin_klDiv_pos : 0 < klDiv coinP coinQ := klDiv_pos coinP_pos coinQ_pos coinP_ne_coinQ

theorem sqrt_two_ninths : Real.sqrt (2 / 9) = Real.sqrt 2 / 3 := by
  rw [show (2 / 9 : ℝ) = (Real.sqrt 2 / 3) ^ 2 by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  exact Real.sqrt_sq (by positivity)

theorem coin_bhattacharyya : bhattacharyya coinP coinQ = 2 * Real.sqrt 2 / 3 := by
  unfold bhattacharyya
  rw [Fintype.sum_bool]
  show Real.sqrt (2 / 3 * (1 / 3)) + Real.sqrt (1 / 3 * (2 / 3)) = _
  rw [show (2 / 3 * (1 / 3) : ℝ) = 2 / 9 by norm_num, show (1 / 3 * (2 / 3) : ℝ) = 2 / 9 by norm_num,
    sqrt_two_ninths]
  ring

theorem coin_hellingerSq : hellingerSq coinP coinQ = 1 - 2 * Real.sqrt 2 / 3 := by
  rw [hellingerSq_eq_one_sub coinP_pos.isProbDist coinQ_pos.isProbDist, coin_bhattacharyya]

theorem coin_hellingerSq_pos : 0 < hellingerSq coinP coinQ := by
  rcases (hellingerSq_nonneg coinP coinQ).lt_or_eq with h | h
  · exact h
  · exact absurd ((hellingerSq_eq_zero_iff coinP_pos.isProbDist coinQ_pos.isProbDist).mp h.symm)
      coinP_ne_coinQ

/-- Wald's thresholds for `α₀ = 1/20`, `β₀ = 1/10`: `B = 18`. -/
theorem wald_example_B : (1 - 1 / 10 : ℝ) / (1 / 20) = 18 := by norm_num

/-- Wald's thresholds for `α₀ = 1/20`, `β₀ = 1/10`: `A = 2/19`. -/
theorem wald_example_A : (1 / 10 : ℝ) / (1 - 1 / 20) = 2 / 19 := by norm_num

/-- With `B = 18` and `A = 2/19`, Wald's inequalities give `α + β ≤ 3/20`. -/
theorem wald_example_guarantee {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hI : 18 * α + β ≤ 1) (hII : β + 2 / 19 * α ≤ 2 / 19) : α + β ≤ 3 / 20 := by
  have h := (wald_thresholds_arith (α₀ := 1 / 20) (β₀ := 1 / 10) hα hβ (by norm_num) (by norm_num)
    (by norm_num) (by rw [wald_example_B]; exact hI) (by rw [wald_example_A]; exact hII)).1
  linarith

/-- A two-step adapted stopping time: stop after one draw if it is `true`, else after two. -/
def tauEx : (Fin 2 → Bool) → Fin 3 := fun ω => if ω 0 = true then 1 else 2

theorem tauEx_adapted : IsAdaptedStoppingTime tauEx := by
  intro t ω₁ ω₂ h
  fin_cases t
  · unfold tauEx
    split_ifs <;> decide
  · have h0 : ω₁ 0 = ω₂ 0 := h 0 (by decide)
    unfold tauEx
    rw [h0]

theorem sum_fin2_bool (F : (Fin 2 → Bool) → ℝ) :
    ∑ ω, F ω = (F ![true, true] + F ![true, false]) + (F ![false, true] + F ![false, false]) := by
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  rfl

/-- Indicator of heads. -/
def headsInd : Bool → ℝ := fun b => if b then 1 else 0

theorem example_expTau : expTau coinP tauEx = 4 / 3 := by
  unfold expTau
  rw [sum_fin2_bool]
  simp [prodProb, Fin.prod_univ_two, tauEx, coinP]
  norm_num

theorem example_meanF : meanF coinP headsInd = 2 / 3 := by
  unfold meanF
  rw [Fintype.sum_bool]
  norm_num [coinP, headsInd]

theorem example_stopped_mean :
    ∑ ω, prodProb coinP ω * stoppedSum headsInd tauEx ω = 8 / 9 := by
  rw [sum_fin2_bool]
  simp [prodProb, stoppedSum, Fin.prod_univ_two, Fin.sum_univ_two, tauEx, coinP, headsInd]
  norm_num

/-- Wald's first identity checked numerically: `8/9 = (4/3) * (2/3)`. -/
theorem example_wald_first_identity :
    ∑ ω, prodProb coinP ω * stoppedSum headsInd tauEx ω = expTau coinP tauEx * meanF coinP headsInd ∧
      expTau coinP tauEx * meanF coinP headsInd = 8 / 9 := by
  refine ⟨wald_first_identity coinP_pos.isProbDist tauEx_adapted headsInd, ?_⟩
  rw [example_expTau, example_meanF]; norm_num

theorem example_geom_three : ∑ t : Fin 3, (1 / 2 : ℝ) ^ ((t : ℕ) + 1) = 7 / 8 := by
  rw [geom_alpha_spending_sum]; norm_num

end

end StatKit.SequentialTesting
