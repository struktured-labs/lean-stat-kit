import Mathlib
import StatKit.StatisticalLearning

/-!
# StatKit.OnlineLearning: exact online learning regret bounds, fully verified

* Hedge / multiplicative weights on losses in [0, 1]: exact potential lower bound, Hoeffding-MGF
  per-round potential bound (via StatKit.StatisticalLearning.hoeffding_mgf_finite), the
  log K / η + η T / 8 regret bound, the tuned sqrt (T log K / 2) bound (K = 1 included), and the
  multiplicative small-loss bounds (1 - exp (-η)) ∑ r ≤ η L* + log K and
  ∑ r ≤ (1 + η) (L* + log K / η).
* Online gradient descent on Fin d → ℝ: one-step lemma, linear / convex O(sqrt T) regret with the
  tuned step D / (G sqrt T), strongly convex O(log T) regret with steps 1 / (μ (t + 1)) and the
  harmonic bound ∑ 1 / (t + 1) ≤ 1 + log T.
* Be-the-leader, FTL regret ≤ stability, FTRL regret ≤ (R u - R x₀) + stability.
* Online-to-batch conversion and its OGD corollary D G / sqrt T.
* Concrete examples.
-/

namespace StatKit.OnlineLearning

open Finset

noncomputable section

set_option linter.unusedSectionVars false

/-! ## 0. Finite sums over prefixes -/

/-- Splitting off the last term of a prefix sum. -/
theorem sum_ite_lt_succ {T : ℕ} (g : Fin T → ℝ) (n : ℕ) (hn : n < T) :
    ∑ s : Fin T, (if (s : ℕ) < n + 1 then g s else 0) =
      ∑ s : Fin T, (if (s : ℕ) < n then g s else 0) + g ⟨n, hn⟩ := by
  have h : ∀ s : Fin T, (if (s : ℕ) < n + 1 then g s else 0) =
      (if (s : ℕ) < n then g s else 0) + (if s = ⟨n, hn⟩ then g s else 0) := by
    intro s
    by_cases h1 : (s : ℕ) < n
    · have h2 : (s : ℕ) < n + 1 := by omega
      have h3 : s ≠ ⟨n, hn⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      simp [h1, h2, h3]
    · by_cases h3 : s = ⟨n, hn⟩
      · subst h3; simp
      · have h2 : ¬ (s : ℕ) < n + 1 := by
          intro h; apply h3; ext; simp only; omega
        simp [h1, h2, h3]
  rw [Finset.sum_congr rfl (fun s _ => h s), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem sum_ite_le_eq_lt_succ {T : ℕ} (g : Fin T → ℝ) (n : ℕ) :
    ∑ s : Fin T, (if (s : ℕ) ≤ n then g s else 0) =
      ∑ s : Fin T, (if (s : ℕ) < n + 1 then g s else 0) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Nat.lt_add_one_iff]

theorem sum_ite_lt_top {T : ℕ} (g : Fin T → ℝ) :
    ∑ s : Fin T, (if (s : ℕ) < T then g s else 0) = ∑ s : Fin T, g s := by
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [s.isLt]

/-- Telescoping over Fin (T + 1). -/
theorem fin_telescope {T : ℕ} (b : Fin (T + 1) → ℝ) :
    ∑ t : Fin T, (b t.castSucc - b t.succ) = b 0 - b (Fin.last T) := by
  let c : ℕ → ℝ := fun n => if h : n < T + 1 then b ⟨n, h⟩ else 0
  have hc : ∀ (n : ℕ) (h : n < T + 1), c n = b ⟨n, h⟩ := by
    intro n h; simp [c, Nat.le_of_lt_succ h]
  have h1 : ∀ t : Fin T, b t.castSucc - b t.succ = c t - c (t + 1) := by
    intro t
    rw [hc t (by omega), hc (t + 1) (by omega)]
    rfl
  rw [Finset.sum_congr rfl (fun t _ => h1 t),
    Fin.sum_univ_eq_sum_range (fun n => c n - c (n + 1)) T, Finset.sum_range_sub',
    hc 0 (by omega), hc T (by omega)]
  rfl

/-! ## 1. Hedge / multiplicative weights -/

variable {K T : ℕ}

/-- Cumulative loss of expert i over rounds s < t. -/
def cumLoss (loss : Fin T → Fin K → ℝ) (t : ℕ) (i : Fin K) : ℝ :=
  ∑ s : Fin T, if (s : ℕ) < t then loss s i else 0

def hedgeWeight (loss : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) (i : Fin K) : ℝ :=
  Real.exp (-η * cumLoss loss t i)

def hedgePotential (loss : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) : ℝ :=
  ∑ i : Fin K, hedgeWeight loss η t i

def hedgeProb (loss : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) (i : Fin K) : ℝ :=
  hedgeWeight loss η t i / hedgePotential loss η t

/-- Expected Hedge loss in round t. -/
def hedgeRoundLoss (loss : Fin T → Fin K → ℝ) (η : ℝ) (t : Fin T) : ℝ :=
  ∑ i : Fin K, hedgeProb loss η t i * loss t i

theorem cumLoss_zero (loss : Fin T → Fin K → ℝ) (i : Fin K) : cumLoss loss 0 i = 0 := by
  simp [cumLoss]

theorem cumLoss_succ (loss : Fin T → Fin K → ℝ) (t : Fin T) (i : Fin K) :
    cumLoss loss ((t : ℕ) + 1) i = cumLoss loss t i + loss t i :=
  sum_ite_lt_succ (fun s => loss s i) t t.isLt

theorem cumLoss_T (loss : Fin T → Fin K → ℝ) (i : Fin K) :
    cumLoss loss T i = ∑ s : Fin T, loss s i :=
  sum_ite_lt_top (fun s => loss s i)

theorem cumLoss_nonneg {loss : Fin T → Fin K → ℝ} (hl : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1)
    (t : ℕ) (i : Fin K) : 0 ≤ cumLoss loss t i :=
  Finset.sum_nonneg fun s _ => by split_ifs <;> [exact (hl s i).1; exact le_rfl]

theorem hedgeWeight_pos (loss : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) (i : Fin K) :
    0 < hedgeWeight loss η t i := Real.exp_pos _

theorem hedgePotential_pos (hK : 0 < K) (loss : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) :
    0 < hedgePotential loss η t :=
  Finset.sum_pos (fun i _ => hedgeWeight_pos loss η t i) ⟨⟨0, hK⟩, Finset.mem_univ _⟩

theorem hedgePotential_zero (loss : Fin T → Fin K → ℝ) (η : ℝ) :
    hedgePotential loss η 0 = (K : ℝ) := by
  simp [hedgePotential, hedgeWeight, cumLoss_zero]

theorem hedgeProb_nonneg (hK : 0 < K) (loss : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) (i : Fin K) :
    0 ≤ hedgeProb loss η t i :=
  div_nonneg (hedgeWeight_pos loss η t i).le (hedgePotential_pos hK loss η t).le

theorem hedgeProb_sum (hK : 0 < K) (loss : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) :
    ∑ i : Fin K, hedgeProb loss η t i = 1 := by
  simp only [hedgeProb]
  rw [← Finset.sum_div]
  exact div_self (hedgePotential_pos hK loss η t).ne'

theorem hedgeProb_isProbDist (hK : 0 < K) (loss : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) :
    StatKit.StatisticalLearning.IsProbDist (hedgeProb loss η t) :=
  ⟨hedgeProb_nonneg hK loss η t, hedgeProb_sum hK loss η t⟩

theorem hedgeRoundLoss_nonneg (hK : 0 < K) {loss : Fin T → Fin K → ℝ}
    (hl : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (η : ℝ) (t : Fin T) :
    0 ≤ hedgeRoundLoss loss η t :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hedgeProb_nonneg hK loss η t i) (hl t i).1

theorem hedgeRoundLoss_le_one (hK : 0 < K) {loss : Fin T → Fin K → ℝ}
    (hl : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (η : ℝ) (t : Fin T) :
    hedgeRoundLoss loss η t ≤ 1 := by
  calc hedgeRoundLoss loss η t ≤ ∑ i : Fin K, hedgeProb loss η t i * 1 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hl t i).2 (hedgeProb_nonneg hK loss η t i)
    _ = 1 := by simp only [mul_one]; exact hedgeProb_sum hK loss η t

theorem hedgePotential_succ (hK : 0 < K) (loss : Fin T → Fin K → ℝ) (η : ℝ) (t : Fin T) :
    hedgePotential loss η ((t : ℕ) + 1) =
      hedgePotential loss η t * ∑ i : Fin K, hedgeProb loss η t i * Real.exp (-η * loss t i) := by
  rw [Finset.mul_sum, hedgePotential]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hedgeProb, hedgeWeight, cumLoss_succ, mul_add, Real.exp_add, hedgeWeight]
  field_simp [(hedgePotential_pos hK loss η t).ne']

/-- The per-round multiplicative factor of the potential. -/
def hedgeFactor (loss : Fin T → Fin K → ℝ) (η : ℝ) (t : Fin T) : ℝ :=
  ∑ i : Fin K, hedgeProb loss η t i * Real.exp (-η * loss t i)

theorem hedgeFactor_pos (hK : 0 < K) (loss : Fin T → Fin K → ℝ) (η : ℝ) (t : Fin T) :
    0 < hedgeFactor loss η t := by
  have h := hedgePotential_succ hK loss η t
  have h1 := hedgePotential_pos hK loss η ((t : ℕ) + 1)
  have h2 := hedgePotential_pos hK loss η t
  rw [h] at h1
  exact pos_of_mul_pos_right h1 h2.le

theorem hedge_log_step (hK : 0 < K) (loss : Fin T → Fin K → ℝ) (η : ℝ) (t : Fin T) :
    Real.log (hedgePotential loss η ((t : ℕ) + 1)) - Real.log (hedgePotential loss η t) =
      Real.log (hedgeFactor loss η t) := by
  have h : hedgePotential loss η ((t : ℕ) + 1) = hedgePotential loss η t * hedgeFactor loss η t :=
    hedgePotential_succ hK loss η t
  rw [h, Real.log_mul (hedgePotential_pos hK loss η t).ne' (hedgeFactor_pos hK loss η t).ne',
    add_sub_cancel_left]

theorem hedge_log_telescope (loss : Fin T → Fin K → ℝ) (η : ℝ) :
    ∑ t : Fin T, (Real.log (hedgePotential loss η ((t : ℕ) + 1)) -
        Real.log (hedgePotential loss η t)) =
      Real.log (hedgePotential loss η T) - Real.log (K : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun t => Real.log (hedgePotential loss η (t + 1)) -
      Real.log (hedgePotential loss η t)) T,
    Finset.sum_range_sub (fun t => Real.log (hedgePotential loss η t)), hedgePotential_zero]

/-- Exact potential lower bound, for every expert i*. -/
theorem hedge_log_potential_ge (loss : Fin T → Fin K → ℝ) (η : ℝ)
    (iStar : Fin K) :
    -η * cumLoss loss T iStar ≤ Real.log (hedgePotential loss η T) := by
  have h1 : hedgeWeight loss η T iStar ≤ hedgePotential loss η T :=
    Finset.single_le_sum (fun i _ => (hedgeWeight_pos loss η T i).le) (Finset.mem_univ iStar)
  have h2 := Real.log_le_log (hedgeWeight_pos loss η T iStar) h1
  rwa [hedgeWeight, Real.log_exp] at h2

/-- Hoeffding-MGF per-round potential bound. -/
theorem hedge_potential_step_hoeffding (hK : 0 < K) {loss : Fin T → Fin K → ℝ}
    (hl : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (η : ℝ) (t : Fin T) :
    Real.log (hedgePotential loss η ((t : ℕ) + 1)) - Real.log (hedgePotential loss η t) ≤
      -η * hedgeRoundLoss loss η t + η ^ 2 / 8 := by
  rw [hedge_log_step hK]
  have hH := StatKit.StatisticalLearning.hoeffding_mgf_finite
    (hedgeProb_isProbDist hK loss η t) (loss t) (hl t) (-η)
  rw [neg_sq] at hH
  have he : hedgeFactor loss η t = Real.exp (-η * hedgeRoundLoss loss η t) *
      ∑ x, hedgeProb loss η t x *
        Real.exp (-η * (loss t x - ∑ y, hedgeProb loss η t y * loss t y)) := by
    rw [hedgeFactor, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← Real.exp_add, hedgeRoundLoss]
    congr 2
    ring
  rw [Real.log_le_iff_le_exp (hedgeFactor_pos hK loss η t), he, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le

/-- Telescoped potential upper bound. -/
theorem hedge_log_potential_le (hK : 0 < K) {loss : Fin T → Fin K → ℝ}
    (hl : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (η : ℝ) :
    Real.log (hedgePotential loss η T) - Real.log (K : ℝ) ≤
      -η * ∑ t : Fin T, hedgeRoundLoss loss η t + (T : ℝ) * (η ^ 2 / 8) := by
  rw [← hedge_log_telescope, Finset.mul_sum]
  have hcard : (T : ℝ) * (η ^ 2 / 8) = ∑ _t : Fin T, η ^ 2 / 8 := by simp
  rw [hcard, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => hedge_potential_step_hoeffding hK hl η t

/-- Hedge additive regret bound log K / η + η T / 8. -/
theorem hedge_regret_hoeffding (hK : 0 < K) {loss : Fin T → Fin K → ℝ}
    (hl : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) {η : ℝ} (hη : 0 < η) (iStar : Fin K) :
    ∑ t : Fin T, hedgeRoundLoss loss η t - cumLoss loss T iStar ≤
      Real.log (K : ℝ) / η + η * (T : ℝ) / 8 := by
  have hlo := hedge_log_potential_ge loss η iStar
  have hup := hedge_log_potential_le hK hl η
  have key : η * (∑ t : Fin T, hedgeRoundLoss loss η t - cumLoss loss T iStar) ≤
      Real.log (K : ℝ) + η * (η * (T : ℝ) / 8) := by nlinarith
  rw [div_add' _ _ _ hη.ne', le_div_iff₀ hη]
  linarith

/-- Hedge with a single expert has zero regret, for every learning rate. -/
theorem hedge_regret_single {loss : Fin T → Fin 1 → ℝ} (η : ℝ) (iStar : Fin 1) :
    ∑ t : Fin T, hedgeRoundLoss loss η t - cumLoss loss T iStar = 0 := by
  have hp : ∀ t : ℕ, hedgeProb loss η t 0 = 1 := by
    intro t
    have := hedgeProb_sum Nat.one_pos loss η t
    simpa using this
  rw [Fin.fin_one_eq_zero iStar, cumLoss_T]
  simp [hedgeRoundLoss, hp]

/-- Tuned learning rate η* = sqrt (8 log K / T): regret ≤ sqrt (T log K / 2). -/
theorem hedge_regret_optimal (hK : 0 < K) (hT : 0 < T) {loss : Fin T → Fin K → ℝ}
    (hl : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (iStar : Fin K) :
    ∑ t : Fin T, hedgeRoundLoss loss (Real.sqrt (8 * Real.log (K : ℝ) / (T : ℝ))) t -
        cumLoss loss T iStar ≤ Real.sqrt ((T : ℝ) * Real.log (K : ℝ) / 2) := by
  rcases Nat.lt_or_ge 1 K with hK2 | hK1
  · have hL : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast hK2)
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    set η := Real.sqrt (8 * Real.log (K : ℝ) / (T : ℝ)) with hηdef
    have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
    have hη2 : η ^ 2 = 8 * Real.log (K : ℝ) / T := Real.sq_sqrt (by positivity)
    refine (hedge_regret_hoeffding hK hl hη iStar).trans (le_of_eq ?_)
    have hLe : Real.log (K : ℝ) = η ^ 2 * T / 8 := by rw [hη2]; field_simp
    have h1 : Real.log (K : ℝ) / η + η * T / 8 = η * T / 4 := by
      rw [hLe]; field_simp; ring
    rw [h1, show (T : ℝ) * Real.log (K : ℝ) / 2 = (η * T / 4) ^ 2 by rw [hLe]; ring,
      Real.sqrt_sq (by positivity)]
  · obtain rfl : K = 1 := by omega
    rw [hedge_regret_single]
    exact Real.sqrt_nonneg _

/-- Chord bound from convexity of exp: exp (-η x) ≤ 1 - (1 - exp (-η)) x on [0, 1]. -/
theorem exp_neg_mul_le_chord (η : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-η * x) ≤ 1 - (1 - Real.exp (-η)) * x := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-η)) (by linarith : 0 ≤ 1 - x) hx0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  calc Real.exp (-η * x) = Real.exp (x * -η) := by ring_nf
    _ ≤ 1 - x + x * Real.exp (-η) := h
    _ = 1 - (1 - Real.exp (-η)) * x := by ring

theorem hedgeFactor_le_mult (hK : 0 < K) {loss : Fin T → Fin K → ℝ}
    (hl : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (η : ℝ) (t : Fin T) :
    hedgeFactor loss η t ≤ 1 - (1 - Real.exp (-η)) * hedgeRoundLoss loss η t := by
  calc hedgeFactor loss η t
      ≤ ∑ i : Fin K, hedgeProb loss η t i * (1 - (1 - Real.exp (-η)) * loss t i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (exp_neg_mul_le_chord η (hl t i).1 (hl t i).2) (hedgeProb_nonneg hK loss η t i)
    _ = ∑ i : Fin K, hedgeProb loss η t i -
          (1 - Real.exp (-η)) * hedgeRoundLoss loss η t := by
        rw [hedgeRoundLoss, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 1 - (1 - Real.exp (-η)) * hedgeRoundLoss loss η t := by rw [hedgeProb_sum hK]

/-- Multiplicative-weights small-loss bound (1 - exp (-η)) ∑ r ≤ η L* + log K. -/
theorem hedge_mult_bound (hK : 0 < K) {loss : Fin T → Fin K → ℝ}
    (hl : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (η : ℝ) (iStar : Fin K) :
    (1 - Real.exp (-η)) * (∑ t : Fin T, hedgeRoundLoss loss η t) ≤
      η * cumLoss loss T iStar + Real.log (K : ℝ) := by
  have hstep : ∀ t : Fin T,
      Real.log (hedgePotential loss η ((t : ℕ) + 1)) - Real.log (hedgePotential loss η t) ≤
        -((1 - Real.exp (-η)) * hedgeRoundLoss loss η t) := by
    intro t
    rw [hedge_log_step hK, Real.log_le_iff_le_exp (hedgeFactor_pos hK loss η t)]
    refine (hedgeFactor_le_mult hK hl η t).trans ?_
    linarith [Real.add_one_le_exp (-((1 - Real.exp (-η)) * hedgeRoundLoss loss η t))]
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin T))) => hstep t
  rw [hedge_log_telescope, Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  have hlo := hedge_log_potential_ge loss η iStar
  linarith

/-- Division form of the multiplicative bound. -/
theorem hedge_mult_bound_div (hK : 0 < K) {loss : Fin T → Fin K → ℝ}
    (hl : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) {η : ℝ} (hη : 0 < η) (iStar : Fin K) :
    ∑ t : Fin T, hedgeRoundLoss loss η t ≤
      (η * cumLoss loss T iStar + Real.log (K : ℝ)) / (1 - Real.exp (-η)) := by
  have hc : 0 < 1 - Real.exp (-η) := by
    have : Real.exp (-η) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  rw [le_div_iff₀ hc, mul_comm]
  exact hedge_mult_bound hK hl η iStar

/-- η ≤ (1 + η) (1 - exp (-η)) for 0 ≤ η (from 1 + η ≤ exp η). -/
theorem one_sub_exp_neg_ge (η : ℝ) : η ≤ (1 + η) * (1 - Real.exp (-η)) := by
  have h1 := Real.add_one_le_exp η
  have h2 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-η)
  nlinarith

/-- Small-loss corollary ∑ r ≤ (1 + η) (L* + log K / η) for every 0 < η. -/
theorem hedge_small_loss (hK : 0 < K) {loss : Fin T → Fin K → ℝ}
    (hl : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) {η : ℝ} (hη : 0 < η) (iStar : Fin K) :
    ∑ t : Fin T, hedgeRoundLoss loss η t ≤
      (1 + η) * (cumLoss loss T iStar + Real.log (K : ℝ) / η) := by
  have hm := hedge_mult_bound hK hl η iStar
  have hc := one_sub_exp_neg_ge η
  have hR : 0 ≤ ∑ t : Fin T, hedgeRoundLoss loss η t :=
    Finset.sum_nonneg fun t _ => hedgeRoundLoss_nonneg hK hl η t
  have e : η * (cumLoss loss T iStar + Real.log (K : ℝ) / η) =
      η * cumLoss loss T iStar + Real.log (K : ℝ) := by field_simp
  have key : η * ∑ t : Fin T, hedgeRoundLoss loss η t ≤
      η * ((1 + η) * (cumLoss loss T iStar + Real.log (K : ℝ) / η)) := by
    have h4 := mul_le_mul_of_nonneg_right hc hR
    have h5 := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ 1 + η)
    nlinarith
  exact le_of_mul_le_mul_left key hη


/-! ## 2. Online gradient descent on Fin d → ℝ -/

variable {d : ℕ}

def dot (u v : Fin d → ℝ) : ℝ := ∑ k : Fin d, u k * v k

def sqNorm (v : Fin d → ℝ) : ℝ := dot v v

theorem sqNorm_nonneg (v : Fin d → ℝ) : 0 ≤ sqNorm v := by
  unfold sqNorm dot
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg (v k)

theorem sqNorm_step (x g u : Fin d → ℝ) (η : ℝ) :
    sqNorm ((x - η • g) - u) = sqNorm (x - u) - 2 * η * dot g (x - u) + η ^ 2 * sqNorm g := by
  simp only [sqNorm, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- One-step non-expansive OGD lemma. -/
theorem ogd_one_step {x xNext g u : Fin d → ℝ} {η : ℝ} (hη : 0 < η)
    (h : sqNorm (xNext - u) ≤ sqNorm ((x - η • g) - u)) :
    dot g (x - u) ≤ (sqNorm (x - u) - sqNorm (xNext - u)) / (2 * η) + (η / 2) * sqNorm g := by
  rw [sqNorm_step] at h
  have e : (sqNorm (x - u) - sqNorm (xNext - u)) / (2 * η) + (η / 2) * sqNorm g =
      (sqNorm (x - u) - sqNorm (xNext - u) + η ^ 2 * sqNorm g) / (2 * η) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

/-- Constant-step linear OGD regret. -/
theorem ogd_linear_regret {T : ℕ} {x : Fin (T + 1) → (Fin d → ℝ)} {g : Fin T → (Fin d → ℝ)}
    {u : Fin d → ℝ} {η : ℝ} (hη : 0 < η)
    (hstep : ∀ t : Fin T, sqNorm (x t.succ - u) ≤ sqNorm ((x t.castSucc - η • g t) - u)) :
    ∑ t : Fin T, dot (g t) (x t.castSucc - u) ≤
      sqNorm (x 0 - u) / (2 * η) + (η / 2) * ∑ t : Fin T, sqNorm (g t) := by
  have h1 := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin T))) =>
    ogd_one_step hη (hstep t)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    fin_telescope (fun i => sqNorm (x i - u))] at h1
  have h2 := sqNorm_nonneg (x (Fin.last T) - u)
  have h3 : (sqNorm (x 0 - u) - sqNorm (x (Fin.last T) - u)) / (2 * η) ≤
      sqNorm (x 0 - u) / (2 * η) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

theorem sum_sqNorm_le {T : ℕ} {g : Fin T → (Fin d → ℝ)} {G : ℝ}
    (hg : ∀ t, sqNorm (g t) ≤ G ^ 2) : ∑ t : Fin T, sqNorm (g t) ≤ (T : ℝ) * G ^ 2 := by
  calc ∑ t : Fin T, sqNorm (g t) ≤ ∑ _t : Fin T, G ^ 2 := Finset.sum_le_sum fun t _ => hg t
    _ = (T : ℝ) * G ^ 2 := by simp

/-- Tuned constant step D / (G sqrt T): linear regret ≤ D G sqrt T. -/
theorem ogd_regret_optimal {T : ℕ} {x : Fin (T + 1) → (Fin d → ℝ)} {g : Fin T → (Fin d → ℝ)}
    {u : Fin d → ℝ} {D G : ℝ} (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hx0 : sqNorm (x 0 - u) ≤ D ^ 2) (hg : ∀ t, sqNorm (g t) ≤ G ^ 2)
    (hstep : ∀ t : Fin T, sqNorm (x t.succ - u) ≤
      sqNorm ((x t.castSucc - (D / (G * Real.sqrt (T : ℝ))) • g t) - u)) :
    ∑ t : Fin T, dot (g t) (x t.castSucc - u) ≤ D * G * Real.sqrt (T : ℝ) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set s := Real.sqrt (T : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hT0
  have hs2 : s ^ 2 = (T : ℝ) := Real.sq_sqrt hT0.le
  have hη : 0 < D / (G * s) := by positivity
  have h1 := ogd_linear_regret hη hstep
  have h2 : sqNorm (x 0 - u) / (2 * (D / (G * s))) ≤ D ^ 2 / (2 * (D / (G * s))) :=
    div_le_div_of_nonneg_right hx0 (by positivity)
  have h3 : (D / (G * s) / 2) * ∑ t : Fin T, sqNorm (g t) ≤ (D / (G * s) / 2) * ((T : ℝ) * G ^ 2) :=
    mul_le_mul_of_nonneg_left (sum_sqNorm_le hg) (by positivity)
  have h4 : D ^ 2 / (2 * (D / (G * s))) + (D / (G * s) / 2) * ((T : ℝ) * G ^ 2) = D * G * s := by
    rw [← hs2]; field_simp; ring
  linarith

/-- Convex-function corollary of the tuned OGD bound. -/
theorem ogd_convex_regret {T : ℕ} {x : Fin (T + 1) → (Fin d → ℝ)} {g : Fin T → (Fin d → ℝ)}
    {f : Fin T → (Fin d → ℝ) → ℝ} {u : Fin d → ℝ} {D G : ℝ} (hD : 0 < D) (hG : 0 < G)
    (hT : 0 < T) (hx0 : sqNorm (x 0 - u) ≤ D ^ 2) (hg : ∀ t, sqNorm (g t) ≤ G ^ 2)
    (hstep : ∀ t : Fin T, sqNorm (x t.succ - u) ≤
      sqNorm ((x t.castSucc - (D / (G * Real.sqrt (T : ℝ))) • g t) - u))
    (hsub : ∀ t, f t (x t.castSucc) - f t u ≤ dot (g t) (x t.castSucc - u)) :
    ∑ t : Fin T, (f t (x t.castSucc) - f t u) ≤ D * G * Real.sqrt (T : ℝ) :=
  (Finset.sum_le_sum fun t _ => hsub t).trans (ogd_regret_optimal hD hG hT hx0 hg hstep)

/-! ### Strongly convex OGD -/

/-- Step size 1 / (μ (t + 1)). -/
def ogdStep (μ : ℝ) (t : ℕ) : ℝ := 1 / (μ * ((t : ℝ) + 1))

theorem one_div_ogdStep (μ : ℝ) (t : ℕ) : 1 / ogdStep μ t = μ * ((t : ℝ) + 1) := by
  rw [ogdStep, one_div_one_div]

theorem ogdStep_telescope_zero (μ : ℝ) : 1 / ogdStep μ 0 - μ = 0 := by
  rw [one_div_ogdStep]; simp

theorem ogdStep_telescope (μ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    1 / ogdStep μ t - 1 / ogdStep μ (t - 1) - μ = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [one_div_ogdStep, one_div_ogdStep, Nat.add_sub_cancel]
  push_cast; ring

theorem ogdStep_pos {μ : ℝ} (hμ : 0 < μ) (t : ℕ) : 0 < ogdStep μ t := by
  unfold ogdStep; positivity

/-- **Strongly convex OGD harmonic regret.** -/
theorem ogd_strongly_convex_regret {T : ℕ} {x : Fin (T + 1) → (Fin d → ℝ)}
    {g : Fin T → (Fin d → ℝ)} {f : Fin T → (Fin d → ℝ) → ℝ} {u : Fin d → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hsc : ∀ t, f t (x t.castSucc) - f t u ≤
      dot (g t) (x t.castSucc - u) - (μ / 2) * sqNorm (x t.castSucc - u))
    (hstep : ∀ t : Fin T, sqNorm (x t.succ - u) ≤
      sqNorm ((x t.castSucc - ogdStep μ t • g t) - u)) :
    ∑ t : Fin T, (f t (x t.castSucc) - f t u) ≤
      (1 / (2 * μ)) * ∑ t : Fin T, sqNorm (g t) / ((t : ℝ) + 1) := by
  let b : Fin (T + 1) → ℝ := fun i => ((i : ℕ) : ℝ) * sqNorm (x i - u)
  have hper : ∀ t : Fin T, f t (x t.castSucc) - f t u ≤
      (μ / 2) * (b t.castSucc - b t.succ) + (1 / (2 * μ)) * (sqNorm (g t) / ((t : ℝ) + 1)) := by
    intro t
    have h1 := ogd_one_step (ogdStep_pos hμ t) (hstep t)
    have e1 : (sqNorm (x t.castSucc - u) - sqNorm (x t.succ - u)) / (2 * ogdStep μ t) =
        μ * ((t : ℝ) + 1) * (sqNorm (x t.castSucc - u) - sqNorm (x t.succ - u)) / 2 := by
      unfold ogdStep; field_simp
    have e2 : (ogdStep μ t / 2) * sqNorm (g t) = (1 / (2 * μ)) * (sqNorm (g t) / ((t : ℝ) + 1)) := by
      unfold ogdStep; field_simp
    have hb1 : b t.castSucc = (t : ℝ) * sqNorm (x t.castSucc - u) := by simp [b]
    have hb2 : b t.succ = ((t : ℝ) + 1) * sqNorm (x t.succ - u) := by simp [b]
    rw [e1, e2] at h1
    rw [hb1, hb2]
    have h2 := hsc t
    nlinarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin T))) => hper t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, fin_telescope] at hsum
  have hb0 : b 0 = 0 := by simp [b]
  have hbT : 0 ≤ b (Fin.last T) := mul_nonneg (Nat.cast_nonneg _) (sqNorm_nonneg _)
  have : (μ / 2) * (b 0 - b (Fin.last T)) ≤ 0 := by
    rw [hb0]; nlinarith
  linarith

/-- Strongly convex OGD under bounded gradients. -/
theorem ogd_strongly_convex_regret_bounded {T : ℕ} {x : Fin (T + 1) → (Fin d → ℝ)}
    {g : Fin T → (Fin d → ℝ)} {f : Fin T → (Fin d → ℝ) → ℝ} {u : Fin d → ℝ} {μ G : ℝ}
    (hμ : 0 < μ) (hg : ∀ t, sqNorm (g t) ≤ G ^ 2)
    (hsc : ∀ t, f t (x t.castSucc) - f t u ≤
      dot (g t) (x t.castSucc - u) - (μ / 2) * sqNorm (x t.castSucc - u))
    (hstep : ∀ t : Fin T, sqNorm (x t.succ - u) ≤
      sqNorm ((x t.castSucc - ogdStep μ t • g t) - u)) :
    ∑ t : Fin T, (f t (x t.castSucc) - f t u) ≤
      (G ^ 2 / (2 * μ)) * ∑ t : Fin T, (1 : ℝ) / ((t : ℝ) + 1) := by
  refine (ogd_strongly_convex_regret hμ hsc hstep).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  rw [div_mul_div_comm, div_mul_div_comm, one_mul, mul_one]
  exact div_le_div_of_nonneg_right (hg t) (by positivity)

/-- Harmonic bound on ranges. -/
theorem harmonic_range_le : ∀ n : ℕ, 0 < n →
    ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 + Real.log (n : ℝ)
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simp
  | (n + 2), _ => by
    have ih := harmonic_range_le (n + 1) (Nat.succ_pos n)
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos hn hn2)
    rw [Real.log_div hn.ne' hn2.ne'] at hl
    have e : ((n : ℝ) + 1) / ((n : ℝ) + 2) - 1 = -(1 / ((n : ℝ) + 2)) := by
      field_simp; ring
    push_cast at ih ⊢
    have e2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [e2]
    linarith

/-- Harmonic bound ∑_{t < T} 1 / (t + 1) ≤ 1 + log T. -/
theorem harmonic_le_one_add_log {T : ℕ} (hT : 0 < T) :
    ∑ t : Fin T, (1 : ℝ) / ((t : ℝ) + 1) ≤ 1 + Real.log (T : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (1 : ℝ) / ((i : ℝ) + 1)) T]
  exact harmonic_range_le T hT

/-- Strongly convex OGD: O(log T) regret. -/
theorem ogd_strongly_convex_log_regret {T : ℕ} (hT : 0 < T) {x : Fin (T + 1) → (Fin d → ℝ)}
    {g : Fin T → (Fin d → ℝ)} {f : Fin T → (Fin d → ℝ) → ℝ} {u : Fin d → ℝ} {μ G : ℝ}
    (hμ : 0 < μ) (hg : ∀ t, sqNorm (g t) ≤ G ^ 2)
    (hsc : ∀ t, f t (x t.castSucc) - f t u ≤
      dot (g t) (x t.castSucc - u) - (μ / 2) * sqNorm (x t.castSucc - u))
    (hstep : ∀ t : Fin T, sqNorm (x t.succ - u) ≤
      sqNorm ((x t.castSucc - ogdStep μ t • g t) - u)) :
    ∑ t : Fin T, (f t (x t.castSucc) - f t u) ≤ (G ^ 2 / (2 * μ)) * (1 + Real.log (T : ℝ)) :=
  (ogd_strongly_convex_regret_bounded hμ hg hsc hstep).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log hT) (by positivity))

/-! ## 3. Be-the-leader, FTL, FTRL -/

variable {α : Type*}

/-- Core FTRL induction on prefixes. -/
theorem ftrl_prefix {T : ℕ} {S : Set α} {f : Fin T → α → ℝ} {R : α → ℝ} {x : Fin (T + 1) → α}
    (h0 : ∀ u ∈ S, R (x 0) ≤ R u)
    (hx : ∀ t : Fin T, x t.succ ∈ S ∧ ∀ u ∈ S,
      R (x t.succ) + ∑ s : Fin T, (if (s : ℕ) ≤ t then f s (x t.succ) else 0) ≤
        R u + ∑ s : Fin T, (if (s : ℕ) ≤ t then f s u else 0)) :
    ∀ n, n ≤ T → ∀ u ∈ S,
      R (x 0) + ∑ s : Fin T, (if (s : ℕ) < n then f s (x s.succ) else 0) ≤
        R u + ∑ s : Fin T, (if (s : ℕ) < n then f s u else 0) := by
  intro n
  induction n with
  | zero => intro _ u hu; simpa using h0 u hu
  | succ n ih =>
    intro hn u hu
    have hnT : n < T := by omega
    set t : Fin T := ⟨n, hnT⟩ with ht
    have ih' := ih (by omega) (x t.succ) (hx t).1
    have hl := (hx t).2 u hu
    rw [sum_ite_le_eq_lt_succ (fun s => f s (x t.succ)) n,
      sum_ite_le_eq_lt_succ (fun s => f s u) n] at hl
    rw [sum_ite_lt_succ (fun s => f s (x s.succ)) n hnT, sum_ite_lt_succ (fun s => f s u) n hnT]
    rw [sum_ite_lt_succ (fun s => f s (x t.succ)) n hnT,
      sum_ite_lt_succ (fun s => f s u) n hnT] at hl
    simp only [← ht] at hl ⊢
    linarith

/-- **Exact FTRL regret bound.** -/
theorem ftrl_regret_bound {T : ℕ} {S : Set α} {f : Fin T → α → ℝ} {R : α → ℝ}
    {x : Fin (T + 1) → α} (h0 : ∀ u ∈ S, R (x 0) ≤ R u)
    (hx : ∀ t : Fin T, x t.succ ∈ S ∧ ∀ u ∈ S,
      R (x t.succ) + ∑ s : Fin T, (if (s : ℕ) ≤ t then f s (x t.succ) else 0) ≤
        R u + ∑ s : Fin T, (if (s : ℕ) ≤ t then f s u else 0)) :
    ∀ u ∈ S, ∑ t : Fin T, f t (x t.castSucc) - ∑ t : Fin T, f t u ≤
      (R u - R (x 0)) + ∑ t : Fin T, (f t (x t.castSucc) - f t (x t.succ)) := by
  intro u hu
  have h := ftrl_prefix h0 hx T le_rfl u hu
  rw [sum_ite_lt_top (fun s => f s (x s.succ)), sum_ite_lt_top (fun s => f s u)] at h
  rw [Finset.sum_sub_distrib]
  linarith

/-- **Be-the-leader lemma.** -/
theorem be_the_leader {T : ℕ} {S : Set α} {f : Fin T → α → ℝ} {x : Fin (T + 1) → α}
    (hx : ∀ t : Fin T, x t.succ ∈ S ∧ ∀ u ∈ S,
      ∑ s : Fin T, (if (s : ℕ) ≤ t then f s (x t.succ) else 0) ≤
        ∑ s : Fin T, (if (s : ℕ) ≤ t then f s u else 0)) :
    ∀ u ∈ S, ∑ t : Fin T, f t (x t.succ) ≤ ∑ t : Fin T, f t u := by
  intro u hu
  have h := ftrl_prefix (R := fun _ => (0 : ℝ)) (fun _ _ => le_rfl)
    (fun t => ⟨(hx t).1, fun v hv => by simpa using (hx t).2 v hv⟩) T le_rfl u hu
  rw [sum_ite_lt_top (fun s => f s (x s.succ)), sum_ite_lt_top (fun s => f s u)] at h
  simpa using h

/-- **FTL regret ≤ stability.** -/
theorem ftl_regret_le_stability {T : ℕ} {S : Set α} {f : Fin T → α → ℝ} {x : Fin (T + 1) → α}
    (hx : ∀ t : Fin T, x t.succ ∈ S ∧ ∀ u ∈ S,
      ∑ s : Fin T, (if (s : ℕ) ≤ t then f s (x t.succ) else 0) ≤
        ∑ s : Fin T, (if (s : ℕ) ≤ t then f s u else 0)) :
    ∀ u ∈ S, ∑ t : Fin T, f t (x t.castSucc) - ∑ t : Fin T, f t u ≤
      ∑ t : Fin T, (f t (x t.castSucc) - f t (x t.succ)) := by
  intro u hu
  have h := be_the_leader hx u hu
  rw [Finset.sum_sub_distrib]
  linarith

/-! ## 4. Online-to-batch conversion -/

/-- The averaged iterate (1 / T) ∑ x t (written with the scalar action). -/
def avgIterate {T : ℕ} (x : Fin T → (Fin d → ℝ)) : Fin d → ℝ := (T : ℝ)⁻¹ • ∑ t : Fin T, x t

/-- **Online-to-batch excess risk.** -/
theorem online_to_batch_excess_risk {T : ℕ} (hT : 0 < T) {F : (Fin d → ℝ) → ℝ}
    {x : Fin T → (Fin d → ℝ)} (hconv : F (avgIterate x) ≤ (∑ t : Fin T, F (x t)) / (T : ℝ))
    (u : Fin d → ℝ) :
    F (avgIterate x) - F u ≤ (∑ t : Fin T, (F (x t) - F u)) / (T : ℝ) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have e : (∑ t : Fin T, (F (x t) - F u)) / (T : ℝ) = (∑ t : Fin T, F (x t)) / (T : ℝ) - F u := by
    rw [Finset.sum_sub_distrib]; simp; field_simp
  rw [e]; linarith

/-- **Online-to-batch with OGD**: excess risk ≤ D G / sqrt T. -/
theorem online_to_batch_ogd {T : ℕ} {x : Fin (T + 1) → (Fin d → ℝ)} {g : Fin T → (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ} {D G : ℝ} (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hx0 : sqNorm (x 0 - u) ≤ D ^ 2) (hg : ∀ t, sqNorm (g t) ≤ G ^ 2)
    (hstep : ∀ t : Fin T, sqNorm (x t.succ - u) ≤
      sqNorm ((x t.castSucc - (D / (G * Real.sqrt (T : ℝ))) • g t) - u))
    (hsub : ∀ t : Fin T, F (x t.castSucc) - F u ≤ dot (g t) (x t.castSucc - u))
    (hconv : F (avgIterate (fun t : Fin T => x t.castSucc)) ≤
      (∑ t : Fin T, F (x t.castSucc)) / (T : ℝ)) :
    F (avgIterate (fun t : Fin T => x t.castSucc)) - F u ≤ D * G / Real.sqrt (T : ℝ) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have h1 := online_to_batch_excess_risk hT hconv u
  have h2 := ogd_convex_regret (f := fun _ => F) hD hG hT hx0 hg hstep hsub
  have hs0 : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT0
  have hs2 : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT0.le
  have h3 : (∑ t : Fin T, (F (x t.castSucc) - F u)) / (T : ℝ) ≤
      D * G * Real.sqrt (T : ℝ) / (T : ℝ) := div_le_div_of_nonneg_right h2 hT0.le
  have e : D * G * Real.sqrt (T : ℝ) / (T : ℝ) = D * G / Real.sqrt (T : ℝ) := by
    rw [div_eq_div_iff hT0.ne' hs0.ne']; linear_combination (D * G) * hs2
  linarith

/-! ## 5. Concrete examples -/

theorem ex_sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Two experts, four rounds: tuned Hedge regret ≤ sqrt (2 log 2). -/
theorem ex_hedge_two_experts {loss : Fin 4 → Fin 2 → ℝ}
    (hl : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (iStar : Fin 2) :
    ∑ t : Fin 4, hedgeRoundLoss loss (Real.sqrt (8 * Real.log ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))) t -
        cumLoss loss 4 iStar ≤ Real.sqrt (2 * Real.log 2) := by
  refine (hedge_regret_optimal (by norm_num) (by norm_num) hl iStar).trans (le_of_eq ?_)
  congr 1
  push_cast
  ring

theorem ex_hedge_bound_pos : 0 < Real.sqrt (2 * Real.log 2) :=
  Real.sqrt_pos.2 (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith)

theorem ex_hedge_bound_lt : Real.sqrt (2 * Real.log 2) < 6 / 5 := by
  rw [Real.sqrt_lt' (by norm_num)]
  have := Real.log_two_lt_d9
  norm_num at this ⊢
  linarith

/-- OGD with D = G = 1, T = 4: optimal bound D G sqrt T = 2. -/
theorem ex_ogd_bound_value : (1 : ℝ) * 1 * Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
  push_cast; rw [ex_sqrt_four]; ring

theorem ex_ogd_regret {x : Fin 5 → (Fin d → ℝ)} {g : Fin 4 → (Fin d → ℝ)} {u : Fin d → ℝ}
    (hx0 : sqNorm (x 0 - u) ≤ 1 ^ 2) (hg : ∀ t, sqNorm (g t) ≤ 1 ^ 2)
    (hstep : ∀ t : Fin 4, sqNorm (x t.succ - u) ≤
      sqNorm ((x t.castSucc - ((1 : ℝ) / (1 * Real.sqrt ((4 : ℕ) : ℝ))) • g t) - u)) :
    ∑ t : Fin 4, dot (g t) (x t.castSucc - u) ≤ 2 := by
  have h := ogd_regret_optimal (T := 4) one_pos one_pos (by norm_num) hx0 hg hstep
  rwa [ex_ogd_bound_value] at h

/-- Online-to-batch value D G / sqrt T = 1 / 2 at D = G = 1, T = 4. -/
theorem ex_online_to_batch_value : (1 : ℝ) * 1 / Real.sqrt ((4 : ℕ) : ℝ) = 1 / 2 := by
  push_cast; rw [ex_sqrt_four]; ring

theorem ex_online_to_batch {x : Fin 5 → (Fin d → ℝ)} {g : Fin 4 → (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
    (hx0 : sqNorm (x 0 - u) ≤ 1 ^ 2) (hg : ∀ t, sqNorm (g t) ≤ 1 ^ 2)
    (hstep : ∀ t : Fin 4, sqNorm (x t.succ - u) ≤
      sqNorm ((x t.castSucc - ((1 : ℝ) / (1 * Real.sqrt ((4 : ℕ) : ℝ))) • g t) - u))
    (hsub : ∀ t : Fin 4, F (x t.castSucc) - F u ≤ dot (g t) (x t.castSucc - u))
    (hconv : F (avgIterate (fun t : Fin 4 => x t.castSucc)) ≤
      (∑ t : Fin 4, F (x t.castSucc)) / ((4 : ℕ) : ℝ)) :
    F (avgIterate (fun t : Fin 4 => x t.castSucc)) - F u ≤ 1 / 2 := by
  have h := online_to_batch_ogd (T := 4) one_pos one_pos (by norm_num) hx0 hg hstep hsub hconv
  rwa [ex_online_to_batch_value] at h

/-- Harmonic sum at T = 4 is 25 / 12. -/
theorem ex_harmonic_four : ∑ t : Fin 4, (1 : ℝ) / ((t : ℝ) + 1) = 25 / 12 := by
  simp [Fin.sum_univ_four]; norm_num

/-- Strongly convex OGD, T = 4, μ = 1, G = 2: harmonic bound 25 / 6. -/
theorem ex_strongly_convex_value :
    ((2 : ℝ) ^ 2 / (2 * 1)) * ∑ t : Fin 4, (1 : ℝ) / ((t : ℝ) + 1) = 25 / 6 := by
  rw [ex_harmonic_four]; norm_num

theorem ex_strongly_convex_regret {x : Fin 5 → (Fin d → ℝ)} {g : Fin 4 → (Fin d → ℝ)}
    {f : Fin 4 → (Fin d → ℝ) → ℝ} {u : Fin d → ℝ} (hg : ∀ t, sqNorm (g t) ≤ 2 ^ 2)
    (hsc : ∀ t, f t (x t.castSucc) - f t u ≤
      dot (g t) (x t.castSucc - u) - (1 / 2) * sqNorm (x t.castSucc - u))
    (hstep : ∀ t : Fin 4, sqNorm (x t.succ - u) ≤
      sqNorm ((x t.castSucc - ogdStep 1 t • g t) - u)) :
    ∑ t : Fin 4, (f t (x t.castSucc) - f t u) ≤ 25 / 6 := by
  have h := ogd_strongly_convex_regret_bounded (μ := 1) one_pos hg hsc hstep
  rwa [ex_strongly_convex_value] at h

theorem ex_one_sub_exp_neg_one_lt_one : 1 - Real.exp (-1) < 1 := by
  have := Real.exp_pos (-1); linarith

end
end StatKit.OnlineLearning
