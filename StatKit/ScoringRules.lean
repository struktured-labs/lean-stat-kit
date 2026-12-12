import Mathlib

/-!
# StatKit.ScoringRules: proper scoring rules, Bregman divergences, calibration, fully verified

* Proper and strictly proper scoring rules on a finite outcome space (loss orientation): the
  Brier score with its exact decomposition (1 - ∑ p²) + ∑ (q - p)², the logarithmic score with
  the exact entropy + KL decomposition (strictly proper on positive distributions), the
  spherical score with an exact gap identity (strictly proper), and closure under nonnegative
  linear combinations and outcome-only shifts.
* Exact Bregman divergences for supplied (Φ, ∇Φ): self / nonnegativity / zero iff, the exact
  three-point identity, the exact centroid identity and centroid optimality, the exact Savage
  representation of every (strictly) proper score from a (strictly) convex Φ, and the squared
  L² and KL instances.
* The exact Murphy reliability-resolution-uncertainty decomposition of the binned Brier score,
  recalibration improvement, and the Cauchy-Schwarz link ECE² ≤ reliability.
* Exact Kelly / horse-race log-growth optimality: growth gap = KL.
* Concrete examples.
-/

namespace StatKit.ScoringRules

open Finset

noncomputable section

set_option linter.unusedSectionVars false

/-! ## 1. Proper scoring rules -/

section Proper

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A probability vector on a finite outcome space. -/
def IsProbDist (p : Ω → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1)

/-- A strictly positive probability vector. -/
def IsPosProbDist (p : Ω → ℝ) : Prop := (∀ x, 0 < p x) ∧ (∑ x, p x = 1)

theorem IsPosProbDist.toProbDist {p : Ω → ℝ} (h : IsPosProbDist p) : IsProbDist p :=
  ⟨fun x => (h.1 x).le, h.2⟩

theorem IsProbDist.le_one {p : Ω → ℝ} (hp : IsProbDist p) (x : Ω) : p x ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)

/-- Expected loss of reporting q when outcomes follow p. -/
def expScore (S : (Ω → ℝ) → Ω → ℝ) (p q : Ω → ℝ) : ℝ := ∑ x : Ω, p x * S q x

/-- Proper (loss orientation): truthful reporting minimizes expected loss. -/
def IsProper (S : (Ω → ℝ) → Ω → ℝ) : Prop :=
  ∀ p q : Ω → ℝ, IsProbDist p → IsProbDist q → expScore S p p ≤ expScore S p q

/-- Strictly proper: truthful reporting is the unique minimizer. -/
def IsStrictlyProper (S : (Ω → ℝ) → Ω → ℝ) : Prop :=
  IsProper S ∧ ∀ p q : Ω → ℝ, IsProbDist p → IsProbDist q →
    (expScore S p q = expScore S p p ↔ q = p)

/-- Sum of squared differences vanishes iff the vectors agree. -/
theorem sum_sq_sub_eq_zero_iff (p q : Ω → ℝ) : ∑ y, (q y - p y) ^ 2 = 0 ↔ q = p := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    funext y
    have h1 := (pow_eq_zero_iff two_ne_zero).1 (h y (Finset.mem_univ y))
    linarith
  · rintro rfl y _
    simp

theorem sum_sq_sub_nonneg (p q : Ω → ℝ) : 0 ≤ ∑ y, (q y - p y) ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### Brier score -/

/-- Multiclass Brier loss. -/
def brierLoss (q : Ω → ℝ) (x : Ω) : ℝ := ∑ y, (q y - (if y = x then 1 else 0)) ^ 2

theorem brierLoss_nonneg (q : Ω → ℝ) (x : Ω) : 0 ≤ brierLoss q x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem brierLoss_expand (q : Ω → ℝ) (x : Ω) :
    brierLoss q x = ∑ y, (q y) ^ 2 - 2 * q x + 1 := by
  have h : ∀ y, (q y - (if y = x then (1 : ℝ) else 0)) ^ 2 =
      (q y) ^ 2 - 2 * (if y = x then q y else 0) + (if y = x then 1 else 0) := by
    intro y
    split_ifs <;> ring
  unfold brierLoss
  rw [Finset.sum_congr rfl (fun y _ => h y), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

theorem brierLoss_le_two {q : Ω → ℝ} (hq : IsProbDist q) (x : Ω) : brierLoss q x ≤ 2 := by
  rw [brierLoss_expand]
  have h1 : ∑ y, q y ^ 2 ≤ ∑ y, q y :=
    Finset.sum_le_sum fun y _ => by nlinarith [hq.1 y, hq.le_one y]
  rw [hq.2] at h1
  nlinarith [hq.1 x]

/-- Exact Brier decomposition: expected loss = uncertainty (1 - ∑ p²) + squared error. -/
theorem expScore_brier_eq {p : Ω → ℝ} (hp : IsProbDist p) (q : Ω → ℝ) :
    expScore brierLoss p q = (1 - ∑ y, (p y) ^ 2) + ∑ y, (q y - p y) ^ 2 := by
  unfold expScore
  simp_rw [brierLoss_expand]
  have e1 : ∑ x, p x * (∑ y, q y ^ 2 - 2 * q x + 1) =
      (∑ y, q y ^ 2) * ∑ x, p x - 2 * ∑ x, p x * q x + ∑ x, p x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ y, (q y - p y) ^ 2 = ∑ y, q y ^ 2 - 2 * ∑ y, p y * q y + ∑ y, p y ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2, hp.2]
  ring

theorem expScore_brier_self {p : Ω → ℝ} (hp : IsProbDist p) :
    expScore brierLoss p p = 1 - ∑ y, (p y) ^ 2 := by
  rw [expScore_brier_eq hp]
  simp

/-- Brier excess loss is exactly the squared Euclidean distance. -/
theorem expScore_brier_gap {p : Ω → ℝ} (hp : IsProbDist p) (q : Ω → ℝ) :
    expScore brierLoss p q = expScore brierLoss p p + ∑ y, (q y - p y) ^ 2 := by
  rw [expScore_brier_eq hp, expScore_brier_self hp]

theorem brier_proper : IsProper (brierLoss (Ω := Ω)) := by
  intro p q hp _
  rw [expScore_brier_gap hp q]
  linarith [sum_sq_sub_nonneg p q]

theorem brier_strictly_proper : IsStrictlyProper (brierLoss (Ω := Ω)) := by
  refine ⟨brier_proper, fun p q hp _ => ?_⟩
  rw [expScore_brier_gap hp q]
  constructor
  · intro h
    exact (sum_sq_sub_eq_zero_iff p q).1 (by linarith)
  · intro h
    rw [(sum_sq_sub_eq_zero_iff p q).2 h, add_zero]

/-- Binary Brier loss for forecast probability q and outcome y. -/
def binBrierLoss (q y : ℝ) : ℝ := (q - y) ^ 2

/-- Expected binary Brier loss under success probability p. -/
def binExpBrier (p q : ℝ) : ℝ := p * binBrierLoss q 1 + (1 - p) * binBrierLoss q 0

theorem binBrier_decomp (p q : ℝ) :
    p * (q - 1) ^ 2 + (1 - p) * (q - 0) ^ 2 = p * (1 - p) + (q - p) ^ 2 := by
  ring

theorem binExpBrier_eq (p q : ℝ) : binExpBrier p q = p * (1 - p) + (q - p) ^ 2 := by
  unfold binExpBrier binBrierLoss
  ring

theorem binExpBrier_le (p q : ℝ) : binExpBrier p p ≤ binExpBrier p q := by
  rw [binExpBrier_eq, binExpBrier_eq]
  nlinarith [sq_nonneg (q - p)]

/-! ### Logarithmic score -/

/-- Logarithmic loss. -/
def logLoss (q : Ω → ℝ) (x : Ω) : ℝ := -Real.log (q x)

/-- Shannon entropy (nats). -/
def shannonEntropy (p : Ω → ℝ) : ℝ := -∑ x, p x * Real.log (p x)

/-- Kullback-Leibler divergence (nats). -/
def klDiv (p q : Ω → ℝ) : ℝ := ∑ x, p x * Real.log (p x / q x)

/-- Exact log-score decomposition: expected loss = entropy + KL. -/
theorem expScore_logLoss_eq {p q : Ω → ℝ} (hp : IsPosProbDist p) (hq : IsPosProbDist q) :
    expScore logLoss p q = shannonEntropy p + klDiv p q := by
  unfold expScore logLoss shannonEntropy klDiv
  have h : ∀ x, p x * Real.log (p x / q x) = p x * Real.log (p x) - p x * Real.log (q x) :=
    fun x => by rw [Real.log_div (hp.1 x).ne' (hq.1 x).ne']; ring
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_sub_distrib]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

/-- Pointwise Gibbs bound a - b ≤ a log (a / b). -/
theorem kl_term_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a - b ≤ a * Real.log (a / b) := by
  have h1 : Real.log (a / b) = -Real.log (b / a) := by rw [← Real.log_inv, inv_div]
  have h2 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have h3 : a * (b / a) = b := by field_simp
  rw [h1]
  nlinarith

theorem kl_term_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  have h1 : Real.log (a / b) = -Real.log (b / a) := by rw [← Real.log_inv, inv_div]
  have hne : b / a ≠ 1 := fun h => hab ((div_eq_one_iff_eq ha.ne').1 h).symm
  have h2 := Real.log_lt_sub_one_of_pos (div_pos hb ha) hne
  have h3 : a * (b / a) = b := by field_simp
  rw [h1]
  nlinarith

theorem klDiv_nonneg {p q : Ω → ℝ} (hp : IsPosProbDist p) (hq : IsPosProbDist q) :
    0 ≤ klDiv p q := by
  have h : ∑ x, (p x - q x) ≤ klDiv p q :=
    Finset.sum_le_sum fun x _ => kl_term_ge (hp.1 x) (hq.1 x)
  rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self] at h
  exact h

theorem klDiv_self {p : Ω → ℝ} (hp : ∀ x, 0 < p x) : klDiv p p = 0 := by
  unfold klDiv
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [div_self (hp x).ne', Real.log_one, mul_zero]

theorem klDiv_pos_of_ne {p q : Ω → ℝ} (hp : IsPosProbDist p) (hq : IsPosProbDist q)
    (hne : q ≠ p) : 0 < klDiv p q := by
  obtain ⟨x, hx⟩ : ∃ x, p x ≠ q x := by
    by_contra h
    push Not at h
    exact hne (funext fun x => (h x).symm)
  have h : ∑ x, (p x - q x) < klDiv p q :=
    Finset.sum_lt_sum (fun x _ => kl_term_ge (hp.1 x) (hq.1 x))
      ⟨x, Finset.mem_univ x, kl_term_gt (hp.1 x) (hq.1 x) hx⟩
  rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self] at h
  exact h

theorem klDiv_eq_zero_iff {p q : Ω → ℝ} (hp : IsPosProbDist p) (hq : IsPosProbDist q) :
    klDiv p q = 0 ↔ q = p := by
  constructor
  · intro h
    by_contra hne
    exact (klDiv_pos_of_ne hp hq hne).ne' h
  · rintro rfl
    exact klDiv_self hp.1

theorem expScore_logLoss_self {p : Ω → ℝ} (hp : IsPosProbDist p) :
    expScore logLoss p p = shannonEntropy p := by
  rw [expScore_logLoss_eq hp hp, klDiv_self hp.1, add_zero]

/-- Strict propriety of the log score on positive distributions. -/
theorem logLoss_strictly_proper_pos {p q : Ω → ℝ} (hp : IsPosProbDist p)
    (hq : IsPosProbDist q) :
    expScore logLoss p p ≤ expScore logLoss p q ∧
      (expScore logLoss p q = expScore logLoss p p ↔ q = p) := by
  rw [expScore_logLoss_eq hp hq, expScore_logLoss_self hp]
  refine ⟨by linarith [klDiv_nonneg hp hq], ?_⟩
  rw [← klDiv_eq_zero_iff hp hq]
  constructor
  · intro h; linarith
  · intro h; rw [h, add_zero]

/-! ### Spherical score -/

/-- Spherical loss (negated spherical score). -/
def sphericalLoss (q : Ω → ℝ) (x : Ω) : ℝ := -q x / Real.sqrt (∑ y, (q y) ^ 2)

theorem sum_sq_pos_of_prob {q : Ω → ℝ} (hq : IsProbDist q) : 0 < ∑ y, (q y) ^ 2 := by
  rcases (Finset.sum_nonneg (fun y _ => sq_nonneg (q y))).lt_or_eq with h | h
  · exact h
  · exfalso
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (q y))).1 h.symm
    have h1 : ∑ y, q y = 0 :=
      Finset.sum_eq_zero fun y hy => (pow_eq_zero_iff two_ne_zero).1 (h0 y hy)
    rw [hq.2] at h1
    norm_num at h1

theorem sqrt_sum_sq_pos {q : Ω → ℝ} (hq : IsProbDist q) : 0 < Real.sqrt (∑ y, (q y) ^ 2) :=
  Real.sqrt_pos.2 (sum_sq_pos_of_prob hq)

theorem expScore_spherical (p q : Ω → ℝ) :
    expScore sphericalLoss p q = -(∑ x, p x * q x) / Real.sqrt (∑ y, (q y) ^ 2) := by
  unfold expScore sphericalLoss
  have h : ∀ x, p x * (-q x / Real.sqrt (∑ y, (q y) ^ 2)) =
      -(p x * q x) / Real.sqrt (∑ y, (q y) ^ 2) := fun x => by ring
  rw [Finset.sum_congr rfl (fun x _ => h x), ← Finset.sum_div, Finset.sum_neg_distrib]

theorem expScore_spherical_self {p : Ω → ℝ} (hp : IsProbDist p) :
    expScore sphericalLoss p p = -Real.sqrt (∑ y, (p y) ^ 2) := by
  rw [expScore_spherical]
  have hs := sqrt_sum_sq_pos hp
  have e : ∑ x, p x * p x = ∑ y, (p y) ^ 2 := Finset.sum_congr rfl fun x _ => by ring
  rw [e, neg_div, neg_inj, div_eq_iff hs.ne', Real.mul_self_sqrt (sum_sq_pos_of_prob hp).le]

theorem spherical_alg (A B s a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hA : A = a ^ 2)
    (hB : B = b ^ 2) :
    -s / b - -a = a / 2 * (A / a ^ 2 - 2 * s / (a * b) + B / b ^ 2) := by
  subst hA hB
  field_simp
  ring

/-- Exact spherical gap: excess loss = (‖p‖ / 2) ‖p / ‖p‖ - q / ‖q‖‖². -/
theorem spherical_gap {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    expScore sphericalLoss p q - expScore sphericalLoss p p =
      Real.sqrt (∑ y, (p y) ^ 2) / 2 *
        ∑ x, (p x / Real.sqrt (∑ y, (p y) ^ 2) - q x / Real.sqrt (∑ y, (q y) ^ 2)) ^ 2 := by
  rw [expScore_spherical, expScore_spherical_self hp]
  have e : ∑ x, (p x / Real.sqrt (∑ y, (p y) ^ 2) - q x / Real.sqrt (∑ y, (q y) ^ 2)) ^ 2 =
      (∑ x, (p x) ^ 2) / Real.sqrt (∑ y, (p y) ^ 2) ^ 2 -
        2 * (∑ x, p x * q x) / (Real.sqrt (∑ y, (p y) ^ 2) * Real.sqrt (∑ y, (q y) ^ 2)) +
        (∑ x, (q x) ^ 2) / Real.sqrt (∑ y, (q y) ^ 2) ^ 2 := by
    simp only [Finset.sum_div, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  exact spherical_alg _ _ _ _ _ (sqrt_sum_sq_pos hp) (sqrt_sum_sq_pos hq)
    (Real.sq_sqrt (sum_sq_pos_of_prob hp).le).symm (Real.sq_sqrt (sum_sq_pos_of_prob hq).le).symm

theorem spherical_proper : IsProper (sphericalLoss (Ω := Ω)) := by
  intro p q hp hq
  have hg := spherical_gap hp hq
  have h1 : 0 ≤ Real.sqrt (∑ y, (p y) ^ 2) / 2 *
      ∑ x, (p x / Real.sqrt (∑ y, (p y) ^ 2) - q x / Real.sqrt (∑ y, (q y) ^ 2)) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  linarith

/-- Strict propriety of the spherical score. -/
theorem spherical_strictly_proper : IsStrictlyProper (sphericalLoss (Ω := Ω)) := by
  refine ⟨spherical_proper, fun p q hp hq => ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  have hg := spherical_gap hp hq
  rw [h, sub_self] at hg
  have ha := sqrt_sum_sq_pos hp
  have hb := sqrt_sum_sq_pos hq
  set a := Real.sqrt (∑ y, (p y) ^ 2) with ha_def
  set b := Real.sqrt (∑ y, (q y) ^ 2) with hb_def
  have hsum : ∑ x, (p x / a - q x / b) ^ 2 = 0 := by
    rcases mul_eq_zero.1 hg.symm with h1 | h1
    · exfalso; linarith
    · exact h1
  have hpt : ∀ x, q x = (b / a) * p x := by
    intro x
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hsum x
      (Finset.mem_univ x)
    have h2 : p x / a - q x / b = 0 := (pow_eq_zero_iff two_ne_zero).1 h0
    have h3 : q x / b = p x / a := by linarith
    calc q x = b * (q x / b) := by field_simp
      _ = b * (p x / a) := by rw [h3]
      _ = (b / a) * p x := by ring
  have hc : ∑ x, q x = (b / a) * ∑ x, p x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => hpt x
  rw [hp.2, hq.2, mul_one] at hc
  funext x
  rw [hpt x, ← hc, one_mul]

/-! ### Closure properties -/

theorem expScore_lin (a b : ℝ) (S₁ S₂ : (Ω → ℝ) → Ω → ℝ) (p q : Ω → ℝ) :
    expScore (a • S₁ + b • S₂) p q = a * expScore S₁ p q + b * expScore S₂ p q := by
  unfold expScore
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem proper_lin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {S₁ S₂ : (Ω → ℝ) → Ω → ℝ}
    (h₁ : IsProper S₁) (h₂ : IsProper S₂) : IsProper (a • S₁ + b • S₂) := by
  intro p q hp hq
  rw [expScore_lin, expScore_lin]
  have e1 := mul_le_mul_of_nonneg_left (h₁ p q hp hq) ha
  have e2 := mul_le_mul_of_nonneg_left (h₂ p q hp hq) hb
  linarith

theorem strictly_proper_lin {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {S₁ S₂ : (Ω → ℝ) → Ω → ℝ}
    (h₁ : IsStrictlyProper S₁) (h₂ : IsProper S₂) : IsStrictlyProper (a • S₁ + b • S₂) := by
  refine ⟨proper_lin ha.le hb h₁.1 h₂, fun p q hp hq => ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  rw [expScore_lin, expScore_lin] at h
  have d1 := h₁.1 p q hp hq
  have d2 := h₂ p q hp hq
  have e2 := mul_le_mul_of_nonneg_left d2 hb
  have h3 : a * (expScore S₁ p q - expScore S₁ p p) ≤ 0 := by nlinarith
  have h4 : expScore S₁ p q - expScore S₁ p p ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos ha hc]
  exact (h₁.2 p q hp hq).1 (le_antisymm (by linarith) d1)

theorem expScore_shift (S : (Ω → ℝ) → Ω → ℝ) (g : Ω → ℝ) (p q : Ω → ℝ) :
    expScore (fun q x => S q x + g x) p q = expScore S p q + ∑ x, p x * g x := by
  unfold expScore
  simp only [mul_add, Finset.sum_add_distrib]

theorem proper_shift {S : (Ω → ℝ) → Ω → ℝ} (g : Ω → ℝ) (h : IsProper S) :
    IsProper (fun q x => S q x + g x) := by
  intro p q hp hq
  rw [expScore_shift, expScore_shift]
  linarith [h p q hp hq]

theorem strictly_proper_shift {S : (Ω → ℝ) → Ω → ℝ} (g : Ω → ℝ) (h : IsStrictlyProper S) :
    IsStrictlyProper (fun q x => S q x + g x) := by
  refine ⟨proper_shift g h.1, fun p q hp hq => ?_⟩
  rw [expScore_shift, expScore_shift, add_left_inj]
  exact h.2 p q hp hq

end Proper

/-! ## 2. Bregman divergences and the Savage representation -/

section Bregman

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Bregman divergence of Φ with supplied gradient. -/
def bregmanDiv (Φ : (Ω → ℝ) → ℝ) (gradΦ : (Ω → ℝ) → Ω → ℝ) (p q : Ω → ℝ) : ℝ :=
  Φ p - Φ q - ∑ x : Ω, gradΦ q x * (p x - q x)

/-- First-order (supporting hyperplane) convexity. -/
def IsDiffConvex (Φ : (Ω → ℝ) → ℝ) (gradΦ : (Ω → ℝ) → Ω → ℝ) : Prop :=
  ∀ p q : Ω → ℝ, Φ q + ∑ x, gradΦ q x * (p x - q x) ≤ Φ p

/-- Strict first-order convexity. -/
def IsDiffStrictlyConvex (Φ : (Ω → ℝ) → ℝ) (gradΦ : (Ω → ℝ) → Ω → ℝ) : Prop :=
  IsDiffConvex Φ gradΦ ∧ ∀ p q : Ω → ℝ, p ≠ q → Φ q + ∑ x, gradΦ q x * (p x - q x) < Φ p

variable (Φ : (Ω → ℝ) → ℝ) (gradΦ : (Ω → ℝ) → Ω → ℝ)

theorem bregmanDiv_self (p : Ω → ℝ) : bregmanDiv Φ gradΦ p p = 0 := by
  simp [bregmanDiv]

theorem bregmanDiv_nonneg (h : IsDiffConvex Φ gradΦ) (p q : Ω → ℝ) :
    0 ≤ bregmanDiv Φ gradΦ p q := by
  unfold bregmanDiv
  linarith [h p q]

theorem bregmanDiv_pos (h : IsDiffStrictlyConvex Φ gradΦ) {p q : Ω → ℝ} (hpq : p ≠ q) :
    0 < bregmanDiv Φ gradΦ p q := by
  unfold bregmanDiv
  linarith [h.2 p q hpq]

theorem bregmanDiv_eq_zero_iff (h : IsDiffStrictlyConvex Φ gradΦ) (p q : Ω → ℝ) :
    bregmanDiv Φ gradΦ p q = 0 ↔ p = q := by
  constructor
  · intro h0
    by_contra hne
    exact (bregmanDiv_pos Φ gradΦ h hne).ne' h0
  · rintro rfl
    exact bregmanDiv_self Φ gradΦ p

/-- Exact three-point identity. -/
theorem bregman_three_point (p q r : Ω → ℝ) :
    bregmanDiv Φ gradΦ p r = bregmanDiv Φ gradΦ p q + bregmanDiv Φ gradΦ q r +
      ∑ x, (gradΦ q x - gradΦ r x) * (p x - q x) := by
  unfold bregmanDiv
  have e1 : ∑ x, gradΦ r x * (p x - r x) =
      ∑ x, gradΦ r x * (q x - r x) + ∑ x, gradΦ r x * (p x - q x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x, (gradΦ q x - gradΦ r x) * (p x - q x) =
      ∑ x, gradΦ q x * (p x - q x) - ∑ x, gradΦ r x * (p x - q x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2]
  ring

/-- Weighted arithmetic mean of points. -/
def centroid {n : ℕ} (w : Fin n → ℝ) (pts : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun x => ∑ j, w j * pts j x

/-- Exact Bregman centroid identity. -/
theorem bregman_centroid_identity {n : ℕ} (w : Fin n → ℝ) (hw : IsProbDist w)
    (pts : Fin n → Ω → ℝ) (q : Ω → ℝ) :
    ∑ j, w j * bregmanDiv Φ gradΦ (pts j) q =
      (∑ j, w j * bregmanDiv Φ gradΦ (pts j) (centroid w pts)) +
        bregmanDiv Φ gradΦ (centroid w pts) q := by
  set xb := centroid w pts with hxb
  have hcross : ∑ j, w j * ∑ x, (gradΦ xb x - gradΦ q x) * (pts j x - xb x) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    have e : ∀ j, w j * ((gradΦ xb x - gradΦ q x) * (pts j x - xb x)) =
        (gradΦ xb x - gradΦ q x) * (w j * pts j x) - ((gradΦ xb x - gradΦ q x) * xb x) * w j :=
      fun j => by ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hw.2]
    have hx : xb x = ∑ j, w j * pts j x := rfl
    rw [hx]
    ring
  have e : ∀ j, w j * bregmanDiv Φ gradΦ (pts j) q =
      w j * bregmanDiv Φ gradΦ (pts j) xb + w j * bregmanDiv Φ gradΦ xb q +
        w j * ∑ x, (gradΦ xb x - gradΦ q x) * (pts j x - xb x) := by
    intro j
    rw [bregman_three_point Φ gradΦ (pts j) xb q]
    ring
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hw.2, hcross]
  ring

/-- The centroid minimizes expected Bregman divergence. -/
theorem bregman_centroid_opt {n : ℕ} (h : IsDiffConvex Φ gradΦ) (w : Fin n → ℝ)
    (hw : IsProbDist w) (pts : Fin n → Ω → ℝ) (q : Ω → ℝ) :
    ∑ j, w j * bregmanDiv Φ gradΦ (pts j) (centroid w pts) ≤
      ∑ j, w j * bregmanDiv Φ gradΦ (pts j) q := by
  rw [bregman_centroid_identity Φ gradΦ w hw pts q]
  linarith [bregmanDiv_nonneg Φ gradΦ h (centroid w pts) q]

/-- Under strict convexity the centroid is the unique minimizer. -/
theorem bregman_centroid_unique {n : ℕ} (h : IsDiffStrictlyConvex Φ gradΦ) (w : Fin n → ℝ)
    (hw : IsProbDist w) (pts : Fin n → Ω → ℝ) (q : Ω → ℝ) :
    ∑ j, w j * bregmanDiv Φ gradΦ (pts j) q =
        ∑ j, w j * bregmanDiv Φ gradΦ (pts j) (centroid w pts) ↔ q = centroid w pts := by
  rw [bregman_centroid_identity Φ gradΦ w hw pts q]
  constructor
  · intro h0
    exact ((bregmanDiv_eq_zero_iff Φ gradΦ h _ _).1 (by linarith)).symm
  · intro h0
    rw [h0, bregmanDiv_self, add_zero]

/-- Savage loss generated by (Φ, ∇Φ). -/
def savageLoss (q : Ω → ℝ) (x : Ω) : ℝ :=
  -Φ q - ∑ y, gradΦ q y * ((if y = x then 1 else 0) - q y)

theorem savageLoss_eq (q : Ω → ℝ) (x : Ω) :
    savageLoss Φ gradΦ q x = -Φ q - gradΦ q x + ∑ y, gradΦ q y * q y := by
  unfold savageLoss
  have h : ∑ y, gradΦ q y * ((if y = x then 1 else 0) - q y) =
      gradΦ q x - ∑ y, gradΦ q y * q y := by
    simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [h]
  ring

/-- Exact Savage representation: expected loss = -Φ p + D_Φ(p, q). -/
theorem expScore_savage_eq {p : Ω → ℝ} (hp : IsProbDist p) (q : Ω → ℝ) :
    expScore (savageLoss Φ gradΦ) p q = -Φ p + bregmanDiv Φ gradΦ p q := by
  unfold expScore bregmanDiv
  simp_rw [savageLoss_eq]
  have e : ∀ x, p x * (-Φ q - gradΦ q x + ∑ y, gradΦ q y * q y) =
      (-Φ q + ∑ y, gradΦ q y * q y) * p x - gradΦ q x * p x := fun x => by ring
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2]
  have e2 : ∑ x, gradΦ q x * (p x - q x) = ∑ x, gradΦ q x * p x - ∑ x, gradΦ q x * q x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e2]
  ring

theorem savage_proper (h : IsDiffConvex Φ gradΦ) : IsProper (savageLoss Φ gradΦ) := by
  intro p q hp _
  rw [expScore_savage_eq Φ gradΦ hp, expScore_savage_eq Φ gradΦ hp, bregmanDiv_self]
  linarith [bregmanDiv_nonneg Φ gradΦ h p q]

theorem savage_strictly_proper (h : IsDiffStrictlyConvex Φ gradΦ) :
    IsStrictlyProper (savageLoss Φ gradΦ) := by
  refine ⟨savage_proper Φ gradΦ h.1, fun p q hp _ => ?_⟩
  rw [expScore_savage_eq Φ gradΦ hp, expScore_savage_eq Φ gradΦ hp, bregmanDiv_self,
    add_right_inj, bregmanDiv_eq_zero_iff Φ gradΦ h, eq_comm]

end Bregman

section BregmanExamples

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Squared Euclidean norm potential. -/
def sqNorm (p : Ω → ℝ) : ℝ := ∑ x, (p x) ^ 2

def sqNormGrad (q : Ω → ℝ) (x : Ω) : ℝ := 2 * q x

theorem bregman_sqNorm (p q : Ω → ℝ) :
    bregmanDiv sqNorm sqNormGrad p q = ∑ x, (p x - q x) ^ 2 := by
  unfold bregmanDiv sqNorm sqNormGrad
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem sqNorm_diffStrictlyConvex : IsDiffStrictlyConvex (sqNorm (Ω := Ω)) sqNormGrad := by
  have key : ∀ p q : Ω → ℝ,
      sqNorm p - (sqNorm q + ∑ x, sqNormGrad q x * (p x - q x)) = ∑ x, (p x - q x) ^ 2 := by
    intro p q
    have h := bregman_sqNorm p q
    unfold bregmanDiv at h
    linarith
  refine ⟨fun p q => ?_, fun p q hpq => ?_⟩
  · have h1 := key p q
    linarith [sum_sq_sub_nonneg q p]
  · have h1 := key p q
    have h2 : ∑ x, (p x - q x) ^ 2 ≠ 0 := fun h0 => hpq ((sum_sq_sub_eq_zero_iff q p).1 h0)
    have h3 : 0 < ∑ x, (p x - q x) ^ 2 := lt_of_le_of_ne (sum_sq_sub_nonneg q p) (Ne.symm h2)
    linarith

/-- Negative entropy potential. -/
def negEntropy (p : Ω → ℝ) : ℝ := ∑ x, p x * Real.log (p x)

def negEntropyGrad (q : Ω → ℝ) (x : Ω) : ℝ := Real.log (q x) + 1

theorem bregman_negEntropy_eq_kl {p q : Ω → ℝ} (hp : IsPosProbDist p) (hq : IsPosProbDist q) :
    bregmanDiv negEntropy negEntropyGrad p q = klDiv p q := by
  unfold bregmanDiv negEntropy negEntropyGrad klDiv
  have h : ∀ x, p x * Real.log (p x / q x) - (p x - q x) =
      p x * Real.log (p x) - q x * Real.log (q x) - (Real.log (q x) + 1) * (p x - q x) :=
    fun x => by rw [Real.log_div (hp.1 x).ne' (hq.1 x).ne']; ring
  have hs : ∑ x, (p x * Real.log (p x / q x) - (p x - q x)) = ∑ x, p x * Real.log (p x / q x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp.2, hq.2]
    ring
  rw [← hs, Finset.sum_congr rfl (fun x _ => h x)]
  simp only [Finset.sum_sub_distrib]

end BregmanExamples

/-! ## 3. Murphy decomposition of the binned Brier score -/

section Murphy

variable {N K : ℕ}

/-- Indices assigned to bin k. -/
def binSet (bin : Fin N → Fin K) (k : Fin K) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N => bin i = k)

def binCount (bin : Fin N → Fin K) (k : Fin K) : ℝ := ((binSet bin k).card : ℝ)

/-- Observed event rate in bin k (0 for an empty bin). -/
def binRate (bin : Fin N → Fin K) (y : Fin N → ℝ) (k : Fin K) : ℝ :=
  if (binSet bin k).card = 0 then 0 else (∑ i ∈ binSet bin k, y i) / binCount bin k

def overallRate (y : Fin N → ℝ) : ℝ := (∑ i : Fin N, y i) / (N : ℝ)

def brierMSE (bin : Fin N → Fin K) (f : Fin K → ℝ) (y : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (f (bin i) - y i) ^ 2) / (N : ℝ)

def reliability (bin : Fin N → Fin K) (f : Fin K → ℝ) (y : Fin N → ℝ) : ℝ :=
  (∑ k : Fin K, binCount bin k * (f k - binRate bin y k) ^ 2) / (N : ℝ)

def resolution (bin : Fin N → Fin K) (y : Fin N → ℝ) : ℝ :=
  (∑ k : Fin K, binCount bin k * (binRate bin y k - overallRate y) ^ 2) / (N : ℝ)

def outcomeVar (y : Fin N → ℝ) : ℝ := (∑ i : Fin N, (y i - overallRate y) ^ 2) / (N : ℝ)

def uncertainty (y : Fin N → ℝ) : ℝ := overallRate y * (1 - overallRate y)

/-- Expected calibration error. -/
def ece (bin : Fin N → Fin K) (f : Fin K → ℝ) (y : Fin N → ℝ) : ℝ :=
  (∑ k : Fin K, binCount bin k * |f k - binRate bin y k|) / (N : ℝ)

variable (bin : Fin N → Fin K) (f : Fin K → ℝ) (y : Fin N → ℝ)

theorem binCount_nonneg (k : Fin K) : 0 ≤ binCount bin k := Nat.cast_nonneg _

theorem sum_by_bin (F : Fin N → ℝ) : ∑ i, F i = ∑ k, ∑ i ∈ binSet bin k, F i := by
  unfold binSet
  exact (Finset.sum_fiberwise Finset.univ bin F).symm

theorem sum_binCount : ∑ k, binCount bin k = (N : ℝ) := by
  have h := sum_by_bin bin (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  unfold binCount
  exact h.symm

theorem sum_bin_eq (k : Fin K) : ∑ i ∈ binSet bin k, y i = binCount bin k * binRate bin y k := by
  by_cases h : (binSet bin k).card = 0
  · have hB : binSet bin k = ∅ := Finset.card_eq_zero.1 h
    simp [hB, binCount]
  · have hc : ((binSet bin k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h
    unfold binRate binCount
    simp only [h, ↓reduceIte]
    field_simp

/-- Within-bin bias-variance split around the bin rate. -/
theorem bin_sq_decomp (k : Fin K) (c : ℝ) :
    ∑ i ∈ binSet bin k, (c - y i) ^ 2 =
      binCount bin k * (c - binRate bin y k) ^ 2 +
        ∑ i ∈ binSet bin k, (y i - binRate bin y k) ^ 2 := by
  have hsum := sum_bin_eq bin y k
  set r := binRate bin y k
  have e : ∀ i, (c - y i) ^ 2 =
      ((c - r) ^ 2 + 2 * (c - r) * r) - 2 * (c - r) * y i + (y i - r) ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, ← Finset.mul_sum, hsum]
  simp only [binCount, nsmul_eq_mul]
  ring

theorem reliability_nonneg : 0 ≤ reliability bin f y :=
  div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (binCount_nonneg bin k) (sq_nonneg _))
    (Nat.cast_nonneg _)

theorem resolution_nonneg : 0 ≤ resolution bin y :=
  div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (binCount_nonneg bin k) (sq_nonneg _))
    (Nat.cast_nonneg _)

theorem outcomeVar_nonneg : 0 ≤ outcomeVar y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem brierMSE_nonneg : 0 ≤ brierMSE bin f y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem ece_nonneg : 0 ≤ ece bin f y :=
  div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (binCount_nonneg bin k) (abs_nonneg _))
    (Nat.cast_nonneg _)

/-- For binary outcomes the outcome variance is the Bernoulli uncertainty. -/
theorem outcomeVar_binary (hN : 0 < N) (hy : ∀ i, y i = 0 ∨ y i = 1) :
    outcomeVar y = uncertainty y := by
  have hy2 : ∀ i, y i ^ 2 = y i := fun i => by rcases hy i with h | h <;> rw [h] <;> norm_num
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  set m := overallRate y with hm
  have hS : ∑ i, y i = N * m := by
    rw [hm, overallRate]
    field_simp
  have e : ∀ i, (y i - m) ^ 2 = (y i - 2 * m * y i) + m ^ 2 := fun i => by
    rw [sub_sq, hy2 i]; ring
  unfold outcomeVar uncertainty
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Exact general Murphy decomposition: MSE = REL - RES + VAR. -/
theorem murphy_decomp_general :
    brierMSE bin f y = reliability bin f y - resolution bin y + outcomeVar y := by
  have h1 : ∑ i, (f (bin i) - y i) ^ 2 = ∑ k, (binCount bin k * (f k - binRate bin y k) ^ 2 +
      ∑ i ∈ binSet bin k, (y i - binRate bin y k) ^ 2) := by
    rw [sum_by_bin bin]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← bin_sq_decomp]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hb : bin i = k := by simpa [binSet] using hi
    rw [hb]
  have h2 : ∑ i, (y i - overallRate y) ^ 2 = ∑ k, (binCount bin k *
      (overallRate y - binRate bin y k) ^ 2 + ∑ i ∈ binSet bin k, (y i - binRate bin y k) ^ 2) := by
    rw [sum_by_bin bin]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← bin_sq_decomp]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ k, binCount bin k * (overallRate y - binRate bin y k) ^ 2 =
      ∑ k, binCount bin k * (binRate bin y k - overallRate y) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by ring
  unfold brierMSE reliability resolution outcomeVar
  rw [h1, h2, Finset.sum_add_distrib, Finset.sum_add_distrib, h3]
  ring

/-- Exact binary Murphy decomposition: MSE = REL - RES + UNC. -/
theorem murphy_brier_decomp (hN : 0 < N) (hy : ∀ i, y i = 0 ∨ y i = 1) :
    brierMSE bin f y = reliability bin f y - resolution bin y + uncertainty y := by
  rw [murphy_decomp_general, outcomeVar_binary y hN hy]

theorem reliability_binRate : reliability bin (binRate bin y) y = 0 := by
  unfold reliability
  simp

/-- Recalibrating to the bin rates removes exactly the reliability term. -/
theorem recalibration_brier_eq :
    brierMSE bin (binRate bin y) y = brierMSE bin f y - reliability bin f y ∧
      brierMSE bin (binRate bin y) y ≤ brierMSE bin f y := by
  have h1 := murphy_decomp_general bin (binRate bin y) y
  have h2 := murphy_decomp_general bin f y
  rw [reliability_binRate] at h1
  refine ⟨by linarith, by linarith [reliability_nonneg bin f y]⟩

/-- Cauchy-Schwarz: ECE² ≤ reliability. -/
theorem ece_sq_le_reliability : (ece bin f y) ^ 2 ≤ reliability bin f y := by
  have hn := binCount_nonneg bin
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt (binCount bin k))
    (fun k => Real.sqrt (binCount bin k) * |f k - binRate bin y k|)
  have e1 : ∀ k, Real.sqrt (binCount bin k) * (Real.sqrt (binCount bin k) *
      |f k - binRate bin y k|) = binCount bin k * |f k - binRate bin y k| := fun k => by
    rw [← mul_assoc, Real.mul_self_sqrt (hn k)]
  have e2 : ∀ k, Real.sqrt (binCount bin k) ^ 2 = binCount bin k := fun k => Real.sq_sqrt (hn k)
  have e3 : ∀ k, (Real.sqrt (binCount bin k) * |f k - binRate bin y k|) ^ 2 =
      binCount bin k * (f k - binRate bin y k) ^ 2 := fun k => by
    rw [mul_pow, Real.sq_sqrt (hn k), sq_abs]
  simp only [e1, e2, e3, sum_binCount] at hcs
  unfold ece reliability
  rw [div_pow]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp
  · have hN : (0 : ℝ) < N := Nat.cast_pos.2 hpos
    rw [div_le_div_iff₀ (by positivity) hN]
    nlinarith [mul_le_mul_of_nonneg_left hcs hN.le]

theorem ece_eq_zero_iff_reliability_eq_zero (hN : 0 < N) :
    ece bin f y = 0 ↔ reliability bin f y = 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  unfold ece reliability
  rw [div_eq_zero_iff, div_eq_zero_iff, or_iff_left hN', or_iff_left hN',
    Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (binCount_nonneg bin k) (abs_nonneg _)),
    Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (binCount_nonneg bin k) (sq_nonneg _))]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  rw [mul_eq_zero, mul_eq_zero, abs_eq_zero, pow_eq_zero_iff two_ne_zero]

end Murphy

/-! ## 4. Kelly criterion -/

section Kelly

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Expected log growth of betting fractions b at odds o under p. -/
def logGrowth (p o b : Ω → ℝ) : ℝ := ∑ x : Ω, p x * Real.log (b x * o x)

/-- Exact Kelly identity: growth gap = KL. -/
theorem kelly_log_growth_gap {p b o : Ω → ℝ} (hp : IsPosProbDist p) (hb : IsPosProbDist b)
    (ho : ∀ x, 0 < o x) : logGrowth p o p - logGrowth p o b = klDiv p b := by
  unfold logGrowth klDiv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Real.log_mul (hp.1 x).ne' (ho x).ne', Real.log_mul (hb.1 x).ne' (ho x).ne',
    Real.log_div (hp.1 x).ne' (hb.1 x).ne']
  ring

/-- Exact Kelly optimality: proportional betting maximizes log growth, uniquely. -/
theorem kelly_log_growth_opt {p b o : Ω → ℝ} (hp : IsPosProbDist p) (hb : IsPosProbDist b)
    (ho : ∀ x, 0 < o x) :
    logGrowth p o b ≤ logGrowth p o p ∧ (logGrowth p o b = logGrowth p o p ↔ b = p) := by
  have hg := kelly_log_growth_gap hp hb ho
  refine ⟨by linarith [klDiv_nonneg hp hb], ?_⟩
  rw [← klDiv_eq_zero_iff hp hb]
  constructor
  · intro h; linarith
  · intro h; linarith

end Kelly

/-! ## 5. Concrete examples -/

section Examples

theorem ex_binExpBrier_half : binExpBrier (3 / 4) (1 / 2) = 1 / 4 := by
  unfold binExpBrier binBrierLoss; norm_num

theorem ex_binExpBrier_opt : binExpBrier (3 / 4) (3 / 4) = 3 / 16 := by
  unfold binExpBrier binBrierLoss; norm_num

theorem ex_binExpBrier_excess : binExpBrier (3 / 4) (1 / 2) - binExpBrier (3 / 4) (3 / 4) = 1 / 16 := by
  rw [ex_binExpBrier_half, ex_binExpBrier_opt]; norm_num

def exY : Fin 4 → ℝ := ![1, 1, 0, 0]
def exBin : Fin 4 → Fin 2 := ![0, 0, 1, 1]
def exF : Fin 2 → ℝ := ![3 / 4, 1 / 4]

theorem exY_binary : ∀ i, exY i = 0 ∨ exY i = 1 := by
  intro i; fin_cases i <;> simp [exY]

theorem ex_binSet_zero : binSet exBin 0 = {0, 1} := by decide

theorem ex_binSet_one : binSet exBin 1 = {2, 3} := by decide

theorem ex_binCount_zero : binCount exBin 0 = 2 := by
  unfold binCount; rw [ex_binSet_zero]; rfl

theorem ex_binCount_one : binCount exBin 1 = 2 := by
  unfold binCount; rw [ex_binSet_one]; rfl

theorem ex_binRate_zero : binRate exBin exY 0 = 1 := by
  unfold binRate binCount; rw [ex_binSet_zero]; simp [exY]

theorem ex_binRate_one : binRate exBin exY 1 = 0 := by
  unfold binRate binCount; rw [ex_binSet_one]; simp [exY]

theorem ex_overallRate : overallRate exY = 1 / 2 := by
  unfold overallRate; rw [Fin.sum_univ_four]; simp [exY]; norm_num

theorem ex_uncertainty : uncertainty exY = 1 / 4 := by
  unfold uncertainty; rw [ex_overallRate]; norm_num

theorem ex_resolution : resolution exBin exY = 1 / 4 := by
  unfold resolution
  rw [Fin.sum_univ_two, ex_binCount_zero, ex_binCount_one, ex_binRate_zero, ex_binRate_one,
    ex_overallRate]
  norm_num

theorem ex_reliability : reliability exBin exF exY = 1 / 16 := by
  unfold reliability
  rw [Fin.sum_univ_two, ex_binCount_zero, ex_binCount_one, ex_binRate_zero, ex_binRate_one]
  simp [exF]
  norm_num

theorem ex_brierMSE : brierMSE exBin exF exY = 1 / 16 := by
  unfold brierMSE
  rw [Fin.sum_univ_four]
  simp [exF, exBin, exY]
  norm_num

theorem ex_ece : ece exBin exF exY = 1 / 4 := by
  unfold ece
  rw [Fin.sum_univ_two, ex_binCount_zero, ex_binCount_one, ex_binRate_zero, ex_binRate_one]
  simp [exF]
  norm_num [abs_of_pos]

theorem ex_ece_sq_eq_reliability : (ece exBin exF exY) ^ 2 = reliability exBin exF exY := by
  rw [ex_ece, ex_reliability]; norm_num

theorem ex_murphy : brierMSE exBin exF exY =
    reliability exBin exF exY - resolution exBin exY + uncertainty exY :=
  murphy_brier_decomp exBin exF exY (by norm_num) exY_binary

def exP : Fin 2 → ℝ := ![3 / 4, 1 / 4]
def exB : Fin 2 → ℝ := ![1 / 2, 1 / 2]
def exOdds : Fin 2 → ℝ := fun _ => 2

theorem exP_pos : IsPosProbDist exP :=
  ⟨by intro x; fin_cases x <;> norm_num [exP], by rw [Fin.sum_univ_two]; norm_num [exP]⟩

theorem exB_pos : IsPosProbDist exB :=
  ⟨by intro x; fin_cases x <;> norm_num [exB], by rw [Fin.sum_univ_two]; norm_num [exB]⟩

theorem exB_ne_exP : exB ≠ exP := by
  intro h
  have h0 := congrFun h 0
  norm_num [exB, exP] at h0

theorem ex_klDiv_pos : 0 < klDiv exP exB := klDiv_pos_of_ne exP_pos exB_pos exB_ne_exP

theorem ex_kelly_gap : logGrowth exP exOdds exB < logGrowth exP exOdds exP := by
  have h := kelly_log_growth_opt (o := exOdds) exP_pos exB_pos (fun _ => by norm_num [exOdds])
  exact lt_of_le_of_ne h.1 (fun h0 => exB_ne_exP (h.2.1 h0))

theorem ex_spherical_strict : expScore sphericalLoss exP exP < expScore sphericalLoss exP exB := by
  have h := spherical_strictly_proper (Ω := Fin 2)
  exact lt_of_le_of_ne (h.1 exP exB exP_pos.toProbDist exB_pos.toProbDist)
    (fun h0 => exB_ne_exP ((h.2 exP exB exP_pos.toProbDist exB_pos.toProbDist).1 h0.symm))

end Examples

end

end StatKit.ScoringRules
