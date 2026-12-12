import Mathlib

/-!
# StatKit.VariationalInference: ELBO, mean-field CAVI, IWAE, forward-KL moment matching, CUBO

Finite latent spaces `[Fintype Z]`, strictly positive (unnormalized) joints `pJoint : Z → ℝ`.

* Evidence `evidence pJoint = ∑ pJoint`, posterior `pJoint / evidence`, ELBO
  `elbo pJoint q = ∑ q log (pJoint / q)`, `klDiv`, `shannonEntropy`.
* Exact fundamental identity `log_evidence_eq_elbo_add_kl` (`log Z = ELBO(q) + KL(q ‖ post)`),
  `elbo_le_log_evidence`, `elbo_eq_log_evidence_iff` (tight iff `q = posterior`), energy-entropy
  and prior-likelihood forms, and exact concavity of the ELBO in `q` (`elbo_concave`).
* Mean-field VI on `Z₁ × Z₂`: `qProd`, factorized entropy, exact CAVI coordinate updates
  `caviUpdate1`, `caviUpdate2` with exact gap identities (ELBO gain = KL(q_old ‖ q_new)),
  coordinate and full-sweep monotonicity, and exactness of mean field on factorized joints.
* IWAE: `iwaeBound q w K`; `K = 1` is the ELBO, `iwaeBound ≤ log evidence` for every `K ≥ 1`,
  the exact leave-one-out average identity and Burda-Grosse-Salakhutdinov monotonicity
  `iwaeBound K ≤ iwaeBound (K + 1)`, hence `ELBO ≤ IWAE_K₁ ≤ IWAE_K₂ ≤ log evidence`.
* Forward KL onto a one-parameter exponential family: exact Pythagorean gap
  `KL(p ‖ e_θ) - KL(p ‖ e_θ*) = KL(e_θ* ‖ e_θ)` under moment matching.
* CUBO (chi-squared upper bound, `n = 2`): `log evidence ≤ cubo` with equality iff
  `q = posterior`, and the ELBO-evidence-CUBO sandwich.
* Concrete examples: a strict sandwich on `Fin 2`, CAVI on a correlated `Bool × Bool` joint.
-/

namespace StatKit.VariationalInference

open Finset

noncomputable section

set_option linter.unusedSectionVars false

/-! ## 0. Basic objects and Gibbs inequality -/

section Basic

variable {Z : Type*} [Fintype Z]

/-- A strictly positive probability vector. -/
def IsPosProbDist (q : Z → ℝ) : Prop := (∀ z, 0 < q z) ∧ ∑ z, q z = 1

/-- Evidence (marginal likelihood) of an unnormalized joint. -/
def evidence (pJoint : Z → ℝ) : ℝ := ∑ z, pJoint z

/-- Posterior `pJoint / evidence pJoint`. -/
def posterior (pJoint : Z → ℝ) (z : Z) : ℝ := pJoint z / evidence pJoint

/-- Evidence lower bound. -/
def elbo (pJoint q : Z → ℝ) : ℝ := ∑ z, q z * Real.log (pJoint z / q z)

/-- Kullback-Leibler divergence `KL(q ‖ p)`. -/
def klDiv (q p : Z → ℝ) : ℝ := ∑ z, q z * Real.log (q z / p z)

/-- Shannon entropy (nats). -/
def shannonEntropy (q : Z → ℝ) : ℝ := -∑ z, q z * Real.log (q z)

/-- Chi-squared upper bound (CUBO with `n = 2`). -/
def cubo (pJoint q : Z → ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (∑ z, q z * (pJoint z / q z) ^ 2)

theorem evidence_pos [Nonempty Z] {pJoint : Z → ℝ} (hp : ∀ z, 0 < pJoint z) :
    0 < evidence pJoint :=
  sum_pos (fun z _ => hp z) univ_nonempty

theorem posterior_isPosProbDist [Nonempty Z] {pJoint : Z → ℝ} (hp : ∀ z, 0 < pJoint z) :
    IsPosProbDist (posterior pJoint) :=
  ⟨fun z => div_pos (hp z) (evidence_pos hp), by
    unfold posterior; rw [← sum_div]; exact div_self (evidence_pos hp).ne'⟩

/-- Per-term Gibbs inequality `a - b ≤ a log (a / b)`. -/
theorem kl_term_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a - b ≤ a * Real.log (a / b) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have e : Real.log (a / b) = - Real.log (b / a) := by rw [← Real.log_inv, inv_div]
  have e2 : a * (b / a - 1) = b - a := by field_simp
  rw [e]; nlinarith [mul_le_mul_of_nonneg_left h ha.le]

/-- Strict per-term Gibbs inequality. -/
theorem kl_term_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hb ha)
    (fun h1 => hne ((div_eq_one_iff_eq ha.ne').1 h1).symm)
  have e : Real.log (a / b) = - Real.log (b / a) := by rw [← Real.log_inv, inv_div]
  have e2 : a * (b / a - 1) = b - a := by field_simp
  rw [e]; nlinarith [mul_lt_mul_of_pos_left h ha]

theorem klDiv_self (q : Z → ℝ) : klDiv q q = 0 := by
  unfold klDiv
  refine sum_eq_zero fun z _ => ?_
  by_cases h : q z = 0
  · simp [h]
  · rw [div_self h, Real.log_one, mul_zero]

/-- **Gibbs' inequality** `KL(q ‖ p) ≥ 0`. -/
theorem klDiv_nonneg {q p : Z → ℝ} (hq : IsPosProbDist q) (hp : IsPosProbDist p) :
    0 ≤ klDiv q p := by
  have h := sum_le_sum fun z (_ : z ∈ univ) => kl_term_ge (hq.1 z) (hp.1 z)
  rw [sum_sub_distrib, hq.2, hp.2, sub_self] at h
  exact h

/-- Gibbs equality case `KL(q ‖ p) = 0 ↔ q = p`. -/
theorem klDiv_eq_zero_iff {q p : Z → ℝ} (hq : IsPosProbDist q) (hp : IsPosProbDist p) :
    klDiv q p = 0 ↔ q = p := by
  constructor
  · intro h0
    have hs : ∑ z, (q z * Real.log (q z / p z) - (q z - p z)) = 0 := by
      rw [sum_sub_distrib, sum_sub_distrib, hq.2, hp.2]; unfold klDiv at h0; rw [h0]; ring
    have hz := (sum_eq_zero_iff_of_nonneg fun z _ =>
      sub_nonneg.2 (kl_term_ge (hq.1 z) (hp.1 z))).1 hs
    funext z
    by_contra hne
    have h1 := kl_term_gt (hq.1 z) (hp.1 z) hne
    have h2 := hz z (mem_univ z)
    linarith
  · rintro rfl; exact klDiv_self q

theorem klDiv_pos_of_ne {q p : Z → ℝ} (hq : IsPosProbDist q) (hp : IsPosProbDist p)
    (hne : q ≠ p) : 0 < klDiv q p :=
  lt_of_le_of_ne (klDiv_nonneg hq hp) fun h => hne ((klDiv_eq_zero_iff hq hp).1 h.symm)

/-- Gibbs (softmax) distributions are strictly positive probability vectors. -/
theorem gibbs_isPosProbDist [Nonempty Z] (f : Z → ℝ) :
    IsPosProbDist (fun z => Real.exp (f z) / ∑ y, Real.exp (f y)) := by
  have hZ : 0 < ∑ y, Real.exp (f y) := sum_pos (fun y _ => Real.exp_pos _) univ_nonempty
  exact ⟨fun z => div_pos (Real.exp_pos _) hZ, by rw [← sum_div]; exact div_self hZ.ne'⟩

/-- KL divergence to a Gibbs distribution. -/
theorem klDiv_gibbs [Nonempty Z] {q : Z → ℝ} (hq : IsPosProbDist q) (f : Z → ℝ) :
    klDiv q (fun z => Real.exp (f z) / ∑ y, Real.exp (f y)) =
      ∑ z, q z * Real.log (q z) - ∑ z, q z * f z + Real.log (∑ y, Real.exp (f y)) := by
  have hZ : 0 < ∑ y, Real.exp (f y) := sum_pos (fun y _ => Real.exp_pos _) univ_nonempty
  have e : ∀ z, q z * Real.log (q z / (Real.exp (f z) / ∑ y, Real.exp (f y))) =
      q z * Real.log (q z) - q z * f z + q z * Real.log (∑ y, Real.exp (f y)) := fun z => by
    rw [Real.log_div (hq.1 z).ne' (div_pos (Real.exp_pos _) hZ).ne',
      Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]; ring
  show ∑ z, q z * Real.log (q z / (Real.exp (f z) / ∑ y, Real.exp (f y))) = _
  rw [sum_congr rfl fun z _ => e z, sum_add_distrib, sum_sub_distrib, ← sum_mul, hq.2, one_mul]

/-- Discrete Jensen inequality for the logarithm. -/
theorem jensen_log {α : Type*} [Fintype α] {π X : α → ℝ} (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∑ i, π i = 1) (hX : ∀ i, 0 < X i) :
    ∑ i, π i * Real.log (X i) ≤ Real.log (∑ i, π i * X i) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ) (w := π) (p := X)
    (fun i _ => hπ0 i) hπ1 (fun i _ => Set.mem_Ioi.2 (hX i))
  simpa only [smul_eq_mul] using h

end Basic

/-! ## 1. ELBO, the fundamental identity, and concavity -/

section ELBO

variable {Z : Type*} [Fintype Z]

/-- **Fundamental VI identity** `log evidence = ELBO(q) + KL(q ‖ posterior)`. -/
theorem log_evidence_eq_elbo_add_kl [Nonempty Z] {pJoint q : Z → ℝ} (hp : ∀ z, 0 < pJoint z)
    (hq : IsPosProbDist q) :
    Real.log (evidence pJoint) = elbo pJoint q + klDiv q (posterior pJoint) := by
  have hE := evidence_pos hp
  unfold elbo klDiv
  rw [← sum_add_distrib]
  conv_lhs => rw [← one_mul (Real.log _), ← hq.2, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  have hqz := hq.1 z
  have hpz := hp z
  rw [← mul_add]
  unfold posterior
  rw [← Real.log_mul (div_pos hpz hqz).ne' (div_pos hqz (div_pos hpz hE)).ne']
  congr 2
  field_simp

theorem elbo_le_log_evidence [Nonempty Z] {pJoint q : Z → ℝ} (hp : ∀ z, 0 < pJoint z)
    (hq : IsPosProbDist q) : elbo pJoint q ≤ Real.log (evidence pJoint) := by
  have := klDiv_nonneg hq (posterior_isPosProbDist hp)
  linarith [log_evidence_eq_elbo_add_kl hp hq]

/-- The ELBO is tight exactly at the posterior. -/
theorem elbo_eq_log_evidence_iff [Nonempty Z] {pJoint q : Z → ℝ} (hp : ∀ z, 0 < pJoint z)
    (hq : IsPosProbDist q) : elbo pJoint q = Real.log (evidence pJoint) ↔ q = posterior pJoint := by
  rw [← klDiv_eq_zero_iff hq (posterior_isPosProbDist hp), log_evidence_eq_elbo_add_kl hp hq]
  constructor <;> intro h <;> linarith

theorem elbo_lt_log_evidence_of_ne [Nonempty Z] {pJoint q : Z → ℝ} (hp : ∀ z, 0 < pJoint z)
    (hq : IsPosProbDist q) (hne : q ≠ posterior pJoint) :
    elbo pJoint q < Real.log (evidence pJoint) :=
  lt_of_le_of_ne (elbo_le_log_evidence hp hq) fun h => hne ((elbo_eq_log_evidence_iff hp hq).1 h)

theorem elbo_posterior [Nonempty Z] {pJoint : Z → ℝ} (hp : ∀ z, 0 < pJoint z) :
    elbo pJoint (posterior pJoint) = Real.log (evidence pJoint) :=
  (elbo_eq_log_evidence_iff hp (posterior_isPosProbDist hp)).2 rfl

/-- Energy-entropy form `ELBO = E_q[log p] + H(q)`. -/
theorem elbo_eq_expected_log_joint_add_entropy {pJoint q : Z → ℝ} (hp : ∀ z, 0 < pJoint z)
    (hq : ∀ z, 0 < q z) :
    elbo pJoint q = (∑ z, q z * Real.log (pJoint z)) + shannonEntropy q := by
  unfold elbo shannonEntropy
  rw [← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [Real.log_div (hp z).ne' (hq z).ne']; ring

/-- Prior-likelihood form `ELBO = E_q[log lik] - KL(q ‖ prior)`. -/
theorem elbo_eq_expected_log_lik_sub_kl_prior {pJoint prior lik q : Z → ℝ}
    (hpr : ∀ z, 0 < prior z) (hlik : ∀ z, 0 < lik z) (hj : ∀ z, pJoint z = prior z * lik z)
    (hq : ∀ z, 0 < q z) :
    elbo pJoint q = (∑ z, q z * Real.log (lik z)) - klDiv q prior := by
  unfold elbo klDiv
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [hj z, Real.log_div (mul_pos (hpr z) (hlik z)).ne' (hq z).ne',
    Real.log_mul (hpr z).ne' (hlik z).ne', Real.log_div (hq z).ne' (hpr z).ne']
  ring

/-- **Concavity of the ELBO** in the variational distribution. -/
theorem elbo_concave {pJoint q₁ q₂ : Z → ℝ} (hp : ∀ z, 0 < pJoint z) (hq₁ : IsPosProbDist q₁)
    (hq₂ : IsPosProbDist q₂) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * elbo pJoint q₁ + (1 - t) * elbo pJoint q₂ ≤
      elbo pJoint (fun z => t * q₁ z + (1 - t) * q₂ z) := by
  have hm : ∀ z, 0 < t * q₁ z + (1 - t) * q₂ z := fun z => by
    rcases ht0.lt_or_eq with h | h
    · nlinarith [mul_pos h (hq₁.1 z), mul_nonneg (sub_nonneg.2 ht1) (hq₂.1 z).le]
    · rw [← h]; simpa using hq₂.1 z
  rw [elbo_eq_expected_log_joint_add_entropy hp hq₁.1, elbo_eq_expected_log_joint_add_entropy hp hq₂.1,
    elbo_eq_expected_log_joint_add_entropy hp hm]
  unfold shannonEntropy
  have hlin : ∑ z, (t * q₁ z + (1 - t) * q₂ z) * Real.log (pJoint z) =
      t * ∑ z, q₁ z * Real.log (pJoint z) + (1 - t) * ∑ z, q₂ z * Real.log (pJoint z) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring
  have hcvx : ∑ z, (t * q₁ z + (1 - t) * q₂ z) * Real.log (t * q₁ z + (1 - t) * q₂ z) ≤
      t * ∑ z, q₁ z * Real.log (q₁ z) + (1 - t) * ∑ z, q₂ z * Real.log (q₂ z) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have h := Real.convexOn_mul_log.2 (Set.mem_Ici.2 (hq₁.1 z).le) (Set.mem_Ici.2 (hq₂.1 z).le)
      ht0 (sub_nonneg.2 ht1) (by ring)
    simp only [smul_eq_mul] at h
    linarith
  linarith

end ELBO


/-! ## 2. Mean-field VI and coordinate ascent (CAVI) -/

section MeanField

variable {Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]

/-- Product (mean-field) variational family. -/
def qProd (q₁ : Z₁ → ℝ) (q₂ : Z₂ → ℝ) (z : Z₁ × Z₂) : ℝ := q₁ z.1 * q₂ z.2

theorem qProd_isPosProbDist {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} (h1 : IsPosProbDist q₁)
    (h2 : IsPosProbDist q₂) : IsPosProbDist (qProd q₁ q₂) :=
  ⟨fun z => mul_pos (h1.1 z.1) (h2.1 z.2), by
    simp only [qProd, Fintype.sum_prod_type]
    simp_rw [← mul_sum, h2.2, mul_one]; exact h1.2⟩

/-- **Factorized entropy** `H(q₁ ⊗ q₂) = H(q₁) + H(q₂)`. -/
theorem shannonEntropy_qProd {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} (h1 : IsPosProbDist q₁)
    (h2 : IsPosProbDist q₂) :
    shannonEntropy (qProd q₁ q₂) = shannonEntropy q₁ + shannonEntropy q₂ := by
  unfold shannonEntropy
  simp only [qProd, Fintype.sum_prod_type]
  have e : ∀ a b, q₁ a * q₂ b * Real.log (q₁ a * q₂ b) =
      q₂ b * (q₁ a * Real.log (q₁ a)) + q₁ a * (q₂ b * Real.log (q₂ b)) := fun a b => by
    rw [Real.log_mul (h1.1 a).ne' (h2.1 b).ne']; ring
  simp only [e, sum_add_distrib, ← sum_mul, ← mul_sum, h2.2, h1.2, one_mul]
  ring

/-- Expected log joint given `q₂`, as a function of `z₁`. -/
def ell1 (pJoint : Z₁ × Z₂ → ℝ) (q₂ : Z₂ → ℝ) (z₁ : Z₁) : ℝ :=
  ∑ z₂, q₂ z₂ * Real.log (pJoint (z₁, z₂))

/-- Normalizer of the CAVI update for factor 1. -/
def caviZ1 (pJoint : Z₁ × Z₂ → ℝ) (q₂ : Z₂ → ℝ) : ℝ := ∑ z₁, Real.exp (ell1 pJoint q₂ z₁)

/-- CAVI optimal factor 1: `q₁* ∝ exp E_{q₂}[log p]`. -/
def caviUpdate1 (pJoint : Z₁ × Z₂ → ℝ) (q₂ : Z₂ → ℝ) (z₁ : Z₁) : ℝ :=
  Real.exp (ell1 pJoint q₂ z₁) / caviZ1 pJoint q₂

/-- Expected log joint given `q₁`, as a function of `z₂`. -/
def ell2 (pJoint : Z₁ × Z₂ → ℝ) (q₁ : Z₁ → ℝ) (z₂ : Z₂) : ℝ :=
  ∑ z₁, q₁ z₁ * Real.log (pJoint (z₁, z₂))

/-- Normalizer of the CAVI update for factor 2. -/
def caviZ2 (pJoint : Z₁ × Z₂ → ℝ) (q₁ : Z₁ → ℝ) : ℝ := ∑ z₂, Real.exp (ell2 pJoint q₁ z₂)

/-- CAVI optimal factor 2: `q₂* ∝ exp E_{q₁}[log p]`. -/
def caviUpdate2 (pJoint : Z₁ × Z₂ → ℝ) (q₁ : Z₁ → ℝ) (z₂ : Z₂) : ℝ :=
  Real.exp (ell2 pJoint q₁ z₂) / caviZ2 pJoint q₁

theorem caviZ1_pos [Nonempty Z₁] (pJoint : Z₁ × Z₂ → ℝ) (q₂ : Z₂ → ℝ) : 0 < caviZ1 pJoint q₂ :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem caviZ2_pos [Nonempty Z₂] (pJoint : Z₁ × Z₂ → ℝ) (q₁ : Z₁ → ℝ) : 0 < caviZ2 pJoint q₁ :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem caviUpdate1_isPosProbDist [Nonempty Z₁] (pJoint : Z₁ × Z₂ → ℝ) (q₂ : Z₂ → ℝ) :
    IsPosProbDist (caviUpdate1 pJoint q₂) :=
  gibbs_isPosProbDist (ell1 pJoint q₂)

theorem caviUpdate2_isPosProbDist [Nonempty Z₂] (pJoint : Z₁ × Z₂ → ℝ) (q₁ : Z₁ → ℝ) :
    IsPosProbDist (caviUpdate2 pJoint q₁) :=
  gibbs_isPosProbDist (ell2 pJoint q₁)

/-- Exact ELBO decomposition along factor 1:
`ELBO(q₁ ⊗ q₂) = log caviZ1 - KL(q₁ ‖ caviUpdate1) + H(q₂)`. -/
theorem elbo_qProd_eq_cavi1 [Nonempty Z₁] {pJoint : Z₁ × Z₂ → ℝ} (hp : ∀ z, 0 < pJoint z)
    {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} (h1 : IsPosProbDist q₁) (h2 : IsPosProbDist q₂) :
    elbo pJoint (qProd q₁ q₂) =
      Real.log (caviZ1 pJoint q₂) - klDiv q₁ (caviUpdate1 pJoint q₂) + shannonEntropy q₂ := by
  rw [elbo_eq_expected_log_joint_add_entropy hp (qProd_isPosProbDist h1 h2).1,
    shannonEntropy_qProd h1 h2]
  have hk : klDiv q₁ (caviUpdate1 pJoint q₂) = ∑ z, q₁ z * Real.log (q₁ z) -
      ∑ z, q₁ z * ell1 pJoint q₂ z + Real.log (caviZ1 pJoint q₂) := klDiv_gibbs h1 (ell1 pJoint q₂)
  have he : ∑ z, qProd q₁ q₂ z * Real.log (pJoint z) = ∑ z, q₁ z * ell1 pJoint q₂ z := by
    simp only [qProd, ell1, Fintype.sum_prod_type, mul_sum, mul_assoc]
  rw [hk, he]; unfold shannonEntropy; ring

/-- Exact ELBO decomposition along factor 2. -/
theorem elbo_qProd_eq_cavi2 [Nonempty Z₂] {pJoint : Z₁ × Z₂ → ℝ} (hp : ∀ z, 0 < pJoint z)
    {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} (h1 : IsPosProbDist q₁) (h2 : IsPosProbDist q₂) :
    elbo pJoint (qProd q₁ q₂) =
      Real.log (caviZ2 pJoint q₁) - klDiv q₂ (caviUpdate2 pJoint q₁) + shannonEntropy q₁ := by
  rw [elbo_eq_expected_log_joint_add_entropy hp (qProd_isPosProbDist h1 h2).1,
    shannonEntropy_qProd h1 h2]
  have hk : klDiv q₂ (caviUpdate2 pJoint q₁) = ∑ z, q₂ z * Real.log (q₂ z) -
      ∑ z, q₂ z * ell2 pJoint q₁ z + Real.log (caviZ2 pJoint q₁) := klDiv_gibbs h2 (ell2 pJoint q₁)
  have he : ∑ z, qProd q₁ q₂ z * Real.log (pJoint z) = ∑ z, q₂ z * ell2 pJoint q₁ z := by
    simp only [qProd, ell2, Fintype.sum_prod_type, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hk, he]; unfold shannonEntropy; ring

/-- **Exact CAVI gap identity** (factor 1): the ELBO gain is `KL(q₁ ‖ caviUpdate1)`. -/
theorem elbo_cavi1_gap [Nonempty Z₁] {pJoint : Z₁ × Z₂ → ℝ} (hp : ∀ z, 0 < pJoint z)
    {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} (h1 : IsPosProbDist q₁) (h2 : IsPosProbDist q₂) :
    elbo pJoint (qProd (caviUpdate1 pJoint q₂) q₂) - elbo pJoint (qProd q₁ q₂) =
      klDiv q₁ (caviUpdate1 pJoint q₂) := by
  rw [elbo_qProd_eq_cavi1 hp (caviUpdate1_isPosProbDist pJoint q₂) h2,
    elbo_qProd_eq_cavi1 hp h1 h2, klDiv_self]
  ring

theorem elbo_cavi1_monotone [Nonempty Z₁] {pJoint : Z₁ × Z₂ → ℝ} (hp : ∀ z, 0 < pJoint z)
    {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} (h1 : IsPosProbDist q₁) (h2 : IsPosProbDist q₂) :
    elbo pJoint (qProd q₁ q₂) ≤ elbo pJoint (qProd (caviUpdate1 pJoint q₂) q₂) := by
  have := elbo_cavi1_gap hp h1 h2
  have := klDiv_nonneg h1 (caviUpdate1_isPosProbDist pJoint q₂)
  linarith

theorem elbo_cavi1_eq_iff [Nonempty Z₁] {pJoint : Z₁ × Z₂ → ℝ} (hp : ∀ z, 0 < pJoint z)
    {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} (h1 : IsPosProbDist q₁) (h2 : IsPosProbDist q₂) :
    elbo pJoint (qProd q₁ q₂) = elbo pJoint (qProd (caviUpdate1 pJoint q₂) q₂) ↔
      q₁ = caviUpdate1 pJoint q₂ := by
  rw [← klDiv_eq_zero_iff h1 (caviUpdate1_isPosProbDist pJoint q₂)]
  have := elbo_cavi1_gap hp h1 h2
  constructor <;> intro h <;> linarith

/-- **Exact CAVI gap identity** (factor 2). -/
theorem elbo_cavi2_gap [Nonempty Z₂] {pJoint : Z₁ × Z₂ → ℝ} (hp : ∀ z, 0 < pJoint z)
    {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} (h1 : IsPosProbDist q₁) (h2 : IsPosProbDist q₂) :
    elbo pJoint (qProd q₁ (caviUpdate2 pJoint q₁)) - elbo pJoint (qProd q₁ q₂) =
      klDiv q₂ (caviUpdate2 pJoint q₁) := by
  rw [elbo_qProd_eq_cavi2 hp h1 (caviUpdate2_isPosProbDist pJoint q₁),
    elbo_qProd_eq_cavi2 hp h1 h2, klDiv_self]
  ring

theorem elbo_cavi2_monotone [Nonempty Z₂] {pJoint : Z₁ × Z₂ → ℝ} (hp : ∀ z, 0 < pJoint z)
    {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} (h1 : IsPosProbDist q₁) (h2 : IsPosProbDist q₂) :
    elbo pJoint (qProd q₁ q₂) ≤ elbo pJoint (qProd q₁ (caviUpdate2 pJoint q₁)) := by
  have := elbo_cavi2_gap hp h1 h2
  have := klDiv_nonneg h2 (caviUpdate2_isPosProbDist pJoint q₁)
  linarith

theorem elbo_cavi2_eq_iff [Nonempty Z₂] {pJoint : Z₁ × Z₂ → ℝ} (hp : ∀ z, 0 < pJoint z)
    {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} (h1 : IsPosProbDist q₁) (h2 : IsPosProbDist q₂) :
    elbo pJoint (qProd q₁ q₂) = elbo pJoint (qProd q₁ (caviUpdate2 pJoint q₁)) ↔
      q₂ = caviUpdate2 pJoint q₁ := by
  rw [← klDiv_eq_zero_iff h2 (caviUpdate2_isPosProbDist pJoint q₁)]
  have := elbo_cavi2_gap hp h1 h2
  constructor <;> intro h <;> linarith

/-- **Full CAVI sweep gap**: one sweep gains exactly `KL(q₁ ‖ q₁new) + KL(q₂ ‖ q₂new)`. -/
theorem elbo_cavi_sweep_gap [Nonempty Z₁] [Nonempty Z₂] {pJoint : Z₁ × Z₂ → ℝ}
    (hp : ∀ z, 0 < pJoint z) {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} (h1 : IsPosProbDist q₁)
    (h2 : IsPosProbDist q₂) :
    elbo pJoint (qProd (caviUpdate1 pJoint q₂) (caviUpdate2 pJoint (caviUpdate1 pJoint q₂))) -
        elbo pJoint (qProd q₁ q₂) =
      klDiv q₁ (caviUpdate1 pJoint q₂) +
        klDiv q₂ (caviUpdate2 pJoint (caviUpdate1 pJoint q₂)) := by
  have g1 := elbo_cavi1_gap hp h1 h2
  have g2 := elbo_cavi2_gap hp (caviUpdate1_isPosProbDist pJoint q₂) h2
  linarith

theorem elbo_cavi_sweep_gap_nonneg [Nonempty Z₁] [Nonempty Z₂] (pJoint : Z₁ × Z₂ → ℝ)
    {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} (h1 : IsPosProbDist q₁)
    (h2 : IsPosProbDist q₂) :
    0 ≤ klDiv q₁ (caviUpdate1 pJoint q₂) + klDiv q₂ (caviUpdate2 pJoint (caviUpdate1 pJoint q₂)) :=
  add_nonneg (klDiv_nonneg h1 (caviUpdate1_isPosProbDist pJoint q₂))
    (klDiv_nonneg h2 (caviUpdate2_isPosProbDist pJoint _))

theorem elbo_cavi_sweep_monotone [Nonempty Z₁] [Nonempty Z₂] {pJoint : Z₁ × Z₂ → ℝ}
    (hp : ∀ z, 0 < pJoint z) {q₁ : Z₁ → ℝ} {q₂ : Z₂ → ℝ} (h1 : IsPosProbDist q₁)
    (h2 : IsPosProbDist q₂) :
    elbo pJoint (qProd q₁ q₂) ≤
      elbo pJoint (qProd (caviUpdate1 pJoint q₂) (caviUpdate2 pJoint (caviUpdate1 pJoint q₂))) := by
  have := elbo_cavi_sweep_gap hp h1 h2
  have := elbo_cavi_sweep_gap_nonneg pJoint h1 h2
  linarith

/-- **Mean field is exact on factorized joints**. -/
theorem mean_field_exact_of_factorized [Nonempty Z₁] [Nonempty Z₂] {pJoint : Z₁ × Z₂ → ℝ}
    {f₁ : Z₁ → ℝ} {f₂ : Z₂ → ℝ} (hf₁ : ∀ a, 0 < f₁ a) (hf₂ : ∀ b, 0 < f₂ b)
    (hfac : ∀ a b, pJoint (a, b) = f₁ a * f₂ b) :
    elbo pJoint (qProd (posterior f₁) (posterior f₂)) = Real.log (evidence pJoint) := by
  have hp : ∀ z, 0 < pJoint z := fun ⟨a, b⟩ => by rw [hfac]; exact mul_pos (hf₁ a) (hf₂ b)
  have hev : evidence pJoint = evidence f₁ * evidence f₂ := by
    unfold evidence; rw [Fintype.sum_prod_type, sum_mul_sum]; simp only [hfac]
  have hq : qProd (posterior f₁) (posterior f₂) = posterior pJoint := by
    funext z
    obtain ⟨a, b⟩ := z
    simp only [qProd, posterior, hev, hfac]
    rw [div_mul_div_comm]
  rw [hq]; exact elbo_posterior hp

theorem qProd_posterior_eq_posterior [Nonempty Z₁] [Nonempty Z₂] {pJoint : Z₁ × Z₂ → ℝ}
    {f₁ : Z₁ → ℝ} {f₂ : Z₂ → ℝ} (hfac : ∀ a b, pJoint (a, b) = f₁ a * f₂ b) :
    qProd (posterior f₁) (posterior f₂) = posterior pJoint := by
  have hev : evidence pJoint = evidence f₁ * evidence f₂ := by
    unfold evidence; rw [Fintype.sum_prod_type, sum_mul_sum]; simp only [hfac]
  funext z
  obtain ⟨a, b⟩ := z
  simp only [qProd, posterior, hev, hfac]
  rw [div_mul_div_comm]

end MeanField


/-! ## 3. Importance-weighted bounds (IWAE) -/

section IWAE

variable {Z : Type*} [Fintype Z]

/-- i.i.d. product of `q` over `K` samples. -/
def prodProb {K : ℕ} (q : Z → ℝ) (z : Fin K → Z) : ℝ := ∏ k, q (z k)

/-- IWAE importance-weight average. -/
def iwaeEst {K : ℕ} (w : Z → ℝ) (z : Fin K → Z) : ℝ := (∑ k, w (z k)) / (K : ℝ)

/-- IWAE bound `E_{z₁..z_K ~ q}[log (1/K ∑ w(z_k))]`. -/
def iwaeBound (q w : Z → ℝ) (K : ℕ) : ℝ :=
  ∑ z : Fin K → Z, prodProb q z * Real.log (iwaeEst w z)

theorem prodProb_isPosProbDist (K : ℕ) {q : Z → ℝ} (hq : IsPosProbDist q) :
    IsPosProbDist (prodProb (K := K) q) := by
  refine ⟨fun z => prod_pos fun k _ => hq.1 _, ?_⟩
  calc ∑ z : Fin K → Z, prodProb q z = ∏ _k : Fin K, ∑ j, q j :=
        (Fintype.prod_sum (fun (_ : Fin K) (j : Z) => q j)).symm
    _ = 1 := by simp [hq.2]

theorem iwaeEst_pos {K : ℕ} (hK : 0 < K) {w : Z → ℝ} (hw : ∀ z, 0 < w z) (z : Fin K → Z) :
    0 < iwaeEst w z := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  exact div_pos (sum_pos (fun k _ => hw _) univ_nonempty) (Nat.cast_pos.2 hK)

/-- Splitting off coordinate `j` of a `(K + 1)`-sample. -/
theorem sum_prodProb_succAbove {n : ℕ} (q : Z → ℝ) (j : Fin (n + 1))
    (H : Z → (Fin n → Z) → ℝ) :
    ∑ z : Fin (n + 1) → Z, prodProb q z * H (z j) (fun i => z (j.succAbove i)) =
      ∑ x, ∑ y : Fin n → Z, q x * prodProb q y * H x y := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => Z) j) _ _ fun p => ?_
  obtain ⟨x, y⟩ := p
  simp only [Fin.insertNthEquiv_apply, prodProb, Fin.prod_univ_succAbove _ j,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- Marginal of one coordinate of the i.i.d. product. -/
theorem sum_prodProb_coord {n : ℕ} {q : Z → ℝ} (hq : IsPosProbDist q) (j : Fin (n + 1))
    (g : Z → ℝ) : ∑ z : Fin (n + 1) → Z, prodProb q z * g (z j) = ∑ x, q x * g x := by
  rw [show (∑ z : Fin (n + 1) → Z, prodProb q z * g (z j)) =
      ∑ x, ∑ y : Fin n → Z, q x * prodProb q y * g x from sum_prodProb_succAbove q j (fun x _ => g x)]
  refine sum_congr rfl fun x _ => ?_
  have e : ∑ y : Fin n → Z, q x * prodProb q y * g x = (∑ y : Fin n → Z, prodProb q y) * (q x * g x) := by
    rw [sum_mul]; exact sum_congr rfl fun y _ => by ring
  rw [e, (prodProb_isPosProbDist n hq).2, one_mul]

/-- Dropping one coordinate of the i.i.d. product. -/
theorem sum_prodProb_drop {n : ℕ} {q : Z → ℝ} (hq : IsPosProbDist q) (j : Fin (n + 1))
    (G : (Fin n → Z) → ℝ) :
    ∑ z : Fin (n + 1) → Z, prodProb q z * G (fun i => z (j.succAbove i)) =
      ∑ y : Fin n → Z, prodProb q y * G y := by
  rw [show (∑ z : Fin (n + 1) → Z, prodProb q z * G (fun i => z (j.succAbove i))) =
      ∑ x, ∑ y : Fin n → Z, q x * prodProb q y * G y from sum_prodProb_succAbove q j (fun _ y => G y)]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul, ← sum_mul, hq.2, one_mul]

/-- The IWAE average is unbiased: `E_q⊗K[iwaeEst w] = E_q[w]`. -/
theorem sum_prodProb_mul_iwaeEst {q : Z → ℝ} (hq : IsPosProbDist q) {K : ℕ} (hK : 0 < K)
    (w : Z → ℝ) : ∑ z : Fin K → Z, prodProb q z * iwaeEst w z = ∑ x, q x * w x := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  unfold iwaeEst
  have e : ∀ z : Fin (n + 1) → Z, prodProb q z * ((∑ k, w (z k)) / ((n + 1 : ℕ) : ℝ)) =
      (∑ k, prodProb q z * w (z k)) / ((n + 1 : ℕ) : ℝ) := fun z => by
    rw [mul_div_assoc', mul_sum]
  rw [sum_congr rfl fun z _ => e z, ← sum_div, sum_comm,
    sum_congr rfl fun k _ => sum_prodProb_coord hq k w, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- **IWAE with `K = 1` is the ELBO.** -/
theorem iwaeBound_one_eq_elbo (pJoint q : Z → ℝ) :
    iwaeBound q (fun z => pJoint z / q z) 1 = elbo pJoint q := by
  unfold iwaeBound elbo
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Z) _ _ fun z => ?_
  simp [prodProb, iwaeEst, Equiv.funUnique]

/-- **IWAE is a lower bound on the log evidence** for every `K ≥ 1`. -/
theorem iwaeBound_le_log_evidence [Nonempty Z] {pJoint q : Z → ℝ} (hp : ∀ z, 0 < pJoint z)
    (hq : IsPosProbDist q) {K : ℕ} (hK : 0 < K) :
    iwaeBound q (fun z => pJoint z / q z) K ≤ Real.log (evidence pJoint) := by
  have hw : ∀ z, 0 < pJoint z / q z := fun z => div_pos (hp z) (hq.1 z)
  have h := jensen_log (π := prodProb (K := K) q) (X := iwaeEst (fun z => pJoint z / q z))
    (fun z => ((prodProb_isPosProbDist K hq).1 z).le) (prodProb_isPosProbDist K hq).2
    (fun z => iwaeEst_pos hK hw z)
  rw [sum_prodProb_mul_iwaeEst hq hK] at h
  have e : ∑ x, q x * (pJoint x / q x) = evidence pJoint := by
    unfold evidence
    exact sum_congr rfl fun x _ => by have := (hq.1 x).ne'; field_simp
  rw [e] at h
  exact h

/-- **Exact leave-one-out average identity** behind IWAE monotonicity. -/
theorem iwae_leave_one_out {K : ℕ} (hK : 0 < K) (w : Z → ℝ) (z : Fin (K + 1) → Z) :
    (∑ k : Fin (K + 1), w (z k)) / ((K : ℝ) + 1) =
      (∑ j : Fin (K + 1), ((∑ k ∈ univ.erase j, w (z k)) / K)) / ((K : ℝ) + 1) := by
  congr 1
  have hs : ∀ j : Fin (K + 1), ∑ k ∈ univ.erase j, w (z k) = (∑ k, w (z k)) - w (z j) :=
    fun j => sum_erase_eq_sub (mem_univ j)
  simp_rw [hs]
  rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  push_cast
  field_simp
  ring

/-- Leave-one-out form of the `(K + 1)`-sample average via `succAbove`. -/
theorem iwaeEst_succ_eq_avg {K : ℕ} (hK : 0 < K) (w : Z → ℝ) (z : Fin (K + 1) → Z) :
    ∑ j : Fin (K + 1), 1 / ((K : ℝ) + 1) * iwaeEst w (fun i => z (j.succAbove i)) =
      iwaeEst w z := by
  have hs : ∀ j : Fin (K + 1), ∑ i : Fin K, w (z (j.succAbove i)) = (∑ k, w (z k)) - w (z j) :=
    fun j => by rw [Fin.sum_univ_succAbove (fun k => w (z k)) j]; ring
  unfold iwaeEst
  simp_rw [hs]
  rw [← mul_sum, ← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  push_cast
  field_simp
  ring

/-- **Burda-Grosse-Salakhutdinov monotonicity** `IWAE_K ≤ IWAE_{K+1}`. -/
theorem iwaeBound_mono_succ {q w : Z → ℝ} (hq : IsPosProbDist q) (hw : ∀ z, 0 < w z) {K : ℕ}
    (hK : 0 < K) : iwaeBound q w K ≤ iwaeBound q w (K + 1) := by
  have hpt : ∀ z : Fin (K + 1) → Z,
      ∑ j : Fin (K + 1), 1 / ((K : ℝ) + 1) * Real.log (iwaeEst w (fun i => z (j.succAbove i))) ≤
        Real.log (iwaeEst w z) := by
    intro z
    have hJ := jensen_log (π := fun _ : Fin (K + 1) => 1 / ((K : ℝ) + 1))
      (X := fun j => iwaeEst w (fun i => z (j.succAbove i))) (fun _ => by positivity)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp)
      (fun j => iwaeEst_pos hK hw _)
    rw [iwaeEst_succ_eq_avg hK w z] at hJ
    exact hJ
  have hdrop : ∀ j : Fin (K + 1), ∑ z : Fin (K + 1) → Z,
      prodProb q z * Real.log (iwaeEst w (fun i => z (j.succAbove i))) = iwaeBound q w K :=
    fun j => sum_prodProb_drop hq j (fun y => Real.log (iwaeEst w y))
  calc iwaeBound q w K = ∑ _j : Fin (K + 1), 1 / ((K : ℝ) + 1) * iwaeBound q w K := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
    _ = ∑ j : Fin (K + 1), 1 / ((K : ℝ) + 1) * ∑ z : Fin (K + 1) → Z,
          prodProb q z * Real.log (iwaeEst w (fun i => z (j.succAbove i))) :=
        sum_congr rfl fun j _ => by rw [hdrop j]
    _ = ∑ z : Fin (K + 1) → Z, prodProb q z * ∑ j : Fin (K + 1),
          1 / ((K : ℝ) + 1) * Real.log (iwaeEst w (fun i => z (j.succAbove i))) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => by ring
    _ ≤ iwaeBound q w (K + 1) := by
        unfold iwaeBound
        exact sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hpt z) ((prodProb_isPosProbDist (K + 1) hq).1 z).le

/-- IWAE monotonicity in the number of samples. -/
theorem iwaeBound_mono {q w : Z → ℝ} (hq : IsPosProbDist q) (hw : ∀ z, 0 < w z) {K₁ K₂ : ℕ}
    (h1 : 0 < K₁) (h12 : K₁ ≤ K₂) : iwaeBound q w K₁ ≤ iwaeBound q w K₂ := by
  induction K₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (iwaeBound_mono_succ hq hw (lt_of_lt_of_le h1 hn))

/-- **IWAE improves on the ELBO** for every `K ≥ 1`. -/
theorem elbo_le_iwaeBound {pJoint q : Z → ℝ} (hp : ∀ z, 0 < pJoint z) (hq : IsPosProbDist q)
    {K : ℕ} (hK : 0 < K) : elbo pJoint q ≤ iwaeBound q (fun z => pJoint z / q z) K := by
  rw [← iwaeBound_one_eq_elbo]
  exact iwaeBound_mono hq (fun z => div_pos (hp z) (hq.1 z)) one_pos hK

/-- `ELBO ≤ IWAE_K₁ ≤ IWAE_K₂ ≤ log evidence` for `1 ≤ K₁ ≤ K₂`. -/
theorem elbo_le_iwae_le_iwae_le_log_evidence [Nonempty Z] {pJoint q : Z → ℝ}
    (hp : ∀ z, 0 < pJoint z) (hq : IsPosProbDist q) {K₁ K₂ : ℕ} (h1 : 0 < K₁) (h12 : K₁ ≤ K₂) :
    elbo pJoint q ≤ iwaeBound q (fun z => pJoint z / q z) K₁ ∧
      iwaeBound q (fun z => pJoint z / q z) K₁ ≤ iwaeBound q (fun z => pJoint z / q z) K₂ ∧
      iwaeBound q (fun z => pJoint z / q z) K₂ ≤ Real.log (evidence pJoint) :=
  ⟨elbo_le_iwaeBound hp hq h1, iwaeBound_mono hq (fun z => div_pos (hp z) (hq.1 z)) h1 h12,
    iwaeBound_le_log_evidence hp hq (lt_of_lt_of_le h1 h12)⟩

end IWAE


/-! ## 4. Forward-KL moment matching and the CUBO upper bound -/

section ForwardKLCubo

variable {Z : Type*} [Fintype Z]

/-- Partition function of the one-parameter exponential family with statistic `T`. -/
def expFamZ (T : Z → ℝ) (θ : ℝ) : ℝ := ∑ z, Real.exp (θ * T z)

/-- One-parameter exponential family `e_θ(z) ∝ exp(θ T z)`. -/
def expFamProb (T : Z → ℝ) (θ : ℝ) (z : Z) : ℝ := Real.exp (θ * T z) / expFamZ T θ

theorem expFamZ_pos [Nonempty Z] (T : Z → ℝ) (θ : ℝ) : 0 < expFamZ T θ :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem expFamProb_isPosProbDist [Nonempty Z] (T : Z → ℝ) (θ : ℝ) :
    IsPosProbDist (expFamProb T θ) :=
  gibbs_isPosProbDist (fun z => θ * T z)

/-- Forward KL onto the exponential family, in closed form. -/
theorem klDiv_expFamProb [Nonempty Z] {p : Z → ℝ} (hp : IsPosProbDist p) (T : Z → ℝ) (θ : ℝ) :
    klDiv p (expFamProb T θ) =
      ∑ z, p z * Real.log (p z) - θ * ∑ z, p z * T z + Real.log (expFamZ T θ) := by
  have h : klDiv p (expFamProb T θ) = ∑ z, p z * Real.log (p z) - ∑ z, p z * (θ * T z) +
      Real.log (expFamZ T θ) := klDiv_gibbs hp (fun z => θ * T z)
  have hl : ∑ z, p z * (θ * T z) = θ * ∑ z, p z * T z := by
    rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
  rw [hl] at h; exact h

/-- **Exact forward-KL Pythagorean gap under moment matching.** -/
theorem forward_kl_expfam_gap [Nonempty Z] {p : Z → ℝ} (hp : IsPosProbDist p) (T : Z → ℝ)
    {θstar : ℝ} (hm : ∑ z, expFamProb T θstar z * T z = ∑ z, p z * T z) (θ : ℝ) :
    klDiv p (expFamProb T θ) - klDiv p (expFamProb T θstar) =
      klDiv (expFamProb T θstar) (expFamProb T θ) := by
  have hs := expFamProb_isPosProbDist T θstar
  have hself := klDiv_expFamProb hs T θstar
  rw [klDiv_self] at hself
  rw [klDiv_expFamProb hp T θ, klDiv_expFamProb hp T θstar, klDiv_expFamProb hs T θ]
  rw [hm] at hself ⊢
  linarith

theorem forward_kl_expfam_gap_nonneg [Nonempty Z] {p : Z → ℝ} (hp : IsPosProbDist p)
    (T : Z → ℝ) {θstar : ℝ} (hm : ∑ z, expFamProb T θstar z * T z = ∑ z, p z * T z) (θ : ℝ) :
    0 ≤ klDiv p (expFamProb T θ) - klDiv p (expFamProb T θstar) := by
  rw [forward_kl_expfam_gap hp T hm θ]
  exact klDiv_nonneg (expFamProb_isPosProbDist T θstar) (expFamProb_isPosProbDist T θ)

/-- **Moment matching minimizes the forward KL** over the exponential family. -/
theorem forward_kl_moment_matching [Nonempty Z] {p : Z → ℝ} (hp : IsPosProbDist p)
    (T : Z → ℝ) {θstar : ℝ} (hm : ∑ z, expFamProb T θstar z * T z = ∑ z, p z * T z) (θ : ℝ) :
    klDiv p (expFamProb T θstar) ≤ klDiv p (expFamProb T θ) := by
  have := forward_kl_expfam_gap_nonneg hp T hm θ
  linarith

/-- Variance identity behind the CUBO:
`∑ q (p/q)² - evidence² = ∑ q (p/q - evidence)²`. -/
theorem cubo_gap_identity {pJoint q : Z → ℝ} (hq : IsPosProbDist q) :
    ∑ z, q z * (pJoint z / q z) ^ 2 - evidence pJoint ^ 2 =
      ∑ z, q z * (pJoint z / q z - evidence pJoint) ^ 2 := by
  have h1 : ∑ z, q z * (pJoint z / q z) = evidence pJoint := by
    unfold evidence
    exact sum_congr rfl fun z _ => by have := (hq.1 z).ne'; field_simp
  have e : ∀ z, q z * (pJoint z / q z - evidence pJoint) ^ 2 = q z * (pJoint z / q z) ^ 2 -
      2 * evidence pJoint * (q z * (pJoint z / q z)) + evidence pJoint ^ 2 * q z :=
    fun z => by ring
  rw [sum_congr rfl fun z _ => e z, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h1,
    hq.2]
  ring

theorem log_evidence_eq_half_log_sq (pJoint : Z → ℝ) :
    Real.log (evidence pJoint) = 1 / 2 * Real.log (evidence pJoint ^ 2) := by
  rw [Real.log_pow]; push_cast; ring

/-- **CUBO is an upper bound on the log evidence.** -/
theorem log_evidence_le_cubo [Nonempty Z] {pJoint q : Z → ℝ} (hp : ∀ z, 0 < pJoint z)
    (hq : IsPosProbDist q) : Real.log (evidence pJoint) ≤ cubo pJoint q := by
  have hE := evidence_pos hp
  have hg := cubo_gap_identity (pJoint := pJoint) hq
  have hnn : 0 ≤ ∑ z, q z * (pJoint z / q z - evidence pJoint) ^ 2 :=
    sum_nonneg fun z _ => mul_nonneg (hq.1 z).le (sq_nonneg _)
  have hle : evidence pJoint ^ 2 ≤ ∑ z, q z * (pJoint z / q z) ^ 2 := by linarith
  unfold cubo
  rw [log_evidence_eq_half_log_sq pJoint]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hle) (by norm_num)

theorem eq_posterior_iff_cubo_gap_zero [Nonempty Z] {pJoint q : Z → ℝ} (hp : ∀ z, 0 < pJoint z)
    (hq : IsPosProbDist q) :
    q = posterior pJoint ↔ ∑ z, q z * (pJoint z / q z - evidence pJoint) ^ 2 = 0 := by
  have hE := evidence_pos hp
  constructor
  · rintro rfl
    refine sum_eq_zero fun z _ => ?_
    have h : pJoint z / posterior pJoint z = evidence pJoint := by
      unfold posterior; have := (hp z).ne'; field_simp
    rw [h, sub_self]; ring
  · intro h0
    have hz := (sum_eq_zero_iff_of_nonneg fun z _ =>
      mul_nonneg (hq.1 z).le (sq_nonneg (pJoint z / q z - evidence pJoint))).1 h0
    funext z
    rcases mul_eq_zero.1 (hz z (mem_univ z)) with h | h
    · exact absurd h (hq.1 z).ne'
    · have h' : pJoint z / q z = evidence pJoint := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
      rw [div_eq_iff (hq.1 z).ne'] at h'
      unfold posterior
      rw [eq_div_iff hE.ne']
      linarith

/-- **CUBO equality case**: tight exactly at the posterior. -/
theorem log_evidence_eq_cubo_iff [Nonempty Z] {pJoint q : Z → ℝ} (hp : ∀ z, 0 < pJoint z)
    (hq : IsPosProbDist q) : Real.log (evidence pJoint) = cubo pJoint q ↔ q = posterior pJoint := by
  have hE := evidence_pos hp
  have hg := cubo_gap_identity (pJoint := pJoint) hq
  have hnn : 0 ≤ ∑ z, q z * (pJoint z / q z - evidence pJoint) ^ 2 :=
    sum_nonneg fun z _ => mul_nonneg (hq.1 z).le (sq_nonneg _)
  rw [eq_posterior_iff_cubo_gap_zero hp hq]
  unfold cubo
  rw [log_evidence_eq_half_log_sq pJoint]
  constructor
  · intro heq
    by_contra hne
    have hpos := lt_of_le_of_ne hnn (Ne.symm hne)
    have hlt : evidence pJoint ^ 2 < ∑ z, q z * (pJoint z / q z) ^ 2 := by linarith
    have := Real.log_lt_log (by positivity) hlt
    linarith
  · intro h
    have : ∑ z, q z * (pJoint z / q z) ^ 2 = evidence pJoint ^ 2 := by linarith
    rw [this]

theorem log_evidence_lt_cubo_of_ne [Nonempty Z] {pJoint q : Z → ℝ} (hp : ∀ z, 0 < pJoint z)
    (hq : IsPosProbDist q) (hne : q ≠ posterior pJoint) :
    Real.log (evidence pJoint) < cubo pJoint q :=
  lt_of_le_of_ne (log_evidence_le_cubo hp hq) fun h => hne ((log_evidence_eq_cubo_iff hp hq).1 h)

/-- **ELBO-evidence-CUBO sandwich.** -/
theorem elbo_le_log_evidence_le_cubo [Nonempty Z] {pJoint q : Z → ℝ} (hp : ∀ z, 0 < pJoint z)
    (hq : IsPosProbDist q) :
    elbo pJoint q ≤ Real.log (evidence pJoint) ∧ Real.log (evidence pJoint) ≤ cubo pJoint q :=
  ⟨elbo_le_log_evidence hp hq, log_evidence_le_cubo hp hq⟩

/-- Strict sandwich away from the posterior. -/
theorem elbo_lt_log_evidence_lt_cubo [Nonempty Z] {pJoint q : Z → ℝ} (hp : ∀ z, 0 < pJoint z)
    (hq : IsPosProbDist q) (hne : q ≠ posterior pJoint) :
    elbo pJoint q < Real.log (evidence pJoint) ∧ Real.log (evidence pJoint) < cubo pJoint q :=
  ⟨elbo_lt_log_evidence_of_ne hp hq hne, log_evidence_lt_cubo_of_ne hp hq hne⟩

end ForwardKLCubo


/-! ## 5. Concrete examples -/

section Examples

/-- Two-state joint `(3/8, 1/8)`: evidence `1/2`, posterior `(3/4, 1/4)`. -/
def exJoint : Fin 2 → ℝ := ![3 / 8, 1 / 8]

/-- Uniform variational distribution on `Fin 2`. -/
def exQ : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem exJoint_pos : ∀ z, 0 < exJoint z := by
  intro z; fin_cases z <;> simp [exJoint]

theorem exQ_isPosProbDist : IsPosProbDist exQ :=
  ⟨by intro z; fin_cases z <;> simp [exQ], by simp [exQ, Fin.sum_univ_two]; norm_num⟩

theorem ex_evidence : evidence exJoint = 1 / 2 := by
  simp [evidence, exJoint, Fin.sum_univ_two]; norm_num

theorem ex_posterior : posterior exJoint = ![3 / 4, 1 / 4] := by
  funext z; unfold posterior; rw [ex_evidence]; fin_cases z <;> simp [exJoint] <;> norm_num

theorem exQ_ne_posterior : exQ ≠ posterior exJoint := by
  rw [ex_posterior]; intro h
  have := congrFun h 0
  simp [exQ] at this
  norm_num at this

theorem ex_elbo_eq : elbo exJoint exQ = 1 / 2 * Real.log (3 / 4) + 1 / 2 * Real.log (1 / 4) := by
  simp only [elbo, exJoint, exQ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

theorem ex_cubo_eq : cubo exJoint exQ = 1 / 2 * Real.log (5 / 16) := by
  simp only [cubo, exJoint, exQ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

/-- **Strict ELBO < log evidence < CUBO sandwich** on the two-state example. -/
theorem ex_strict_sandwich :
    elbo exJoint exQ < Real.log (1 / 2) ∧ Real.log (1 / 2) < cubo exJoint exQ := by
  rw [← ex_evidence]
  exact elbo_lt_log_evidence_lt_cubo exJoint_pos exQ_isPosProbDist exQ_ne_posterior

theorem ex_kl_pos : 0 < klDiv exQ (posterior exJoint) :=
  klDiv_pos_of_ne exQ_isPosProbDist (posterior_isPosProbDist exJoint_pos) exQ_ne_posterior

theorem ex_iwae_sandwich :
    elbo exJoint exQ ≤ iwaeBound exQ (fun z => exJoint z / exQ z) 2 ∧
      iwaeBound exQ (fun z => exJoint z / exQ z) 2 ≤ Real.log (1 / 2) := by
  rw [← ex_evidence]
  exact ⟨elbo_le_iwaeBound exJoint_pos exQ_isPosProbDist (by norm_num),
    iwaeBound_le_log_evidence exJoint_pos exQ_isPosProbDist (by norm_num)⟩

/-- Correlated `Bool × Bool` joint: `3/8` on the diagonal, `1/8` off it. -/
def exJoint2 : Bool × Bool → ℝ := fun z => if z.1 = z.2 then 3 / 8 else 1 / 8

/-- Factor `(P(true), P(false)) = (3/4, 1/4)`. -/
def exQb : Bool → ℝ := fun b => if b then 3 / 4 else 1 / 4

theorem exJoint2_pos : ∀ z, 0 < exJoint2 z := fun z => by
  unfold exJoint2; split_ifs <;> norm_num

theorem exQb_isPosProbDist : IsPosProbDist exQb :=
  ⟨fun b => by unfold exQb; split_ifs <;> norm_num, by simp [exQb]; norm_num⟩

theorem ex_joint2_evidence : evidence exJoint2 = 1 := by
  simp [evidence, exJoint2, Fintype.sum_prod_type]; norm_num

theorem ex_cavi1_isPosProbDist : IsPosProbDist (caviUpdate1 exJoint2 exQb) :=
  caviUpdate1_isPosProbDist exJoint2 exQb

theorem ex_cavi1_monotone :
    elbo exJoint2 (qProd exQb exQb) ≤ elbo exJoint2 (qProd (caviUpdate1 exJoint2 exQb) exQb) :=
  elbo_cavi1_monotone exJoint2_pos exQb_isPosProbDist exQb_isPosProbDist

theorem ex_cavi_sweep_monotone :
    elbo exJoint2 (qProd exQb exQb) ≤ elbo exJoint2
      (qProd (caviUpdate1 exJoint2 exQb) (caviUpdate2 exJoint2 (caviUpdate1 exJoint2 exQb))) :=
  elbo_cavi_sweep_monotone exJoint2_pos exQb_isPosProbDist exQb_isPosProbDist

theorem ex_entropy_qProd :
    shannonEntropy (qProd exQb exQb) = shannonEntropy exQb + shannonEntropy exQb :=
  shannonEntropy_qProd exQb_isPosProbDist exQb_isPosProbDist

theorem ex_ell1_true :
    ell1 exJoint2 exQb true = 3 / 4 * Real.log (3 / 8) + 1 / 4 * Real.log (1 / 8) := by
  simp [ell1, exJoint2, exQb]

theorem ex_ell1_false :
    ell1 exJoint2 exQb false = 1 / 4 * Real.log (3 / 8) + 3 / 4 * Real.log (1 / 8) := by
  simp [ell1, exJoint2, exQb]; ring

/-- The CAVI update moves the first factor: `exQb ≠ caviUpdate1 exJoint2 exQb`
(its odds are `√3`, not `3`), so the coordinate step strictly increases the ELBO. -/
theorem ex_cavi1_moves : exQb ≠ caviUpdate1 exJoint2 exQb := by
  intro h
  have ht := congrFun h true
  have hf := congrFun h false
  simp only [exQb, caviUpdate1, ite_true, Bool.false_eq_true, ite_false] at ht hf
  have hZ := caviZ1_pos exJoint2 exQb
  have hodds : Real.exp (ell1 exJoint2 exQb true) = 3 * Real.exp (ell1 exJoint2 exQb false) := by
    rw [eq_div_iff hZ.ne'] at ht hf; linarith
  have hl := congrArg Real.log hodds
  rw [Real.log_exp, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, ex_ell1_true,
    ex_ell1_false] at hl
  have h38 : Real.log (3 / 8) = Real.log 3 + Real.log (1 / 8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [h38] at hl
  linarith

theorem ex_cavi1_strict :
    elbo exJoint2 (qProd exQb exQb) < elbo exJoint2 (qProd (caviUpdate1 exJoint2 exQb) exQb) :=
  lt_of_le_of_ne ex_cavi1_monotone fun h =>
    ex_cavi1_moves ((elbo_cavi1_eq_iff exJoint2_pos exQb_isPosProbDist exQb_isPosProbDist).1 h)

/-- Mean field is exact on the factorized joint `(3/4, 1/4) ⊗ (3/4, 1/4)`. -/
theorem ex_mean_field_exact :
    elbo (fun z : Bool × Bool => exQb z.1 * exQb z.2) (qProd (posterior exQb) (posterior exQb)) =
      Real.log (evidence (fun z : Bool × Bool => exQb z.1 * exQb z.2)) :=
  mean_field_exact_of_factorized exQb_isPosProbDist.1 exQb_isPosProbDist.1 fun _ _ => rfl

end Examples

end

end StatKit.VariationalInference
