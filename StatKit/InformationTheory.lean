import Mathlib

/-!
# StatKit.InformationTheory: entropy, KL, TV, Hellinger, DPI, Pinsker, tensorization, Le Cam

Finite discrete distributions `IsPMF p` (`p ≥ 0`, `∑ p = 1`) on `[Fintype α]`.
* Entropy `entropy p = -∑ p log p` (`0 log 0 = 0` via `Real.log 0 = 0`): `entropy_nonneg`,
  `entropy_le_log_card` (`H(p) ≤ log |α|`, via Gibbs against the uniform pmf).
* KL `klDiv p q = ∑ p log (p/q)` under `AbsCont p q`: Gibbs `klDiv_nonneg`, equality case
  `klDiv_eq_zero_iff` (`KL = 0 ↔ p = q`).
* TV `tvDist p q = ½ ∑ |p - q|`: `tvDist_eq_pos`, `tvDist_eq_filter`
  (`= ∑_{q ≤ p} (p - q)`), `abs_event_le_tv` (`|P(A) - Q(A)| ≤ TV` for every event),
  `event_tv_attained` (`A = {q ≤ p}`), `tvDist_nonneg`, `tvDist_le_one`, `tvDist_comm`,
  `tvDist_triangle`.
* Hellinger `hellingerSq p q = ½ ∑ (√p - √q)²`: `hellingerSq_nonneg`, `hellingerSq_le_one`,
  `hellingerSq_le_tv` (`H² ≤ TV`), `tv_le_sqrt_hellinger` (`TV ≤ √(2 H²)`, Cauchy-Schwarz).
* `log_sum_ineq` (finsets, `b = 0` allowed where `a = 0`); Markov kernels `IsMarkovKernel`,
  `pushforward`, `pushforward_isPMF`; data processing `klDiv_dpi`, `tvDist_dpi`.
* Pinsker with the exact constant 2: `binKL_pinsker` (`2(a-b)² ≤ binKL a b`, monotonicity of
  `pinskerAux` from the sign of its derivative `(a - t)(4 - 1/(t(1-t)))`), `pinsker`
  (`2 TV² ≤ KL`, log-sum on `{q ≤ p}` and its complement), `tv_le_sqrt_kl`;
  `pinsker_constant_four_fails` (`KL(Bern ½ ‖ Bern ¾) < 4 TV²`).
* Tensorization: `klDiv_prod` (`KL(p₁⊗p₂ ‖ q₁⊗q₂) = KL₁ + KL₂`), `klDiv_iid` (`= n KL`).
* Le Cam: `testing_bound` (`P₀(Aᶜ) + P₁(A) ≥ 1 - TV`), `testing_bound_max`, `le_cam`
  (`max risk ≥ (Δ/2)(1 - TV)` when `|θ₀ - θ₁| ≥ 2Δ`), `le_cam_kl` (`≥ (Δ/2)(1 - √(KL/2))`).
* Bernoulli: `klDiv_bern_half` (`= -½ log(1 - 4δ²)`), `klDiv_bern_half_le` (`≤ 2δ²/(1-4δ²)`),
  `klDiv_bern_half_le_eight` (`≤ 8δ²` for `|δ| ≤ ¼`), `bern_two_point`, and the explicit
  `Ω(1/√n)` minimax bound `bern_minimax_lower` (`≥ 1/(32√n)` with `δ = 1/(4√n)`).

Not covered: continuous distributions / measure-theoretic KL, Fano and Assouad, chi-square and
general f-divergences, optimal constants beyond Pinsker.
-/

namespace StatKit.InformationTheory
open Finset Real

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Finite pmf. -/
def IsPMF (p : α → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Absolute continuity `p ≪ q`. -/
def AbsCont (p q : α → ℝ) : Prop := ∀ x, 0 < p x → 0 < q x

/-- Shannon entropy (nats); `0 log 0 = 0` since `Real.log 0 = 0`. -/
noncomputable def entropy (p : α → ℝ) : ℝ := - ∑ x, p x * Real.log (p x)

/-- Kullback-Leibler divergence. -/
noncomputable def klDiv (p q : α → ℝ) : ℝ := ∑ x, p x * Real.log (p x / q x)

/-- Total variation distance. -/
noncomputable def tvDist (p q : α → ℝ) : ℝ := (1 / 2) * ∑ x, |p x - q x|

/-- Squared Hellinger distance. -/
noncomputable def hellingerSq (p q : α → ℝ) : ℝ :=
  (1 / 2) * ∑ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2

theorem IsPMF.le_one {p : α → ℝ} (hp : IsPMF p) (x : α) : p x ≤ 1 :=
  hp.2 ▸ single_le_sum (fun y _ => hp.1 y) (mem_univ x)

/-! ### Entropy -/

theorem entropy_nonneg {p : α → ℝ} (hp : IsPMF p) : 0 ≤ entropy p := by
  unfold entropy
  rw [neg_nonneg]
  exact sum_nonpos fun x _ =>
    mul_nonpos_of_nonneg_of_nonpos (hp.1 x) (Real.log_nonpos (hp.1 x) (hp.le_one x))

/-- Per-term Gibbs inequality `a - b ≤ a log (a / b)`. -/
theorem kl_term_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.lt_or_eq with ha | ha
  · have hb' := hab ha
    have h := Real.log_le_sub_one_of_pos (div_pos hb' ha)
    have e : Real.log (a / b) = - Real.log (b / a) := by rw [← Real.log_inv, inv_div]
    have e2 : a * (b / a - 1) = b - a := by field_simp
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left h ha.le]
  · subst ha; simp; linarith

/-- Strict per-term Gibbs inequality. -/
theorem kl_term_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hb ha)
    (fun h1 => hne ((div_eq_one_iff_eq ha.ne').1 h1).symm)
  have e : Real.log (a / b) = - Real.log (b / a) := by rw [← Real.log_inv, inv_div]
  have e2 : a * (b / a - 1) = b - a := by field_simp
  rw [e]; nlinarith [mul_lt_mul_of_pos_left h ha]

/-- **Gibbs' inequality**. -/
theorem klDiv_nonneg {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hpq : AbsCont p q) :
    0 ≤ klDiv p q := by
  have h := sum_le_sum fun x (_ : x ∈ univ) => kl_term_ge (hp.1 x) (hq.1 x) (hpq x)
  rw [sum_sub_distrib, hp.2, hq.2, sub_self] at h
  exact h

/-- Gibbs equality case: `KL(p‖q) = 0 ↔ p = q`. -/
theorem klDiv_eq_zero_iff {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hpq : AbsCont p q) :
    klDiv p q = 0 ↔ p = q := by
  constructor
  · intro h0
    have hs : ∑ x, (p x * Real.log (p x / q x) - (p x - q x)) = 0 := by
      rw [sum_sub_distrib, sum_sub_distrib, hp.2, hq.2]; unfold klDiv at h0; rw [h0]; ring
    have hz := (sum_eq_zero_iff_of_nonneg fun x _ =>
      sub_nonneg.2 (kl_term_ge (hp.1 x) (hq.1 x) (hpq x))).1 hs
    funext x
    have hx := hz x (mem_univ x)
    rcases (hp.1 x).lt_or_eq with hpx | hpx
    · by_contra hne
      have := kl_term_gt hpx (hpq x hpx) hne
      linarith
    · rw [← hpx] at hx ⊢; simp at hx; linarith
  · rintro rfl
    unfold klDiv
    refine sum_eq_zero fun x _ => ?_
    by_cases h : p x = 0
    · simp [h]
    · rw [div_self h, Real.log_one, mul_zero]

/-- `0 ≤ H(p) ≤ log |α|`. -/
theorem entropy_le_log_card {p : α → ℝ} (hp : IsPMF p) :
    entropy p ≤ Real.log (Fintype.card α) := by
  have hne : Nonempty α := by
    by_contra h; rw [not_nonempty_iff] at h; have := hp.2; simp at this
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  let u : α → ℝ := fun _ => 1 / Fintype.card α
  have hu : IsPMF u := ⟨fun _ => by positivity, by simp [u, card_univ]⟩
  have hk := klDiv_nonneg hp hu fun _ _ => by positivity
  have e : klDiv p u = - entropy p + Real.log (Fintype.card α) := by
    have e1 : ∀ x, p x * Real.log (p x / u x) =
        p x * Real.log (p x) + p x * Real.log (Fintype.card α) := fun x => by
      by_cases h : p x = 0
      · simp [h]
      · simp only [u, div_div_eq_mul_div, div_one]
        rw [Real.log_mul h hc.ne']; ring
    unfold klDiv entropy; simp_rw [e1]; rw [sum_add_distrib, ← sum_mul, hp.2]; ring
  linarith

/-! ### Total variation -/

theorem tvDist_comm (p q : α → ℝ) : tvDist p q = tvDist q p := by
  unfold tvDist; simp_rw [abs_sub_comm]

theorem tvDist_nonneg (p q : α → ℝ) : 0 ≤ tvDist p q := by
  unfold tvDist; have := sum_nonneg fun x (_ : x ∈ univ) => abs_nonneg (p x - q x); linarith

theorem tvDist_triangle (p q r : α → ℝ) : tvDist p r ≤ tvDist p q + tvDist q r := by
  unfold tvDist
  rw [← mul_add, ← sum_add_distrib]
  gcongr with x
  exact abs_sub_le _ _ _

theorem tvDist_self (p : α → ℝ) : tvDist p p = 0 := by simp [tvDist]

/-- Positive-part form: `TV = ∑ max (p - q) 0`. -/
theorem tvDist_eq_pos {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    tvDist p q = ∑ x, max (p x - q x) 0 := by
  have h1 : ∀ x, |p x - q x| = 2 * max (p x - q x) 0 - (p x - q x) := fun x => by
    rcases le_total (q x) (p x) with h | h
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  unfold tvDist; simp_rw [h1]
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, hp.2, hq.2]; ring

/-- `TV = ∑_{q x ≤ p x} (p x - q x)`. -/
theorem tvDist_eq_filter {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    tvDist p q = ∑ x with q x ≤ p x, (p x - q x) := by
  rw [tvDist_eq_pos hp hq, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith [not_le.1 h])

theorem event_sub_le_tv {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) (A : Finset α) :
    ∑ x ∈ A, p x - ∑ x ∈ A, q x ≤ tvDist p q := by
  rw [tvDist_eq_pos hp hq, ← sum_sub_distrib]
  calc ∑ x ∈ A, (p x - q x) ≤ ∑ x ∈ A, max (p x - q x) 0 := sum_le_sum fun x _ => le_max_left _ _
    _ ≤ ∑ x, max (p x - q x) 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ => le_max_right _ _

/-- Variational characterization: `|P(A) - Q(A)| ≤ TV(p, q)` for every event `A`. -/
theorem abs_event_le_tv {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) (A : Finset α) :
    |∑ x ∈ A, p x - ∑ x ∈ A, q x| ≤ tvDist p q := by
  rw [abs_le]
  constructor
  · have := event_sub_le_tv hq hp A; rw [tvDist_comm] at this; linarith
  · exact event_sub_le_tv hp hq A

/-- The supremum is attained at `A = {x | q x ≤ p x}`. -/
theorem event_tv_attained {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    ∑ x with q x ≤ p x, p x - ∑ x with q x ≤ p x, q x = tvDist p q := by
  rw [tvDist_eq_filter hp hq, sum_sub_distrib]

theorem tvDist_le_one {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) : tvDist p q ≤ 1 := by
  rw [tvDist_eq_pos hp hq, ← hp.2]
  exact sum_le_sum fun x _ => max_le (by linarith [hq.1 x]) (hp.1 x)

/-! ### Hellinger -/

theorem hellingerSq_nonneg (p q : α → ℝ) : 0 ≤ hellingerSq p q := by
  unfold hellingerSq
  have := sum_nonneg fun x (_ : x ∈ univ) => sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x))
  linarith

theorem sqrt_diff_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * (Real.sqrt a * Real.sqrt b) := by
  have h1 := Real.sq_sqrt ha; have h2 := Real.sq_sqrt hb; nlinarith

theorem hellingerSq_le_one {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) : hellingerSq p q ≤ 1 := by
  unfold hellingerSq
  have h : ∑ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ≤ ∑ x, (p x + q x) :=
    sum_le_sum fun x _ => by
      rw [sqrt_diff_sq (hp.1 x) (hq.1 x)]
      have := mul_nonneg (Real.sqrt_nonneg (p x)) (Real.sqrt_nonneg (q x)); linarith
  rw [sum_add_distrib, hp.2, hq.2] at h; linarith

theorem abs_sub_eq_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| = |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
  have e : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
    have h1 := Real.sq_sqrt ha; have h2 := Real.sq_sqrt hb; nlinarith
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]

/-- `H² ≤ TV`. -/
theorem hellingerSq_le_tv {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    hellingerSq p q ≤ tvDist p q := by
  unfold hellingerSq tvDist
  gcongr with x
  rw [abs_sub_eq_sqrt (hp.1 x) (hq.1 x), ← sq_abs]
  rw [sq]
  gcongr
  calc |Real.sqrt (p x) - Real.sqrt (q x)| ≤ |Real.sqrt (p x)| + |Real.sqrt (q x)| := abs_sub _ _
    _ = Real.sqrt (p x) + Real.sqrt (q x) := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]

/-- `TV ≤ √(2 H²)` (Cauchy-Schwarz). -/
theorem tv_le_sqrt_hellinger {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    tvDist p q ≤ Real.sqrt (2 * hellingerSq p q) := by
  apply Real.le_sqrt_of_sq_le
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun x => |Real.sqrt (p x) - Real.sqrt (q x)|)
    (fun x => Real.sqrt (p x) + Real.sqrt (q x))
  have hsum : ∑ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ≤ 4 := by
    have : ∑ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ≤ ∑ x, 2 * (p x + q x) :=
      sum_le_sum fun x _ => by
        have h1 := Real.sq_sqrt (hp.1 x); have h2 := Real.sq_sqrt (hq.1 x)
        nlinarith [sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x))]
    rw [← mul_sum, sum_add_distrib, hp.2, hq.2] at this; linarith
  simp_rw [sq_abs] at cs
  simp_rw [← abs_sub_eq_sqrt (hp.1 _) (hq.1 _)] at cs
  unfold tvDist hellingerSq
  have h0 : 0 ≤ ∑ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 :=
    sum_nonneg fun x _ => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hsum h0]


/-! ### Log-sum inequality -/

/-- Per-term log-sum bound: `a log c + a - b c ≤ a log (a / b)` for `c > 0`. -/
theorem logsum_term {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) (hc : 0 < c) :
    a * Real.log c + a - b * c ≤ a * Real.log (a / b) := by
  have h := kl_term_ge ha (mul_nonneg hb hc.le) fun h => mul_pos (hab h) hc
  rcases ha.lt_or_eq with ha' | ha'
  · have hb' := hab ha'
    have e : Real.log (a / (b * c)) = Real.log (a / b) - Real.log c := by
      rw [← div_div, Real.log_div (div_pos ha' hb').ne' hc.ne']
    rw [e] at h; nlinarith
  · subst ha'; simp; positivity

/-- **Log-sum inequality** on a finset (`b i = 0` allowed where `a i = 0`). -/
theorem log_sum_ineq {ι : Type*} (s : Finset ι) {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hab : ∀ i ∈ s, 0 < a i → 0 < b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  rcases (sum_nonneg ha).lt_or_eq with hA | hA
  · obtain ⟨j, hj, haj⟩ : ∃ j ∈ s, 0 < a j := by
      by_contra h
      simp only [not_exists, not_and, not_lt] at h
      linarith [sum_nonpos h]
    have hB : 0 < ∑ i ∈ s, b i := lt_of_lt_of_le (hab j hj haj) (single_le_sum hb hj)
    have key := sum_le_sum fun i hi =>
      logsum_term (ha i hi) (hb i hi) (hab i hi) (div_pos hA hB)
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul] at key
    have e : (∑ i ∈ s, b i) * ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) = ∑ i ∈ s, a i := by
      field_simp
    linarith
  · rw [← hA, zero_mul]
    have hz := (sum_eq_zero_iff_of_nonneg ha).1 hA.symm
    exact sum_nonneg fun i hi => by rw [hz i hi, zero_mul]

/-! ### Markov kernels and the data-processing inequality -/

/-- Markov kernel `K : α → β → ℝ` (rows are pmfs). -/
def IsMarkovKernel (K : α → β → ℝ) : Prop := (∀ x y, 0 ≤ K x y) ∧ ∀ x, ∑ y, K x y = 1

/-- Pushforward `(K p)(y) = ∑ x, p x K x y`. -/
def pushforward (K : α → β → ℝ) (p : α → ℝ) (y : β) : ℝ := ∑ x, p x * K x y

theorem pushforward_isPMF {K : α → β → ℝ} (hK : IsMarkovKernel K) {p : α → ℝ} (hp : IsPMF p) :
    IsPMF (pushforward K p) := by
  refine ⟨fun y => sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hK.1 x y), ?_⟩
  unfold pushforward; rw [sum_comm]; simp_rw [← mul_sum, hK.2, mul_one, hp.2]

theorem pos_of_mul_pos_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a * b) :
    0 < a ∧ 0 < b := by
  rcases ha.lt_or_eq with ha | ha
  · rcases hb.lt_or_eq with hb | hb
    · exact ⟨ha, hb⟩
    · rw [← hb, mul_zero] at h; exact absurd h (lt_irrefl 0)
  · rw [← ha, zero_mul] at h; exact absurd h (lt_irrefl 0)

/-- **Data-processing inequality for KL**. -/
theorem klDiv_dpi {K : α → β → ℝ} (hK : IsMarkovKernel K) {p q : α → ℝ} (hp : IsPMF p)
    (hq : IsPMF q) (hpq : AbsCont p q) :
    klDiv (pushforward K p) (pushforward K q) ≤ klDiv p q := by
  calc klDiv (pushforward K p) (pushforward K q)
      ≤ ∑ y, ∑ x, (p x * K x y) * Real.log ((p x * K x y) / (q x * K x y)) :=
        sum_le_sum fun y _ => log_sum_ineq univ (fun x _ => mul_nonneg (hp.1 x) (hK.1 x y))
          (fun x _ => mul_nonneg (hq.1 x) (hK.1 x y)) fun x _ h => by
            obtain ⟨h1, h2⟩ := pos_of_mul_pos_nonneg (hp.1 x) (hK.1 x y) h
            exact mul_pos (hpq x h1) h2
    _ = ∑ y, ∑ x, K x y * (p x * Real.log (p x / q x)) := by
        refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
        by_cases hk : K x y = 0
        · simp [hk]
        · rw [mul_div_mul_right _ _ hk]; ring
    _ = klDiv p q := by
        rw [sum_comm]; unfold klDiv
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_mul, hK.2, one_mul]

/-- **Data-processing inequality for total variation**. -/
theorem tvDist_dpi {K : α → β → ℝ} (hK : IsMarkovKernel K) (p q : α → ℝ) :
    tvDist (pushforward K p) (pushforward K q) ≤ tvDist p q := by
  unfold tvDist pushforward
  gcongr
  calc ∑ y, |∑ x, p x * K x y - ∑ x, q x * K x y|
      ≤ ∑ y, ∑ x, |p x - q x| * K x y := sum_le_sum fun y _ => by
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
        rw [← sub_mul, abs_mul, abs_of_nonneg (hK.1 x y)]
    _ = ∑ x, |p x - q x| := by
        rw [sum_comm]; refine sum_congr rfl fun x _ => ?_; rw [← mul_sum, hK.2, mul_one]

/-! ### Pinsker -/

/-- Binary KL divergence. -/
noncomputable def binKL (a b : ℝ) : ℝ :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

theorem four_le_inv {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 4 ≤ 1 / (t * (1 - t)) := by
  rw [le_div_iff₀ (mul_pos h0 (by linarith))]; nlinarith [sq_nonneg (2 * t - 1)]

/-- Auxiliary potential `G(t) = -a log t - (1-a) log (1-t) - 2 (a-t)²`. -/
noncomputable def pinskerAux (a t : ℝ) : ℝ :=
  -a * Real.log t - (1 - a) * Real.log (1 - t) - 2 * (a - t) ^ 2

theorem pinskerAux_hasDeriv (a : ℝ) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (pinskerAux a) ((a - t) * (4 - 1 / (t * (1 - t)))) t := by
  have d1 : HasDerivAt (fun t => Real.log t) t⁻¹ t := Real.hasDerivAt_log h0.ne'
  have d2 : HasDerivAt (fun t => Real.log (1 - t)) ((-1) / (1 - t)) t := by
    have := ((hasDerivAt_id t).const_sub 1).log (by simp; linarith)
    simpa using this
  have d3 : HasDerivAt (fun t => (a - t) ^ 2) (2 * (a - t) * (-1)) t := by
    have h := ((hasDerivAt_id t).const_sub a).pow 2
    refine HasDerivAt.congr_deriv h ?_; simp
  have := ((d1.const_mul (-a)).sub (d2.const_mul (1 - a))).sub (d3.const_mul 2)
  have hf : pinskerAux a = (((fun y => -a * Real.log y) - fun y => (1 - a) * Real.log (1 - y)) -
      fun y => 2 * (a - y) ^ 2) := by funext y; simp [pinskerAux]
  have h1' : (1 - t) ≠ 0 := by linarith
  rw [hf]; refine this.congr_deriv ?_; field_simp; ring

theorem pinskerAux_cont_left {a b : ℝ} (hb0 : 0 < b) (ha1 : a ≤ 1) :
    ContinuousOn (pinskerAux a) (Set.Icc b a) := by
  unfold pinskerAux
  have c1 : ContinuousOn (fun t => -a * Real.log t) (Set.Icc b a) :=
    continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])
  have c2 : ContinuousOn (fun t => (1 - a) * Real.log (1 - t)) (Set.Icc b a) := by
    rcases ha1.lt_or_eq with h | h
    · exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).log fun t ht =>
        (show (0:ℝ) < 1 - t by linarith [ht.2]).ne')
    · subst h; simp only [sub_self, zero_mul]; exact continuousOn_const
  exact (c1.sub c2).sub (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))

theorem pinskerAux_cont_right {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b < 1) :
    ContinuousOn (pinskerAux a) (Set.Icc a b) := by
  unfold pinskerAux
  have c1 : ContinuousOn (fun t => -a * Real.log t) (Set.Icc a b) := by
    rcases ha0.lt_or_eq with h | h
    · exact continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])
    · subst h; simp only [neg_zero, zero_mul]; exact continuousOn_const
  have c2 : ContinuousOn (fun t => (1 - a) * Real.log (1 - t)) (Set.Icc a b) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).log fun t ht =>
      (show (0:ℝ) < 1 - t by linarith [ht.2]).ne')
  exact (c1.sub c2).sub (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))

/-- **Binary Pinsker** with the exact constant 2: `2 (a - b)² ≤ binKL a b`, for
`a ∈ [0,1]`, `b ∈ (0,1)`. -/
theorem binKL_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ binKL a b := by
  have e : binKL a b - 2 * (a - b) ^ 2 = pinskerAux a b - pinskerAux a a := by
    unfold binKL pinskerAux
    have t1 : a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
      rcases ha0.lt_or_eq with h | h
      · rw [Real.log_div h.ne' hb0.ne']; ring
      · subst h; simp
    have t2 : (1 - a) * Real.log ((1 - a) / (1 - b)) =
        (1 - a) * Real.log (1 - a) - (1 - a) * Real.log (1 - b) := by
      rcases ha1.lt_or_eq with h | h
      · rw [Real.log_div (by linarith) (by linarith)]; ring
      · subst h; simp
    rw [t1, t2]; ring
  suffices pinskerAux a a ≤ pinskerAux a b by linarith
  rcases le_total b a with hba | hab
  · have hanti : AntitoneOn (pinskerAux a) (Set.Icc b a) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc b a) (pinskerAux_cont_left hb0 ha1)
        (f' := fun t => (a - t) * (4 - 1 / (t * (1 - t))))
      · intro t ht
        rw [interior_Icc] at ht
        exact (pinskerAux_hasDeriv a (by linarith [ht.1]) (by linarith [ht.2])).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have := four_le_inv (by linarith [ht.1] : 0 < t) (by linarith [ht.2] : t < 1)
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) (by linarith)
    exact hanti ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba
  · have hmono : MonotoneOn (pinskerAux a) (Set.Icc a b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (pinskerAux_cont_right ha0 hb1)
        (f' := fun t => (a - t) * (4 - 1 / (t * (1 - t))))
      · intro t ht
        rw [interior_Icc] at ht
        exact (pinskerAux_hasDeriv a (by linarith [ht.1]) (by linarith [ht.2])).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have := four_le_inv (by linarith [ht.1] : 0 < t) (by linarith [ht.2] : t < 1)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.1]) (by linarith)
    exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

theorem sum_zero_of_abscont {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hpq : AbsCont p q)
    (s : Finset α) (h : ∑ x ∈ s, q x = 0) : ∑ x ∈ s, p x = 0 := by
  have hz := (sum_eq_zero_iff_of_nonneg fun x _ => hq.1 x).1 h
  refine sum_eq_zero fun x hx => ?_
  rcases (hp.1 x).lt_or_eq with h1 | h1
  · exact absurd (hz x hx) (hpq x h1).ne'
  · exact h1.symm

/-- **Pinsker's inequality** `2 TV² ≤ KL` (exact constant 2), via the log-sum inequality on the
event `A = {x | q x ≤ p x}` and its complement. -/
theorem pinsker {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hpq : AbsCont p q) :
    2 * tvDist p q ^ 2 ≤ klDiv p q := by
  classical
  set A := (univ : Finset α).filter fun x => q x ≤ p x
  set B := (univ : Finset α).filter fun x => ¬ q x ≤ p x
  set a := ∑ x ∈ A, p x
  set b := ∑ x ∈ A, q x
  have hpa : a + ∑ x ∈ B, p x = 1 := by rw [← hp.2]; exact sum_filter_add_sum_filter_not _ _ _
  have hqb : b + ∑ x ∈ B, q x = 1 := by rw [← hq.2]; exact sum_filter_add_sum_filter_not _ _ _
  have htv : tvDist p q = a - b := by rw [tvDist_eq_filter hp hq, sum_sub_distrib]
  have hkl : a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) ≤ klDiv p q := by
    have h1 := log_sum_ineq A (fun x _ => hp.1 x) (fun x _ => hq.1 x) (fun x _ => hpq x)
    have h2 := log_sum_ineq B (fun x _ => hp.1 x) (fun x _ => hq.1 x) (fun x _ => hpq x)
    have e1 : 1 - a = ∑ x ∈ B, p x := by linarith
    have e2 : 1 - b = ∑ x ∈ B, q x := by linarith
    rw [e1, e2]
    unfold klDiv; rw [← sum_filter_add_sum_filter_not univ (fun x => q x ≤ p x)]
    exact add_le_add h1 h2
  have hb0 : 0 ≤ b := sum_nonneg fun x _ => hq.1 x
  have hB0 : 0 ≤ ∑ x ∈ B, q x := sum_nonneg fun x _ => hq.1 x
  have ha0 : 0 ≤ a := sum_nonneg fun x _ => hp.1 x
  have hA0 : 0 ≤ ∑ x ∈ B, p x := sum_nonneg fun x _ => hp.1 x
  rcases hb0.lt_or_eq with hb | hb
  · rcases hB0.lt_or_eq with hB | hB
    · have := binKL_pinsker ha0 (by linarith) hb (by linarith)
      unfold binKL at this; rw [htv]; linarith
    · have := sum_zero_of_abscont hp hq hpq B hB.symm
      have h0 : tvDist p q = 0 := by rw [htv]; linarith
      rw [h0]; simpa using klDiv_nonneg hp hq hpq
  · have := sum_zero_of_abscont hp hq hpq A hb.symm
    have h0 : tvDist p q = 0 := by rw [htv]; linarith
    rw [h0]; simpa using klDiv_nonneg hp hq hpq

theorem tv_le_sqrt_kl {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hpq : AbsCont p q) :
    tvDist p q ≤ Real.sqrt (klDiv p q / 2) := by
  apply Real.le_sqrt_of_sq_le
  have := pinsker hp hq hpq; linarith

/-! ### KL tensorization -/

/-- Product pmf on `α × β`. -/
def prodPMF2 (p₁ : α → ℝ) (p₂ : β → ℝ) (z : α × β) : ℝ := p₁ z.1 * p₂ z.2

/-- i.i.d. product pmf on `Fin n → α`. -/
def iidPMF (n : ℕ) (p : α → ℝ) (x : Fin n → α) : ℝ := ∏ i, p (x i)

theorem kl_prod_term {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (h₁ : 0 < a₁ → 0 < b₁)
    (h₂ : 0 < a₂ → 0 < b₂) :
    a₁ * a₂ * Real.log (a₁ * a₂ / (b₁ * b₂)) =
      a₂ * (a₁ * Real.log (a₁ / b₁)) + a₁ * (a₂ * Real.log (a₂ / b₂)) := by
  rcases ha₁.lt_or_eq with h1 | h1
  · rcases ha₂.lt_or_eq with h2 | h2
    · have hb1 := h₁ h1; have hb2 := h₂ h2
      rw [← div_mul_div_comm, Real.log_mul (div_pos h1 hb1).ne' (div_pos h2 hb2).ne']; ring
    · subst h2; simp
  · subst h1; simp

theorem prodPMF2_isPMF {p₁ : α → ℝ} {p₂ : β → ℝ} (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) :
    IsPMF (prodPMF2 p₁ p₂) :=
  ⟨fun z => mul_nonneg (hp₁.1 _) (hp₂.1 _), by
    unfold prodPMF2; rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, hp₂.2, mul_one, hp₁.2]⟩

/-- **KL tensorization** (two factors). -/
theorem klDiv_prod {p₁ q₁ : α → ℝ} {p₂ q₂ : β → ℝ} (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂)
    (h₁ : AbsCont p₁ q₁) (h₂ : AbsCont p₂ q₂) :
    klDiv (prodPMF2 p₁ p₂) (prodPMF2 q₁ q₂) = klDiv p₁ q₁ + klDiv p₂ q₂ := by
  unfold klDiv prodPMF2
  rw [Fintype.sum_prod_type]
  simp_rw [kl_prod_term (hp₁.1 _) (hp₂.1 _) (h₁ _) (h₂ _), sum_add_distrib, ← sum_mul, ← mul_sum,
    hp₂.2, one_mul, ← sum_mul, hp₁.2, one_mul]

theorem iidPMF_isPMF {p : α → ℝ} (hp : IsPMF p) (n : ℕ) : IsPMF (iidPMF n p) :=
  ⟨fun x => prod_nonneg fun i _ => hp.1 _, by
    unfold iidPMF; rw [← Fintype.prod_sum (fun _ a => p a)]; simp [hp.2]⟩

/-- Marginalization: `E_{iid}[f (x i)] = E_p[f]`. -/
theorem iid_marginal {p : α → ℝ} (hp : IsPMF p) {n : ℕ} (i : Fin n) (f : α → ℝ) :
    ∑ x : Fin n → α, iidPMF n p x * f (x i) = ∑ a, p a * f a := by
  classical
  have e1 : ∀ x : Fin n → α, iidPMF n p x * f (x i) =
      ∏ j, (p (x j) * if j = i then f (x j) else 1) := fun x => by
    rw [prod_mul_distrib, Fintype.prod_ite_eq']; rfl
  simp_rw [e1]
  rw [← Fintype.prod_sum (fun j a => p a * if j = i then f a else 1)]
  have e2 : ∀ j, ∑ a, (p a * if j = i then f a else 1) = if j = i then ∑ a, p a * f a else 1 :=
    fun j => by split_ifs <;> simp [hp.2]
  simp_rw [e2]; rw [Fintype.prod_ite_eq']

theorem iid_kl_term {p q : α → ℝ} (hp : IsPMF p) (hpq : AbsCont p q) {n : ℕ} (x : Fin n → α) :
    iidPMF n p x * Real.log (iidPMF n p x / iidPMF n q x) =
      ∑ i, iidPMF n p x * Real.log (p (x i) / q (x i)) := by
  by_cases h0 : iidPMF n p x = 0
  · simp [h0]
  · have hpos : ∀ i, 0 < p (x i) := fun i =>
      (hp.1 _).lt_of_ne fun h => h0 (prod_eq_zero (mem_univ i) h.symm)
    unfold iidPMF
    rw [← prod_div_distrib, Real.log_prod fun i _ => (div_pos (hpos i) (hpq _ (hpos i))).ne',
      mul_sum]

/-- **KL tensorization** (i.i.d.): `KL(p^⊗n ‖ q^⊗n) = n · KL(p ‖ q)`. -/
theorem klDiv_iid {p q : α → ℝ} (hp : IsPMF p) (hpq : AbsCont p q) (n : ℕ) :
    klDiv (iidPMF n p) (iidPMF n q) = n * klDiv p q := by
  unfold klDiv
  simp_rw [iid_kl_term hp hpq]
  rw [sum_comm]
  simp_rw [iid_marginal hp _ (fun a => Real.log (p a / q a))]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem iid_absCont {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hpq : AbsCont p q) (n : ℕ) :
    AbsCont (iidPMF n p) (iidPMF n q) := fun x hx => by
  have hpos : ∀ i, 0 < p (x i) := fun i =>
    (hp.1 _).lt_of_ne fun h => hx.ne' (prod_eq_zero (mem_univ i) h.symm)
  exact prod_pos fun i _ => hpq _ (hpos i)

/-! ### Le Cam's two-point method -/

/-- Testing reduction: type-I + type-II error `≥ 1 - TV`. -/
theorem testing_bound [DecidableEq α] {p₀ p₁ : α → ℝ} (hp₀ : IsPMF p₀) (hp₁ : IsPMF p₁)
    (A : Finset α) : 1 - tvDist p₀ p₁ ≤ ∑ x ∈ Aᶜ, p₀ x + ∑ x ∈ A, p₁ x := by
  have h := event_sub_le_tv hp₀ hp₁ A
  have hc := sum_compl_add_sum A p₀
  rw [hp₀.2] at hc; linarith

theorem testing_bound_max [DecidableEq α] {p₀ p₁ : α → ℝ} (hp₀ : IsPMF p₀) (hp₁ : IsPMF p₁)
    (A : Finset α) : (1 - tvDist p₀ p₁) / 2 ≤ max (∑ x ∈ Aᶜ, p₀ x) (∑ x ∈ A, p₁ x) := by
  have := testing_bound hp₀ hp₁ A
  have h1 := le_max_left (∑ x ∈ Aᶜ, p₀ x) (∑ x ∈ A, p₁ x)
  have h2 := le_max_right (∑ x ∈ Aᶜ, p₀ x) (∑ x ∈ A, p₁ x)
  linarith

theorem expect_ge_on {p g : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hg : ∀ x, 0 ≤ g x) (s : Finset α)
    {c : ℝ} (hc : ∀ x ∈ s, c ≤ g x) : c * ∑ x ∈ s, p x ≤ ∑ x, p x * g x := by
  rw [mul_sum]
  calc ∑ x ∈ s, c * p x ≤ ∑ x ∈ s, p x * g x :=
        sum_le_sum fun x hx => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hc x hx) (hp x)
    _ ≤ ∑ x, p x * g x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ s) fun x _ _ => mul_nonneg (hp x) (hg x)

/-- **Le Cam's two-point lower bound**. -/
theorem le_cam {p₀ p₁ : α → ℝ} (hp₀ : IsPMF p₀) (hp₁ : IsPMF p₁) {θ₀ θ₁ Δ : ℝ} (hΔ : 0 < Δ)
    (hsep : 2 * Δ ≤ |θ₀ - θ₁|) (est : α → ℝ) :
    Δ / 2 * (1 - tvDist p₀ p₁) ≤
      max (∑ x, p₀ x * |est x - θ₀|) (∑ x, p₁ x * |est x - θ₁|) := by
  classical
  set A := (univ : Finset α).filter fun x => Δ ≤ |est x - θ₀|
  set B := (univ : Finset α).filter fun x => ¬ Δ ≤ |est x - θ₀|
  have hE₀ := expect_ge_on hp₀.1 (fun x => abs_nonneg (est x - θ₀)) A (c := Δ)
    fun x hx => (mem_filter.1 hx).2
  have hE₁ := expect_ge_on hp₁.1 (fun x => abs_nonneg (est x - θ₁)) B (c := Δ) fun x hx => by
    have h := not_le.1 (mem_filter.1 hx).2
    have t2 : |θ₀ - θ₁| ≤ |est x - θ₀| + |est x - θ₁| := by
      calc |θ₀ - θ₁| = |(est x - θ₁) - (est x - θ₀)| := by
            rw [show (est x - θ₁) - (est x - θ₀) = θ₀ - θ₁ by ring]
        _ ≤ |est x - θ₁| + |est x - θ₀| := abs_sub _ _
        _ = _ := add_comm _ _
    linarith
  have hsplit : ∑ x ∈ A, p₁ x + ∑ x ∈ B, p₁ x = 1 := by
    rw [← hp₁.2]; exact sum_filter_add_sum_filter_not _ _ _
  have hev := event_sub_le_tv hp₁ hp₀ A
  rw [tvDist_comm] at hev
  have h1 := le_max_left (∑ x, p₀ x * |est x - θ₀|) (∑ x, p₁ x * |est x - θ₁|)
  have h2 := le_max_right (∑ x, p₀ x * |est x - θ₀|) (∑ x, p₁ x * |est x - θ₁|)
  nlinarith

/-- Le Cam + Pinsker: `max risk ≥ (Δ/2)(1 - √(KL/2))`. -/
theorem le_cam_kl {p₀ p₁ : α → ℝ} (hp₀ : IsPMF p₀) (hp₁ : IsPMF p₁) (h01 : AbsCont p₀ p₁)
    {θ₀ θ₁ Δ : ℝ} (hΔ : 0 < Δ) (hsep : 2 * Δ ≤ |θ₀ - θ₁|) (est : α → ℝ) :
    Δ / 2 * (1 - Real.sqrt (klDiv p₀ p₁ / 2)) ≤
      max (∑ x, p₀ x * |est x - θ₀|) (∑ x, p₁ x * |est x - θ₁|) := by
  refine le_trans ?_ (le_cam hp₀ hp₁ hΔ hsep est)
  have := tv_le_sqrt_kl hp₀ hp₁ h01
  have : 0 < Δ / 2 := by positivity
  nlinarith

/-! ### Bernoulli examples -/

/-- Bernoulli pmf on `Bool`. -/
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

theorem bern_isPMF {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsPMF (bern p) :=
  ⟨fun b => by cases b <;> simp [bern] <;> linarith, by simp [bern, Fintype.sum_bool]⟩

theorem bern_absCont {p q : ℝ} (h0 : 0 < q) (h1 : q < 1) : AbsCont (bern p) (bern q) :=
  fun b _ => by cases b <;> simp [bern] <;> linarith

theorem tvDist_bern (a b : ℝ) : tvDist (bern a) (bern b) = |a - b| := by
  simp only [tvDist, bern, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show 1 - a - (1 - b) = -(a - b) by ring, abs_neg]; ring

/-- Exact KL between `Bern(1/2)` and `Bern(1/2 + δ)`: `-(1/2) log (1 - 4δ²)`. -/
theorem klDiv_bern_half {δ : ℝ} (h : |δ| < 1 / 2) :
    klDiv (bern (1 / 2)) (bern (1 / 2 + δ)) = -(1 / 2) * Real.log (1 - 4 * δ ^ 2) := by
  have h1 := (abs_lt.1 h).1; have h2 := (abs_lt.1 h).2
  simp only [klDiv, bern, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  have hp : (0 : ℝ) < 1 / 2 + δ := by linarith
  have hm : (0 : ℝ) < 1 - (1 / 2 + δ) := by linarith
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← mul_add,
    ← Real.log_mul (by positivity) (by positivity)]
  have e : 1 / 2 / (1 / 2 + δ) * (1 / 2 / (1 - (1 / 2 + δ))) = (1 - 4 * δ ^ 2)⁻¹ := by
    field_simp; ring
  rw [e, Real.log_inv]; ring

/-- `KL(Bern(1/2) ‖ Bern(1/2+δ)) ≤ 2δ² / (1 - 4δ²)`. -/
theorem klDiv_bern_half_le {δ : ℝ} (h : |δ| < 1 / 2) :
    klDiv (bern (1 / 2)) (bern (1 / 2 + δ)) ≤ 2 * δ ^ 2 / (1 - 4 * δ ^ 2) := by
  have h1 := (abs_lt.1 h).1; have h2 := (abs_lt.1 h).2
  have hy : 0 < 1 - 4 * δ ^ 2 := by nlinarith
  rw [klDiv_bern_half h]
  have := Real.one_sub_inv_le_log_of_pos hy
  have e : 1 - (1 - 4 * δ ^ 2)⁻¹ = -(4 * δ ^ 2 / (1 - 4 * δ ^ 2)) := by field_simp; ring
  rw [e] at this
  have e2 : 2 * δ ^ 2 / (1 - 4 * δ ^ 2) = (1 / 2) * (4 * δ ^ 2 / (1 - 4 * δ ^ 2)) := by ring
  rw [e2]; linarith

/-- `KL(Bern(1/2) ‖ Bern(1/2+δ)) ≤ 8δ²` for `|δ| ≤ 1/4` (in fact `≤ 8δ²/3`). -/
theorem klDiv_bern_half_le_eight {δ : ℝ} (h : |δ| ≤ 1 / 4) :
    klDiv (bern (1 / 2)) (bern (1 / 2 + δ)) ≤ 8 * δ ^ 2 := by
  have h' : |δ| < 1 / 2 := by linarith
  have hsq : δ ^ 2 ≤ 1 / 16 := by
    have := sq_abs δ ▸ pow_le_pow_left₀ (abs_nonneg δ) h 2; nlinarith
  have hy : 3 / 4 ≤ 1 - 4 * δ ^ 2 := by linarith
  refine (klDiv_bern_half_le h').trans ?_
  rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg δ]

/-- Pinsker's constant cannot be raised to 4: `KL(Bern(1/2) ‖ Bern(3/4)) < 4 TV²`. -/
theorem pinsker_constant_four_fails :
    klDiv (bern (1 / 2)) (bern (3 / 4)) < 4 * tvDist (bern (1 / 2)) (bern (3 / 4)) ^ 2 := by
  have e : klDiv (bern (1 / 2)) (bern (3 / 4)) = (1 / 2) * Real.log (4 / 3) := by
    simp only [klDiv, bern, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← mul_add,
      ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [e, tvDist_bern]
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  norm_num [abs_of_neg] at this ⊢; linarith

/-- General-`δ` Bernoulli two-point bound for `n` i.i.d. draws, `0 < δ ≤ 1/4`. -/
theorem bern_two_point {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (est : (Fin n → Bool) → ℝ) :
    δ / 4 * (1 - 2 * δ * Real.sqrt n) ≤
      max (∑ x, iidPMF n (bern (1 / 2)) x * |est x - 1 / 2|)
        (∑ x, iidPMF n (bern (1 / 2 + δ)) x * |est x - (1 / 2 + δ)|) := by
  have hP0 := iidPMF_isPMF (bern_isPMF (p := 1 / 2) (by norm_num) (by norm_num)) n
  have hP1 := iidPMF_isPMF (bern_isPMF (p := 1 / 2 + δ) (by linarith) (by linarith)) n
  have hac := iid_absCont (bern_isPMF (p := 1 / 2) (by norm_num) (by norm_num))
    (bern_isPMF (p := 1 / 2 + δ) (by linarith) (by linarith))
    (bern_absCont (by linarith) (by linarith)) n
  have hlc := le_cam_kl hP0 hP1 hac (θ₀ := 1 / 2) (θ₁ := 1 / 2 + δ) (Δ := δ / 2) (by positivity)
    (by rw [show (1 / 2 : ℝ) - (1 / 2 + δ) = -δ by ring, abs_neg, abs_of_pos hδ0]; linarith) est
  have hkl : klDiv (iidPMF n (bern (1 / 2))) (iidPMF n (bern (1 / 2 + δ))) ≤ n * (8 * δ ^ 2) := by
    rw [klDiv_iid (bern_isPMF (by norm_num) (by norm_num)) (bern_absCont (by linarith) (by linarith))]
    exact mul_le_mul_of_nonneg_left
      (klDiv_bern_half_le_eight (by rw [abs_of_pos hδ0]; exact hδ1)) (Nat.cast_nonneg n)
  have hs : Real.sqrt (klDiv (iidPMF n (bern (1 / 2))) (iidPMF n (bern (1 / 2 + δ))) / 2) ≤
      2 * δ * Real.sqrt n := by
    have e : 2 * δ * Real.sqrt n = Real.sqrt ((2 * δ) ^ 2 * n) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [e]; apply Real.sqrt_le_sqrt; nlinarith
  refine le_trans ?_ hlc
  have : 0 < δ / 2 / 2 := by positivity
  nlinarith

/-- **Explicit `Ω(1/√n)` Bernoulli minimax lower bound**: with `δ = 1/(4√n)`, every estimator
has worst-case mean absolute error at least `1/(32 √n)` over `{1/2, 1/2 + δ}`. -/
theorem bern_minimax_lower {n : ℕ} (hn : 1 ≤ n) (est : (Fin n → Bool) → ℝ) :
    1 / (32 * Real.sqrt n) ≤
      max (∑ x, iidPMF n (bern (1 / 2)) x * |est x - 1 / 2|)
        (∑ x, iidPMF n (bern (1 / 2 + 1 / (4 * Real.sqrt n))) x *
          |est x - (1 / 2 + 1 / (4 * Real.sqrt n))|) := by
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hs0 : 0 < Real.sqrt n := by linarith
  have h := bern_two_point (n := n) (δ := 1 / (4 * Real.sqrt n)) (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) est
  refine le_trans (le_of_eq ?_) h
  field_simp; ring

end StatKit.InformationTheory
