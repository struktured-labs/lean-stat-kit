import StatKit.InformationTheory

/-!
# StatKit.EMAlgorithm: ELBO, exact ELBO-KL identity, EM monotone ascent, mixture M-step

Latent-variable models on a finite latent space `[Fintype Z]` with joint `joint θ z ≥ 0`,
reusing `IsPMF`, `AbsCont`, `klDiv`, `klDiv_nonneg`, `klDiv_eq_zero_iff`, `entropy`, `bern` from
`StatKit.InformationTheory`.
* `margL joint θ = ∑ z joint θ z`, posterior `post joint θ = joint θ / margL joint θ`,
  `post_isPMF`.
* ELBO `elbo joint q θ = ∑ q log (joint θ / q)`: exact identity `log_margL_eq_elbo_add_kl`
  (`log L(θ) = ELBO(q, θ) + KL(q ‖ post θ)`), `elbo_le_log_margL`, the E-step optimality
  `elbo_eq_log_margL_iff` (`ELBO = log L ↔ q = post θ`), `elbo_post`.
* EM: `emQ joint θₒ θ = ∑ post θₒ log joint θ`, `elbo_post_eq_emQ_add_entropy`, the exact
  improvement identity `em_logL_diff`
  (`log L(θₙ) - log L(θₒ) = (Q(θₙ) - Q(θₒ)) + KL(post θₒ ‖ post θₙ)`), `em_monotone_ascent`,
  `em_strict_ascent`, and `em_sequence_monotone` for whole EM trajectories.
* Mixture-weight M-step: `wQ r w = ∑ (rᵢ log w + (1 - rᵢ) log (1 - w))` is uniquely maximized at
  the mean responsibility `wstar r` (`wQ (wstar r) - wQ w = n KL(Bern w* ‖ Bern w)`).
* Concrete two-component mixture (component likelihoods `3/4`, `1/4`): from `w = 1/2` the
  E-step gives responsibility `3/4`, the M-step gives `w = 3/4`, and `L` rises from `1/2` to `5/8`.

Not covered: continuous latent variables, convergence to stationary points, EM rates, GEM
variants beyond the `Q`-increase condition.
-/

namespace StatKit.EMAlgorithm
open Finset StatKit.InformationTheory

set_option linter.unusedSectionVars false

variable {Θ Z : Type*} [Fintype Z]

/-! ### Marginal likelihood and posterior -/

/-- Marginal likelihood `L(θ) = ∑ z, p(θ, z)`. -/
def margL (joint : Θ → Z → ℝ) (θ : Θ) : ℝ := ∑ z, joint θ z

/-- Posterior over the latent variable. -/
noncomputable def post (joint : Θ → Z → ℝ) (θ : Θ) (z : Z) : ℝ := joint θ z / margL joint θ

/-- Evidence lower bound. -/
noncomputable def elbo (joint : Θ → Z → ℝ) (q : Z → ℝ) (θ : Θ) : ℝ :=
  ∑ z, q z * Real.log (joint θ z / q z)

/-- EM auxiliary function `Q(θ | θₒ)`. -/
noncomputable def emQ (joint : Θ → Z → ℝ) (θo θ : Θ) : ℝ :=
  ∑ z, post joint θo z * Real.log (joint θ z)

theorem post_isPMF {joint : Θ → Z → ℝ} {θ : Θ} (hj : ∀ z, 0 ≤ joint θ z)
    (hL : 0 < margL joint θ) : IsPMF (post joint θ) :=
  ⟨fun z => div_nonneg (hj z) hL.le, by
    unfold post; rw [← sum_div]; exact div_self hL.ne'⟩

theorem post_pos_iff {joint : Θ → Z → ℝ} {θ : Θ} (hL : 0 < margL joint θ) (z : Z) :
    0 < post joint θ z ↔ 0 < joint θ z := div_pos_iff_of_pos_right hL

theorem absCont_post {joint : Θ → Z → ℝ} {θ : Θ} {q : Z → ℝ} (hL : 0 < margL joint θ)
    (hqj : ∀ z, 0 < q z → 0 < joint θ z) : AbsCont q (post joint θ) :=
  fun z hz => (post_pos_iff hL z).2 (hqj z hz)

/-! ### ELBO -/

/-- **Exact ELBO-KL decomposition** `log L(θ) = ELBO(q, θ) + KL(q ‖ p(· | θ))`. -/
theorem log_margL_eq_elbo_add_kl {joint : Θ → Z → ℝ} {θ : Θ} {q : Z → ℝ}
    (hL : 0 < margL joint θ) (hq : IsPMF q) (hqj : ∀ z, 0 < q z → 0 < joint θ z) :
    Real.log (margL joint θ) = elbo joint q θ + klDiv q (post joint θ) := by
  unfold elbo klDiv
  rw [← sum_add_distrib]
  conv_lhs => rw [← one_mul (Real.log _), ← hq.2, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rcases (hq.1 z).lt_or_eq with hz | hz
  · have hj := hqj z hz
    rw [← mul_add, ← Real.log_mul (div_pos hj hz).ne' (div_pos hz ((post_pos_iff hL z).2 hj)).ne']
    congr 2
    unfold post
    field_simp
  · rw [← hz]; ring

theorem elbo_le_log_margL {joint : Θ → Z → ℝ} {θ : Θ} {q : Z → ℝ} (hj : ∀ z, 0 ≤ joint θ z)
    (hL : 0 < margL joint θ) (hq : IsPMF q) (hqj : ∀ z, 0 < q z → 0 < joint θ z) :
    elbo joint q θ ≤ Real.log (margL joint θ) := by
  have := klDiv_nonneg hq (post_isPMF hj hL) (absCont_post hL hqj)
  linarith [log_margL_eq_elbo_add_kl hL hq hqj]

/-- **E-step optimality**: the ELBO is tight exactly at the posterior. -/
theorem elbo_eq_log_margL_iff {joint : Θ → Z → ℝ} {θ : Θ} {q : Z → ℝ} (hj : ∀ z, 0 ≤ joint θ z)
    (hL : 0 < margL joint θ) (hq : IsPMF q) (hqj : ∀ z, 0 < q z → 0 < joint θ z) :
    elbo joint q θ = Real.log (margL joint θ) ↔ q = post joint θ := by
  rw [← klDiv_eq_zero_iff hq (post_isPMF hj hL) (absCont_post hL hqj),
    log_margL_eq_elbo_add_kl hL hq hqj]
  constructor <;> intro h <;> linarith

theorem post_pos_joint {joint : Θ → Z → ℝ} {θ : Θ} (hL : 0 < margL joint θ) :
    ∀ z, 0 < post joint θ z → 0 < joint θ z := fun z => (post_pos_iff hL z).1

theorem elbo_post {joint : Θ → Z → ℝ} {θ : Θ} (hj : ∀ z, 0 ≤ joint θ z)
    (hL : 0 < margL joint θ) : elbo joint (post joint θ) θ = Real.log (margL joint θ) :=
  (elbo_eq_log_margL_iff hj hL (post_isPMF hj hL) (post_pos_joint hL)).2 rfl

/-! ### EM monotone ascent -/

/-- `ELBO(post θₒ, θ) = Q(θ | θₒ) + H(post θₒ)` when `supp p(θₒ, ·) ⊆ supp p(θ, ·)`. -/
theorem elbo_post_eq_emQ_add_entropy {joint : Θ → Z → ℝ} {θo θ : Θ} (hj : ∀ z, 0 ≤ joint θo z)
    (hLo : 0 < margL joint θo) (hsupp : ∀ z, 0 < joint θo z → 0 < joint θ z) :
    elbo joint (post joint θo) θ = emQ joint θo θ + entropy (post joint θo) := by
  unfold elbo emQ entropy
  rw [← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rcases le_or_gt (post joint θo z) 0 with h | hp
  · rw [le_antisymm h ((post_isPMF hj hLo).1 z)]; ring
  · have hz := (post_pos_iff hLo z).1 hp
    rw [Real.log_div (hsupp z hz).ne' hp.ne']; ring

/-- **Exact EM improvement identity**
`log L(θₙ) - log L(θₒ) = (Q(θₙ | θₒ) - Q(θₒ | θₒ)) + KL(post θₒ ‖ post θₙ)`. -/
theorem em_logL_diff {joint : Θ → Z → ℝ} {θo θn : Θ} (hjo : ∀ z, 0 ≤ joint θo z)
    (hLo : 0 < margL joint θo) (hLn : 0 < margL joint θn)
    (hsupp : ∀ z, 0 < joint θo z → 0 < joint θn z) :
    Real.log (margL joint θn) - Real.log (margL joint θo) =
      (emQ joint θo θn - emQ joint θo θo) + klDiv (post joint θo) (post joint θn) := by
  have h1 := log_margL_eq_elbo_add_kl hLn (post_isPMF hjo hLo)
    (fun z hz => hsupp z ((post_pos_iff hLo z).1 hz))
  have h2 := elbo_post hjo hLo
  have h3 := elbo_post_eq_emQ_add_entropy hjo hLo hsupp
  have h4 := elbo_post_eq_emQ_add_entropy (θ := θo) hjo hLo fun z hz => hz
  linarith

theorem em_kl_nonneg {joint : Θ → Z → ℝ} {θo θn : Θ} (hjo : ∀ z, 0 ≤ joint θo z)
    (hjn : ∀ z, 0 ≤ joint θn z) (hLo : 0 < margL joint θo) (hLn : 0 < margL joint θn)
    (hsupp : ∀ z, 0 < joint θo z → 0 < joint θn z) :
    0 ≤ klDiv (post joint θo) (post joint θn) :=
  klDiv_nonneg (post_isPMF hjo hLo) (post_isPMF hjn hLn)
    (absCont_post hLn fun z hz => hsupp z ((post_pos_iff hLo z).1 hz))

/-- **EM monotone ascent**: any `Q`-improving step does not decrease the likelihood. -/
theorem em_monotone_ascent {joint : Θ → Z → ℝ} {θo θn : Θ} (hjo : ∀ z, 0 ≤ joint θo z)
    (hjn : ∀ z, 0 ≤ joint θn z) (hLo : 0 < margL joint θo) (hLn : 0 < margL joint θn)
    (hsupp : ∀ z, 0 < joint θo z → 0 < joint θn z) (hQ : emQ joint θo θo ≤ emQ joint θo θn) :
    Real.log (margL joint θo) ≤ Real.log (margL joint θn) := by
  linarith [em_logL_diff hjo hLo hLn hsupp, em_kl_nonneg hjo hjn hLo hLn hsupp]

theorem em_monotone_ascent_margL {joint : Θ → Z → ℝ} {θo θn : Θ} (hjo : ∀ z, 0 ≤ joint θo z)
    (hjn : ∀ z, 0 ≤ joint θn z) (hLo : 0 < margL joint θo) (hLn : 0 < margL joint θn)
    (hsupp : ∀ z, 0 < joint θo z → 0 < joint θn z) (hQ : emQ joint θo θo ≤ emQ joint θo θn) :
    margL joint θo ≤ margL joint θn :=
  (Real.log_le_log_iff hLo hLn).1 (em_monotone_ascent hjo hjn hLo hLn hsupp hQ)

/-- **Strict EM ascent**: strict `Q`-increase, or a weak increase with a changed posterior. -/
theorem em_strict_ascent {joint : Θ → Z → ℝ} {θo θn : Θ} (hjo : ∀ z, 0 ≤ joint θo z)
    (hjn : ∀ z, 0 ≤ joint θn z) (hLo : 0 < margL joint θo) (hLn : 0 < margL joint θn)
    (hsupp : ∀ z, 0 < joint θo z → 0 < joint θn z)
    (hQ : emQ joint θo θo < emQ joint θo θn ∨
      (emQ joint θo θo ≤ emQ joint θo θn ∧ post joint θo ≠ post joint θn)) :
    Real.log (margL joint θo) < Real.log (margL joint θn) := by
  have hd := em_logL_diff hjo hLo hLn hsupp
  have hk := em_kl_nonneg hjo hjn hLo hLn hsupp
  rcases hQ with h | ⟨h, hne⟩
  · linarith
  · have hk0 : klDiv (post joint θo) (post joint θn) ≠ 0 := fun h0 =>
      hne ((klDiv_eq_zero_iff (post_isPMF hjo hLo) (post_isPMF hjn hLn)
        (absCont_post hLn fun z hz => hsupp z ((post_pos_iff hLo z).1 hz))).1 h0)
    have := lt_of_le_of_ne hk (Ne.symm hk0)
    linarith

/-- An EM trajectory has monotone nondecreasing log-likelihood. -/
theorem em_sequence_monotone {joint : Θ → Z → ℝ} (θ : ℕ → Θ) (hj : ∀ n z, 0 ≤ joint (θ n) z)
    (hL : ∀ n, 0 < margL joint (θ n)) (hsupp : ∀ n z, 0 < joint (θ n) z → 0 < joint (θ (n + 1)) z)
    (hQ : ∀ n, emQ joint (θ n) (θ n) ≤ emQ joint (θ n) (θ (n + 1))) :
    Monotone fun n => Real.log (margL joint (θ n)) :=
  monotone_nat_of_le_succ fun n =>
    em_monotone_ascent (hj n) (hj (n + 1)) (hL n) (hL (n + 1)) (hsupp n) (hQ n)

/-! ### Mixture-weight M-step -/

/-- Weight part of the EM `Q`-function with responsibilities `r`. -/
noncomputable def wQ {n : ℕ} (r : Fin n → ℝ) (w : ℝ) : ℝ :=
  ∑ i, (r i * Real.log w + (1 - r i) * Real.log (1 - w))

/-- Mean responsibility (the M-step weight). -/
noncomputable def wstar {n : ℕ} (r : Fin n → ℝ) : ℝ := (1 / n) * ∑ i, r i

theorem wQ_eq {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) (w : ℝ) :
    wQ r w = n * (wstar r * Real.log w + (1 - wstar r) * Real.log (1 - w)) := by
  unfold wQ wstar
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem klDiv_bern_eq {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    klDiv (bern a) (bern b) =
      (a * Real.log a + (1 - a) * Real.log (1 - a)) -
        (a * Real.log b + (1 - a) * Real.log (1 - b)) := by
  simp only [klDiv, bern, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Real.log_div ha0.ne' hb0.ne', Real.log_div (by linarith) (by linarith)]
  ring

theorem wstar_mem {n : ℕ} (hn : 0 < n) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i ∧ r i < 1) :
    0 < wstar r ∧ wstar r < 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS0 : 0 < ∑ i, r i := sum_pos (fun i _ => (hr i).1) univ_nonempty
  have hS1 : ∑ i, r i < ∑ _i : Fin n, (1 : ℝ) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => (hr i).2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hS1
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  unfold wstar
  constructor
  · positivity
  · rw [one_div, inv_mul_lt_iff₀ hnr, mul_one]; exact hS1

/-- `wQ (w*) - wQ w = n · KL(Bern w* ‖ Bern w)`. -/
theorem wQ_sub {n : ℕ} (hn : 0 < n) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i ∧ r i < 1) {w : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) :
    wQ r (wstar r) - wQ r w = n * klDiv (bern (wstar r)) (bern w) := by
  obtain ⟨h0, h1⟩ := wstar_mem hn hr
  rw [wQ_eq hn, wQ_eq hn, klDiv_bern_eq h0 h1 hw0 hw1]; ring

/-- **M-step**: the mean responsibility maximizes the weight `Q`-function. -/
theorem mstep_weight_max {n : ℕ} (hn : 0 < n) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i ∧ r i < 1)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) : wQ r w ≤ wQ r (wstar r) := by
  obtain ⟨h0, h1⟩ := wstar_mem hn hr
  have hk := klDiv_nonneg (bern_isPMF h0.le h1.le) (bern_isPMF hw0.le hw1.le)
    (bern_absCont hw0 hw1)
  have := wQ_sub hn hr hw0 hw1
  have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- **Uniqueness of the M-step maximizer**. -/
theorem mstep_weight_unique {n : ℕ} (hn : 0 < n) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i ∧ r i < 1)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hne : w ≠ wstar r) : wQ r w < wQ r (wstar r) := by
  obtain ⟨h0, h1⟩ := wstar_mem hn hr
  have hk := klDiv_nonneg (bern_isPMF h0.le h1.le) (bern_isPMF hw0.le hw1.le)
    (bern_absCont hw0 hw1)
  have hk0 : klDiv (bern (wstar r)) (bern w) ≠ 0 := fun h => by
    have := congrFun ((klDiv_eq_zero_iff (bern_isPMF h0.le h1.le) (bern_isPMF hw0.le hw1.le)
      (bern_absCont hw0 hw1)).1 h) true
    simp [bern] at this
    exact hne this.symm
  have hkp := lt_of_le_of_ne hk (Ne.symm hk0)
  have := wQ_sub hn hr hw0 hw1
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith [mul_pos hnr hkp]

/-! ### Concrete two-component mixture EM step -/

/-- One observation, component likelihoods `3/4` (component `true`) and `1/4` (`false`),
mixture weight `w` on component `true`. -/
noncomputable def mixJoint (w : ℝ) (z : Bool) : ℝ := if z then w * (3 / 4) else (1 - w) * (1 / 4)

theorem mix_margL (w : ℝ) : margL mixJoint w = (1 + 2 * w) / 4 := by
  simp only [margL, mixJoint, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- **E-step** at `w = 1/2`: responsibility `3/4` for component `true`. -/
theorem mix_estep : post mixJoint (1 / 2) true = 3 / 4 ∧ post mixJoint (1 / 2) false = 1 / 4 := by
  unfold post; rw [mix_margL]; norm_num [mixJoint]

theorem mix_emQ {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    emQ mixJoint (1 / 2) w =
      wQ (fun _ : Fin 1 => (3 / 4 : ℝ)) w + (3 / 4 * Real.log (3 / 4) + 1 / 4 * Real.log (1 / 4)) := by
  unfold emQ
  rw [Fintype.sum_bool, mix_estep.1, mix_estep.2]
  simp only [mixJoint, Bool.false_eq_true, ↓reduceIte]
  rw [Real.log_mul hw0.ne' (by norm_num), Real.log_mul (by linarith) (by norm_num)]
  simp only [wQ, Fin.sum_univ_one]
  ring

theorem mix_wstar : wstar (fun _ : Fin 1 => (3 / 4 : ℝ)) = 3 / 4 := by simp [wstar]

/-- **M-step**: `w = 3/4` maximizes `Q(w | 1/2)` over `(0, 1)`, uniquely. -/
theorem mix_mstep {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    emQ mixJoint (1 / 2) w ≤ emQ mixJoint (1 / 2) (3 / 4) := by
  have h := mstep_weight_max (r := fun _ : Fin 1 => (3 / 4 : ℝ)) one_pos
    (fun _ => ⟨by norm_num, by norm_num⟩) hw0 hw1
  rw [mix_wstar] at h
  rw [mix_emQ hw0 hw1, mix_emQ (by norm_num) (by norm_num)]
  linarith

theorem mix_mstep_strict {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hne : w ≠ 3 / 4) :
    emQ mixJoint (1 / 2) w < emQ mixJoint (1 / 2) (3 / 4) := by
  have h := mstep_weight_unique (r := fun _ : Fin 1 => (3 / 4 : ℝ)) one_pos
    (fun _ => ⟨by norm_num, by norm_num⟩) hw0 hw1 (by rw [mix_wstar]; exact hne)
  rw [mix_wstar] at h
  rw [mix_emQ hw0 hw1, mix_emQ (by norm_num) (by norm_num)]
  linarith

/-- Exact likelihoods: `L(1/2) = 1/2 < 5/8 = L(3/4)`. -/
theorem mix_ascent : margL mixJoint (1 / 2) = 1 / 2 ∧ margL mixJoint (3 / 4) = 5 / 8 ∧
    Real.log (margL mixJoint (1 / 2)) < Real.log (margL mixJoint (3 / 4)) := by
  rw [mix_margL, mix_margL]
  refine ⟨by norm_num, by norm_num, Real.log_lt_log (by norm_num) (by norm_num)⟩

theorem mixJoint_nonneg {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (z : Bool) : 0 ≤ mixJoint w z := by
  cases z <;> simp [mixJoint] <;> linarith

/-- The same strict ascent, derived from the general `em_strict_ascent`. -/
theorem mix_em_strict : Real.log (margL mixJoint (1 / 2)) < Real.log (margL mixJoint (3 / 4)) :=
  em_strict_ascent (mixJoint_nonneg (by norm_num) (by norm_num))
    (mixJoint_nonneg (by norm_num) (by norm_num)) (by rw [mix_margL]; norm_num)
    (by rw [mix_margL]; norm_num) (fun z _ => by cases z <;> norm_num [mixJoint])
    (Or.inl (mix_mstep_strict (by norm_num) (by norm_num) (by norm_num)))

end StatKit.EMAlgorithm
