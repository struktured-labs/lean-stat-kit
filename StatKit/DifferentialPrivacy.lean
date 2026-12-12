import Mathlib

/-!
# StatKit.DifferentialPrivacy: finite differential privacy, exact and fully verified

Randomized mechanisms on a finite output space, (eps, del)-differential privacy and pure DP:

* definitions, the pointwise ratio characterization of pure DP, monotonicity, reflexivity,
  constant mechanisms;
* the expectation characterization against every [0,1]-valued test function;
* deterministic and randomized post-processing, tight sequential composition
  (eps1 + eps2, del1 + del2), group privacy along paths, parallel composition, convex mixtures,
  and the exact Poisson-subsampling amplification bound log (1 + q (e^eps - 1));
* canonical mechanisms: randomized response (exact privacy, unbiased debiasing, exact variance),
  the exponential mechanism (privacy and the McSherry-Talwar utility bound) and a finite discrete
  Laplace mechanism;
* statistical trade-offs: the Kairouz-Oh-Viswanath hypothesis-testing region, sharp total
  variation bounds for pure and approximate DP, and the KL bound for pure DP;
* concrete numerical examples (randomized response with p = 3/4).
-/

namespace StatKit.DifferentialPrivacy

open Finset

noncomputable section

set_option linter.unusedSectionVars false

variable {α α₁ α₂ : Type*} {Ω Ω₁ Ω₂ Ω₃ : Type*}
variable [Fintype Ω] [DecidableEq Ω] [Fintype Ω₁] [DecidableEq Ω₁] [Fintype Ω₂] [DecidableEq Ω₂]
variable [Fintype Ω₃] [DecidableEq Ω₃]

/-! ## Definitions -/

/-- A probability vector on a finite type. -/
def IsProbDist (p : Ω → ℝ) : Prop := (∀ o, 0 ≤ p o) ∧ (∑ o, p o = 1)

/-- A randomized mechanism: every input gives a probability vector on the outputs. -/
def IsMech (M : α → Ω → ℝ) : Prop := ∀ x, (∀ o, 0 ≤ M x o) ∧ (∑ o, M x o = 1)

/-- (eps, del)-differential privacy with respect to an adjacency relation. -/
def IsDP (Adj : α → α → Prop) (eps del : ℝ) (M : α → Ω → ℝ) : Prop :=
  ∀ x y, Adj x y → ∀ S : Finset Ω, ∑ o ∈ S, M x o ≤ Real.exp eps * (∑ o ∈ S, M y o) + del

/-- Pure eps-differential privacy. -/
def IsPureDP (Adj : α → α → Prop) (eps : ℝ) (M : α → Ω → ℝ) : Prop := IsDP Adj eps 0 M

variable {Adj : α → α → Prop} {eps eps2 del del2 : ℝ} {M : α → Ω → ℝ}

theorem IsMech.nonneg (hM : IsMech M) (x : α) (o : Ω) : 0 ≤ M x o := (hM x).1 o

theorem IsMech.sum_eq_one (hM : IsMech M) (x : α) : ∑ o, M x o = 1 := (hM x).2

theorem IsMech.isProbDist (hM : IsMech M) (x : α) : IsProbDist (M x) := hM x

theorem IsMech.sum_le_one (hM : IsMech M) (x : α) (S : Finset Ω) : ∑ o ∈ S, M x o ≤ 1 := by
  rw [← hM.sum_eq_one x]
  exact Finset.sum_le_univ_sum_of_nonneg (fun o => hM.nonneg x o)

theorem IsMech.sum_nonneg (hM : IsMech M) (x : α) (S : Finset Ω) : 0 ≤ ∑ o ∈ S, M x o :=
  Finset.sum_nonneg (fun o _ => hM.nonneg x o)

/-- Pointwise ratio characterization of pure DP. -/
theorem isPureDP_iff_pointwise :
    IsPureDP Adj eps M ↔ ∀ x y, Adj x y → ∀ o, M x o ≤ Real.exp eps * M y o := by
  constructor
  · intro h x y hxy o
    have := h x y hxy {o}
    simpa using this
  · intro h x y hxy S
    rw [add_zero, Finset.mul_sum]
    exact Finset.sum_le_sum (fun o _ => h x y hxy o)

/-- DP forces del at least 0 as soon as one adjacent pair exists (take S empty). -/
theorem IsDP.del_nonneg (h : IsDP Adj eps del M) {x y : α} (hxy : Adj x y) : 0 ≤ del := by
  have := h x y hxy ∅
  simpa using this

/-- Monotonicity of DP in eps and del. -/
theorem IsDP.mono (hM : IsMech M) (h : IsDP Adj eps del M) (he : eps ≤ eps2) (hd : del ≤ del2) :
    IsDP Adj eps2 del2 M := by
  intro x y hxy S
  have h1 := h x y hxy S
  have hs := hM.sum_nonneg y S
  have : Real.exp eps * ∑ o ∈ S, M y o ≤ Real.exp eps2 * ∑ o ∈ S, M y o :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hs
  linarith

theorem IsDP.mono_eps (hM : IsMech M) (h : IsDP Adj eps del M) (he : eps ≤ eps2) :
    IsDP Adj eps2 del M := h.mono hM he le_rfl

theorem IsDP.mono_del (h : IsDP Adj eps del M) (hd : del ≤ del2) : IsDP Adj eps del2 M := by
  intro x y hxy S
  have := h x y hxy S
  linarith

theorem IsPureDP.mono (hM : IsMech M) (h : IsPureDP Adj eps M) (he : eps ≤ eps2) :
    IsPureDP Adj eps2 M := IsDP.mono_eps hM h he

/-- Pure DP implies (eps, del)-DP for every del at least 0. -/
theorem IsPureDP.toDP (h : IsPureDP Adj eps M) (hd : 0 ≤ del) : IsDP Adj eps del M :=
  IsDP.mono_del h hd

/-- Weakening the adjacency relation preserves DP. -/
theorem IsDP.of_adj_le {Adj2 : α → α → Prop} (h : IsDP Adj eps del M)
    (hA : ∀ x y, Adj2 x y → Adj x y) : IsDP Adj2 eps del M :=
  fun x y hxy S => h x y (hA x y hxy) S

/-- Reflexivity: every mechanism is (eps, del)-DP for the equality relation, eps, del at least 0. -/
theorem isDP_eq (hM : IsMech M) (he : 0 ≤ eps) (hd : 0 ≤ del) :
    IsDP (fun x y => x = y) eps del M := by
  intro x y hxy S
  subst hxy
  have hs := hM.sum_nonneg x S
  have : ∑ o ∈ S, M x o ≤ Real.exp eps * ∑ o ∈ S, M x o :=
    le_mul_of_one_le_left hs (Real.one_le_exp he)
  linarith

/-- A constant (input-independent) mechanism is (0, 0)-DP. -/
theorem isDP_const (B : Ω → ℝ) : IsDP Adj 0 0 (fun (_ : α) => B) := by
  intro x y _ S
  simp

theorem isPureDP_const (B : Ω → ℝ) : IsPureDP Adj 0 (fun (_ : α) => B) := isDP_const B

/-! ## Expectation characterization -/

/-- The DP inequality extends from indicator functions to every [0,1]-valued test function. -/
theorem dp_expectation_bound (hDP : IsDP Adj eps del M) {x y : α} (hxy : Adj x y)
    (h : Ω → ℝ) (hh : ∀ o, 0 ≤ h o ∧ h o ≤ 1) :
    ∑ o, M x o * h o ≤ Real.exp eps * (∑ o, M y o * h o) + del := by
  have hpt : ∀ o, (M x o - Real.exp eps * M y o) * h o ≤
      if Real.exp eps * M y o < M x o then M x o - Real.exp eps * M y o else 0 := by
    intro o
    have := hh o
    split_ifs with hc
    · nlinarith
    · push Not at hc
      nlinarith
  have h1 : ∑ o, (M x o - Real.exp eps * M y o) * h o ≤
      ∑ o ∈ univ.filter (fun o => Real.exp eps * M y o < M x o),
        (M x o - Real.exp eps * M y o) := by
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum (fun o _ => hpt o)
  have h2 := hDP x y hxy (univ.filter (fun o => Real.exp eps * M y o < M x o))
  have e1 : ∑ o, (M x o - Real.exp eps * M y o) * h o =
      ∑ o, M x o * h o - Real.exp eps * ∑ o, M y o * h o := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun o _ => by ring)
  have e2 : ∑ o ∈ univ.filter (fun o => Real.exp eps * M y o < M x o),
      (M x o - Real.exp eps * M y o) =
      ∑ o ∈ univ.filter (fun o => Real.exp eps * M y o < M x o), M x o -
        Real.exp eps * ∑ o ∈ univ.filter (fun o => Real.exp eps * M y o < M x o), M y o := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  linarith

/-- Same bound, stated with the mechanism hypothesis of the textbook formulation. -/
theorem dp_expectation_bound_of_mech (_hM : IsMech M) (hDP : IsDP Adj eps del M) {x y : α}
    (hxy : Adj x y) (h : Ω → ℝ) (hh : ∀ o, 0 ≤ h o ∧ h o ≤ 1) :
    ∑ o, M x o * h o ≤ Real.exp eps * (∑ o, M y o * h o) + del :=
  dp_expectation_bound hDP hxy h hh

/-- Weighted averaging of pointwise affine bounds. -/
theorem mix_bound {ι : Type*} [Fintype ι] (w a b : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {E d : ℝ} (h : ∀ i, a i ≤ E * b i + d) :
    ∑ i, w i * a i ≤ E * ∑ i, w i * b i + d := by
  calc ∑ i, w i * a i ≤ ∑ i, w i * (E * b i + d) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw0 i))
    _ = E * ∑ i, w i * b i + d * ∑ i, w i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = E * ∑ i, w i * b i + d := by rw [hw1, mul_one]

/-! ## Post-processing -/

/-- Randomized post-processing by a Markov kernel K. -/
def postMech (K : Ω → Ω₂ → ℝ) (M : α → Ω → ℝ) : α → Ω₂ → ℝ :=
  fun x o2 => ∑ o, M x o * K o o2

/-- The deterministic kernel of a map f. -/
def detKernel (f : Ω → Ω₂) : Ω → Ω₂ → ℝ := fun o o2 => if f o = o2 then 1 else 0

/-- Push-forward of a mechanism along a map. -/
def pushMech (f : Ω → Ω₂) (M : α → Ω → ℝ) : α → Ω₂ → ℝ := postMech (detKernel f) M

theorem postMech_sum (K : Ω → Ω₂ → ℝ) (M : α → Ω → ℝ) (x : α) (S : Finset Ω₂) :
    ∑ o2 ∈ S, postMech K M x o2 = ∑ o, M x o * ∑ o2 ∈ S, K o o2 := by
  unfold postMech
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun o _ => by rw [Finset.mul_sum])

theorem detKernel_isProbDist (f : Ω → Ω₂) (o : Ω) : IsProbDist (detKernel f o) := by
  refine ⟨fun o2 => ?_, ?_⟩
  · unfold detKernel; split_ifs <;> norm_num
  · simp [detKernel]

theorem pushMech_apply (f : Ω → Ω₂) (M : α → Ω → ℝ) (x : α) (o2 : Ω₂) :
    pushMech f M x o2 = ∑ o ∈ univ.filter (fun o => f o = o2), M x o := by
  rw [Finset.sum_filter]
  simp [pushMech, postMech, detKernel]

theorem postMech_isMech {K : Ω → Ω₂ → ℝ} (hK : ∀ o, IsProbDist (K o)) (hM : IsMech M) :
    IsMech (postMech K M) := by
  intro x
  refine ⟨fun o2 => Finset.sum_nonneg (fun o _ => mul_nonneg (hM.nonneg x o) ((hK o).1 o2)), ?_⟩
  have := postMech_sum K M x univ
  rw [this]
  simp only [(hK _).2, mul_one]
  exact hM.sum_eq_one x

/-- Randomized post-processing preserves (eps, del)-DP. -/
theorem dp_postprocessing_rand {K : Ω → Ω₂ → ℝ} (hK : ∀ o, IsProbDist (K o))
    (h : IsDP Adj eps del M) : IsDP Adj eps del (postMech K M) := by
  intro x y hxy S
  rw [postMech_sum, postMech_sum]
  apply dp_expectation_bound h hxy
  intro o
  refine ⟨Finset.sum_nonneg (fun o2 _ => (hK o).1 o2), ?_⟩
  calc ∑ o2 ∈ S, K o o2 ≤ ∑ o2, K o o2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun o2 => (hK o).1 o2)
    _ = 1 := (hK o).2

/-- Deterministic post-processing preserves (eps, del)-DP. -/
theorem dp_postprocessing_det (f : Ω → Ω₂) (h : IsDP Adj eps del M) :
    IsDP Adj eps del (pushMech f M) :=
  dp_postprocessing_rand (detKernel_isProbDist f) h

theorem pureDP_postprocessing_rand {K : Ω → Ω₂ → ℝ} (hK : ∀ o, IsProbDist (K o))
    (h : IsPureDP Adj eps M) : IsPureDP Adj eps (postMech K M) := dp_postprocessing_rand hK h

/-! ## Sequential composition -/

/-- Section of a set of pairs at a first coordinate. -/
def sec (S : Finset (Ω₁ × Ω₂)) (o1 : Ω₁) : Finset Ω₂ := univ.filter (fun o2 => (o1, o2) ∈ S)

/-- Section of a set of pairs at a second coordinate. -/
def sec2 (S : Finset (Ω₁ × Ω₂)) (o2 : Ω₂) : Finset Ω₁ := univ.filter (fun o1 => (o1, o2) ∈ S)

theorem sum_prod_sec (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) (S : Finset (Ω₁ × Ω₂)) :
    ∑ p ∈ S, f p.1 * g p.2 = ∑ o1, f o1 * ∑ o2 ∈ sec S o1, g o2 := by
  have e : ∑ p ∈ S, f p.1 * g p.2 = ∑ p : Ω₁ × Ω₂, if p ∈ S then f p.1 * g p.2 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun o1 _ => ?_)
  rw [sec, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun o2 _ => ?_)
  split_ifs <;> simp

theorem sum_prod_sec2 (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) (S : Finset (Ω₁ × Ω₂)) :
    ∑ p ∈ S, f p.1 * g p.2 = ∑ o2, g o2 * ∑ o1 ∈ sec2 S o2, f o1 := by
  have e : ∑ p ∈ S, f p.1 * g p.2 = ∑ p : Ω₁ × Ω₂, if p ∈ S then f p.1 * g p.2 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun o2 _ => ?_)
  rw [sec2, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun o1 _ => ?_)
  split_ifs <;> simp [mul_comm]

/-- Independent product of two mechanisms on the same input. -/
def prodMech (M1 : α → Ω₁ → ℝ) (M2 : α → Ω₂ → ℝ) : α → Ω₁ × Ω₂ → ℝ :=
  fun x p => M1 x p.1 * M2 x p.2

theorem prodMech_isMech {M1 : α → Ω₁ → ℝ} {M2 : α → Ω₂ → ℝ} (hM1 : IsMech M1)
    (hM2 : IsMech M2) : IsMech (prodMech M1 M2) := by
  intro x
  refine ⟨fun p => mul_nonneg (hM1.nonneg x _) (hM2.nonneg x _), ?_⟩
  have := sum_prod_sec (M1 x) (M2 x) univ
  simp only [prodMech]
  rw [this]
  have hs : ∀ o1, sec (univ : Finset (Ω₁ × Ω₂)) o1 = univ := by
    intro o1; ext o2; simp [sec]
  simp only [hs, hM2.sum_eq_one x, mul_one]
  exact hM1.sum_eq_one x

/-- Core averaging step of sequential composition. -/
theorem seq_core {M1 : α → Ω₁ → ℝ} {e1 e2 d1 d2 : ℝ} (hM1 : IsMech M1)
    (h1 : IsDP Adj e1 d1 M1) {x y : α} (hxy : Adj x y) (Px Py : Ω₁ → ℝ)
    (h0 : ∀ o, 0 ≤ Px o) (hle : ∀ o, Px o ≤ 1) (hPy0 : ∀ o, 0 ≤ Py o)
    (hb : ∀ o, Px o ≤ Real.exp e2 * Py o + d2) (hd2 : 0 ≤ d2) :
    ∑ o, M1 x o * Px o ≤ Real.exp (e1 + e2) * ∑ o, M1 y o * Py o + (d1 + d2) := by
  have hg0 : ∀ o, 0 ≤ min (Px o) (Real.exp e2 * Py o) :=
    fun o => le_min (h0 o) (mul_nonneg (Real.exp_pos e2).le (hPy0 o))
  have hg1 : ∀ o, min (Px o) (Real.exp e2 * Py o) ≤ 1 := fun o => (min_le_left _ _).trans (hle o)
  have hdiff : ∀ o, Px o ≤ min (Px o) (Real.exp e2 * Py o) + d2 := by
    intro o
    have hbo := hb o
    rcases min_cases (Px o) (Real.exp e2 * Py o) with ⟨h, h2⟩ | ⟨h, h2⟩ <;> rw [h]
    · linarith
    · linarith
  have hE : ∑ o, M1 x o * min (Px o) (Real.exp e2 * Py o) ≤
      Real.exp e1 * ∑ o, M1 y o * min (Px o) (Real.exp e2 * Py o) + d1 :=
    dp_expectation_bound h1 hxy (fun o => min (Px o) (Real.exp e2 * Py o)) (fun o => ⟨hg0 o, hg1 o⟩)
  have s1 : ∑ o, M1 x o * Px o ≤ ∑ o, M1 x o * min (Px o) (Real.exp e2 * Py o) + d2 :=
    mix_bound (M1 x) Px (fun o => min (Px o) (Real.exp e2 * Py o)) (hM1.nonneg x)
      (hM1.sum_eq_one x) (E := 1) (fun o => by rw [one_mul]; exact hdiff o) |>.trans
      (by rw [one_mul])
  have s2 : ∑ o, M1 y o * min (Px o) (Real.exp e2 * Py o) ≤ Real.exp e2 * ∑ o, M1 y o * Py o := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun o _ => ?_)
    calc M1 y o * min (Px o) (Real.exp e2 * Py o) ≤ M1 y o * (Real.exp e2 * Py o) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (hM1.nonneg y o)
      _ = Real.exp e2 * (M1 y o * Py o) := by ring
  have s3 := mul_le_mul_of_nonneg_left s2 (Real.exp_pos e1).le
  rw [Real.exp_add, mul_assoc]
  linarith

/-- Tight sequential composition: (eps1, del1) and (eps2, del2) compose to
(eps1 + eps2, del1 + del2). Only del2 at least 0 is needed. -/
theorem dp_seq_composition {M1 : α → Ω₁ → ℝ} {M2 : α → Ω₂ → ℝ} {e1 e2 d1 d2 : ℝ}
    (hM1 : IsMech M1) (hM2 : IsMech M2) (h1 : IsDP Adj e1 d1 M1) (h2 : IsDP Adj e2 d2 M2) :
    IsDP Adj (e1 + e2) (d1 + d2) (prodMech M1 M2) := by
  intro x y hxy S
  show ∑ p ∈ S, M1 x p.1 * M2 x p.2 ≤ Real.exp (e1 + e2) * ∑ p ∈ S, M1 y p.1 * M2 y p.2 + (d1 + d2)
  rw [sum_prod_sec, sum_prod_sec]
  exact seq_core hM1 h1 hxy (fun o1 => ∑ o2 ∈ sec S o1, M2 x o2)
    (fun o1 => ∑ o2 ∈ sec S o1, M2 y o2) (fun o1 => hM2.sum_nonneg x _)
    (fun o1 => hM2.sum_le_one x _) (fun o1 => hM2.sum_nonneg y _)
    (fun o1 => h2 x y hxy (sec S o1)) (h2.del_nonneg hxy)

/-- Pure sequential composition. -/
theorem pureDP_seq_composition {M1 : α → Ω₁ → ℝ} {M2 : α → Ω₂ → ℝ} {e1 e2 : ℝ}
    (hM1 : IsMech M1) (hM2 : IsMech M2) (h1 : IsPureDP Adj e1 M1) (h2 : IsPureDP Adj e2 M2) :
    IsPureDP Adj (e1 + e2) (prodMech M1 M2) := by
  have h := dp_seq_composition hM1 hM2 h1 h2
  rw [add_zero] at h
  exact h

/-- Three-fold sequential composition. -/
theorem dp_seq_composition3 {M1 : α → Ω₁ → ℝ} {M2 : α → Ω₂ → ℝ} {M3 : α → Ω₃ → ℝ}
    {e1 e2 e3 d1 d2 d3 : ℝ} (hM1 : IsMech M1) (hM2 : IsMech M2) (hM3 : IsMech M3)
    (h1 : IsDP Adj e1 d1 M1) (h2 : IsDP Adj e2 d2 M2) (h3 : IsDP Adj e3 d3 M3) :
    IsDP Adj (e1 + e2 + e3) (d1 + d2 + d3) (prodMech (prodMech M1 M2) M3) :=
  dp_seq_composition (prodMech_isMech hM1 hM2) hM3 (dp_seq_composition hM1 hM2 h1 h2) h3

/-! ## Group privacy -/

/-- Group privacy along a path of k adjacent steps. -/
theorem dp_group_privacy (h : IsDP Adj eps del M) :
    ∀ (k : ℕ) (p : Fin (k + 1) → α), (∀ i : Fin k, Adj (p i.castSucc) (p i.succ)) →
      ∀ S : Finset Ω, ∑ o ∈ S, M (p 0) o ≤
        Real.exp ((k : ℝ) * eps) * ∑ o ∈ S, M (p (Fin.last k)) o +
          (∑ i : Fin k, Real.exp (((i : ℕ) : ℝ) * eps)) * del := by
  intro k
  induction k with
  | zero => intro p _ S; simp
  | succ k ih =>
    intro p hp S
    have hq : ∑ o ∈ S, M (p (Fin.castSucc 0)) o ≤
        Real.exp ((k : ℝ) * eps) * ∑ o ∈ S, M (p (Fin.last k).castSucc) o +
          (∑ i : Fin k, Real.exp (((i : ℕ) : ℝ) * eps)) * del :=
      ih (fun i => p i.castSucc) (fun i => by have := hp i.castSucc; rwa [Fin.succ_castSucc] at this) S
    rw [Fin.castSucc_zero] at hq
    have hstep : ∑ o ∈ S, M (p (Fin.last k).castSucc) o ≤
        Real.exp eps * ∑ o ∈ S, M (p (Fin.last (k + 1))) o + del := by
      have := h _ _ (hp (Fin.last k)) S
      rwa [Fin.succ_last] at this
    have e1 : Real.exp (((k + 1 : ℕ) : ℝ) * eps) = Real.exp ((k : ℝ) * eps) * Real.exp eps := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have e2 : ∑ i : Fin (k + 1), Real.exp (((i : ℕ) : ℝ) * eps) =
        ∑ i : Fin k, Real.exp (((i : ℕ) : ℝ) * eps) + Real.exp ((k : ℝ) * eps) := by
      rw [Fin.sum_univ_castSucc]; simp
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left hstep (Real.exp_pos ((k : ℝ) * eps)).le
    linarith

/-- Pure group privacy: k steps cost exp (k eps). -/
theorem pureDP_group_privacy (h : IsPureDP Adj eps M) (k : ℕ) (p : Fin (k + 1) → α)
    (hp : ∀ i : Fin k, Adj (p i.castSucc) (p i.succ)) (S : Finset Ω) :
    ∑ o ∈ S, M (p 0) o ≤ Real.exp ((k : ℝ) * eps) * ∑ o ∈ S, M (p (Fin.last k)) o := by
  have := dp_group_privacy h k p hp S
  rw [mul_zero, add_zero] at this
  exact this

/-! ## Parallel composition and mixtures -/

/-- Adjacency on pairs: change exactly one coordinate. -/
def AdjPair (Adj1 : α₁ → α₁ → Prop) (Adj2 : α₂ → α₂ → Prop) (x y : α₁ × α₂) : Prop :=
  (Adj1 x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ Adj2 x.2 y.2)

/-- Independent mechanisms on the two coordinates. -/
def pairMech (M1 : α₁ → Ω₁ → ℝ) (M2 : α₂ → Ω₂ → ℝ) : α₁ × α₂ → Ω₁ × Ω₂ → ℝ :=
  fun x o => M1 x.1 o.1 * M2 x.2 o.2

theorem pairMech_isMech {M1 : α₁ → Ω₁ → ℝ} {M2 : α₂ → Ω₂ → ℝ} (hM1 : IsMech M1)
    (hM2 : IsMech M2) : IsMech (pairMech M1 M2) := by
  have := prodMech_isMech (M1 := fun z : α₁ × α₂ => M1 z.1) (M2 := fun z : α₁ × α₂ => M2 z.2)
    (fun z => hM1 z.1) (fun z => hM2 z.2)
  exact this

/-- Parallel composition: (max eps1 eps2, max del1 del2)-DP. -/
theorem dp_parallel_composition {Adj1 : α₁ → α₁ → Prop} {Adj2 : α₂ → α₂ → Prop}
    {M1 : α₁ → Ω₁ → ℝ} {M2 : α₂ → Ω₂ → ℝ} {e1 e2 d1 d2 : ℝ} (hM1 : IsMech M1)
    (hM2 : IsMech M2) (h1 : IsDP Adj1 e1 d1 M1) (h2 : IsDP Adj2 e2 d2 M2) :
    IsDP (AdjPair Adj1 Adj2) (max e1 e2) (max d1 d2) (pairMech M1 M2) := by
  have g1 := h1.mono hM1 (le_max_left e1 e2) (le_max_left d1 d2)
  have g2 := h2.mono hM2 (le_max_right e1 e2) (le_max_right d1 d2)
  intro x y hxy S
  show ∑ p ∈ S, M1 x.1 p.1 * M2 x.2 p.2 ≤
    Real.exp (max e1 e2) * ∑ p ∈ S, M1 y.1 p.1 * M2 y.2 p.2 + max d1 d2
  rcases hxy with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [sum_prod_sec2, sum_prod_sec2, hb]
    exact mix_bound (M2 y.2) _ _ (hM2.nonneg y.2) (hM2.sum_eq_one y.2)
      (fun o2 => g1 x.1 y.1 ha (sec2 S o2))
  · rw [sum_prod_sec, sum_prod_sec, ha]
    exact mix_bound (M1 y.1) _ _ (hM1.nonneg y.1) (hM1.sum_eq_one y.1)
      (fun o1 => g2 x.2 y.2 hb (sec S o1))

/-- Convex mixture of two mechanisms. -/
def mixMech (p : ℝ) (M1 M2 : α → Ω → ℝ) : α → Ω → ℝ := fun x o => p * M1 x o + (1 - p) * M2 x o

theorem mixMech_isMech {p : ℝ} {M1 M2 : α → Ω → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hM1 : IsMech M1) (hM2 : IsMech M2) : IsMech (mixMech p M1 M2) := by
  intro x
  refine ⟨fun o => ?_, ?_⟩
  · have := hM1.nonneg x o; have := hM2.nonneg x o
    unfold mixMech; nlinarith
  · simp only [mixMech, Finset.sum_add_distrib, ← Finset.mul_sum, hM1.sum_eq_one x,
      hM2.sum_eq_one x]
    ring

/-- Convex mixtures preserve (eps, del)-DP. -/
theorem dp_mixture {p : ℝ} {M1 M2 : α → Ω → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h1 : IsDP Adj eps del M1) (h2 : IsDP Adj eps del M2) : IsDP Adj eps del (mixMech p M1 M2) := by
  intro x y hxy S
  simp only [mixMech, Finset.sum_add_distrib, ← Finset.mul_sum]
  have g1 := mul_le_mul_of_nonneg_left (h1 x y hxy S) hp0
  have g2 := mul_le_mul_of_nonneg_left (h2 x y hxy S) (sub_nonneg.mpr hp1)
  linarith

/-! ## Subsampling amplification -/

/-- Two-sided ratio bounds behind Poisson-subsampling amplification. -/
theorem subsample_ratio_bounds {eps q : ℝ} (heps : 0 ≤ eps) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h1 : P ≤ Real.exp eps * Q)
    (h2 : Q ≤ Real.exp eps * P) :
    (1 - q) * Q + q * P ≤ (1 + q * (Real.exp eps - 1)) * Q ∧
      Q ≤ (1 + q * (Real.exp eps - 1)) * ((1 - q) * Q + q * P) := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hq0]
  · have hEpos : 0 < Real.exp eps := Real.exp_pos eps
    have hFpos : 0 < Real.exp (-eps) := Real.exp_pos _
    have hEF : Real.exp eps * Real.exp (-eps) = 1 := by rw [← Real.exp_add]; simp
    have hE1 : 1 ≤ Real.exp eps := Real.one_le_exp heps
    have h3 : Real.exp eps * Real.exp eps * Real.exp (-eps) = Real.exp eps := by
      rw [mul_assoc, hEF, mul_one]
    have hsum : 2 ≤ Real.exp eps + Real.exp (-eps) := by
      nlinarith [mul_nonneg (sq_nonneg (Real.exp eps - 1)) hFpos.le]
    have hPF : Real.exp (-eps) * Q ≤ P := by
      have := mul_le_mul_of_nonneg_left h2 hFpos.le
      calc Real.exp (-eps) * Q ≤ Real.exp (-eps) * (Real.exp eps * P) := this
        _ = (Real.exp eps * Real.exp (-eps)) * P := by ring
        _ = P := by rw [hEF, one_mul]
    have hc : 0 ≤ 1 + q * (Real.exp eps - 1) := by nlinarith
    have hk := mul_le_mul_of_nonneg_left
      (show (1 - q) * Q + q * (Real.exp (-eps) * Q) ≤ (1 - q) * Q + q * P by
        nlinarith [mul_le_mul_of_nonneg_left hPF hq0]) hc
    have hq' : 0 ≤ 1 - q := by linarith
    have h5 : q * q * (Real.exp eps * Real.exp (-eps)) * Q = q * q * Q := by rw [hEF, mul_one]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hq0 hq') (sub_nonneg.mpr hsum)) hQ]

/-- Subsampled mechanism on the two neighbouring inputs: true = with the record (P mixed with
the baseline Q at rate q), false = without it (Q). -/
def subsampleMech (q : ℝ) (P Q : Ω → ℝ) : Bool → Ω → ℝ :=
  fun b o => cond b ((1 - q) * Q o + q * P o) (Q o)

/-- Exact Poisson-subsampling amplification: if P and Q are mutually within exp eps pointwise,
then the subsampled pair is log (1 + q (exp eps - 1))-indistinguishable in both directions. -/
theorem pureDP_subsampling_amplification {eps q : ℝ} (heps : 0 ≤ eps) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {P Q : Ω → ℝ} (hP : ∀ o, 0 ≤ P o) (hQ : ∀ o, 0 ≤ Q o)
    (h1 : ∀ o, P o ≤ Real.exp eps * Q o) (h2 : ∀ o, Q o ≤ Real.exp eps * P o) :
    IsPureDP (fun _ _ => True) (Real.log (1 + q * (Real.exp eps - 1))) (subsampleMech q P Q) := by
  have hE : 1 ≤ Real.exp eps := Real.one_le_exp heps
  have hc : 1 ≤ 1 + q * (Real.exp eps - 1) := by nlinarith
  rw [isPureDP_iff_pointwise]
  intro x y _ o
  rw [Real.exp_log (by linarith)]
  have hb := subsample_ratio_bounds heps hq0 hq1 (hP o) (hQ o) (h1 o) (h2 o)
  have hR : 0 ≤ (1 - q) * Q o + q * P o := by
    have := hP o; have := hQ o; nlinarith
  cases x <;> cases y <;> simp only [subsampleMech, Bool.cond_true, Bool.cond_false] <;>
    first
    | exact hb.1
    | exact hb.2
    | nlinarith [mul_le_mul_of_nonneg_right hc (hQ o), mul_le_mul_of_nonneg_right hc hR]

/-- Amplification for a pure eps-DP mechanism with symmetric neighbours x, y. -/
theorem pureDP_subsampling_amplification_mech {q : ℝ} (heps : 0 ≤ eps) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hM : IsMech M) (h : IsPureDP Adj eps M) {x y : α} (hxy : Adj x y)
    (hyx : Adj y x) :
    IsPureDP (fun _ _ => True) (Real.log (1 + q * (Real.exp eps - 1)))
      (subsampleMech q (M x) (M y)) :=
  pureDP_subsampling_amplification heps hq0 hq1 (hM.nonneg x) (hM.nonneg y)
    (isPureDP_iff_pointwise.mp h x y hxy) (isPureDP_iff_pointwise.mp h y x hyx)

/-- The amplified privacy level never exceeds eps. -/
theorem subsampling_factor_le {eps q : ℝ} (heps : 0 ≤ eps) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.log (1 + q * (Real.exp eps - 1)) ≤ eps := by
  have hE : 1 ≤ Real.exp eps := Real.one_le_exp heps
  rw [Real.log_le_iff_le_exp (by nlinarith)]
  nlinarith

/-- The amplification factor is at least 1. -/
theorem subsampling_factor_ge_one {eps q : ℝ} (heps : 0 ≤ eps) (hq0 : 0 ≤ q) :
    1 ≤ 1 + q * (Real.exp eps - 1) := by
  have hE : 1 ≤ Real.exp eps := Real.one_le_exp heps
  nlinarith

/-! ## Randomized response -/

/-- Randomized response: report the true bit with probability p. -/
def rrMech (p : ℝ) : Bool → Bool → ℝ := fun x b => if b = x then p else 1 - p

/-- The debiased randomized-response estimator. -/
def rrEst (p : ℝ) (b : Bool) : ℝ := ((if b then 1 else 0) - (1 - p)) / (2 * p - 1)

theorem rrMech_isMech {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsMech (rrMech p) := by
  intro x
  refine ⟨fun b => ?_, ?_⟩
  · unfold rrMech; split_ifs <;> linarith
  · cases x <;> simp [rrMech, Fintype.sum_bool]

/-- Exact privacy of randomized response: log (p / (1 - p))-pure DP. -/
theorem rrMech_pureDP {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    IsPureDP (fun _ _ => True) (Real.log (p / (1 - p))) (rrMech p) := by
  have h1p : 0 < 1 - p := by linarith
  have h1p' : (1 - p) ≠ 0 := h1p.ne'
  have hr1 : 1 ≤ p / (1 - p) := by rw [le_div_iff₀ h1p]; linarith
  have hrp : p / (1 - p) * (1 - p) = p := by field_simp
  rw [isPureDP_iff_pointwise]
  intro x y _ b
  rw [Real.exp_log (div_pos (by linarith) h1p)]
  unfold rrMech
  split_ifs <;> nlinarith [mul_le_mul_of_nonneg_right hr1 (by linarith : (0:ℝ) ≤ p),
    mul_le_mul_of_nonneg_right hr1 h1p.le]

/-- The privacy level of randomized response is attained: the ratio p / (1 - p) is achieved. -/
theorem rrMech_ratio_attained {p : ℝ} (hp1 : p < 1) :
    rrMech p true true = Real.exp (Real.log (p / (1 - p))) * rrMech p false true ∨ p ≤ 0 := by
  by_cases hp : 0 < p
  · left
    have h1p : 0 < 1 - p := by linarith
    rw [Real.exp_log (div_pos hp h1p)]
    simp [rrMech]
    field_simp
  · right; linarith

/-- Unbiasedness of the debiased estimator. -/
theorem rrEst_unbiased {p : ℝ} (hp : 1 / 2 < p) (x : Bool) :
    ∑ b : Bool, rrMech p x b * rrEst p b = if x then 1 else 0 := by
  have h : 2 * p - 1 ≠ 0 := (by linarith : (0:ℝ) < 2 * p - 1).ne'
  rw [Fintype.sum_bool]
  cases x
  · show (1 - p) * ((1 - (1 - p)) / (2 * p - 1)) + p * ((0 - (1 - p)) / (2 * p - 1)) = 0
    simp only [div_eq_mul_inv]
    ring
  · show p * ((1 - (1 - p)) / (2 * p - 1)) + (1 - p) * ((0 - (1 - p)) / (2 * p - 1)) = 1
    simp only [div_eq_mul_inv]
    linear_combination mul_inv_cancel₀ h

/-- Exact variance of the debiased estimator. -/
theorem rrEst_variance {p : ℝ} (hp : 1 / 2 < p) (x : Bool) :
    ∑ b : Bool, rrMech p x b * (rrEst p b - (if x then 1 else 0)) ^ 2 =
      p * (1 - p) / (2 * p - 1) ^ 2 := by
  have h : 2 * p - 1 ≠ 0 := (by linarith : (0:ℝ) < 2 * p - 1).ne'
  rw [Fintype.sum_bool]
  cases x
  · show (1 - p) * ((1 - (1 - p)) / (2 * p - 1) - 0) ^ 2 + p * ((0 - (1 - p)) / (2 * p - 1) - 0) ^ 2
      = p * (1 - p) / (2 * p - 1) ^ 2
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  · show p * ((1 - (1 - p)) / (2 * p - 1) - 1) ^ 2 + (1 - p) * ((0 - (1 - p)) / (2 * p - 1) - 1) ^ 2
      = p * (1 - p) / (2 * p - 1) ^ 2
    simp only [div_eq_mul_inv, ← inv_pow]
    linear_combination (p * ((2 * p - 1)⁻¹ - 1) - (1 - p) * ((2 * p - 1)⁻¹ + 1)) * mul_inv_cancel₀ h

/-! ## Exponential mechanism -/

/-- The exponential mechanism with utility u, sensitivity scale Δ and privacy eps. -/
def expMech (u : α → Ω → ℝ) (Δ ε : ℝ) : α → Ω → ℝ :=
  fun x o => Real.exp (ε * u x o / (2 * Δ)) / ∑ o', Real.exp (ε * u x o' / (2 * Δ))

theorem expZ_pos [Nonempty Ω] (u : α → Ω → ℝ) (Δ ε : ℝ) (x : α) :
    0 < ∑ o', Real.exp (ε * u x o' / (2 * Δ)) :=
  Finset.sum_pos (fun o _ => Real.exp_pos _) Finset.univ_nonempty

theorem expMech_isMech [Nonempty Ω] (u : α → Ω → ℝ) (Δ ε : ℝ) : IsMech (expMech u Δ ε) := by
  intro x
  refine ⟨fun o => div_nonneg (Real.exp_pos _).le (expZ_pos u Δ ε x).le, ?_⟩
  unfold expMech
  rw [← Finset.sum_div, div_self (expZ_pos u Δ ε x).ne']

/-- Weight ratio of the exponential mechanism. -/
theorem expWeight_le {u : α → Ω → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) {x y : α} {o : Ω}
    (h : |u x o - u y o| ≤ Δ) :
    Real.exp (ε * u x o / (2 * Δ)) ≤ Real.exp (ε / 2) * Real.exp (ε * u y o / (2 * Δ)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : ε * (u x o - u y o) ≤ ε * Δ := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hε
  have h2 : ε * u x o / (2 * Δ) - ε * u y o / (2 * Δ) ≤ ε / 2 := by
    rw [← sub_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The exponential mechanism is eps-pure DP for utilities of sensitivity Δ. -/
theorem expMech_pureDP [Nonempty Ω] {u : α → Ω → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (hsens : ∀ x y, Adj x y → ∀ o, |u x o - u y o| ≤ Δ) : IsPureDP Adj ε (expMech u Δ ε) := by
  rw [isPureDP_iff_pointwise]
  intro x y hxy o
  have hZx := expZ_pos u Δ ε x
  have hZy := expZ_pos u Δ ε y
  have hw := expWeight_le (u := u) hΔ hε (hsens x y hxy o)
  have hZ : ∑ o', Real.exp (ε * u y o' / (2 * Δ)) ≤
      Real.exp (ε / 2) * ∑ o', Real.exp (ε * u x o' / (2 * Δ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun o' _ =>
      expWeight_le hΔ hε (by rw [abs_sub_comm]; exact hsens x y hxy o'))
  have hsq : Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have key := mul_le_mul hw hZ hZy.le (by positivity)
  unfold expMech
  rw [div_le_iff₀ hZx, show ∀ a b c d : ℝ, a * (b / c) * d = a * b * d / c from
    fun a b c d => by ring, le_div_iff₀ hZy, hsq]
  linarith

/-- The exponential mechanism on Fin k with k positive. -/
theorem expMech_pureDP_fin {k : ℕ} (hk : 0 < k) {u : α → Fin k → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ)
    (hε : 0 ≤ ε) (hsens : ∀ x y, Adj x y → ∀ o, |u x o - u y o| ≤ Δ) :
    IsMech (expMech u Δ ε) ∧ IsPureDP Adj ε (expMech u Δ ε) := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact ⟨expMech_isMech u Δ ε, expMech_pureDP hΔ hε hsens⟩

/-- McSherry-Talwar utility bound: outputs with utility at least t below a reference output
have total probability at most |Bad| exp (-(eps t / (2 Δ))). -/
theorem expMech_bad_prob_le [Nonempty Ω] {u : α → Ω → ℝ} {Δ ε t : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (x : α) (ostar : Ω) :
    ∑ o ∈ univ.filter (fun o => u x o ≤ u x ostar - t), expMech u Δ ε x o ≤
      ((univ.filter (fun o => u x o ≤ u x ostar - t)).card : ℝ) *
        Real.exp (-(ε * t / (2 * Δ))) := by
  have hZ := expZ_pos u Δ ε x
  have hb : ∀ o ∈ univ.filter (fun o => u x o ≤ u x ostar - t),
      expMech u Δ ε x o ≤ Real.exp (-(ε * t / (2 * Δ))) := by
    intro o ho
    rw [Finset.mem_filter] at ho
    have h1 : ε * u x o ≤ -(ε * t) + ε * u x ostar := by
      nlinarith [mul_le_mul_of_nonneg_left ho.2 hε]
    have hi : 0 ≤ (2 * Δ)⁻¹ := inv_nonneg.mpr (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 hi
    have h3 : ε * u x o / (2 * Δ) ≤ -(ε * t / (2 * Δ)) + ε * u x ostar / (2 * Δ) := by
      simp only [div_eq_mul_inv]; linarith
    show Real.exp (ε * u x o / (2 * Δ)) / ∑ o', Real.exp (ε * u x o' / (2 * Δ)) ≤ _
    rw [div_le_iff₀ hZ]
    calc Real.exp (ε * u x o / (2 * Δ))
        ≤ Real.exp (-(ε * t / (2 * Δ))) * Real.exp (ε * u x ostar / (2 * Δ)) := by
          rw [← Real.exp_add, Real.exp_le_exp]; exact h3
      _ ≤ Real.exp (-(ε * t / (2 * Δ))) * ∑ o', Real.exp (ε * u x o' / (2 * Δ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun o' => Real.exp (ε * u x o' / (2 * Δ)))
              (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ ostar))
            (Real.exp_pos _).le
  calc ∑ o ∈ univ.filter (fun o => u x o ≤ u x ostar - t), expMech u Δ ε x o
      ≤ ∑ o ∈ univ.filter (fun o => u x o ≤ u x ostar - t), Real.exp (-(ε * t / (2 * Δ))) :=
        Finset.sum_le_sum hb
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Coarser utility bound by the size of the output space. -/
theorem expMech_bad_prob_le_card [Nonempty Ω] {u : α → Ω → ℝ} {Δ ε t : ℝ} (hΔ : 0 < Δ)
    (hε : 0 ≤ ε) (x : α) (ostar : Ω) :
    ∑ o ∈ univ.filter (fun o => u x o ≤ u x ostar - t), expMech u Δ ε x o ≤
      (Fintype.card Ω : ℝ) * Real.exp (-(ε * t / (2 * Δ))) := by
  refine (expMech_bad_prob_le hΔ hε x ostar).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact_mod_cast Finset.card_le_univ _

/-! ## Finite discrete Laplace mechanism -/

/-- Discrete Laplace mechanism on a finite grid g for a real-valued query f. -/
def discLaplaceMech (f : α → ℝ) (g : Ω → ℝ) (Δ ε : ℝ) : α → Ω → ℝ :=
  fun x o => Real.exp (-(ε * |g o - f x| / (2 * Δ))) /
    ∑ o', Real.exp (-(ε * |g o' - f x| / (2 * Δ)))

theorem discLaplaceMech_eq_expMech (f : α → ℝ) (g : Ω → ℝ) (Δ ε : ℝ) :
    discLaplaceMech f g Δ ε = expMech (fun x o => -|g o - f x|) Δ ε := by
  funext x o
  simp only [discLaplaceMech, expMech, mul_neg, neg_div]

theorem discLaplaceMech_isMech [Nonempty Ω] (f : α → ℝ) (g : Ω → ℝ) (Δ ε : ℝ) :
    IsMech (discLaplaceMech f g Δ ε) := by
  rw [discLaplaceMech_eq_expMech]; exact expMech_isMech _ _ _

/-- The discrete Laplace mechanism is eps-pure DP for queries of sensitivity Δ. -/
theorem discLaplaceMech_pureDP [Nonempty Ω] {f : α → ℝ} {g : Ω → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ)
    (hε : 0 ≤ ε) (hsens : ∀ x y, Adj x y → |f x - f y| ≤ Δ) :
    IsPureDP Adj ε (discLaplaceMech f g Δ ε) := by
  rw [discLaplaceMech_eq_expMech]
  apply expMech_pureDP hΔ hε
  intro x y hxy o
  show |(-|g o - f x|) - (-|g o - f y|)| ≤ Δ
  rw [neg_sub_neg]
  calc |(|g o - f y| - |g o - f x|)| ≤ |(g o - f y) - (g o - f x)| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ = |f x - f y| := by congr 1; ring
    _ ≤ Δ := hsens x y hxy

/-- Unnormalized Laplace weight ratio with scale Δ. -/
theorem laplace_weight_ratio {f : α → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) {x y : α}
    (hs : |f x - f y| ≤ Δ) (z : ℝ) :
    Real.exp (-(ε * |z - f x| / Δ)) ≤ Real.exp ε * Real.exp (-(ε * |z - f y| / Δ)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : |z - f y| - |z - f x| ≤ Δ := by
    calc |z - f y| - |z - f x| ≤ |(z - f y) - (z - f x)| := abs_sub_abs_le_abs_sub _ _
      _ = |f x - f y| := by congr 1; ring
      _ ≤ Δ := hs
  have h2 : ε * (|z - f y| - |z - f x|) ≤ ε * Δ := mul_le_mul_of_nonneg_left h1 hε
  have h3 : ε * |z - f y| / Δ - ε * |z - f x| / Δ ≤ ε := by
    rw [← sub_div, div_le_iff₀ hΔ]; linarith
  linarith

/-! ## Statistical trade-offs -/

/-- Kairouz-Oh-Viswanath hypothesis-testing region: for every rejection set S with Type I error
alpha = M x (S) and Type II error beta = 1 - M y (S), both trade-off inequalities hold. -/
theorem dp_kov_tradeoff (hM : IsMech M) (h : IsDP Adj eps del M) {x y : α} (hxy : Adj x y)
    (hyx : Adj y x) (S : Finset Ω) :
    Real.exp eps * (∑ o ∈ S, M x o) + (1 - ∑ o ∈ S, M y o) ≥ 1 - del ∧
      (∑ o ∈ S, M x o) + Real.exp eps * (1 - ∑ o ∈ S, M y o) ≥ 1 - del := by
  constructor
  · have := h y x hyx S
    linarith
  · have h2 := h x y hxy Sᶜ
    have c1 := Finset.sum_compl_add_sum S (M x)
    have c2 := Finset.sum_compl_add_sum S (M y)
    rw [hM.sum_eq_one x] at c1
    rw [hM.sum_eq_one y] at c2
    have e2 : ∑ o ∈ Sᶜ, M y o = 1 - ∑ o ∈ S, M y o := by linarith
    rw [e2] at h2
    linarith

/-- The set where P exceeds Q. -/
def posSet (P Q : Ω → ℝ) : Finset Ω := univ.filter (fun o => Q o < P o)

/-- L1 distance as twice the excess mass on the positive set. -/
theorem sum_abs_eq (P Q : Ω → ℝ) (hsum : ∑ o, P o = ∑ o, Q o) :
    ∑ o, |P o - Q o| = 2 * (∑ o ∈ posSet P Q, P o - ∑ o ∈ posSet P Q, Q o) := by
  have h1 : ∑ o, |P o - Q o| =
      ∑ o ∈ posSet P Q, (P o - Q o) + ∑ o ∈ (posSet P Q)ᶜ, (Q o - P o) := by
    rw [← Finset.sum_add_sum_compl (posSet P Q) (fun o => |P o - Q o|)]
    congr 1
    · apply Finset.sum_congr rfl
      intro o ho
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at ho
      rw [abs_of_pos (by linarith)]
    · apply Finset.sum_congr rfl
      intro o ho
      simp only [posSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at ho
      rw [abs_of_nonpos (by linarith)]
      ring
  have h2 : ∑ o ∈ posSet P Q, (P o - Q o) + ∑ o ∈ (posSet P Q)ᶜ, (P o - Q o) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, hsum, sub_self]
  have h3 : ∑ o ∈ (posSet P Q)ᶜ, (Q o - P o) = -∑ o ∈ (posSet P Q)ᶜ, (P o - Q o) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun o _ => by ring)
  have e : ∑ o ∈ posSet P Q, (P o - Q o) = ∑ o ∈ posSet P Q, P o - ∑ o ∈ posSet P Q, Q o :=
    Finset.sum_sub_distrib _ _
  rw [h1, h3]
  linarith

/-- Approximate DP total variation bound, sharp: TV at most (exp eps - 1 + 2 del) / (exp eps + 1). -/
theorem tvDist_le_of_dp (hM : IsMech M) (h : IsDP Adj eps del M) {x y : α} (hxy : Adj x y)
    (hyx : Adj y x) :
    (∑ o, |M x o - M y o|) / 2 ≤ (Real.exp eps - 1 + 2 * del) / (Real.exp eps + 1) := by
  have hs : ∑ o, M x o = ∑ o, M y o := by rw [hM.sum_eq_one x, hM.sum_eq_one y]
  rw [sum_abs_eq _ _ hs]
  have h1 := h x y hxy (posSet (M x) (M y))
  have h2 := h y x hyx (posSet (M x) (M y))ᶜ
  have c1 := Finset.sum_compl_add_sum (posSet (M x) (M y)) (M x)
  have c2 := Finset.sum_compl_add_sum (posSet (M x) (M y)) (M y)
  rw [hM.sum_eq_one x] at c1
  rw [hM.sum_eq_one y] at c2
  have e1 : ∑ o ∈ (posSet (M x) (M y))ᶜ, M x o = 1 - ∑ o ∈ posSet (M x) (M y), M x o := by
    linarith
  have e2 : ∑ o ∈ (posSet (M x) (M y))ᶜ, M y o = 1 - ∑ o ∈ posSet (M x) (M y), M y o := by
    linarith
  rw [e1, e2] at h2
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Sharp pure-DP total variation bound: TV at most (exp eps - 1) / (exp eps + 1). -/
theorem tvDist_le_of_pureDP (hM : IsMech M) (h : IsPureDP Adj eps M) {x y : α} (hxy : Adj x y)
    (hyx : Adj y x) :
    (∑ o, |M x o - M y o|) / 2 ≤ (Real.exp eps - 1) / (Real.exp eps + 1) := by
  have := tvDist_le_of_dp hM h hxy hyx
  rwa [mul_zero, add_zero] at this

/-- Pure DP bounds the KL divergence by eps (with 0 log 0 = 0). -/
theorem kl_le_of_pureDP (hM : IsMech M) (h : IsPureDP Adj eps M) {x y : α} (hxy : Adj x y)
    (hpos : ∀ o, 0 < M y o) : ∑ o, M x o * Real.log (M x o / M y o) ≤ eps := by
  have hpt := isPureDP_iff_pointwise.mp h x y hxy
  calc ∑ o, M x o * Real.log (M x o / M y o) ≤ ∑ o, M x o * eps := by
        apply Finset.sum_le_sum
        intro o _
        rcases (hM.nonneg x o).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · apply mul_le_mul_of_nonneg_left _ h0.le
          rw [Real.log_le_iff_le_exp (div_pos h0 (hpos o)), div_le_iff₀ (hpos o)]
          exact hpt o
    _ = eps := by rw [← Finset.sum_mul, hM.sum_eq_one x, one_mul]

/-! ## Concrete examples: randomized response with p = 3/4 -/

theorem rr34_isMech : IsMech (rrMech (3 / 4)) := rrMech_isMech (by norm_num) (by norm_num)

/-- Randomized response with p = 3/4 is exactly log 3-pure DP. -/
theorem rr34_pureDP : IsPureDP (fun _ _ => True) (Real.log 3) (rrMech (3 / 4)) := by
  have h := rrMech_pureDP (p := 3 / 4) (by norm_num) (by norm_num)
  rwa [show (3 / 4 : ℝ) / (1 - 3 / 4) = 3 by norm_num] at h

theorem rr34_unbiased (x : Bool) :
    ∑ b : Bool, rrMech (3 / 4) x b * rrEst (3 / 4) b = if x then 1 else 0 :=
  rrEst_unbiased (by norm_num) x

theorem rr34_estimates : rrEst (3 / 4) true = 3 / 2 ∧ rrEst (3 / 4) false = -1 / 2 := by
  constructor <;> simp [rrEst] <;> norm_num

/-- Exact variance 3/4 of the debiased estimator at p = 3/4. -/
theorem rr34_variance (x : Bool) :
    ∑ b : Bool, rrMech (3 / 4) x b * (rrEst (3 / 4) b - (if x then 1 else 0)) ^ 2 = 3 / 4 := by
  rw [rrEst_variance (by norm_num)]; norm_num

/-- TV between the true and false outputs of randomized response at p = 3/4 is 1/2. -/
theorem rr34_tv :
    (∑ b : Bool, |rrMech (3 / 4) true b - rrMech (3 / 4) false b|) / 2 = 1 / 2 := by
  simp [rrMech, Fintype.sum_bool]
  rw [abs_of_pos (by norm_num), abs_of_neg (by norm_num)]
  norm_num

/-- The sharp pure-DP TV bound (3 - 1) / (3 + 1) = 1/2 is attained by randomized response. -/
theorem rr34_tv_attains_bound :
    (∑ b : Bool, |rrMech (3 / 4) true b - rrMech (3 / 4) false b|) / 2 =
      (Real.exp (Real.log 3) - 1) / (Real.exp (Real.log 3) + 1) := by
  rw [rr34_tv, Real.exp_log (by norm_num)]; norm_num

/-- The KOV trade-off is tight for randomized response at p = 3/4 with S = {true}. -/
theorem rr34_kov_tight :
    Real.exp (Real.log 3) * (∑ o ∈ ({true} : Finset Bool), rrMech (3 / 4) false o) +
      (1 - ∑ o ∈ ({true} : Finset Bool), rrMech (3 / 4) true o) = 1 - 0 := by
  rw [Real.exp_log (by norm_num)]
  simp [rrMech]
  norm_num

/-- Subsampling at rate 1/2 of a log 3 mechanism gives factor 1 + (1/2)(3 - 1) = 2. -/
theorem subsample_half_log3 : 1 + (1 / 2 : ℝ) * (Real.exp (Real.log 3) - 1) = 2 := by
  rw [Real.exp_log (by norm_num)]; norm_num

end

end StatKit.DifferentialPrivacy
