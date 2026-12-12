import Mathlib

/-!
# StatKit.GraphicalModels: conditional independence, Bayesian networks, MRFs, chain BP

* Division-free finite conditional independence (\`CondIndep\`), the factorization criterion,
  all five graphoid axioms (symmetry, decomposition, weak union, contraction, intersection),
  closure under functions of \`X\`, and conditional mutual information (\`condMutInfo ≥ 0\`,
  \`= 0 ↔ CondIndep\` on strictly positive joints).
* Bayesian networks on topologically ordered DAGs: exact normalization and exact prefix
  marginalization of \`bnJoint\`; chain, fork and collider structures; the XOR collider
  (marginally independent, conditionally dependent).
* Gibbs distributions / Markov random fields: exact global Markov property for separating
  partitions and the local Markov property (Markov blanket).
* Exact forward-backward belief propagation on chains: partition function, node marginals,
  and the partition function read off at any node.
* Concrete examples.
-/

namespace StatKit.GraphicalModels

open Finset

noncomputable section

set_option linter.unusedSectionVars false

/-! ## 0. Probability vectors and events -/

section Basic

variable {Ω : Type*} [Fintype Ω]

/-- A probability vector on a finite space. -/
def IsProbDist (P : Ω → ℝ) : Prop := (∀ ω, 0 ≤ P ω) ∧ ∑ ω, P ω = 1

/-- A strictly positive probability vector. -/
def IsPosProbDist (P : Ω → ℝ) : Prop := (∀ ω, 0 < P ω) ∧ ∑ ω, P ω = 1

theorem IsPosProbDist.toProbDist {P : Ω → ℝ} (h : IsPosProbDist P) : IsProbDist P :=
  ⟨fun ω => (h.1 ω).le, h.2⟩

/-- Mass of an event. -/
def pr (P : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] : ℝ := ∑ ω, if E ω then P ω else 0

theorem pr_congr (P : Ω → ℝ) {E F : Ω → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ ω, E ω ↔ F ω) : pr P E = pr P F := by
  unfold pr
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hE : E ω
  · rw [ite_eq_left hE, ite_eq_left ((h ω).1 hE)]
  · rw [ite_eq_right hE, ite_eq_right fun hF => hE ((h ω).2 hF)]

theorem pr_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (E : Ω → Prop) [DecidablePred E] :
    0 ≤ pr P E := by
  unfold pr
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact hP ω
  · exact le_rfl

theorem pr_mono {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {E F : Ω → Prop} [DecidablePred E]
    [DecidablePred F] (h : ∀ ω, E ω → F ω) : pr P E ≤ pr P F := by
  unfold pr
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hE : E ω
  · rw [ite_eq_left hE, ite_eq_left (h ω hE)]
  · rw [ite_eq_right hE]
    split_ifs
    · exact hP ω
    · exact le_rfl

theorem pr_false (P : Ω → ℝ) {E : Ω → Prop} [DecidablePred E] (h : ∀ ω, ¬ E ω) :
    pr P E = 0 := by
  unfold pr
  exact Finset.sum_eq_zero fun ω _ => ite_eq_right (h ω)

theorem pr_true (P : Ω → ℝ) {E : Ω → Prop} [DecidablePred E] (h : ∀ ω, E ω) :
    pr P E = ∑ ω, P ω := by
  unfold pr
  exact Finset.sum_congr rfl fun ω _ => ite_eq_left (h ω)

theorem pr_singleton [DecidableEq Ω] (P : Ω → ℝ) (ω₀ : Ω) :
    pr P (fun ω => ω = ω₀) = P ω₀ := by
  unfold pr
  simp

/-- Marginalisation over the values of \`X\`. -/
theorem pr_sum {α : Type*} [Fintype α] [DecidableEq α] (P : Ω → ℝ) (X : Ω → α)
    (E : Ω → Prop) [DecidablePred E] :
    ∑ a, pr P (fun ω => X ω = a ∧ E ω) = pr P E := by
  unfold pr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hE : E ω
  · simp [hE]
  · simp [hE]

/-- Pushing an event forward through a function of \`X\`. -/
theorem pr_comp {α α' : Type*} [Fintype α] [DecidableEq α] [DecidableEq α'] (P : Ω → ℝ)
    (X : Ω → α) (f : α → α') (a' : α') (E : Ω → Prop) [DecidablePred E] :
    pr P (fun ω => f (X ω) = a' ∧ E ω) =
      ∑ a ∈ univ.filter (fun a => f a = a'), pr P (fun ω => X ω = a ∧ E ω) := by
  rw [← pr_sum P X (fun ω => f (X ω) = a' ∧ E ω), Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hfa : f a = a'
  · rw [ite_eq_left hfa]
    exact pr_congr P fun ω => ⟨fun h => ⟨h.1, h.2.2⟩,
      fun h => ⟨h.1, by rw [h.1]; exact hfa, h.2⟩⟩
  · rw [ite_eq_right hfa]
    exact pr_false P fun ω h => hfa (by rw [← h.1]; exact h.2.1)

end Basic

/-! ## 1. Conditional independence and the graphoid axioms -/

section CI

variable {Ω : Type*} [Fintype Ω]
variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- \`P(X = a)\`. -/
def prob1 (P : Ω → ℝ) (X : Ω → α) (a : α) : ℝ := pr P (fun ω => X ω = a)

/-- \`P(X = a, Y = b)\`. -/
def prob2 (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (a : α) (b : β) : ℝ :=
  pr P (fun ω => X ω = a ∧ Y ω = b)

/-- \`P(X = a, Y = b, Z = c)\`. -/
def prob3 (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (a : α) (b : β) (c : γ) : ℝ :=
  pr P (fun ω => X ω = a ∧ Y ω = b ∧ Z ω = c)

theorem prob1_eq_sum (P : Ω → ℝ) (X : Ω → α) (a : α) :
    prob1 P X a = ∑ ω, if X ω = a then P ω else 0 := rfl

theorem prob2_eq_sum (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (a : α) (b : β) :
    prob2 P X Y a b = ∑ ω, if X ω = a ∧ Y ω = b then P ω else 0 := rfl

theorem prob3_eq_sum (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (a : α) (b : β) (c : γ) :
    prob3 P X Y Z a b c = ∑ ω, if X ω = a ∧ Y ω = b ∧ Z ω = c then P ω else 0 := rfl

/-- Marginal independence. -/
def Indep (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : Prop :=
  ∀ a b, prob2 P X Y a b = prob1 P X a * prob1 P Y b

/-- Division-free conditional independence \`X ⊥ Y | Z\`. -/
def CondIndep (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ a b c, prob3 P X Y Z a b c * prob1 P Z c = prob2 P X Z a c * prob2 P Y Z b c

/-! ### Marginals -/

theorem sum_prob3_fst [Fintype α] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (b : β) (c : γ) : ∑ a, prob3 P X Y Z a b c = prob2 P Y Z b c := by
  unfold prob3 prob2
  exact pr_sum P X (fun ω => Y ω = b ∧ Z ω = c)

theorem sum_prob3_snd [Fintype β] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (a : α) (c : γ) : ∑ b, prob3 P X Y Z a b c = prob2 P X Z a c := by
  unfold prob3 prob2
  rw [← pr_sum P Y (fun ω => X ω = a ∧ Z ω = c)]
  exact Finset.sum_congr rfl fun b _ => pr_congr P fun ω => by tauto

theorem sum_prob3_thd [Fintype γ] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (a : α) (b : β) : ∑ c, prob3 P X Y Z a b c = prob2 P X Y a b := by
  unfold prob3 prob2
  rw [← pr_sum P Z (fun ω => X ω = a ∧ Y ω = b)]
  exact Finset.sum_congr rfl fun c _ => pr_congr P fun ω => by tauto

theorem sum_prob2_fst [Fintype α] (P : Ω → ℝ) (X : Ω → α) (Z : Ω → γ) (c : γ) :
    ∑ a, prob2 P X Z a c = prob1 P Z c := by
  unfold prob2 prob1
  exact pr_sum P X (fun ω => Z ω = c)

theorem sum_prob2_snd [Fintype β] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (a : α) :
    ∑ b, prob2 P X Y a b = prob1 P X a := by
  unfold prob2 prob1
  rw [← pr_sum P Y (fun ω => X ω = a)]
  exact Finset.sum_congr rfl fun b _ => pr_congr P fun ω => by tauto

theorem sum_prob1 [Fintype α] (P : Ω → ℝ) (X : Ω → α) : ∑ a, prob1 P X a = ∑ ω, P ω := by
  unfold prob1
  rw [← pr_true P (E := fun _ => True) (fun _ => trivial), ← pr_sum P X (fun _ => True)]
  exact Finset.sum_congr rfl fun a _ => pr_congr P fun ω => by simp

theorem prob1_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (a : α) :
    0 ≤ prob1 P X a := pr_nonneg hP _

theorem prob2_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β) (a : α)
    (b : β) : 0 ≤ prob2 P X Y a b := pr_nonneg hP _

theorem prob3_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (a : α) (b : β) (c : γ) : 0 ≤ prob3 P X Y Z a b c := pr_nonneg hP _

theorem prob1_isProbDist [Fintype α] {P : Ω → ℝ} (hP : IsProbDist P) (X : Ω → α) :
    IsProbDist (prob1 P X) :=
  ⟨fun a => prob1_nonneg hP.1 X a, by rw [sum_prob1, hP.2]⟩

/-! ### Factorization criterion -/

/-- If the joint of \`(X, Y, Z)\` factors as \`f(x, z) g(y, z)\`, then \`X ⊥ Y | Z\`. -/
theorem condIndep_of_factorization [Fintype α] [Fintype β] (P : Ω → ℝ) (X : Ω → α)
    (Y : Ω → β) (Z : Ω → γ) (f : α → γ → ℝ) (g : β → γ → ℝ)
    (h : ∀ a b c, prob3 P X Y Z a b c = f a c * g b c) : CondIndep P X Y Z := by
  intro a b c
  have h2 : ∀ a, prob2 P X Z a c = f a c * ∑ b, g b c := fun a => by
    rw [← sum_prob3_snd P X Y Z a c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => h a b c
  have h3 : prob2 P Y Z b c = (∑ a, f a c) * g b c := by
    rw [← sum_prob3_fst P X Y Z b c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => h a b c
  have h1 : prob1 P Z c = (∑ a, f a c) * ∑ b, g b c := by
    rw [← sum_prob2_fst P X Z c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => h2 a
  rw [h a b c, h1, h2 a, h3]
  ring

/-- Pointwise factorization through a bijective coordinate triple. -/
theorem condIndep_of_pointwise [Fintype α] [Fintype β] [DecidableEq Ω] (P : Ω → ℝ)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hinj : ∀ ω ω', X ω = X ω' → Y ω = Y ω' → Z ω = Z ω' → ω = ω')
    (hsurj : ∀ a b c, ∃ ω, X ω = a ∧ Y ω = b ∧ Z ω = c)
    (F : α → γ → ℝ) (G : β → γ → ℝ) (hfac : ∀ ω, P ω = F (X ω) (Z ω) * G (Y ω) (Z ω)) :
    CondIndep P X Y Z := by
  refine condIndep_of_factorization P X Y Z F G fun a b c => ?_
  obtain ⟨ω₀, ha, hb, hc⟩ := hsurj a b c
  have e : prob3 P X Y Z a b c = P ω₀ := by
    unfold prob3
    rw [← pr_singleton P ω₀]
    exact pr_congr P fun ω => ⟨fun h => hinj ω ω₀ (h.1.trans ha.symm) (h.2.1.trans hb.symm)
      (h.2.2.trans hc.symm), fun h => by subst h; exact ⟨ha, hb, hc⟩⟩
  rw [e, hfac, ha, hb, hc]

/-- Marginal independence is conditional independence given a constant. -/
theorem indep_iff_condIndep_unit (P : Ω → ℝ) (hP : ∑ ω, P ω = 1) (X : Ω → α) (Y : Ω → β) :
    Indep P X Y ↔ CondIndep P X Y (fun _ => ()) := by
  have e3 : ∀ a b, prob3 P X Y (fun _ => ()) a b () = prob2 P X Y a b := fun a b => by
    unfold prob3 prob2
    exact pr_congr P fun ω => by simp
  have e2X : ∀ a, prob2 P X (fun _ => ()) a () = prob1 P X a := fun a => by
    unfold prob2 prob1
    exact pr_congr P fun ω => by simp
  have e2Y : ∀ b, prob2 P Y (fun _ => ()) b () = prob1 P Y b := fun b => by
    unfold prob2 prob1
    exact pr_congr P fun ω => by simp
  have e1 : prob1 P (fun _ : Ω => ()) () = 1 := by
    unfold prob1
    rw [pr_true P (fun _ => rfl), hP]
  constructor
  · intro h a b c
    cases c
    rw [e3, e1, e2X, e2Y, mul_one]
    exact h a b
  · intro h a b
    have := h a b ()
    rwa [e3, e1, e2X, e2Y, mul_one] at this

/-! ### Graphoid axioms -/

theorem prob3_swap (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (a : α) (b : β) (c : γ) :
    prob3 P X Y Z a b c = prob3 P Y X Z b a c := by
  unfold prob3
  exact pr_congr P fun ω => by tauto

/-- Graphoid axiom 1: symmetry. -/
theorem condIndep_symm (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    CondIndep P X Y Z ↔ CondIndep P Y X Z := by
  constructor
  · intro h a b c
    rw [prob3_swap, h b a c]
    ring
  · intro h a b c
    rw [prob3_swap, h b a c]
    ring

/-- Graphoid axiom 2a: decomposition (left component). -/
theorem condIndep_decomp_left [Fintype δ] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (W : Ω → δ)
    (Z : Ω → γ) (h : CondIndep P X (fun ω => (Y ω, W ω)) Z) : CondIndep P X Y Z := by
  intro a b c
  have e1 : prob3 P X Y Z a b c = ∑ w, prob3 P X (fun ω => (Y ω, W ω)) Z a (b, w) c := by
    unfold prob3
    rw [← pr_sum P W (fun ω => X ω = a ∧ Y ω = b ∧ Z ω = c)]
    exact Finset.sum_congr rfl fun w _ => pr_congr P fun ω => by
      simp only [Prod.mk.injEq]; tauto
  have e2 : prob2 P Y Z b c = ∑ w, prob2 P (fun ω => (Y ω, W ω)) Z (b, w) c := by
    unfold prob2
    rw [← pr_sum P W (fun ω => Y ω = b ∧ Z ω = c)]
    exact Finset.sum_congr rfl fun w _ => pr_congr P fun ω => by
      simp only [Prod.mk.injEq]; tauto
  rw [e1, e2, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => h a (b, w) c

/-- Graphoid axiom 2b: decomposition (right component). -/
theorem condIndep_decomp_right [Fintype β] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (W : Ω → δ)
    (Z : Ω → γ) (h : CondIndep P X (fun ω => (Y ω, W ω)) Z) : CondIndep P X W Z := by
  intro a w c
  have e1 : prob3 P X W Z a w c = ∑ b, prob3 P X (fun ω => (Y ω, W ω)) Z a (b, w) c := by
    unfold prob3
    rw [← pr_sum P Y (fun ω => X ω = a ∧ W ω = w ∧ Z ω = c)]
    exact Finset.sum_congr rfl fun b _ => pr_congr P fun ω => by
      simp only [Prod.mk.injEq]; tauto
  have e2 : prob2 P W Z w c = ∑ b, prob2 P (fun ω => (Y ω, W ω)) Z (b, w) c := by
    unfold prob2
    rw [← pr_sum P Y (fun ω => W ω = w ∧ Z ω = c)]
    exact Finset.sum_congr rfl fun b _ => pr_congr P fun ω => by
      simp only [Prod.mk.injEq]; tauto
  rw [e1, e2, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => h a (b, w) c

/-- Graphoid axiom 3: weak union (nonnegative \`P\`). -/
theorem condIndep_weak_union [Fintype β] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α)
    (Y : Ω → β) (W : Ω → δ) (Z : Ω → γ) (h : CondIndep P X (fun ω => (Y ω, W ω)) Z) :
    CondIndep P X Y (fun ω => (Z ω, W ω)) := by
  rintro a b ⟨c, w⟩
  have eL : prob3 P X Y (fun ω => (Z ω, W ω)) a b (c, w) =
      prob3 P X (fun ω => (Y ω, W ω)) Z a (b, w) c := by
    unfold prob3
    exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
  have eY : prob2 P Y (fun ω => (Z ω, W ω)) b (c, w) =
      prob2 P (fun ω => (Y ω, W ω)) Z (b, w) c := by
    unfold prob2
    exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
  have eX : prob2 P X (fun ω => (Z ω, W ω)) a (c, w) =
      ∑ b', prob3 P X (fun ω => (Y ω, W ω)) Z a (b', w) c := by
    unfold prob2 prob3
    rw [← pr_sum P Y (fun ω => X ω = a ∧ (Z ω, W ω) = (c, w))]
    exact Finset.sum_congr rfl fun b' _ => pr_congr P fun ω => by
      simp only [Prod.mk.injEq]; tauto
  have eZ : prob1 P (fun ω => (Z ω, W ω)) (c, w) =
      ∑ b', prob2 P (fun ω => (Y ω, W ω)) Z (b', w) c := by
    unfold prob1 prob2
    rw [← pr_sum P Y (fun ω => (Z ω, W ω) = (c, w))]
    exact Finset.sum_congr rfl fun b' _ => pr_congr P fun ω => by
      simp only [Prod.mk.injEq]; tauto
  rw [eL, eY, eX, eZ]
  by_cases hz : prob1 P Z c = 0
  · have hq : prob3 P X (fun ω => (Y ω, W ω)) Z a (b, w) c = 0 := by
      refine le_antisymm ?_ (prob3_nonneg hP _ _ _ _ _ _)
      have := pr_mono hP (E := fun ω => X ω = a ∧ (Y ω, W ω) = (b, w) ∧ Z ω = c)
        (F := fun ω => Z ω = c) (fun ω hω => hω.2.2)
      unfold prob1 at hz
      unfold prob3
      linarith
    have hr : prob2 P (fun ω => (Y ω, W ω)) Z (b, w) c = 0 := by
      refine le_antisymm ?_ (prob2_nonneg hP _ _ _ _)
      have := pr_mono hP (E := fun ω => (Y ω, W ω) = (b, w) ∧ Z ω = c)
        (F := fun ω => Z ω = c) (fun ω hω => hω.2)
      unfold prob1 at hz
      unfold prob2
      linarith
    rw [hq, hr]
    ring
  · apply mul_right_cancel₀ hz
    have hS : (∑ b', prob3 P X (fun ω => (Y ω, W ω)) Z a (b', w) c) * prob1 P Z c =
        prob2 P X Z a c * ∑ b', prob2 P (fun ω => (Y ω, W ω)) Z (b', w) c := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ => h a (b', w) c
    have hq := h a (b, w) c
    linear_combination (∑ b', prob2 P (fun ω => (Y ω, W ω)) Z (b', w) c) * hq -
      prob2 P (fun ω => (Y ω, W ω)) Z (b, w) c * hS

/-- Graphoid axiom 4: contraction (nonnegative \`P\`). -/
theorem condIndep_contraction {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β)
    (W : Ω → δ) (Z : Ω → γ) (h1 : CondIndep P X Y Z)
    (h2 : CondIndep P X W (fun ω => (Z ω, Y ω))) :
    CondIndep P X (fun ω => (Y ω, W ω)) Z := by
  rintro a ⟨b, w⟩ c
  have eq : prob3 P X W (fun ω => (Z ω, Y ω)) a w (c, b) =
      prob3 P X (fun ω => (Y ω, W ω)) Z a (b, w) c := by
    unfold prob3
    exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
  have em : prob1 P (fun ω => (Z ω, Y ω)) (c, b) = prob2 P Y Z b c := by
    unfold prob1 prob2
    exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
  have et : prob2 P X (fun ω => (Z ω, Y ω)) a (c, b) = prob3 P X Y Z a b c := by
    unfold prob2 prob3
    exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
  have er : prob2 P W (fun ω => (Z ω, Y ω)) w (c, b) =
      prob2 P (fun ω => (Y ω, W ω)) Z (b, w) c := by
    unfold prob2
    exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
  have H2 := h2 a w (c, b)
  rw [eq, em, et, er] at H2
  have H1 := h1 a b c
  by_cases hm : prob2 P Y Z b c = 0
  · have hq : prob3 P X (fun ω => (Y ω, W ω)) Z a (b, w) c = 0 := by
      refine le_antisymm ?_ (prob3_nonneg hP _ _ _ _ _ _)
      have := pr_mono hP (E := fun ω => X ω = a ∧ (Y ω, W ω) = (b, w) ∧ Z ω = c)
        (F := fun ω => Y ω = b ∧ Z ω = c) (fun ω hω => by
          obtain ⟨_, h2', h3'⟩ := hω
          simp only [Prod.mk.injEq] at h2'
          exact ⟨h2'.1, h3'⟩)
      unfold prob2 at hm
      unfold prob3
      linarith
    have hr : prob2 P (fun ω => (Y ω, W ω)) Z (b, w) c = 0 := by
      refine le_antisymm ?_ (prob2_nonneg hP _ _ _ _)
      have := pr_mono hP (E := fun ω => (Y ω, W ω) = (b, w) ∧ Z ω = c)
        (F := fun ω => Y ω = b ∧ Z ω = c) (fun ω hω => by
          obtain ⟨h2', h3'⟩ := hω
          simp only [Prod.mk.injEq] at h2'
          exact ⟨h2'.1, h3'⟩)
      unfold prob2 at hm
      unfold prob2
      linarith
    rw [hq, hr]
    ring
  · apply mul_right_cancel₀ hm
    linear_combination prob1 P Z c * H2 + prob2 P (fun ω => (Y ω, W ω)) Z (b, w) c * H1

/-- Graphoid axiom 5: intersection (strictly positive \`(Y, W, Z)\` joint). -/
theorem condIndep_intersection [Fintype β] [Fintype δ] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β)
    (W : Ω → δ) (Z : Ω → γ) (hpos : ∀ y w c, 0 < prob3 P Y W Z y w c)
    (h1 : CondIndep P X Y (fun ω => (Z ω, W ω)))
    (h2 : CondIndep P X W (fun ω => (Z ω, Y ω))) :
    CondIndep P X (fun ω => (Y ω, W ω)) Z := by
  rintro a ⟨b, w⟩ c
  -- relabel both hypotheses in terms of Q, A, B, D, E, r
  have H1 : ∀ w', prob3 P X (fun ω => (Y ω, W ω)) Z a (b, w') c * prob2 P W Z w' c =
      prob3 P X W Z a w' c * prob3 P Y W Z b w' c := by
    intro w'
    have H := h1 a b (c, w')
    have e1 : prob3 P X Y (fun ω => (Z ω, W ω)) a b (c, w') =
        prob3 P X (fun ω => (Y ω, W ω)) Z a (b, w') c := by
      unfold prob3
      exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
    have e2 : prob1 P (fun ω => (Z ω, W ω)) (c, w') = prob2 P W Z w' c := by
      unfold prob1 prob2
      exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
    have e3 : prob2 P X (fun ω => (Z ω, W ω)) a (c, w') = prob3 P X W Z a w' c := by
      unfold prob2 prob3
      exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
    have e4 : prob2 P Y (fun ω => (Z ω, W ω)) b (c, w') = prob3 P Y W Z b w' c := by
      unfold prob2 prob3
      exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
    rwa [e1, e2, e3, e4] at H
  have H2 : ∀ w', prob3 P X (fun ω => (Y ω, W ω)) Z a (b, w') c * prob2 P Y Z b c =
      prob3 P X Y Z a b c * prob3 P Y W Z b w' c := by
    intro w'
    have H := h2 a w' (c, b)
    have e1 : prob3 P X W (fun ω => (Z ω, Y ω)) a w' (c, b) =
        prob3 P X (fun ω => (Y ω, W ω)) Z a (b, w') c := by
      unfold prob3
      exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
    have e2 : prob1 P (fun ω => (Z ω, Y ω)) (c, b) = prob2 P Y Z b c := by
      unfold prob1 prob2
      exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
    have e3 : prob2 P X (fun ω => (Z ω, Y ω)) a (c, b) = prob3 P X Y Z a b c := by
      unfold prob2 prob3
      exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
    have e4 : prob2 P W (fun ω => (Z ω, Y ω)) w' (c, b) = prob3 P Y W Z b w' c := by
      unfold prob2 prob3
      exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
    rwa [e1, e2, e3, e4] at H
  have eG : prob2 P (fun ω => (Y ω, W ω)) Z (b, w) c = prob3 P Y W Z b w c := by
    unfold prob2 prob3
    exact pr_congr P fun ω => by simp only [Prod.mk.injEq]; tauto
  rw [eG]
  have hB : ∀ w', 0 < prob2 P W Z w' c := fun w' => by
    rw [← sum_prob3_fst P Y W Z w' c]
    exact lt_of_lt_of_le (hpos b w' c)
      (Finset.single_le_sum (fun y _ => (hpos y w' c).le) (Finset.mem_univ b))
  have hD : 0 < prob2 P Y Z b c := by
    rw [← sum_prob3_snd P Y W Z b c]
    exact lt_of_lt_of_le (hpos b w c)
      (Finset.single_le_sum (fun w' _ => (hpos b w' c).le) (Finset.mem_univ w))
  have hAD : ∀ w', prob3 P X W Z a w' c * prob2 P Y Z b c =
      prob3 P X Y Z a b c * prob2 P W Z w' c := by
    intro w'
    apply mul_right_cancel₀ (hpos b w' c).ne'
    linear_combination (-(prob2 P Y Z b c)) * H1 w' + prob2 P W Z w' c * H2 w'
  have HS : prob2 P X Z a c * prob2 P Y Z b c = prob3 P X Y Z a b c * prob1 P Z c := by
    rw [← sum_prob3_snd P X W Z a c, ← sum_prob2_fst P W Z c, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w' _ => hAD w'
  apply mul_right_cancel₀ hD.ne'
  linear_combination prob1 P Z c * H2 w - prob3 P Y W Z b w c * HS

/-- Conditional independence is preserved by functions of \`X\`. -/
theorem condIndep_comp_left [Fintype α] {α' : Type*} [DecidableEq α'] (P : Ω → ℝ)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (f : α → α') (h : CondIndep P X Y Z) :
    CondIndep P (fun ω => f (X ω)) Y Z := by
  intro a' b c
  have e3 : prob3 P (fun ω => f (X ω)) Y Z a' b c =
      ∑ a ∈ univ.filter (fun a => f a = a'), prob3 P X Y Z a b c :=
    pr_comp P X f a' (fun ω => Y ω = b ∧ Z ω = c)
  have e2 : prob2 P (fun ω => f (X ω)) Z a' c =
      ∑ a ∈ univ.filter (fun a => f a = a'), prob2 P X Z a c :=
    pr_comp P X f a' (fun ω => Z ω = c)
  rw [e3, e2, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => h a b c

/-- Conditional independence is preserved by functions of \`Y\`. -/
theorem condIndep_comp_right [Fintype β] {β' : Type*} [DecidableEq β'] (P : Ω → ℝ)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (f : β → β') (h : CondIndep P X Y Z) :
    CondIndep P X (fun ω => f (Y ω)) Z :=
  (condIndep_symm P _ _ Z).1 (condIndep_comp_left P Y X Z f ((condIndep_symm P X Y Z).1 h))

/-! ### Conditional mutual information -/

/-- Conditional mutual information \`I(X; Y | Z)\` (natural log). -/
def condMutInfo [Fintype α] [Fintype β] [Fintype γ] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) : ℝ :=
  ∑ a, ∑ b, ∑ c, prob3 P X Y Z a b c *
    Real.log (prob3 P X Y Z a b c * prob1 P Z c / (prob2 P X Z a c * prob2 P Y Z b c))

theorem cmi_term_ge {p u v : ℝ} (hp : 0 < p) (hu : 0 < u) (hv : 0 < v) :
    p - u / v ≤ p * Real.log (p * v / u) := by
  have hx : 0 < u / (p * v) := by positivity
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hp.le
  have hlog : Real.log (p * v / u) = -Real.log (u / (p * v)) := by
    rw [← Real.log_inv, inv_div]
  have e : p * (u / (p * v)) = u / v := by field_simp
  rw [hlog]
  nlinarith [h, e]

theorem cmi_term_gt {p u v : ℝ} (hp : 0 < p) (hu : 0 < u) (hv : 0 < v) (hne : p * v ≠ u) :
    p - u / v < p * Real.log (p * v / u) := by
  have hx : 0 < u / (p * v) := by positivity
  have hx1 : u / (p * v) ≠ 1 := by
    intro h1
    rw [div_eq_one_iff_eq (by positivity)] at h1
    exact hne h1.symm
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hx hx1) hp
  have hlog : Real.log (p * v / u) = -Real.log (u / (p * v)) := by
    rw [← Real.log_inv, inv_div]
  have e : p * (u / (p * v)) = u / v := by field_simp
  rw [hlog]
  nlinarith [h, e]

/-- The lower-bound terms of \`condMutInfo\` sum to zero. -/
theorem cmi_lower_sum_zero [Fintype α] [Fintype β] [Fintype γ] (P : Ω → ℝ) (X : Ω → α)
    (Y : Ω → β) (Z : Ω → γ) :
    ∑ a, ∑ b, ∑ c, (prob3 P X Y Z a b c -
      prob2 P X Z a c * prob2 P Y Z b c / prob1 P Z c) = 0 := by
  have inner : ∀ a c, ∑ b, (prob3 P X Y Z a b c -
      prob2 P X Z a c * prob2 P Y Z b c / prob1 P Z c) =
      prob2 P X Z a c - prob2 P X Z a c * prob1 P Z c / prob1 P Z c := by
    intro a c
    rw [Finset.sum_sub_distrib, sum_prob3_snd, ← Finset.sum_div, ← Finset.mul_sum,
      sum_prob2_fst]
  have outer : ∀ c, ∑ a, (prob2 P X Z a c - prob2 P X Z a c * prob1 P Z c / prob1 P Z c) = 0 := by
    intro c
    rw [Finset.sum_sub_distrib, sum_prob2_fst, ← Finset.sum_div, ← Finset.sum_mul, sum_prob2_fst]
    rcases eq_or_ne (prob1 P Z c) 0 with h0 | h0
    · rw [h0]; simp
    · field_simp; ring
  calc ∑ a, ∑ b, ∑ c, (prob3 P X Y Z a b c - prob2 P X Z a c * prob2 P Y Z b c / prob1 P Z c)
      = ∑ a, ∑ c, ∑ b, (prob3 P X Y Z a b c -
          prob2 P X Z a c * prob2 P Y Z b c / prob1 P Z c) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, (prob3 P X Y Z a b c -
          prob2 P X Z a c * prob2 P Y Z b c / prob1 P Z c) := Finset.sum_comm
    _ = ∑ c, ∑ a, (prob2 P X Z a c - prob2 P X Z a c * prob1 P Z c / prob1 P Z c) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => inner a c
    _ = 0 := Finset.sum_eq_zero fun c _ => outer c

section CMIpos

variable [Fintype α] [Fintype β] [Fintype γ] {P : Ω → ℝ} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}

theorem prob2XZ_pos (hpos : ∀ a b c, 0 < prob3 P X Y Z a b c) (a : α) (b : β) (c : γ) :
    0 < prob2 P X Z a c := by
  rw [← sum_prob3_snd P X Y Z a c]
  exact lt_of_lt_of_le (hpos a b c)
    (Finset.single_le_sum (fun b' _ => (hpos a b' c).le) (Finset.mem_univ b))

theorem prob2YZ_pos (hpos : ∀ a b c, 0 < prob3 P X Y Z a b c) (a : α) (b : β) (c : γ) :
    0 < prob2 P Y Z b c := by
  rw [← sum_prob3_fst P X Y Z b c]
  exact lt_of_lt_of_le (hpos a b c)
    (Finset.single_le_sum (fun a' _ => (hpos a' b c).le) (Finset.mem_univ a))

theorem prob1Z_pos (hpos : ∀ a b c, 0 < prob3 P X Y Z a b c) (a : α) (b : β) (c : γ) :
    0 < prob1 P Z c := by
  rw [← sum_prob2_fst P X Z c]
  exact lt_of_lt_of_le (prob2XZ_pos hpos a b c)
    (Finset.single_le_sum (fun a' _ => (prob2XZ_pos hpos a' b c).le) (Finset.mem_univ a))

/-- Pointwise gap of the CMI summand over its lower bound. -/
def cmiGap (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (a : α) (b : β) (c : γ) : ℝ :=
  prob3 P X Y Z a b c *
    Real.log (prob3 P X Y Z a b c * prob1 P Z c / (prob2 P X Z a c * prob2 P Y Z b c)) -
  (prob3 P X Y Z a b c - prob2 P X Z a c * prob2 P Y Z b c / prob1 P Z c)

theorem cmiGap_nonneg (hpos : ∀ a b c, 0 < prob3 P X Y Z a b c) (a : α) (b : β) (c : γ) :
    0 ≤ cmiGap P X Y Z a b c := by
  unfold cmiGap
  have := cmi_term_ge (hpos a b c)
    (mul_pos (prob2XZ_pos hpos a b c) (prob2YZ_pos hpos a b c)) (prob1Z_pos hpos a b c)
  linarith

theorem cmiGap_pos (hpos : ∀ a b c, 0 < prob3 P X Y Z a b c) (a : α) (b : β) (c : γ)
    (hne : prob3 P X Y Z a b c * prob1 P Z c ≠ prob2 P X Z a c * prob2 P Y Z b c) :
    0 < cmiGap P X Y Z a b c := by
  unfold cmiGap
  have := cmi_term_gt (hpos a b c)
    (mul_pos (prob2XZ_pos hpos a b c) (prob2YZ_pos hpos a b c)) (prob1Z_pos hpos a b c) hne
  linarith

theorem condMutInfo_eq_sum_gap (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutInfo P X Y Z = ∑ a, ∑ b, ∑ c, cmiGap P X Y Z a b c := by
  have h0 := cmi_lower_sum_zero P X Y Z
  unfold condMutInfo cmiGap
  simp only [Finset.sum_sub_distrib]
  simp only [Finset.sum_sub_distrib] at h0
  linarith

/-- \`I(X; Y | Z) ≥ 0\` on strictly positive joints. -/
theorem condMutInfo_nonneg (hpos : ∀ a b c, 0 < prob3 P X Y Z a b c) :
    0 ≤ condMutInfo P X Y Z := by
  rw [condMutInfo_eq_sum_gap]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => cmiGap_nonneg hpos a b c

/-- \`I(X; Y | Z) = 0 ↔ X ⊥ Y | Z\` on strictly positive joints. -/
theorem condMutInfo_eq_zero_iff (hpos : ∀ a b c, 0 < prob3 P X Y Z a b c) :
    condMutInfo P X Y Z = 0 ↔ CondIndep P X Y Z := by
  constructor
  · intro h0 a b c
    rw [condMutInfo_eq_sum_gap] at h0
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => cmiGap_nonneg hpos a b c).1 h0 a (Finset.mem_univ a)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => cmiGap_nonneg hpos a b c).1 ha b (Finset.mem_univ b)
    have hc := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
      cmiGap_nonneg hpos a b c).1 hb c (Finset.mem_univ c)
    by_contra hne
    exact (cmiGap_pos hpos a b c hne).ne' hc
  · intro h
    unfold condMutInfo
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => ?_
    rw [h a b c, div_self (mul_pos (prob2XZ_pos hpos a b c) (prob2YZ_pos hpos a b c)).ne',
      Real.log_one, mul_zero]

end CMIpos

end CI

/-! ## 2. Bayesian networks on topologically ordered DAGs -/

section BayesNet

variable {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- A CPT family on a topologically ordered DAG with parent sets \`pa\`. -/
def IsDAGCPT (pa : Fin n → Finset (Fin n)) (cpt : (i : Fin n) → (Fin n → S) → S → ℝ) : Prop :=
  (∀ i, ∀ j ∈ pa i, j < i) ∧
  (∀ i (x y : Fin n → S), (∀ j ∈ pa i, x j = y j) → ∀ s, cpt i x s = cpt i y s) ∧
  (∀ i x, IsProbDist (cpt i x))

/-- Joint distribution of a Bayesian network. -/
def bnJoint (cpt : (i : Fin n) → (Fin n → S) → S → ℝ) (x : Fin n → S) : ℝ :=
  ∏ i, cpt i x (x i)

theorem cpt_update_eq {pa : Fin n → Finset (Fin n)} {cpt : (i : Fin n) → (Fin n → S) → S → ℝ}
    (h : IsDAGCPT pa cpt) (i K : Fin n) (hiK : i ≤ K) (x : Fin n → S) (s t : S) :
    cpt i (Function.update x K s) t = cpt i x t := by
  refine h.2.1 i _ _ (fun j hj => ?_) t
  have hjK : j ≠ K := ne_of_lt (lt_of_lt_of_le (h.1 i j hj) hiK)
  simp [hjK]

theorem bnJoint_nonneg {pa : Fin n → Finset (Fin n)} {cpt : (i : Fin n) → (Fin n → S) → S → ℝ}
    (h : IsDAGCPT pa cpt) (x : Fin n → S) : 0 ≤ bnJoint cpt x :=
  Finset.prod_nonneg fun i _ => (h.2.2 i x).1 _

theorem bnJoint_prefix_aux {pa : Fin n → Finset (Fin n)}
    {cpt : (i : Fin n) → (Fin n → S) → S → ℝ} (h : IsDAGCPT pa cpt) :
    ∀ d k, k + d = n → ∀ x₀ : Fin n → S,
      ∑ x : Fin n → S, (if ∀ i : Fin n, (i : ℕ) < k → x i = x₀ i then bnJoint cpt x else 0) =
        ∏ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k), cpt i x₀ (x₀ i) := by
  intro d
  induction d with
  | zero =>
    intro k hk x₀
    have hk' : k = n := by omega
    subst hk'
    rw [Finset.sum_eq_single x₀]
    · rw [ite_eq_left (fun i _ => rfl), bnJoint]
      congr 1
      ext i
      simp
    · intro x _ hx
      rw [ite_eq_right]
      intro hall
      exact hx (funext fun i => hall i i.isLt)
    · intro hx
      exact absurd (Finset.mem_univ x₀) hx
  | succ d ih =>
    intro k hk x₀
    have hkn : k < n := by omega
    set K : Fin n := ⟨k, hkn⟩ with hKdef
    have step : ∀ x : Fin n → S,
        (if ∀ i : Fin n, (i : ℕ) < k → x i = x₀ i then bnJoint cpt x else 0) =
        ∑ s : S, (if ∀ i : Fin n, (i : ℕ) < k + 1 → x i = Function.update x₀ K s i
          then bnJoint cpt x else 0) := by
      intro x
      rw [Finset.sum_eq_single (x K)]
      · have hiff : (∀ i : Fin n, (i : ℕ) < k + 1 → x i = Function.update x₀ K (x K) i) ↔
            (∀ i : Fin n, (i : ℕ) < k → x i = x₀ i) := by
          constructor
          · intro hB i hi
            have hne : i ≠ K := fun e => by
              rw [e] at hi
              exact lt_irrefl k hi
            have := hB i (by omega)
            rwa [Function.update_apply, ite_eq_right hne] at this
          · intro hA i hi
            by_cases e : i = K
            · rw [e, Function.update_apply, ite_eq_left rfl]
            · rw [Function.update_apply, ite_eq_right e]
              apply hA
              have : (i : ℕ) ≠ k := fun h' => e (Fin.ext h')
              omega
        exact (if_congr hiff rfl rfl).symm
      · intro s _ hs
        rw [ite_eq_right]
        intro hB
        have := hB K (by simp [K])
        rw [Function.update_apply, ite_eq_left rfl] at this
        exact hs this.symm
      · intro hx
        exact absurd (Finset.mem_univ _) hx
    have hfil : univ.filter (fun i : Fin n => (i : ℕ) < k + 1) =
        insert K (univ.filter fun i : Fin n => (i : ℕ) < k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, K, Fin.ext_iff]
      omega
    have hK : K ∉ univ.filter (fun i : Fin n => (i : ℕ) < k) := by simp [K]
    calc ∑ x : Fin n → S, (if ∀ i : Fin n, (i : ℕ) < k → x i = x₀ i then bnJoint cpt x else 0)
        = ∑ x : Fin n → S, ∑ s : S, (if ∀ i : Fin n, (i : ℕ) < k + 1 →
            x i = Function.update x₀ K s i then bnJoint cpt x else 0) :=
          Finset.sum_congr rfl fun x _ => step x
      _ = ∑ s : S, ∑ x : Fin n → S, (if ∀ i : Fin n, (i : ℕ) < k + 1 →
            x i = Function.update x₀ K s i then bnJoint cpt x else 0) := Finset.sum_comm
      _ = ∑ s : S, ∏ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k + 1),
            cpt i (Function.update x₀ K s) (Function.update x₀ K s i) :=
          Finset.sum_congr rfl fun s _ => ih (k + 1) (by omega) _
      _ = ∑ s : S, cpt K x₀ s * ∏ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k),
            cpt i x₀ (x₀ i) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hfil, Finset.prod_insert hK, Function.update_apply, ite_eq_left rfl,
            cpt_update_eq h K K le_rfl]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hik : i < K := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Fin.lt_def.2 hi
          rw [Function.update_apply, ite_eq_right hik.ne, cpt_update_eq h i K hik.le]
      _ = ∏ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k), cpt i x₀ (x₀ i) := by
          rw [← Finset.sum_mul, (h.2.2 K x₀).2, one_mul]

/-- Exact prefix marginalization: summing out every coordinate \`i ≥ k\` leaves the product of
the first \`k\` CPTs. -/
theorem bnJoint_prefix_marginal {pa : Fin n → Finset (Fin n)}
    {cpt : (i : Fin n) → (Fin n → S) → S → ℝ} (h : IsDAGCPT pa cpt) (k : ℕ) (hk : k ≤ n)
    (x₀ : Fin n → S) :
    ∑ x : Fin n → S, (if ∀ i : Fin n, (i : ℕ) < k → x i = x₀ i then bnJoint cpt x else 0) =
      ∏ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k), cpt i x₀ (x₀ i) :=
  bnJoint_prefix_aux h (n - k) k (by omega) x₀

/-- Exact normalization of a Bayesian network joint. -/
theorem bnJoint_isProbDist [Nonempty S] {pa : Fin n → Finset (Fin n)}
    {cpt : (i : Fin n) → (Fin n → S) → S → ℝ} (h : IsDAGCPT pa cpt) :
    IsProbDist (bnJoint cpt) := by
  refine ⟨bnJoint_nonneg h, ?_⟩
  have := bnJoint_prefix_marginal h 0 (Nat.zero_le n) (fun _ => Classical.arbitrary S)
  simpa using this

end BayesNet

/-! ## 3. Three-node canonical structures -/

section ThreeNode

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem prob3_point_fst_thd_snd (P : α × β × γ → ℝ) (x : α) (y : β) (z : γ) :
    prob3 P Prod.fst (fun ω => ω.2.2) (fun ω => ω.2.1) x z y = P (x, y, z) := by
  unfold prob3
  rw [← pr_singleton P (x, y, z)]
  exact pr_congr P fun ω => by
    obtain ⟨a, b, c⟩ := ω
    simp only [Prod.mk.injEq]
    tauto

theorem prob3_point (P : α × β × γ → ℝ) (x : α) (y : β) (z : γ) :
    prob3 P Prod.fst (fun ω => ω.2.1) (fun ω => ω.2.2) x y z = P (x, y, z) := by
  unfold prob3
  rw [← pr_singleton P (x, y, z)]
  exact pr_congr P fun ω => by
    obtain ⟨a, b, c⟩ := ω
    simp only [Prod.mk.injEq]

theorem prob2_fst_snd_eq (P : α × β × γ → ℝ) (x : α) (y : β) :
    prob2 P Prod.fst (fun ω => ω.2.1) x y = ∑ z, P (x, y, z) := by
  rw [← sum_prob3_thd P Prod.fst (fun ω => ω.2.1) (fun ω => ω.2.2)]
  exact Finset.sum_congr rfl fun z _ => prob3_point P x y z

theorem prob2_fst_thd_eq (P : α × β × γ → ℝ) (x : α) (z : γ) :
    prob2 P Prod.fst (fun ω => ω.2.2) x z = ∑ y, P (x, y, z) := by
  rw [← sum_prob3_snd P Prod.fst (fun ω => ω.2.1) (fun ω => ω.2.2)]
  exact Finset.sum_congr rfl fun y _ => prob3_point P x y z

theorem prob2_snd_thd_eq (P : α × β × γ → ℝ) (y : β) (z : γ) :
    prob2 P (fun ω => ω.2.1) (fun ω => ω.2.2) y z = ∑ x, P (x, y, z) := by
  rw [← sum_prob3_fst P Prod.fst (fun ω => ω.2.1) (fun ω => ω.2.2)]
  exact Finset.sum_congr rfl fun x _ => prob3_point P x y z

theorem prob1_fst_eq (P : α × β × γ → ℝ) (x : α) :
    prob1 P Prod.fst x = ∑ y, ∑ z, P (x, y, z) := by
  rw [← sum_prob2_snd P Prod.fst (fun ω => ω.2.1)]
  exact Finset.sum_congr rfl fun y _ => prob2_fst_snd_eq P x y

theorem prob1_snd_eq (P : α × β × γ → ℝ) (y : β) :
    prob1 P (fun ω => ω.2.1) y = ∑ x, ∑ z, P (x, y, z) := by
  rw [← sum_prob2_fst P Prod.fst (fun ω => ω.2.1)]
  exact Finset.sum_congr rfl fun x _ => prob2_fst_snd_eq P x y

theorem prob1_thd_eq (P : α × β × γ → ℝ) (z : γ) :
    prob1 P (fun ω => ω.2.2) z = ∑ x, ∑ y, P (x, y, z) := by
  rw [← sum_prob2_fst P Prod.fst (fun ω => ω.2.2)]
  exact Finset.sum_congr rfl fun x _ => prob2_fst_thd_eq P x z

/-- Chain \`X → Y → Z\`: \`X ⊥ Z | Y\`. -/
theorem chain3_condIndep (p : α → ℝ) (q : α → β → ℝ) (r : β → γ → ℝ) :
    CondIndep (fun ω : α × β × γ => p ω.1 * q ω.1 ω.2.1 * r ω.2.1 ω.2.2)
      Prod.fst (fun ω => ω.2.2) (fun ω => ω.2.1) :=
  condIndep_of_factorization _ _ _ _ (fun x y => p x * q x y) (fun z y => r y z)
    fun x z y => by rw [prob3_point_fst_thd_snd]

/-- Fork \`X ← Y → Z\`: \`X ⊥ Z | Y\`. -/
theorem fork3_condIndep (p : β → ℝ) (q : β → α → ℝ) (r : β → γ → ℝ) :
    CondIndep (fun ω : α × β × γ => p ω.2.1 * q ω.2.1 ω.1 * r ω.2.1 ω.2.2)
      Prod.fst (fun ω => ω.2.2) (fun ω => ω.2.1) :=
  condIndep_of_factorization _ _ _ _ (fun x y => p y * q y x) (fun z y => r y z)
    fun x z y => by rw [prob3_point_fst_thd_snd]

/-- Collider \`X → Z ← Y\`: \`X\` and \`Y\` are marginally independent. -/
theorem collider3_uncond_indep (p : α → ℝ) (q : β → ℝ) (r : α → β → γ → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1) (hr : ∀ x y, ∑ z, r x y z = 1) :
    Indep (fun ω : α × β × γ => p ω.1 * q ω.2.1 * r ω.1 ω.2.1 ω.2.2)
      Prod.fst (fun ω => ω.2.1) := by
  intro x y
  have h2 : ∀ x y, prob2 (fun ω : α × β × γ => p ω.1 * q ω.2.1 * r ω.1 ω.2.1 ω.2.2)
      Prod.fst (fun ω => ω.2.1) x y = p x * q y := fun x y => by
    rw [prob2_fst_snd_eq]
    show ∑ z, p x * q y * r x y z = p x * q y
    rw [← Finset.mul_sum, hr, mul_one]
  rw [h2, ← sum_prob2_snd _ Prod.fst (fun ω : α × β × γ => ω.2.1) x,
    ← sum_prob2_fst _ Prod.fst (fun ω : α × β × γ => ω.2.1) y]
  simp only [h2]
  rw [← Finset.mul_sum, ← Finset.sum_mul, hp, hq]
  ring

end ThreeNode

/-- The XOR collider: two fair coins and their XOR. -/
def xorP (ω : Bool × Bool × Bool) : ℝ :=
  1 / 2 * (1 / 2) * (if ω.2.2 = xor ω.1 ω.2.1 then 1 else 0)

theorem xor_collider_indep : Indep xorP Prod.fst (fun ω => ω.2.1) :=
  collider3_uncond_indep (fun _ => 1 / 2) (fun _ => 1 / 2)
    (fun x y z => if z = xor x y then 1 else 0) (by simp) (by simp)
    (fun x y => by cases x <;> cases y <;> simp)

theorem xor_collider_cond_dep : ¬ CondIndep xorP Prod.fst (fun ω => ω.2.1) (fun ω => ω.2.2) := by
  intro h
  have H := h true true false
  rw [prob3_point, prob1_thd_eq, prob2_fst_thd_eq, prob2_snd_thd_eq] at H
  simp [xorP] at H

/-- XOR collider: marginally independent and conditionally dependent. -/
theorem xor_collider_indep_and_cond_dep :
    Indep xorP Prod.fst (fun ω => ω.2.1) ∧
      ¬ CondIndep xorP Prod.fst (fun ω => ω.2.1) (fun ω => ω.2.2) :=
  ⟨xor_collider_indep, xor_collider_cond_dep⟩

/-! ## 4. Gibbs distributions / Markov random fields -/

section MRF

variable {n m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- Restriction of a configuration to a set of nodes. -/
def restrict (A : Finset (Fin n)) (x : Fin n → S) : A → S := fun i => x i

/-- Unnormalized MRF weight. -/
def mrfWeight (ψ : Fin m → (Fin n → S) → ℝ) (x : Fin n → S) : ℝ := ∏ c, ψ c x

/-- Partition function. -/
def mrfZ (ψ : Fin m → (Fin n → S) → ℝ) : ℝ := ∑ x : Fin n → S, mrfWeight ψ x

/-- Gibbs distribution. -/
def gibbsProb (ψ : Fin m → (Fin n → S) → ℝ) (x : Fin n → S) : ℝ := mrfWeight ψ x / mrfZ ψ

/-- Each factor depends only on its scope. -/
def DependsOnScope (scope : Fin m → Finset (Fin n)) (ψ : Fin m → (Fin n → S) → ℝ) : Prop :=
  ∀ c (x y : Fin n → S), (∀ i ∈ scope c, x i = y i) → ψ c x = ψ c y

theorem mrfZ_pos [Nonempty S] {ψ : Fin m → (Fin n → S) → ℝ} (hψ : ∀ c x, 0 < ψ c x) :
    0 < mrfZ ψ :=
  Finset.sum_pos (fun x _ => Finset.prod_pos fun c _ => hψ c x) Finset.univ_nonempty

theorem gibbsProb_isPosProbDist [Nonempty S] {ψ : Fin m → (Fin n → S) → ℝ}
    (hψ : ∀ c x, 0 < ψ c x) : IsPosProbDist (gibbsProb ψ) := by
  refine ⟨fun x => div_pos (Finset.prod_pos fun c _ => hψ c x) (mrfZ_pos hψ), ?_⟩
  unfold gibbsProb
  rw [← Finset.sum_div]
  exact div_self (mrfZ_pos hψ).ne'

/-- Exact global Markov property: if no factor touches both \`A\` and \`B\`, then
\`x_A ⊥ x_B | x_C\` for a partition \`A, B, C\` of the nodes. -/
theorem gibbs_global_markov (scope : Fin m → Finset (Fin n)) (ψ : Fin m → (Fin n → S) → ℝ)
    (hψ : DependsOnScope scope ψ) (A B C : Finset (Fin n)) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hcov : ∀ i, i ∈ A ∨ i ∈ B ∨ i ∈ C)
    (hsep : ∀ c, Disjoint (scope c) A ∨ Disjoint (scope c) B) :
    CondIndep (gibbsProb ψ) (restrict A) (restrict B) (restrict C) := by
  classical
  let T := univ.filter (fun c : Fin m => Disjoint (scope c) B)
  let U := univ.filter (fun c : Fin m => ¬ Disjoint (scope c) B)
  let F : (A → S) → (C → S) → ℝ := fun a c =>
    if hx : ∃ x : Fin n → S, restrict A x = a ∧ restrict C x = c
    then (∏ k ∈ T, ψ k hx.choose) / mrfZ ψ else 0
  let G : (B → S) → (C → S) → ℝ := fun b c =>
    if hx : ∃ x : Fin n → S, restrict B x = b ∧ restrict C x = c
    then ∏ k ∈ U, ψ k hx.choose else 0
  refine condIndep_of_pointwise _ _ _ _ ?_ ?_ F G ?_
  · intro x y hA hB hC
    funext i
    rcases hcov i with hi | hi | hi
    · exact congrFun hA ⟨i, hi⟩
    · exact congrFun hB ⟨i, hi⟩
    · exact congrFun hC ⟨i, hi⟩
  · intro a b c
    refine ⟨fun i => if hA : i ∈ A then a ⟨i, hA⟩ else if hB : i ∈ B then b ⟨i, hB⟩ else
      c ⟨i, by rcases hcov i with h | h | h <;> first | exact h | exact absurd h ‹_›⟩, ?_, ?_, ?_⟩
    · funext ⟨i, hi⟩
      simp [restrict, hi]
    · funext ⟨i, hi⟩
      have hiA : i ∉ A := Finset.disjoint_right.1 hAB hi
      simp [restrict, hi, hiA]
    · funext ⟨i, hi⟩
      have hiA : i ∉ A := Finset.disjoint_right.1 hAC hi
      have hiB : i ∉ B := Finset.disjoint_right.1 hBC hi
      simp [restrict, hiA, hiB]
  · intro x
    have hF : F (restrict A x) (restrict C x) = (∏ k ∈ T, ψ k x) / mrfZ ψ := by
      have hx : ∃ x' : Fin n → S, restrict A x' = restrict A x ∧ restrict C x' = restrict C x :=
        ⟨x, rfl, rfl⟩
      simp only [F, dite_eq_left hx]
      congr 1
      refine Finset.prod_congr rfl fun k hk => hψ k _ _ fun i hi => ?_
      have hkB : Disjoint (scope k) B := (Finset.mem_filter.1 hk).2
      obtain ⟨hA', hC'⟩ := hx.choose_spec
      rcases hcov i with h | h | h
      · exact congrFun hA' ⟨i, h⟩
      · exact absurd h (Finset.disjoint_left.1 hkB hi)
      · exact congrFun hC' ⟨i, h⟩
    have hG : G (restrict B x) (restrict C x) = ∏ k ∈ U, ψ k x := by
      have hx : ∃ x' : Fin n → S, restrict B x' = restrict B x ∧ restrict C x' = restrict C x :=
        ⟨x, rfl, rfl⟩
      simp only [G, dite_eq_left hx]
      refine Finset.prod_congr rfl fun k hk => hψ k _ _ fun i hi => ?_
      have hkB : ¬ Disjoint (scope k) B := (Finset.mem_filter.1 hk).2
      have hkA : Disjoint (scope k) A := (hsep k).resolve_right hkB
      obtain ⟨hB', hC'⟩ := hx.choose_spec
      rcases hcov i with h | h | h
      · exact absurd h (Finset.disjoint_left.1 hkA hi)
      · exact congrFun hB' ⟨i, h⟩
      · exact congrFun hC' ⟨i, h⟩
    rw [hF, hG]
    unfold gibbsProb mrfWeight
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun c : Fin m => Disjoint (scope c) B)]
    ring

/-- Markov blanket of a node: all nodes sharing a factor with it. -/
def markovBlanket (scope : Fin m → Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (univ.filter fun c => v ∈ scope c).biUnion scope \ {v}

/-- Nodes outside \`v\` and its Markov blanket. -/
def nonBlanket (scope : Fin m → Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ \ insert v (markovBlanket scope v)

/-- Exact local Markov property: a node is independent of the rest given its blanket. -/
theorem gibbs_local_markov (scope : Fin m → Finset (Fin n)) (ψ : Fin m → (Fin n → S) → ℝ)
    (hψ : DependsOnScope scope ψ) (v : Fin n) :
    CondIndep (gibbsProb ψ) (fun x => x v) (restrict (nonBlanket scope v))
      (restrict (markovBlanket scope v)) := by
  have hg := gibbs_global_markov scope ψ hψ {v} (nonBlanket scope v) (markovBlanket scope v)
    (by simp [nonBlanket]) (by simp [markovBlanket])
    (Finset.disjoint_left.2 fun i hi hi' => by
      simp only [nonBlanket, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        not_or] at hi
      exact hi.2 hi')
    (fun i => by
      by_cases hv : i = v
      · left; simp [hv]
      · by_cases hb : i ∈ markovBlanket scope v
        · right; right; exact hb
        · right; left
          simp [nonBlanket, hv, hb])
    (fun c => by
      by_cases hv : v ∈ scope c
      · right
        refine Finset.disjoint_left.2 fun i hi hi' => ?_
        simp only [nonBlanket, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          not_or] at hi'
        apply hi'.2
        simp only [markovBlanket, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨⟨c, hv, hi⟩, hi'.1⟩
      · left
        exact Finset.disjoint_singleton_right.2 hv)
  exact condIndep_comp_left _ _ _ _
    (fun r : ({v} : Finset (Fin n)) → S => r ⟨v, Finset.mem_singleton_self v⟩) hg

end MRF

/-! ## 5. Exact chain belief propagation (forward-backward) -/

section ChainBP

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Unnormalized chain weight. -/
def chainWeight {n : ℕ} (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ)
    (x : Fin (n + 1) → S) : ℝ :=
  (∏ i : Fin (n + 1), φ i (x i)) * ∏ i : Fin n, ψ i (x i.castSucc) (x i.succ)

/-- Node potential indexed by a natural number (zero out of range). -/
def phiN {n : ℕ} (φ : Fin (n + 1) → S → ℝ) (t : ℕ) (s : S) : ℝ :=
  if h : t < n + 1 then φ ⟨t, h⟩ s else 0

/-- Edge potential indexed by a natural number (zero out of range). -/
def psiN {n : ℕ} (ψ : Fin n → S → S → ℝ) (t : ℕ) (s s' : S) : ℝ :=
  if h : t < n then ψ ⟨t, h⟩ s s' else 0

/-- Forward recursion. -/
def fwdAux {n : ℕ} (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) : ℕ → S → ℝ
  | 0, s => phiN φ 0 s
  | t + 1, s' => phiN φ (t + 1) s' * ∑ s, fwdAux φ ψ t s * psiN ψ t s s'

/-- Backward recursion, indexed by the number of remaining steps. -/
def bwdAux {n : ℕ} (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) : ℕ → S → ℝ
  | 0, _ => 1
  | r + 1, s => ∑ s', psiN ψ (n - (r + 1)) s s' * phiN φ (n - r) s' * bwdAux φ ψ r s'

/-- Forward messages. -/
def fwdMsg {n : ℕ} (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) (t : Fin (n + 1))
    (s : S) : ℝ := fwdAux φ ψ t s

/-- Backward messages. -/
def bwdMsg {n : ℕ} (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) (t : Fin (n + 1))
    (s : S) : ℝ := bwdAux φ ψ (n - t) s

variable {n : ℕ}

theorem fwdMsg_zero (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) (s : S) :
    fwdMsg φ ψ 0 s = φ 0 s := by
  unfold fwdMsg
  rw [Fin.val_zero, fwdAux, phiN, dite_eq_left (Nat.succ_pos n)]
  rfl

theorem fwdMsg_succ (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) (t : Fin n) (s' : S) :
    fwdMsg φ ψ t.succ s' = φ t.succ s' * ∑ s, fwdMsg φ ψ t.castSucc s * ψ t s s' := by
  unfold fwdMsg
  rw [Fin.val_succ, fwdAux, phiN, dite_eq_left (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [psiN, dite_eq_left t.isLt]
  rfl

theorem bwdMsg_last (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) (s : S) :
    bwdMsg φ ψ (Fin.last n) s = 1 := by
  unfold bwdMsg
  rw [Fin.val_last, Nat.sub_self, bwdAux]

theorem bwdMsg_castSucc (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) (t : Fin n) (s : S) :
    bwdMsg φ ψ t.castSucc s = ∑ s', ψ t s s' * φ t.succ s' * bwdMsg φ ψ t.succ s' := by
  unfold bwdMsg
  have ht := t.isLt
  have e0 : n - (t.castSucc : ℕ) = (n - ((t : ℕ) + 1)) + 1 := by
    rw [Fin.val_castSucc]; omega
  have e1 : n - (n - ((t : ℕ) + 1) + 1) = t := by omega
  have e2 : n - (n - ((t : ℕ) + 1)) = (t : ℕ) + 1 := by omega
  rw [e0, bwdAux, e1, e2]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [psiN, dite_eq_left ht, phiN, dite_eq_left (by omega), Fin.val_succ]
  rfl

/-- Forward messages of the chain truncated to its first \`n + 1\` nodes. -/
theorem fwdAux_restrict (φ : Fin (n + 2) → S → ℝ) (ψ : Fin (n + 1) → S → S → ℝ) :
    ∀ t, t ≤ n → fwdAux (fun i => φ i.castSucc) (fun i => ψ i.castSucc) t =
      fwdAux φ ψ t := by
  intro t
  induction t with
  | zero =>
    intro _
    funext s
    simp only [fwdAux, phiN, dite_eq_left (Nat.succ_pos n), dite_eq_left (Nat.succ_pos (n + 1))]
    rfl
  | succ t ih =>
    intro ht
    funext s'
    simp only [fwdAux]
    rw [ih (by omega)]
    have h1 : phiN (fun i : Fin (n + 1) => φ i.castSucc) (t + 1) s' = phiN φ (t + 1) s' := by
      unfold phiN
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      rfl
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 : psiN (fun i : Fin n => ψ i.castSucc) t s s' = psiN ψ t s s' := by
      unfold psiN
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      rfl
    rw [h2]

theorem chainWeight_snoc (φ : Fin (n + 2) → S → ℝ) (ψ : Fin (n + 1) → S → S → ℝ)
    (x : Fin (n + 1) → S) (s : S) :
    chainWeight φ ψ (Fin.snoc x s) =
      chainWeight (fun i => φ i.castSucc) (fun i => ψ i.castSucc) x *
        (ψ (Fin.last n) (x (Fin.last n)) s * φ (Fin.last (n + 1)) s) := by
  have e : ∀ i : Fin n, (Fin.snoc x s : Fin (n + 2) → S) i.castSucc.succ = x i.succ := by
    intro i
    have : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
    rw [this, Fin.snoc_castSucc]
  simp only [chainWeight, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last, e]
  ring

theorem sum_fun_snoc {n : ℕ} (f : (Fin (n + 1) → S) → ℝ) :
    ∑ x : Fin (n + 1) → S, f x = ∑ s : S, ∑ x : Fin n → S, f (Fin.snoc x s) := by
  rw [← (Fin.snocEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Forward messages compute the sum over all configurations with a final-node test function. -/
theorem chain_fwd_sum : ∀ (n : ℕ) (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ)
    (h : S → ℝ), ∑ x : Fin (n + 1) → S, chainWeight φ ψ x * h (x (Fin.last n)) =
      ∑ s, fwdMsg φ ψ (Fin.last n) s * h s := by
  intro n
  induction n with
  | zero =>
    intro φ ψ h
    rw [sum_fun_snoc]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_unique]
    unfold chainWeight fwdMsg
    simp [fwdAux, phiN]
    rfl
  | succ n ih =>
    intro φ ψ h
    rw [sum_fun_snoc]
    simp only [chainWeight_snoc, Fin.snoc_last]
    have key : ∀ s, ∑ x : Fin (n + 1) → S,
        chainWeight (fun i => φ i.castSucc) (fun i => ψ i.castSucc) x *
          (ψ (Fin.last n) (x (Fin.last n)) s * φ (Fin.last (n + 1)) s) * h s =
        fwdMsg φ ψ (Fin.last (n + 1)) s * h s := by
      intro s
      have := ih (fun i => φ i.castSucc) (fun i => ψ i.castSucc)
        (fun s0 => ψ (Fin.last n) s0 s * φ (Fin.last (n + 1)) s * h s)
      simp only [← mul_assoc] at this ⊢
      rw [this]
      rw [← Fin.succ_last, fwdMsg_succ, Fin.succ_last]
      unfold fwdMsg
      rw [Fin.val_last, Fin.val_castSucc, Fin.val_last,
        fwdAux_restrict φ ψ n le_rfl, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s0 _ => ?_
      ring
    exact Finset.sum_congr rfl fun s _ => key s

/-- Exact partition function via forward messages. -/
theorem chain_bp_partition (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) :
    ∑ x : Fin (n + 1) → S, chainWeight φ ψ x = ∑ s, fwdMsg φ ψ (Fin.last n) s := by
  have := chain_fwd_sum n φ ψ (fun _ => 1)
  simpa using this

theorem fwd_bwd_step (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) (t : ℕ) (ht : t < n) :
    ∑ s, fwdAux φ ψ t s * bwdAux φ ψ (n - t) s =
      ∑ s, fwdAux φ ψ (t + 1) s * bwdAux φ ψ (n - (t + 1)) s := by
  have e0 : n - t = (n - (t + 1)) + 1 := by omega
  have e1 : n - (n - (t + 1) + 1) = t := by omega
  have e2 : n - (n - (t + 1)) = t + 1 := by omega
  rw [e0]
  simp only [bwdAux, e1, e2, fwdAux, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => ?_
  ring

theorem fwd_bwd_const_aux (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) :
    ∀ d t, t + d = n → ∑ s, fwdAux φ ψ t s * bwdAux φ ψ (n - t) s =
      ∑ x : Fin (n + 1) → S, chainWeight φ ψ x := by
  intro d
  induction d with
  | zero =>
    intro t ht
    have : t = n := by omega
    subst this
    rw [chain_bp_partition, Nat.sub_self]
    simp only [bwdAux, mul_one]
    rfl
  | succ d ih =>
    intro t ht
    rw [fwd_bwd_step φ ψ t (by omega)]
    exact ih (t + 1) (by omega)

/-- The partition function can be read off at any node. -/
theorem chain_bp_partition_at_any_node (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ)
    (t : Fin (n + 1)) :
    ∑ s, fwdMsg φ ψ t s * bwdMsg φ ψ t s = ∑ x : Fin (n + 1) → S, chainWeight φ ψ x :=
  fwd_bwd_const_aux φ ψ (n - t) t (by omega)

/-- Node potentials with node \`t\` clamped to state \`s\`. -/
def clampPhi (φ : Fin (n + 1) → S → ℝ) (t : Fin (n + 1)) (s : S) : Fin (n + 1) → S → ℝ :=
  fun i u => if i = t ∧ u ≠ s then 0 else φ i u

theorem chainWeight_clamp (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) (t : Fin (n + 1))
    (s : S) (x : Fin (n + 1) → S) :
    chainWeight (clampPhi φ t s) ψ x = if x t = s then chainWeight φ ψ x else 0 := by
  unfold chainWeight
  by_cases hx : x t = s
  · rw [ite_eq_left hx]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold clampPhi
    rw [ite_eq_right]
    rintro ⟨rfl, h⟩
    exact h hx
  · rw [ite_eq_right hx]
    rw [Finset.prod_eq_zero (Finset.mem_univ t), zero_mul]
    unfold clampPhi
    rw [ite_eq_left ⟨rfl, hx⟩]

theorem phiN_clamp_ne (φ : Fin (n + 1) → S → ℝ) (t : Fin (n + 1)) (s : S) (u : ℕ)
    (hu : u ≠ t) (v : S) : phiN (clampPhi φ t s) u v = phiN φ u v := by
  unfold phiN
  split_ifs with h
  · unfold clampPhi
    rw [ite_eq_right]
    rintro ⟨e, _⟩
    exact hu (congrArg Fin.val e)
  · rfl

theorem fwdAux_clamp_lt (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) (t : Fin (n + 1))
    (s : S) : ∀ u, u < (t : ℕ) → fwdAux (clampPhi φ t s) ψ u = fwdAux φ ψ u := by
  intro u
  induction u with
  | zero =>
    intro hu
    funext v
    simp only [fwdAux]
    exact phiN_clamp_ne φ t s 0 (by omega) v
  | succ u ih =>
    intro hu
    funext v
    simp only [fwdAux]
    rw [ih (by omega), phiN_clamp_ne φ t s (u + 1) (by omega) v]

theorem fwdAux_clamp_eq (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) (t : Fin (n + 1))
    (s : S) (v : S) :
    fwdAux (clampPhi φ t s) ψ t v = if v = s then fwdAux φ ψ t v else 0 := by
  have hphi : phiN (clampPhi φ t s) t v = if v = s then phiN φ t v else 0 := by
    unfold phiN
    rw [dite_eq_left t.isLt, dite_eq_left t.isLt]
    unfold clampPhi
    by_cases hv : v = s
    · rw [ite_eq_left hv, ite_eq_right]
      rintro ⟨_, h⟩
      exact h hv
    · rw [ite_eq_right hv, ite_eq_left ⟨Fin.ext rfl, hv⟩]
  obtain ⟨tv, htv⟩ := t
  cases tv with
  | zero =>
    simp only [fwdAux]
    exact hphi
  | succ k =>
    simp only [fwdAux]
    rw [fwdAux_clamp_lt φ ψ ⟨k + 1, htv⟩ s k (by simp)]
    simp only at hphi
    rw [hphi]
    split_ifs <;> simp

theorem bwdAux_clamp (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) (t : Fin (n + 1))
    (s : S) : ∀ r, (t : ℕ) + r ≤ n → bwdAux (clampPhi φ t s) ψ r = bwdAux φ ψ r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    funext v
    simp only [bwdAux]
    rw [ih (by omega)]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [phiN_clamp_ne φ t s (n - r) (by omega) v']

/-- Exact forward-backward node marginal. -/
theorem chain_bp_marginal (φ : Fin (n + 1) → S → ℝ) (ψ : Fin n → S → S → ℝ) (t : Fin (n + 1))
    (s : S) :
    ∑ x : Fin (n + 1) → S, (if x t = s then chainWeight φ ψ x else 0) =
      fwdMsg φ ψ t s * bwdMsg φ ψ t s := by
  rw [← Finset.sum_congr rfl fun x _ => chainWeight_clamp φ ψ t s x,
    ← chain_bp_partition_at_any_node (clampPhi φ t s) ψ t]
  unfold fwdMsg bwdMsg
  rw [bwdAux_clamp φ ψ t s (n - t) (by omega)]
  simp only [fwdAux_clamp_eq, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

end ChainBP

/-! ## 6. Concrete examples -/

section Examples

/-- Three independent fair bits. -/
def unifP (_ : Bool × Bool × Bool) : ℝ := 1 / 8

theorem unifP_pos (a b c : Bool) :
    0 < prob3 unifP Prod.fst (fun ω => ω.2.1) (fun ω => ω.2.2) a b c := by
  rw [prob3_point]
  unfold unifP
  norm_num

theorem unifP_condIndep : CondIndep unifP Prod.fst (fun ω => ω.2.1) (fun ω => ω.2.2) := by
  intro a b c
  rw [prob3_point, prob1_thd_eq, prob2_fst_thd_eq, prob2_snd_thd_eq]
  simp only [unifP, Fintype.sum_bool]
  norm_num

theorem ex_unif_cmi_zero : condMutInfo unifP Prod.fst (fun ω => ω.2.1) (fun ω => ω.2.2) = 0 :=
  (condMutInfo_eq_zero_iff unifP_pos).2 unifP_condIndep

/-- Node potentials of the 3-node binary chain example. -/
def exPhi : Fin 3 → Bool → ℝ := fun _ b => if b then 2 else 1

/-- Edge potentials of the 3-node binary chain example (agreement bonus 3). -/
def exPsi : Fin 2 → Bool → Bool → ℝ := fun _ b b' => if b = b' then 3 else 1

theorem ex_fwd0 (s : Bool) : fwdAux exPhi exPsi 0 s = if s then 2 else 1 := by
  cases s <;> simp [fwdAux, phiN, exPhi]

theorem ex_fwd1 (s : Bool) : fwdAux exPhi exPsi 1 s = if s then 14 else 5 := by
  cases s <;> simp [fwdAux, phiN, psiN, exPhi, exPsi] <;> norm_num

theorem ex_fwd2 (s : Bool) : fwdAux exPhi exPsi 2 s = if s then 94 else 29 := by
  cases s <;> simp [fwdAux, phiN, psiN, exPhi, exPsi] <;> norm_num

theorem ex_bwd1 (s : Bool) : bwdAux exPhi exPsi 1 s = if s then 7 else 5 := by
  cases s <;> simp [bwdAux, phiN, psiN, exPhi, exPsi] <;> norm_num

/-- Partition function of the example chain: 29 + 94 = 123. -/
theorem ex_chain_partition : ∑ x : Fin 3 → Bool, chainWeight exPhi exPsi x = 123 := by
  rw [chain_bp_partition]
  simp only [fwdMsg, Fin.val_last, ex_fwd2, Fintype.sum_bool]
  norm_num

/-- Brute-force evaluation of the same partition function (no messages). -/
theorem ex_chain_partition_bruteforce :
    ∑ x : Fin 3 → Bool, chainWeight exPhi exPsi x = 123 := by
  simp only [sum_fun_snoc, Fintype.sum_unique, Fintype.sum_bool]
  simp [chainWeight, Fin.prod_univ_succ, Fin.snoc, exPhi, exPsi]
  norm_num

/-- Middle-node marginal via forward-backward: 14 * 7 = 98. -/
theorem ex_chain_marginal_true :
    ∑ x : Fin 3 → Bool, (if x 1 = true then chainWeight exPhi exPsi x else 0) = 98 := by
  rw [chain_bp_marginal]
  show fwdAux exPhi exPsi 1 true * bwdAux exPhi exPsi 1 true = 98
  rw [ex_fwd1, ex_bwd1]
  norm_num

/-- Middle-node marginal via forward-backward: 5 * 5 = 25. -/
theorem ex_chain_marginal_false :
    ∑ x : Fin 3 → Bool, (if x 1 = false then chainWeight exPhi exPsi x else 0) = 25 := by
  rw [chain_bp_marginal]
  show fwdAux exPhi exPsi 1 false * bwdAux exPhi exPsi 1 false = 25
  rw [ex_fwd1, ex_bwd1]
  norm_num

/-- The node marginals add up to the partition function: 98 + 25 = 123. -/
theorem ex_chain_marginals_sum :
    (∑ x : Fin 3 → Bool, (if x 1 = true then chainWeight exPhi exPsi x else 0)) +
      (∑ x : Fin 3 → Bool, (if x 1 = false then chainWeight exPhi exPsi x else 0)) =
        ∑ x : Fin 3 → Bool, chainWeight exPhi exPsi x := by
  rw [ex_chain_marginal_true, ex_chain_marginal_false, ex_chain_partition]
  norm_num

/-- Parents of the 2-node example BN \`0 → 1\`. -/
def exPa : Fin 2 → Finset (Fin 2) := fun i => if i = 0 then ∅ else {0}

/-- CPTs of the 2-node example BN: a fair root and a 3/4-copy child. -/
def exCpt : (i : Fin 2) → (Fin 2 → Bool) → Bool → ℝ :=
  fun i x s => if i = 0 then 1 / 2 else if s = x 0 then 3 / 4 else 1 / 4

theorem ex_isDAGCPT : IsDAGCPT exPa exCpt := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hj
    fin_cases i
    · simp [exPa] at hj
    · simp [exPa] at hj
      rw [hj]
      decide
  · intro i x y hxy s
    fin_cases i
    · simp [exCpt]
    · have h0 := hxy 0 (by simp [exPa])
      simp [exCpt, h0]
  · intro i x
    refine ⟨fun s => ?_, ?_⟩
    · unfold exCpt
      split_ifs <;> norm_num
    · fin_cases i
      · simp [exCpt]
      · cases h : x 0 <;> simp [exCpt, h] <;> norm_num

theorem ex_bn_sum : ∑ x : Fin 2 → Bool, bnJoint exCpt x = 1 :=
  (bnJoint_isProbDist ex_isDAGCPT).2

/-- Factor scopes of the MRF chain \`0 - 1 - 2\`. -/
def exScope : Fin 2 → Finset (Fin 3) := fun c => if c = 0 then {0, 1} else {1, 2}

theorem ex_blanket0 : markovBlanket exScope 0 = {1} := by decide

theorem ex_blanket1 : markovBlanket exScope 1 = {0, 2} := by decide

theorem ex_nonBlanket0 : nonBlanket exScope 0 = {2} := by decide

end Examples

end

end StatKit.GraphicalModels
