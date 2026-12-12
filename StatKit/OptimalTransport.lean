import Mathlib

/-!
# StatKit.OptimalTransport: discrete optimal transport, Kantorovich duality, TV, 1D Wasserstein

Exact finite optimal transport between probability vectors on Fin m and Fin n:

* couplings, transport cost, total mass, monotonicity / linearity in the cost, convexity of the
  coupling set, the product, diagonal and transposed couplings;
* the exact finite gluing lemma and the triangle inequality for glued transport costs;
* Kantorovich weak duality, exact complementary slackness (with the optimality corollary), the
  1-Lipschitz Kantorovich-Rubinstein bound and the mean-difference bound;
* total variation = optimal transport under the discrete metric: TV identities, the coupling
  lower bound and the explicit maximal coupling attaining it (strong duality and attainment);
* 1D empirical Wasserstein: the rearrangement inequality, optimality of the monotone matching for
  W_2^2, and the CDF L^1 lower bound on W_1;
* concrete numerical examples.
-/

namespace StatKit.OptimalTransport

open Finset

noncomputable section

variable {m n l : ℕ}

/-! ## Probability vectors, couplings, transport cost -/

/-- A probability vector on Fin m. -/
def IsProbDist (p : Fin m → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1)

/-- A coupling of p and q: a nonnegative matrix with row sums p and column sums q. -/
def IsCoupling (p : Fin m → ℝ) (q : Fin n → ℝ) (π : Fin m → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = p i) ∧ (∀ j, ∑ i, π i j = q j)

/-- The transport cost of a plan π under cost matrix c. -/
def transportCost (c : Fin m → Fin n → ℝ) (π : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, c i j * π i j

variable {p : Fin m → ℝ} {q : Fin n → ℝ} {π π₁ π₂ : Fin m → Fin n → ℝ}

theorem IsCoupling.nonneg (h : IsCoupling p q π) (i : Fin m) (j : Fin n) : 0 ≤ π i j := h.1 i j

theorem IsCoupling.row_sum (h : IsCoupling p q π) (i : Fin m) : ∑ j, π i j = p i := h.2.1 i

theorem IsCoupling.col_sum (h : IsCoupling p q π) (j : Fin n) : ∑ i, π i j = q j := h.2.2 j

/-- Total mass equals the mass of the first marginal. -/
theorem IsCoupling.total_mass (h : IsCoupling p q π) : ∑ i, ∑ j, π i j = ∑ i, p i :=
  Finset.sum_congr rfl (fun i _ => h.2.1 i)

/-- Total mass equals the mass of the second marginal. -/
theorem IsCoupling.total_mass_right (h : IsCoupling p q π) : ∑ i, ∑ j, π i j = ∑ j, q j := by
  refine (Finset.sum_comm).trans ?_
  exact Finset.sum_congr rfl (fun j _ => h.2.2 j)

/-- The two marginals carry the same mass. -/
theorem IsCoupling.mass_eq (h : IsCoupling p q π) : ∑ i, p i = ∑ j, q j := by
  rw [← h.total_mass, h.total_mass_right]

/-- A coupling of probability vectors has total mass one. -/
theorem IsCoupling.total_mass_one (h : IsCoupling p q π) (hp : IsProbDist p) :
    ∑ i, ∑ j, π i j = 1 := by
  rw [h.total_mass, hp.2]

theorem IsCoupling.left_nonneg (h : IsCoupling p q π) (i : Fin m) : 0 ≤ p i := by
  rw [← h.2.1 i]; exact Finset.sum_nonneg (fun j _ => h.1 i j)

theorem IsCoupling.right_nonneg (h : IsCoupling p q π) (j : Fin n) : 0 ≤ q j := by
  rw [← h.2.2 j]; exact Finset.sum_nonneg (fun i _ => h.1 i j)

/-- Every entry is bounded by its row marginal. -/
theorem IsCoupling.le_left (h : IsCoupling p q π) (i : Fin m) (j : Fin n) : π i j ≤ p i := by
  rw [← h.2.1 i]; exact Finset.single_le_sum (fun k _ => h.1 i k) (Finset.mem_univ j)

/-- Every entry is bounded by its column marginal. -/
theorem IsCoupling.le_right (h : IsCoupling p q π) (i : Fin m) (j : Fin n) : π i j ≤ q j := by
  rw [← h.2.2 j]
  exact Finset.single_le_sum (f := fun k => π k j) (fun k _ => h.1 k j) (Finset.mem_univ i)

/-- A zero column marginal forces a zero column. -/
theorem IsCoupling.col_zero (h : IsCoupling p q π) {j : Fin n} (hq : q j = 0) (i : Fin m) :
    π i j = 0 := by
  have hs : ∑ i, π i j = 0 := by rw [h.2.2 j, hq]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h.1 i j)).1 hs i (Finset.mem_univ i)

/-- A zero row marginal forces a zero row. -/
theorem IsCoupling.row_zero (h : IsCoupling p q π) {i : Fin m} (hp : p i = 0) (j : Fin n) :
    π i j = 0 := by
  have hs : ∑ j, π i j = 0 := by rw [h.2.1 i, hp]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h.1 i j)).1 hs j (Finset.mem_univ j)

/-- Non-negativity of the transport cost for a nonnegative cost and plan. -/
theorem transportCost_nonneg {c : Fin m → Fin n → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    (hπ : ∀ i j, 0 ≤ π i j) : 0 ≤ transportCost c π :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hc i j) (hπ i j)))

theorem IsCoupling.transportCost_nonneg (h : IsCoupling p q π) {c : Fin m → Fin n → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) : 0 ≤ transportCost c π :=
  StatKit.OptimalTransport.transportCost_nonneg hc h.1

/-- Monotonicity of the transport cost in the cost matrix. -/
theorem transportCost_mono {c₁ c₂ : Fin m → Fin n → ℝ} (hc : ∀ i j, c₁ i j ≤ c₂ i j)
    (hπ : ∀ i j, 0 ≤ π i j) : transportCost c₁ π ≤ transportCost c₂ π :=
  Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun j _ => mul_le_mul_of_nonneg_right (hc i j) (hπ i j)))

/-- Linearity of the transport cost in the cost matrix. -/
theorem transportCost_linear_cost (a b : ℝ) (c₁ c₂ : Fin m → Fin n → ℝ)
    (π : Fin m → Fin n → ℝ) :
    transportCost (fun i j => a * c₁ i j + b * c₂ i j) π
      = a * transportCost c₁ π + b * transportCost c₂ π := by
  unfold transportCost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- Additivity of the transport cost in the cost matrix. -/
theorem transportCost_add_cost (c₁ c₂ : Fin m → Fin n → ℝ) (π : Fin m → Fin n → ℝ) :
    transportCost (fun i j => c₁ i j + c₂ i j) π = transportCost c₁ π + transportCost c₂ π := by
  have := transportCost_linear_cost 1 1 c₁ c₂ π
  simp only [one_mul] at this
  exact this

/-- Linearity of the transport cost in the plan. -/
theorem transportCost_linear_plan (c : Fin m → Fin n → ℝ) (a b : ℝ)
    (π₁ π₂ : Fin m → Fin n → ℝ) :
    transportCost c (fun i j => a * π₁ i j + b * π₂ i j)
      = a * transportCost c π₁ + b * transportCost c π₂ := by
  unfold transportCost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The coupling set is convex. -/
theorem IsCoupling.convex (h₁ : IsCoupling p q π₁) (h₂ : IsCoupling p q π₂) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsCoupling p q (fun i j => t * π₁ i j + (1 - t) * π₂ i j) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · exact add_nonneg (mul_nonneg ht0 (h₁.1 i j)) (mul_nonneg (by linarith) (h₂.1 i j))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁.2.1, h₂.2.1]; ring
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁.2.2, h₂.2.2]; ring

/-- The transport cost is affine along convex combinations of plans. -/
theorem transportCost_convex (c : Fin m → Fin n → ℝ) (t : ℝ) (π₁ π₂ : Fin m → Fin n → ℝ) :
    transportCost c (fun i j => t * π₁ i j + (1 - t) * π₂ i j)
      = t * transportCost c π₁ + (1 - t) * transportCost c π₂ :=
  transportCost_linear_plan c t (1 - t) π₁ π₂

/-! ## Standard couplings -/

/-- The independent (product) coupling. -/
def prodCoupling (p : Fin m → ℝ) (q : Fin n → ℝ) (i : Fin m) (j : Fin n) : ℝ := p i * q j

theorem prodCoupling_isCoupling (hp : IsProbDist p) (hq : IsProbDist q) :
    IsCoupling p q (prodCoupling p q) := by
  refine ⟨fun i j => mul_nonneg (hp.1 i) (hq.1 j), fun i => ?_, fun j => ?_⟩
  · simp only [prodCoupling]; rw [← Finset.mul_sum, hq.2, mul_one]
  · simp only [prodCoupling]; rw [← Finset.sum_mul, hp.2, one_mul]

/-- The diagonal (identity) coupling of p with itself. -/
def diagCoupling (p : Fin n → ℝ) (i j : Fin n) : ℝ := if i = j then p i else 0

theorem diagCoupling_isCoupling {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    IsCoupling p p (diagCoupling p) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · unfold diagCoupling
    split_ifs
    · exact hp i
    · exact le_rfl
  · simp [diagCoupling]
  · simp [diagCoupling]

/-- The cost of the diagonal coupling only sees the diagonal of the cost. -/
theorem transportCost_diag (c : Fin n → Fin n → ℝ) (p : Fin n → ℝ) :
    transportCost c (diagCoupling p) = ∑ i, c i i * p i := by
  unfold transportCost diagCoupling
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [mul_ite]

theorem transportCost_diag_zero {c : Fin n → Fin n → ℝ} (hc : ∀ i, c i i = 0)
    (p : Fin n → ℝ) : transportCost c (diagCoupling p) = 0 := by
  rw [transportCost_diag]; simp [hc]

/-- The transposed coupling. -/
def transposeCoupling (π : Fin m → Fin n → ℝ) (j : Fin n) (i : Fin m) : ℝ := π i j

theorem IsCoupling.transpose (h : IsCoupling p q π) : IsCoupling q p (transposeCoupling π) :=
  ⟨fun j i => h.1 i j, fun j => h.2.2 j, fun i => h.2.1 i⟩

theorem transportCost_transpose (c : Fin m → Fin n → ℝ) (π : Fin m → Fin n → ℝ) :
    transportCost (fun j i => c i j) (transposeCoupling π) = transportCost c π := by
  unfold transportCost transposeCoupling
  exact Finset.sum_comm

/-- For a symmetric cost, transposing a plan preserves its cost. -/
theorem transportCost_transpose_symm {c : Fin n → Fin n → ℝ} (hc : ∀ i j, c i j = c j i)
    (π : Fin n → Fin n → ℝ) : transportCost c (transposeCoupling π) = transportCost c π := by
  unfold transportCost transposeCoupling
  refine (Finset.sum_comm).trans ?_
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hc]))

/-! ## The exact finite gluing lemma -/

/-- The glued plan through the middle marginal q. -/
def glueCoupling (q : Fin n → ℝ) (π₁ : Fin m → Fin n → ℝ) (π₂ : Fin n → Fin l → ℝ)
    (i : Fin m) (k : Fin l) : ℝ :=
  ∑ j, if q j = 0 then 0 else π₁ i j * π₂ j k / q j

/-- The weight of the path i → j → k in the glued plan. -/
def glueW (q : Fin n → ℝ) (π₁ : Fin m → Fin n → ℝ) (π₂ : Fin n → Fin l → ℝ)
    (i : Fin m) (j : Fin n) (k : Fin l) : ℝ :=
  if q j = 0 then 0 else π₁ i j * π₂ j k / q j

theorem glueCoupling_eq (q : Fin n → ℝ) (π₁ : Fin m → Fin n → ℝ) (π₂ : Fin n → Fin l → ℝ)
    (i : Fin m) (k : Fin l) : glueCoupling q π₁ π₂ i k = ∑ j, glueW q π₁ π₂ i j k := rfl

variable {r : Fin l → ℝ} {ρ : Fin n → Fin l → ℝ}

theorem glueW_nonneg (h₁ : IsCoupling p q π) (h₂ : IsCoupling q r ρ) (i : Fin m) (j : Fin n)
    (k : Fin l) : 0 ≤ glueW q π ρ i j k := by
  unfold glueW
  split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (h₁.1 i j) (h₂.1 j k)) (h₁.right_nonneg j)

theorem glueW_sum_right (h₁ : IsCoupling p q π) (h₂ : IsCoupling q r ρ) (i : Fin m)
    (j : Fin n) : ∑ k, glueW q π ρ i j k = π i j := by
  unfold glueW
  by_cases hq : q j = 0
  · simp [hq, h₁.col_zero hq i]
  · simp only [ite_eq_right hq]
    rw [← Finset.sum_div, ← Finset.mul_sum, h₂.2.1 j, mul_div_assoc, div_self hq, mul_one]

theorem glueW_sum_left (h₁ : IsCoupling p q π) (h₂ : IsCoupling q r ρ) (j : Fin n)
    (k : Fin l) : ∑ i, glueW q π ρ i j k = ρ j k := by
  unfold glueW
  by_cases hq : q j = 0
  · simp [hq, h₂.row_zero hq k]
  · simp only [ite_eq_right hq]
    rw [← Finset.sum_div, ← Finset.sum_mul, h₁.2.2 j, mul_div_right_comm, div_self hq, one_mul]

/-- The exact finite gluing lemma: the glued plan couples the outer marginals. -/
theorem glueCoupling_isCoupling (h₁ : IsCoupling p q π) (h₂ : IsCoupling q r ρ) :
    IsCoupling p r (glueCoupling q π ρ) := by
  refine ⟨fun i k => ?_, fun i => ?_, fun k => ?_⟩
  · rw [glueCoupling_eq]; exact Finset.sum_nonneg (fun j _ => glueW_nonneg h₁ h₂ i j k)
  · simp only [glueCoupling_eq]
    refine (Finset.sum_comm).trans ?_
    rw [← h₁.2.1 i]
    exact Finset.sum_congr rfl (fun j _ => glueW_sum_right h₁ h₂ i j)
  · simp only [glueCoupling_eq]
    refine (Finset.sum_comm).trans ?_
    rw [← h₂.2.2 k]
    exact Finset.sum_congr rfl (fun j _ => glueW_sum_left h₁ h₂ j k)

/-- Triangle inequality for glued plans, with three possibly different cost matrices. -/
theorem transportCost_glue_le_general (h₁ : IsCoupling p q π) (h₂ : IsCoupling q r ρ)
    (c : Fin m → Fin l → ℝ) (c₁ : Fin m → Fin n → ℝ) (c₂ : Fin n → Fin l → ℝ)
    (htri : ∀ i j k, c i k ≤ c₁ i j + c₂ j k) :
    transportCost c (glueCoupling q π ρ) ≤ transportCost c₁ π + transportCost c₂ ρ := by
  calc transportCost c (glueCoupling q π ρ)
      = ∑ i, ∑ k, ∑ j, c i k * glueW q π ρ i j k := by
        unfold transportCost
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
        rw [glueCoupling_eq, Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, ∑ j, (c₁ i j * glueW q π ρ i j k + c₂ j k * glueW q π ρ i j k) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro k _
        apply Finset.sum_le_sum; intro j _
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (htri i j k) (glueW_nonneg h₁ h₂ i j k)
    _ = ∑ i, ∑ k, ∑ j, c₁ i j * glueW q π ρ i j k
          + ∑ i, ∑ k, ∑ j, c₂ j k * glueW q π ρ i j k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Finset.sum_add_distrib]
    _ = transportCost c₁ π + transportCost c₂ ρ := by
        congr 1
        · unfold transportCost
          refine Finset.sum_congr rfl (fun i _ => ?_)
          refine (Finset.sum_comm).trans ?_
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.mul_sum, glueW_sum_right h₁ h₂ i j]
        · unfold transportCost
          rw [Finset.sum_congr rfl (fun i _ => (Finset.sum_comm :
            ∑ k, ∑ j, c₂ j k * glueW q π ρ i j k = ∑ j, ∑ k, c₂ j k * glueW q π ρ i j k))]
          refine (Finset.sum_comm).trans ?_
          refine Finset.sum_congr rfl (fun j _ => ?_)
          refine (Finset.sum_comm).trans ?_
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [← Finset.mul_sum, glueW_sum_left h₁ h₂ j k]

/-- Triangle inequality for the glued plan under a cost satisfying the triangle inequality
(no non-negativity assumption needed). -/
theorem transportCost_glue_le {c : Fin n → Fin n → ℝ} {p q r : Fin n → ℝ}
    {π ρ : Fin n → Fin n → ℝ} (h₁ : IsCoupling p q π) (h₂ : IsCoupling q r ρ)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    transportCost c (glueCoupling q π ρ) ≤ transportCost c π + transportCost c ρ :=
  transportCost_glue_le_general h₁ h₂ c c c htri

/-! ## Kantorovich duality -/

/-- The Kantorovich dual objective. -/
def kantorovichDualObj (f : Fin m → ℝ) (g : Fin n → ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : ℝ :=
  ∑ i, f i * p i + ∑ j, g j * q j

/-- The dual objective, rewritten against any coupling. -/
theorem kantorovichDualObj_eq (f : Fin m → ℝ) (g : Fin n → ℝ) (h : IsCoupling p q π) :
    kantorovichDualObj f g p q = ∑ i, ∑ j, (f i + g j) * π i j := by
  unfold kantorovichDualObj
  have e1 : ∑ i, f i * p i = ∑ i, ∑ j, f i * π i j :=
    Finset.sum_congr rfl (fun i _ => by rw [← h.2.1 i, Finset.mul_sum])
  have e2 : ∑ j, g j * q j = ∑ i, ∑ j, g j * π i j := by
    refine Eq.trans ?_ (Finset.sum_comm).symm
    exact Finset.sum_congr rfl (fun j _ => by rw [← h.2.2 j, Finset.mul_sum])
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The duality gap as a sum of nonnegative reduced costs times plan entries. -/
theorem duality_gap_eq (c : Fin m → Fin n → ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ)
    (h : IsCoupling p q π) :
    transportCost c π - kantorovichDualObj f g p q
      = ∑ i, ∑ j, (c i j - (f i + g j)) * π i j := by
  rw [kantorovichDualObj_eq f g h]
  unfold transportCost
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- Kantorovich weak duality. -/
theorem kantorovich_weak_duality {c : Fin m → Fin n → ℝ} {f : Fin m → ℝ} {g : Fin n → ℝ}
    (h : IsCoupling p q π) (hfg : ∀ i j, f i + g j ≤ c i j) :
    kantorovichDualObj f g p q ≤ transportCost c π := by
  rw [kantorovichDualObj_eq f g h]
  unfold transportCost
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  exact mul_le_mul_of_nonneg_right (hfg i j) (h.1 i j)

/-- Exact complementary slackness. -/
theorem kantorovich_complementary_slackness {c : Fin m → Fin n → ℝ} {f : Fin m → ℝ}
    {g : Fin n → ℝ} (h : IsCoupling p q π) (hfg : ∀ i j, f i + g j ≤ c i j) :
    kantorovichDualObj f g p q = transportCost c π ↔ ∀ i j, 0 < π i j → f i + g j = c i j := by
  have hnn : ∀ i j, 0 ≤ (c i j - (f i + g j)) * π i j :=
    fun i j => mul_nonneg (sub_nonneg.2 (hfg i j)) (h.1 i j)
  have hsum := duality_gap_eq c f g h
  constructor
  · intro H i j hpos
    have h0 : ∑ i, ∑ j, (c i j - (f i + g j)) * π i j = 0 := by rw [← hsum, H, sub_self]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j))).1 h0 i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).1 hi j (Finset.mem_univ j)
    rcases mul_eq_zero.1 hij with h1 | h1
    · linarith
    · linarith
  · intro H
    have hz : ∀ i j, (c i j - (f i + g j)) * π i j = 0 := by
      intro i j
      rcases (h.1 i j).lt_or_eq with hp | hp
      · rw [H i j hp, sub_self, zero_mul]
      · rw [← hp, mul_zero]
    have h0 : ∑ i, ∑ j, (c i j - (f i + g j)) * π i j = 0 :=
      Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => hz i j))
    linarith

/-- Optimality certificate: a coupling satisfying complementary slackness with a feasible dual
pair minimizes the transport cost over all couplings. -/
theorem coupling_optimal_of_slackness {c : Fin m → Fin n → ℝ} {f : Fin m → ℝ} {g : Fin n → ℝ}
    {πs : Fin m → Fin n → ℝ} (hs : IsCoupling p q πs) (hfg : ∀ i j, f i + g j ≤ c i j)
    (hcs : ∀ i j, 0 < πs i j → f i + g j = c i j) (h : IsCoupling p q π) :
    transportCost c πs ≤ transportCost c π := by
  rw [← (kantorovich_complementary_slackness hs hfg).2 hcs]
  exact kantorovich_weak_duality h hfg

/-- Dually, such a dual pair maximizes the dual objective over all feasible dual pairs. -/
theorem dual_optimal_of_slackness {c : Fin m → Fin n → ℝ} {f f' : Fin m → ℝ}
    {g g' : Fin n → ℝ} {πs : Fin m → Fin n → ℝ} (hs : IsCoupling p q πs)
    (hfg : ∀ i j, f i + g j ≤ c i j) (hcs : ∀ i j, 0 < πs i j → f i + g j = c i j)
    (hfg' : ∀ i j, f' i + g' j ≤ c i j) :
    kantorovichDualObj f' g' p q ≤ kantorovichDualObj f g p q := by
  rw [(kantorovich_complementary_slackness hs hfg).2 hcs]
  exact kantorovich_weak_duality hs hfg'

/-- Expectation difference against a coupling. -/
theorem sum_sub_eq_coupling {p q : Fin n → ℝ} {π : Fin n → Fin n → ℝ} (h : IsCoupling p q π)
    (φ : Fin n → ℝ) :
    ∑ i, φ i * p i - ∑ j, φ j * q j = ∑ i, ∑ j, (φ i - φ j) * π i j := by
  have e := kantorovichDualObj_eq φ (fun j => -φ j) h
  unfold kantorovichDualObj at e
  have e2 : ∑ j, (-φ j) * q j = -∑ j, φ j * q j := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [e2] at e
  rw [sub_eq_add_neg, e]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- Expectation difference bounded by the coupling average of |φ i - φ j|. -/
theorem abs_sum_sub_le {p q : Fin n → ℝ} {π : Fin n → Fin n → ℝ} (h : IsCoupling p q π)
    (φ : Fin n → ℝ) :
    |∑ i, φ i * p i - ∑ j, φ j * q j| ≤ ∑ i, ∑ j, |φ i - φ j| * π i j := by
  rw [sum_sub_eq_coupling h φ]
  calc |∑ i, ∑ j, (φ i - φ j) * π i j| ≤ ∑ i, |∑ j, (φ i - φ j) * π i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(φ i - φ j) * π i j| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i, ∑ j, |φ i - φ j| * π i j := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [abs_mul, abs_of_nonneg (h.1 i j)]

/-- The 1-Lipschitz Kantorovich-Rubinstein dual bound. -/
theorem kantorovich_rubinstein_weak {p q : Fin n → ℝ} {π c : Fin n → Fin n → ℝ}
    (h : IsCoupling p q π) (φ : Fin n → ℝ) (hφ : ∀ i j, |φ i - φ j| ≤ c i j) :
    |∑ i, φ i * p i - ∑ j, φ j * q j| ≤ transportCost c π := by
  refine (abs_sum_sub_le h φ).trans ?_
  unfold transportCost
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  exact mul_le_mul_of_nonneg_right (hφ i j) (h.1 i j)

/-- Mean difference bounded by the W_1 transport cost of any coupling. -/
theorem abs_mean_sub_le_w1 {p q : Fin n → ℝ} {π : Fin n → Fin n → ℝ} (h : IsCoupling p q π)
    (x : Fin n → ℝ) :
    |∑ i, x i * p i - ∑ j, x j * q j| ≤ transportCost (fun i j => |x i - x j|) π :=
  kantorovich_rubinstein_weak h x (fun _ _ => le_rfl)

/-! ## Total variation and discrete-metric optimal transport -/

/-- The discrete metric cost. -/
def discCost (i j : Fin n) : ℝ := if i = j then 0 else 1

/-- Total variation distance. -/
def tvDist (p q : Fin n → ℝ) : ℝ := (∑ i, |p i - q i|) / 2

theorem discCost_self (i : Fin n) : discCost i i = 0 := by simp [discCost]

theorem discCost_nonneg (i j : Fin n) : 0 ≤ discCost i j := by
  unfold discCost; split_ifs <;> norm_num

theorem discCost_symm (i j : Fin n) : discCost i j = discCost j i := by
  unfold discCost
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem discCost_triangle (i j k : Fin n) : discCost i k ≤ discCost i j + discCost j k := by
  unfold discCost
  by_cases hik : i = k
  · rw [ite_eq_left hik]
    split_ifs <;> norm_num
  · rw [ite_eq_right hik]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_right hik]; norm_num
    · rw [ite_eq_right hij]; split_ifs <;> norm_num

theorem tvDist_nonneg (p q : Fin n → ℝ) : 0 ≤ tvDist p q :=
  div_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _)) (by norm_num)

theorem tvDist_self (p : Fin n → ℝ) : tvDist p p = 0 := by simp [tvDist]

theorem tvDist_comm (p q : Fin n → ℝ) : tvDist p q = tvDist q p := by
  unfold tvDist
  rw [Finset.sum_congr rfl (fun i _ => abs_sub_comm (p i) (q i))]

theorem tvDist_triangle (p q r : Fin n → ℝ) : tvDist p r ≤ tvDist p q + tvDist q r := by
  unfold tvDist
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum (fun i _ => abs_sub_le (p i) (q i) (r i))

theorem tvDist_le_one {p q : Fin n → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    tvDist p q ≤ 1 := by
  unfold tvDist
  have h : ∑ i, |p i - q i| ≤ ∑ i, (p i + q i) := Finset.sum_le_sum (fun i _ =>
    abs_sub_le_iff.2 ⟨by linarith [hq.1 i], by linarith [hp.1 i]⟩)
  rw [Finset.sum_add_distrib, hp.2, hq.2] at h
  linarith

theorem max_sub_zero_eq (a b : ℝ) : max (a - b) 0 = (|a - b| + (a - b)) / 2 := by
  rcases le_total 0 (a - b) with h | h
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, abs_of_nonpos h]; ring

theorem min_eq_half (a b : ℝ) : min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

/-- Positive-part formula for TV (only equal masses are needed). -/
theorem sum_max_sub_eq_tvDist {p q : Fin n → ℝ} (hs : ∑ i, p i = ∑ i, q i) :
    ∑ i, max (p i - q i) 0 = tvDist p q := by
  rw [Finset.sum_congr rfl (fun i _ => max_sub_zero_eq (p i) (q i))]
  unfold tvDist
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, sub_self, add_zero]

theorem sum_max_sub_eq_tvDist_right {p q : Fin n → ℝ} (hs : ∑ i, p i = ∑ i, q i) :
    ∑ i, max (q i - p i) 0 = tvDist p q := by
  rw [sum_max_sub_eq_tvDist hs.symm, tvDist_comm]

theorem sum_max_sub_eq_tvDist_of_prob {p q : Fin n → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) : ∑ i, max (p i - q i) 0 = tvDist p q :=
  sum_max_sub_eq_tvDist (by rw [hp.2, hq.2])

theorem sum_max_sub_eq_tvDist_right_of_prob {p q : Fin n → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) : ∑ i, max (q i - p i) 0 = tvDist p q :=
  sum_max_sub_eq_tvDist_right (by rw [hp.2, hq.2])

/-- Overlap formula: the shared mass is 1 - TV. -/
theorem sum_min_eq_one_sub_tvDist {p q : Fin n → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    ∑ i, min (p i) (q i) = 1 - tvDist p q := by
  rw [Finset.sum_congr rfl (fun i _ => min_eq_half (p i) (q i))]
  unfold tvDist
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.2, hq.2]
  ring

theorem eq_of_tvDist_eq_zero {p q : Fin n → ℝ} (h : tvDist p q = 0) : p = q := by
  unfold tvDist at h
  have hs : ∑ i, |p i - q i| = 0 := by linarith
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (p i - q i))).1 hs i
    (Finset.mem_univ i)
  exact sub_eq_zero.1 (abs_eq_zero.1 this)

theorem tvDist_eq_zero_iff {p q : Fin n → ℝ} : tvDist p q = 0 ↔ p = q :=
  ⟨eq_of_tvDist_eq_zero, fun h => by rw [h, tvDist_self]⟩

/-- Discrete-metric cost = total mass minus diagonal mass. -/
theorem transportCost_disc_eq (π : Fin n → Fin n → ℝ) :
    transportCost discCost π = ∑ i, ∑ j, π i j - ∑ i, π i i := by
  have key : ∀ i, ∑ j, discCost i j * π i j = ∑ j, π i j - π i i := by
    intro i
    have h2 : ∀ j, discCost i j * π i j = π i j - (if i = j then π i j else 0) := by
      intro j; unfold discCost; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_sub_distrib]
    simp
  unfold transportCost
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_sub_distrib]

/-- The diagonal mass of any coupling is at most the overlap. -/
theorem IsCoupling.diag_le_overlap {p q : Fin n → ℝ} {π : Fin n → Fin n → ℝ}
    (h : IsCoupling p q π) : ∑ i, π i i ≤ ∑ i, min (p i) (q i) :=
  Finset.sum_le_sum (fun i _ => le_min (h.le_left i i) (h.le_right i i))

theorem IsCoupling.diag_le_one_sub_tvDist {p q : Fin n → ℝ} {π : Fin n → Fin n → ℝ}
    (h : IsCoupling p q π) (hp : IsProbDist p) (hq : IsProbDist q) :
    ∑ i, π i i ≤ 1 - tvDist p q := by
  rw [← sum_min_eq_one_sub_tvDist hp hq]; exact h.diag_le_overlap

/-- Coupling lower bound: TV is at most the discrete transport cost of every coupling. -/
theorem tvDist_le_transportCost_disc {p q : Fin n → ℝ} {π : Fin n → Fin n → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (h : IsCoupling p q π) :
    tvDist p q ≤ transportCost discCost π := by
  rw [transportCost_disc_eq, h.total_mass, hp.2]
  linarith [h.diag_le_one_sub_tvDist hp hq]

/-- The explicit maximal coupling. -/
def maxCoupling (p q : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if tvDist p q = 0 then diagCoupling p i j
  else (if i = j then min (p i) (q i) else 0)
    + max (p i - q i) 0 * max (q j - p j) 0 / tvDist p q

theorem maxCoupling_of_tv_zero {p q : Fin n → ℝ} (ht : tvDist p q = 0) :
    maxCoupling p q = diagCoupling p := by
  funext i j; unfold maxCoupling; rw [ite_eq_left ht]

theorem maxCoupling_of_tv_ne {p q : Fin n → ℝ} (ht : tvDist p q ≠ 0) (i j : Fin n) :
    maxCoupling p q i j = (if i = j then min (p i) (q i) else 0)
      + max (p i - q i) 0 * max (q j - p j) 0 / tvDist p q := by
  unfold maxCoupling; rw [ite_eq_right ht]

theorem min_add_max_sub (a b : ℝ) : min a b + max (a - b) 0 = a := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

theorem min_add_max_sub_right (a b : ℝ) : min a b + max (b - a) 0 = b := by
  rw [min_comm]; exact min_add_max_sub b a

theorem max_sub_mul_max_sub (a b : ℝ) : max (a - b) 0 * max (b - a) 0 = 0 := by
  rcases le_total a b with h | h
  · rw [max_eq_right (by linarith : a - b ≤ 0)]; ring
  · rw [max_eq_right (by linarith : b - a ≤ 0)]; ring

/-- The maximal coupling is a coupling. -/
theorem maxCoupling_isCoupling {p q : Fin n → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    IsCoupling p q (maxCoupling p q) := by
  by_cases ht : tvDist p q = 0
  · rw [maxCoupling_of_tv_zero ht]
    have hpq := eq_of_tvDist_eq_zero ht
    rw [← hpq]
    exact diagCoupling_isCoupling hp.1
  · have htpos : 0 < tvDist p q := lt_of_le_of_ne (tvDist_nonneg p q) (Ne.symm ht)
    have hA := sum_max_sub_eq_tvDist_of_prob hp hq
    have hB := sum_max_sub_eq_tvDist_right_of_prob hp hq
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · rw [maxCoupling_of_tv_ne ht]
      apply add_nonneg
      · split_ifs
        · exact le_min (hp.1 i) (hq.1 i)
        · exact le_rfl
      · exact div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) htpos.le
    · rw [Finset.sum_congr rfl (fun j _ => maxCoupling_of_tv_ne ht i j)]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_div, ← Finset.mul_sum, hB, mul_div_assoc, div_self ht, mul_one]
      exact min_add_max_sub (p i) (q i)
    · rw [Finset.sum_congr rfl (fun i _ => maxCoupling_of_tv_ne ht i j)]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_div, ← Finset.sum_mul, hA, mul_div_right_comm, div_self ht, one_mul]
      exact min_add_max_sub_right (p j) (q j)

/-- The maximal coupling attains TV: strong duality and attainment for discrete-metric OT. -/
theorem transportCost_maxCoupling {p q : Fin n → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    transportCost discCost (maxCoupling p q) = tvDist p q := by
  by_cases ht : tvDist p q = 0
  · rw [maxCoupling_of_tv_zero ht, ht]
    exact transportCost_diag_zero discCost_self p
  · have hc := maxCoupling_isCoupling hp hq
    rw [transportCost_disc_eq, hc.total_mass, hp.2]
    have hd : ∀ i, maxCoupling p q i i = min (p i) (q i) := by
      intro i
      rw [maxCoupling_of_tv_ne ht, ite_eq_left rfl, max_sub_mul_max_sub, zero_div, add_zero]
    rw [Finset.sum_congr rfl (fun i _ => hd i), sum_min_eq_one_sub_tvDist hp hq]
    ring

/-- Discrete-metric optimal transport: TV is the minimum discrete transport cost. -/
theorem tvDist_eq_min_transportCost_disc {p q : Fin n → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) :
    (∀ π, IsCoupling p q π → tvDist p q ≤ transportCost discCost π) ∧
      ∃ π, IsCoupling p q π ∧ transportCost discCost π = tvDist p q :=
  ⟨fun _ h => tvDist_le_transportCost_disc hp hq h,
    ⟨maxCoupling p q, maxCoupling_isCoupling hp hq, transportCost_maxCoupling hp hq⟩⟩

/-! ## 1D empirical Wasserstein -/

/-- The Hardy-Littlewood-Polya rearrangement inequality. -/
theorem rearrangement_sum_le {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y)
    (σ : Equiv.Perm (Fin n)) : ∑ i, x i * y (σ i) ≤ ∑ i, x i * y i :=
  (hx.monovary hy).sum_mul_comp_perm_le_sum_mul

/-- Optimality of the monotone matching for the 1D empirical W_2^2. -/
theorem empirical_w2_sq_monotone_opt {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y)
    (σ : Equiv.Perm (Fin n)) : ∑ i, (x i - y i) ^ 2 ≤ ∑ i, (x i - y (σ i)) ^ 2 := by
  have hr := rearrangement_sum_le hx hy σ
  have hs : ∑ i, y (σ i) ^ 2 = ∑ i, y i ^ 2 := Equiv.sum_comp σ (fun i => y i ^ 2)
  have e1 : ∑ i, (x i - y i) ^ 2 = ∑ i, x i ^ 2 - 2 * ∑ i, x i * y i + ∑ i, y i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have e2 : ∑ i, (x i - y (σ i)) ^ 2
      = ∑ i, x i ^ 2 - 2 * ∑ i, x i * y (σ i) + ∑ i, y (σ i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e1, e2, hs]
  linarith

/-- The discrete CDF of a vector on Fin n. -/
def cdf (p : Fin n → ℝ) (k : Fin n) : ℝ := ∑ i : Fin n, if i ≤ k then p i else 0

/-- The indicator of i ≤ t. -/
def ind (i t : Fin n) : ℝ := if i ≤ t then 1 else 0

/-- The left grid point of the k-th gap. -/
def lo (k : Fin (n - 1)) : Fin n := ⟨k.1, by have := k.2; omega⟩

/-- The right grid point of the k-th gap. -/
def hi (k : Fin (n - 1)) : Fin n := ⟨k.1 + 1, by have := k.2; omega⟩

/-- Extension of a grid function to ℕ. -/
def extN (x : Fin n → ℝ) (t : ℕ) : ℝ := if h : t < n then x ⟨t, h⟩ else 0

theorem cdf_sub_eq (p q : Fin n → ℝ) (t : Fin n) :
    cdf p t - cdf q t = ∑ i, ind i t * p i - ∑ j, ind j t * q j := by
  unfold cdf ind
  congr 1 <;> exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> ring)

/-- Telescoping over the gaps between i ≤ j. -/
theorem gap_sum_eq {x : Fin n → ℝ} {i j : Fin n} (hij : i ≤ j) :
    ∑ k : Fin (n - 1), (x (hi k) - x (lo k)) * |ind i (lo k) - ind j (lo k)| = x j - x i := by
  have hij' : i.1 ≤ j.1 := hij
  have hterm : ∀ k : Fin (n - 1), (x (hi k) - x (lo k)) * |ind i (lo k) - ind j (lo k)|
      = if i.1 ≤ k.1 ∧ k.1 < j.1 then extN x (k.1 + 1) - extN x k.1 else 0 := by
    intro k
    have h1 : extN x (k.1 + 1) = x (hi k) := by
      unfold extN; rw [dite_eq_left (by have := k.2; omega)]; rfl
    have h0 : extN x k.1 = x (lo k) := by
      unfold extN; rw [dite_eq_left (by have := k.2; omega)]; rfl
    rw [h1, h0]
    unfold ind
    have ha_iff : i ≤ lo k ↔ i.1 ≤ k.1 := Iff.rfl
    have hb_iff : j ≤ lo k ↔ j.1 ≤ k.1 := Iff.rfl
    by_cases ha : i.1 ≤ k.1
    · by_cases hb : j.1 ≤ k.1
      · rw [ite_eq_left (ha_iff.2 ha), ite_eq_left (hb_iff.2 hb), ite_eq_right (by omega)]; simp
      · rw [ite_eq_left (ha_iff.2 ha), ite_eq_right (fun h => hb (hb_iff.1 h)), ite_eq_left ⟨ha, by omega⟩]
        simp
    · by_cases hb : j.1 ≤ k.1
      · omega
      · rw [ite_eq_right (fun h => ha (ha_iff.1 h)), ite_eq_right (fun h => hb (hb_iff.1 h)),
          ite_eq_right (by omega)]
        simp
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  rw [show (∑ k : Fin (n - 1),
      (if i.1 ≤ k.1 ∧ k.1 < j.1 then extN x (k.1 + 1) - extN x k.1 else 0))
      = ∑ t ∈ Finset.range (n - 1),
        (if i.1 ≤ t ∧ t < j.1 then extN x (t + 1) - extN x t else 0) from
      Fin.sum_univ_eq_sum_range
        (fun t => if i.1 ≤ t ∧ t < j.1 then extN x (t + 1) - extN x t else 0) (n - 1)]
  rw [← Finset.sum_filter]
  have hset : (Finset.range (n - 1)).filter (fun t => i.1 ≤ t ∧ t < j.1)
      = Finset.Ico i.1 j.1 := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have := j.2
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨by omega, h⟩
  rw [hset, Finset.sum_Ico_eq_sub _ hij', Finset.sum_range_sub, Finset.sum_range_sub]
  have hj : extN x j.1 = x j := by unfold extN; rw [dite_eq_left j.2]
  have hi' : extN x i.1 = x i := by unfold extN; rw [dite_eq_left i.2]
  rw [hj, hi']
  ring

theorem gap_sum_eq_abs {x : Fin n → ℝ} (hx : Monotone x) (i j : Fin n) :
    ∑ k : Fin (n - 1), (x (hi k) - x (lo k)) * |ind i (lo k) - ind j (lo k)| = |x i - x j| := by
  rcases le_total i j with h | h
  · rw [gap_sum_eq h, abs_of_nonpos (sub_nonpos.2 (hx h))]; ring
  · have e : ∀ k : Fin (n - 1), (x (hi k) - x (lo k)) * |ind i (lo k) - ind j (lo k)|
        = (x (hi k) - x (lo k)) * |ind j (lo k) - ind i (lo k)| :=
      fun k => by rw [abs_sub_comm]
    rw [Finset.sum_congr rfl (fun k _ => e k), gap_sum_eq h,
      abs_of_nonneg (sub_nonneg.2 (hx h))]

theorem cdf_l1_le_w1_aux {x : Fin n → ℝ} (hx : Monotone x) {p q : Fin n → ℝ}
    {π : Fin n → Fin n → ℝ} (h : IsCoupling p q π) :
    ∑ k : Fin (n - 1), (x (hi k) - x (lo k)) * |cdf p (lo k) - cdf q (lo k)|
      ≤ transportCost (fun i j => |x i - x j|) π := by
  have hstep : ∀ k : Fin (n - 1), (x (hi k) - x (lo k)) * |cdf p (lo k) - cdf q (lo k)|
      ≤ ∑ i, ∑ j, ((x (hi k) - x (lo k)) * |ind i (lo k) - ind j (lo k)|) * π i j := by
    intro k
    have hle : lo k ≤ hi k := by show (k.1 : ℕ) ≤ k.1 + 1; omega
    have hg : 0 ≤ x (hi k) - x (lo k) := sub_nonneg.2 (hx hle)
    rw [cdf_sub_eq]
    calc (x (hi k) - x (lo k)) * |∑ i, ind i (lo k) * p i - ∑ j, ind j (lo k) * q j|
        ≤ (x (hi k) - x (lo k)) * ∑ i, ∑ j, |ind i (lo k) - ind j (lo k)| * π i j :=
          mul_le_mul_of_nonneg_left (abs_sum_sub_le h (fun i => ind i (lo k))) hg
      _ = ∑ i, ∑ j, ((x (hi k) - x (lo k)) * |ind i (lo k) - ind j (lo k)|) * π i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
  calc ∑ k : Fin (n - 1), (x (hi k) - x (lo k)) * |cdf p (lo k) - cdf q (lo k)|
      ≤ ∑ k : Fin (n - 1), ∑ i, ∑ j,
          ((x (hi k) - x (lo k)) * |ind i (lo k) - ind j (lo k)|) * π i j :=
        Finset.sum_le_sum (fun k _ => hstep k)
    _ = ∑ i, ∑ j, (∑ k : Fin (n - 1),
          (x (hi k) - x (lo k)) * |ind i (lo k) - ind j (lo k)|) * π i j := by
        refine (Finset.sum_comm).trans ?_
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine (Finset.sum_comm).trans ?_
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul]
    _ = transportCost (fun i j => |x i - x j|) π := by
        unfold transportCost
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [gap_sum_eq_abs hx i j]

/-- The exact 1D W_1 lower bound by the CDF L^1 distance. -/
theorem cdf_l1_le_w1 {x : Fin n → ℝ} (hx : Monotone x) {p q : Fin n → ℝ}
    {π : Fin n → Fin n → ℝ} (h : IsCoupling p q π) :
    ∑ k : Fin (n - 1),
        (x ⟨k.1 + 1, by have := k.2; omega⟩ - x ⟨k.1, by have := k.2; omega⟩)
          * |cdf p ⟨k.1, by have := k.2; omega⟩ - cdf q ⟨k.1, by have := k.2; omega⟩|
      ≤ transportCost (fun i j => |x i - x j|) π :=
  cdf_l1_le_w1_aux hx h


/-! ## Concrete examples -/

/-- Two-point example: first distribution. -/
def ex2p : Fin 2 → ℝ := ![3 / 4, 1 / 4]

/-- Two-point example: second distribution. -/
def ex2q : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- Kantorovich dual certificate, first potential. -/
def ex2f : Fin 2 → ℝ := ![1, 0]

/-- Kantorovich dual certificate, second potential. -/
def ex2g : Fin 2 → ℝ := ![-1, 0]

theorem ex2p_prob : IsProbDist ex2p :=
  ⟨fun i => by fin_cases i <;> norm_num [ex2p], by norm_num [ex2p, Fin.sum_univ_two]⟩

theorem ex2q_prob : IsProbDist ex2q :=
  ⟨fun i => by fin_cases i <;> norm_num [ex2q], by norm_num [ex2q, Fin.sum_univ_two]⟩

theorem ex2_tv : tvDist ex2p ex2q = 1 / 2 := by
  unfold tvDist
  rw [Fin.sum_univ_two]
  have h0 : ex2p 0 - ex2q 0 = 1 / 2 := by norm_num [ex2p, ex2q]
  have h1 : ex2p 1 - ex2q 1 = -(1 / 2) := by norm_num [ex2p, ex2q]
  rw [h0, h1, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

theorem ex2_maxCoupling_isCoupling : IsCoupling ex2p ex2q (maxCoupling ex2p ex2q) :=
  maxCoupling_isCoupling ex2p_prob ex2q_prob

theorem ex2_maxCoupling_cost : transportCost discCost (maxCoupling ex2p ex2q) = 1 / 2 := by
  rw [transportCost_maxCoupling ex2p_prob ex2q_prob, ex2_tv]

theorem ex2_dual_feasible : ∀ i j, ex2f i + ex2g j ≤ discCost i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [ex2f, ex2g, discCost]

theorem ex2_dual_value : kantorovichDualObj ex2f ex2g ex2p ex2q = 1 / 2 := by
  norm_num [kantorovichDualObj, ex2f, ex2g, ex2p, ex2q, Fin.sum_univ_two]

theorem ex2_strong_duality :
    kantorovichDualObj ex2f ex2g ex2p ex2q = transportCost discCost (maxCoupling ex2p ex2q) := by
  rw [ex2_dual_value, ex2_maxCoupling_cost]

theorem ex2_slackness :
    ∀ i j, 0 < maxCoupling ex2p ex2q i j → ex2f i + ex2g j = discCost i j :=
  (kantorovich_complementary_slackness ex2_maxCoupling_isCoupling ex2_dual_feasible).1
    ex2_strong_duality

theorem ex2_optimal (π : Fin 2 → Fin 2 → ℝ) (h : IsCoupling ex2p ex2q π) :
    1 / 2 ≤ transportCost discCost π := by
  rw [← ex2_tv]; exact tvDist_le_transportCost_disc ex2p_prob ex2q_prob h

/-- Three-point grid. -/
def ex3x : Fin 3 → ℝ := ![0, 1, 3]

/-- Three-point example: first distribution. -/
def ex3p : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

/-- Three-point example: second distribution. -/
def ex3q : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]

/-- The monotone (optimal) coupling on the three-point grid. -/
def ex3π : Fin 3 → Fin 3 → ℝ := ![![0, 1 / 2, 0], ![0, 0, 1 / 2], ![0, 0, 0]]

theorem ex3x_mono : Monotone ex3x := by
  intro a b hab
  have hab' : a.1 ≤ b.1 := hab
  fin_cases a <;> fin_cases b <;> simp at hab' <;> norm_num [ex3x]

theorem ex3_coupling : IsCoupling ex3p ex3q ex3π := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [ex3π]
  · fin_cases i <;> norm_num [ex3π, ex3p, Fin.sum_univ_three]
  · fin_cases j <;> norm_num [ex3π, ex3q, Fin.sum_univ_three]

theorem ex3_cost : transportCost (fun i j => |ex3x i - ex3x j|) ex3π = 3 / 2 := by
  have h12 : |(1 : ℝ) - 3| = 2 := by rw [abs_of_neg (by norm_num)]; norm_num
  simp [transportCost, ex3π, ex3x, Fin.sum_univ_three, h12]
  norm_num

theorem ex3_cdf_p0 : cdf ex3p 0 = 1 / 2 := by
  simp [cdf, ex3p]

theorem ex3_cdf_p1 : cdf ex3p 1 = 1 := by
  simp [cdf, Fin.sum_univ_three, ex3p, Fin.le_def]; norm_num

theorem ex3_cdf_q0 : cdf ex3q 0 = 0 := by
  simp [cdf, ex3q]

theorem ex3_cdf_q1 : cdf ex3q 1 = 1 / 2 := by
  simp [cdf, Fin.sum_univ_three, ex3q, Fin.le_def]

/-- The CDF L^1 lower bound on the three-point example equals 3/2. -/
theorem ex3_cdf : ∑ k : Fin (3 - 1), (ex3x (hi k) - ex3x (lo k))
      * |cdf ex3p (lo k) - cdf ex3q (lo k)| = 3 / 2 := by
  show ∑ k : Fin 2, (ex3x (hi k) - ex3x (lo k)) * |cdf ex3p (lo k) - cdf ex3q (lo k)| = 3 / 2
  rw [Fin.sum_univ_two]
  have l0 : (lo (0 : Fin 2) : Fin 3) = 0 := rfl
  have l1 : (lo (1 : Fin 2) : Fin 3) = 1 := rfl
  have u0 : (hi (0 : Fin 2) : Fin 3) = 1 := rfl
  have u1 : (hi (1 : Fin 2) : Fin 3) = 2 := rfl
  rw [l0, l1, u0, u1, ex3_cdf_p0, ex3_cdf_p1, ex3_cdf_q0, ex3_cdf_q1]
  have a1 : |(1 / 2 : ℝ) - 0| = 1 / 2 := by norm_num
  have a2 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
  rw [a1, a2]
  norm_num [ex3x]

/-- On the three-point example the CDF lower bound is attained: W_1 = 3/2. -/
theorem ex3_attained :
    ∑ k : Fin (3 - 1), (ex3x (hi k) - ex3x (lo k)) * |cdf ex3p (lo k) - cdf ex3q (lo k)|
      = transportCost (fun i j => |ex3x i - ex3x j|) ex3π := by
  rw [ex3_cdf, ex3_cost]

theorem ex3_w1_lower (π : Fin 3 → Fin 3 → ℝ) (h : IsCoupling ex3p ex3q π) :
    3 / 2 ≤ transportCost (fun i j => |ex3x i - ex3x j|) π := by
  rw [← ex3_cdf]; exact cdf_l1_le_w1_aux ex3x_mono h

end

end StatKit.OptimalTransport
