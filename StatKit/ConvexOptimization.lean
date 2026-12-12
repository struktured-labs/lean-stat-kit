import StatKit.PCAAndLowRank

/-!
# StatKit.ConvexOptimization: first-order convex optimization on `Fin d → ℝ`

Statistical convex optimization theory on `Fin d → ℝ`, reusing `dot` and `sqNorm` from
`StatKit.PCAAndLowRank`. Functions come with an explicit gradient (or subgradient) oracle
`g : (Fin d → ℝ) → Fin d → ℝ`; every property is a first-order inequality, so no calculus is
needed and every rate is an exact, finite statement.

* First-order convexity `IsConvexFO`, `μ`-strong convexity `IsStronglyConvex`, `L`-smoothness
  `IsLSmooth`, co-coercivity `IsCoCoercive`, gradient Lipschitzness `IsGradLipschitz` and the
  Polyak-Łojasiewicz inequality `IsPL`: closure under sums and scaling, gradient monotonicity,
  first-order optimality, quadratic growth, unique minimizers, strong convexity implies PL,
  co-coercivity of smooth convex functions, `μ ≤ L`, and Nesterov's sharp inequality
  (Theorem 2.1.12) `⟨∇f x - ∇f y, x - y⟩ ≥ μL/(μ+L) ‖x - y‖² + 1/(μ+L) ‖∇f x - ∇f y‖²`.
* Gradient descent `gdIter`: the descent lemma, the nonconvex `O(1/T)` stationarity rate, the
  convex `O(1/T)` suboptimality rate `‖x₀ - x*‖² / (2ηT)`, linear convergence under PL,
  iterate contraction `(1 - μη)` under strong convexity, and the sharp Nesterov contraction
  `((L - μ)/(L + μ))²` at `η = 2/(L + μ)`.
* The subgradient method for `G`-Lipschitz convex objectives: telescoping average and best-iterate
  bounds, and the optimal step `η = R/(G√T)` giving `R G/√T`.
* Proximal operators `IsProx`: subgradient characterization (via a vanishing convex
  combination), firm non-expansiveness, 1-Lipschitzness, uniqueness, fixed points are minimizers,
  closed-form prox of `(a/2)‖·‖²`. Euclidean projections `IsProj` onto convex sets: variational
  inequality, Pythagorean inequality, firm non-expansiveness, uniqueness, the nonnegative orthant.
* Fenchel conjugates `IsFenchelConj` (variational spec, no `EReal`): Fenchel-Young with its
  equality case (subgradients), uniqueness, closed forms for `(1/2)‖·‖²` (self-conjugate) and
  `(a/2)‖·‖²`, and the 1D exponential `exp* (s) = s log s - s`.
* Concrete verified examples: `f(x) = (1/2)(4x₀² + x₁²)` (`μ = 1`, `L = 4`, `κ = 4`), its GD
  contractions `3/4` and `9/25`, a subgradient bound, orthant projection, Fenchel-Young equalities.
-/

namespace StatKit.ConvexOptimization

open Finset StatKit.PCAAndLowRank

noncomputable section

variable {d : ℕ}

/-! ## Vector algebra -/

theorem dot_add_l (u v w : Fin d → ℝ) : dot (u + v) w = dot u w + dot v w := by
  unfold dot; rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by rw [Pi.add_apply]; ring

theorem dot_add_r (u v w : Fin d → ℝ) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by rw [Pi.add_apply]; ring

theorem dot_sub_l (u v w : Fin d → ℝ) : dot (u - v) w = dot u w - dot v w := by
  unfold dot; rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by rw [Pi.sub_apply]; ring

theorem dot_sub_r (u v w : Fin d → ℝ) : dot u (v - w) = dot u v - dot u w := by
  unfold dot; rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by rw [Pi.sub_apply]; ring

theorem dot_smul_l (c : ℝ) (u v : Fin d → ℝ) : dot (c • u) v = c * dot u v := by
  unfold dot; rw [mul_sum]
  exact sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

theorem dot_smul_r (c : ℝ) (u v : Fin d → ℝ) : dot u (c • v) = c * dot u v := by
  unfold dot; rw [mul_sum]
  exact sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

theorem dot_neg_l (u v : Fin d → ℝ) : dot (-u) v = -dot u v := by
  unfold dot; rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => by rw [Pi.neg_apply]; ring

theorem dot_neg_r (u v : Fin d → ℝ) : dot u (-v) = -dot u v := by
  unfold dot; rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => by rw [Pi.neg_apply]; ring

theorem dot_zero_l (v : Fin d → ℝ) : dot 0 v = 0 := by simp [dot]

theorem dot_zero_r (v : Fin d → ℝ) : dot v 0 = 0 := by simp [dot]

theorem dot_self_eq (v : Fin d → ℝ) : dot v v = sqNorm v := rfl

theorem dot_sub_swap (u a b : Fin d → ℝ) : dot u (b - a) = -dot u (a - b) := by
  rw [← dot_neg_r, neg_sub]

theorem sqNorm_zero_eq : sqNorm (0 : Fin d → ℝ) = 0 := by simp [sqNorm, dot]

theorem sqNorm_add_e (u v : Fin d → ℝ) :
    sqNorm (u + v) = sqNorm u + 2 * dot u v + sqNorm v := by
  unfold sqNorm; rw [dot_add_l, dot_add_r, dot_add_r, dot_comm v u]; ring

theorem sqNorm_sub_e (u v : Fin d → ℝ) :
    sqNorm (u - v) = sqNorm u - 2 * dot u v + sqNorm v := by
  unfold sqNorm; rw [dot_sub_l, dot_sub_r, dot_sub_r, dot_comm v u]; ring

theorem sqNorm_smul_e (c : ℝ) (u : Fin d → ℝ) : sqNorm (c • u) = c ^ 2 * sqNorm u := by
  unfold sqNorm; rw [dot_smul_l, dot_smul_r]; ring

theorem sqNorm_neg_e (u : Fin d → ℝ) : sqNorm (-u) = sqNorm u := by
  unfold sqNorm; rw [dot_neg_l, dot_neg_r]; ring

theorem sqNorm_sub_comm (u v : Fin d → ℝ) : sqNorm (u - v) = sqNorm (v - u) := by
  rw [sqNorm_sub_e, sqNorm_sub_e, dot_comm u v]; ring

theorem sqNorm_eq_zero_iff (v : Fin d → ℝ) : sqNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [sqNorm_eq_sum_sq, sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (v k))] at h
    funext k
    have hk := h k (mem_univ k)
    simpa using hk
  · rintro rfl; exact sqNorm_zero_eq

theorem eq_of_sqNorm_sub_le_zero {u v : Fin d → ℝ} (h : sqNorm (u - v) ≤ 0) : u = v :=
  sub_eq_zero.mp ((sqNorm_eq_zero_iff _).mp (le_antisymm h (sqNorm_nonneg _)))

/-- `2 ⟨u, v⟩ ≤ ‖u‖² + ‖v‖²`. -/
theorem two_dot_le (u v : Fin d → ℝ) : 2 * dot u v ≤ sqNorm u + sqNorm v := by
  have h := sqNorm_nonneg (u - v); rw [sqNorm_sub_e] at h; linarith

/-- Completing the square: the quadratic `⟨g, v⟩ + (μ/2)‖v‖²` is at least `-‖g‖²/(2μ)`. -/
theorem quad_lower_bound {μ : ℝ} (hμ : 0 < μ) (g v : Fin d → ℝ) :
    -(1 / (2 * μ)) * sqNorm g ≤ dot g v + (μ / 2) * sqNorm v := by
  have hμ0 : μ ≠ 0 := hμ.ne'
  have h0 := sqNorm_nonneg (μ • v + g)
  rw [sqNorm_add_e, sqNorm_smul_e, dot_smul_l, dot_comm v g] at h0
  have e : dot g v + (μ / 2) * sqNorm v + (1 / (2 * μ)) * sqNorm g
      = (μ ^ 2 * sqNorm v + 2 * (μ * dot g v) + sqNorm g) / (2 * μ) := by
    field_simp; ring
  have h1 : 0 ≤ (μ ^ 2 * sqNorm v + 2 * (μ * dot g v) + sqNorm g) / (2 * μ) :=
    div_nonneg h0 (by positivity)
  linarith

/-- Weighted Young inequality `⟨u, v⟩ ≤ ‖u‖²/(2L) + (L/2)‖v‖²`. -/
theorem dot_le_weighted {L : ℝ} (hL : 0 < L) (u v : Fin d → ℝ) :
    dot u v ≤ (1 / (2 * L)) * sqNorm u + (L / 2) * sqNorm v := by
  have h := quad_lower_bound hL (-u) v
  rw [sqNorm_neg_e, dot_neg_l] at h; linarith

/-- `‖y‖² - ‖x‖² - 2⟨x, y - x⟩ = ‖y - x‖²`. -/
theorem sqNorm_sub_shift (x y : Fin d → ℝ) :
    sqNorm y - sqNorm x - 2 * dot x (y - x) = sqNorm (y - x) := by
  rw [sqNorm_sub_e, dot_sub_r, dot_comm x y, dot_self_eq]; ring

/-- The algebraic identity behind firm non-expansiveness. -/
theorem firm_identity (u pu v pv : Fin d → ℝ) :
    dot (u - pu) (pv - pu) + dot (v - pv) (pu - pv) = sqNorm (pu - pv) - dot (u - v) (pu - pv) := by
  unfold sqNorm dot
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; ring

/-- A quantity bounded by `t A` for every `t ∈ (0, 1]` is nonpositive. -/
theorem nonpos_of_le_mul_all {δ A : ℝ} (hA : 0 ≤ A) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → δ ≤ t * A) :
    δ ≤ 0 := by
  by_contra hδ0
  have hδ : 0 < δ := lt_of_not_ge hδ0
  have hpos : 0 < δ + A + 1 := by linarith
  have h1 := h (δ / (δ + A + 1)) (div_pos hδ hpos) (by rw [div_le_one hpos]; linarith)
  have h2 : δ / (δ + A + 1) * A < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]; nlinarith
  linarith

/-! ## First-order convexity, strong convexity, smoothness, PL -/

/-- First-order convexity with gradient (or subgradient) oracle `g`. -/
def IsConvexFO (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∀ x y, f x + dot (g x) (y - x) ≤ f y

/-- `μ`-strong convexity. -/
def IsStronglyConvex (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → Fin d → ℝ) (μ : ℝ) : Prop :=
  ∀ x y, f x + dot (g x) (y - x) + (μ / 2) * sqNorm (y - x) ≤ f y

/-- `L`-smoothness (quadratic upper bound). -/
def IsLSmooth (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → Fin d → ℝ) (L : ℝ) : Prop :=
  ∀ x y, f y ≤ f x + dot (g x) (y - x) + (L / 2) * sqNorm (y - x)

/-- `1/L`-co-coercivity of a gradient map. -/
def IsCoCoercive (g : (Fin d → ℝ) → Fin d → ℝ) (L : ℝ) : Prop :=
  ∀ x y, (1 / L) * sqNorm (g x - g y) ≤ dot (g x - g y) (x - y)

/-- `L`-Lipschitz gradient (squared form). -/
def IsGradLipschitz (g : (Fin d → ℝ) → Fin d → ℝ) (L : ℝ) : Prop :=
  ∀ x y, sqNorm (g x - g y) ≤ L ^ 2 * sqNorm (x - y)

/-- Polyak-Łojasiewicz inequality with constant `μ` and reference value `fStar`. -/
def IsPL (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → Fin d → ℝ) (μ fStar : ℝ) : Prop :=
  ∀ x, μ * (f x - fStar) ≤ (1 / 2) * sqNorm (g x)

variable {f f₁ f₂ : (Fin d → ℝ) → ℝ} {g g₁ g₂ : (Fin d → ℝ) → Fin d → ℝ} {μ μ₁ μ₂ L L₁ L₂ : ℝ}

theorem stronglyConvex_zero_iff : IsStronglyConvex f g 0 ↔ IsConvexFO f g := by
  simp [IsStronglyConvex, IsConvexFO]

theorem IsStronglyConvex.mono {ν : ℝ} (h : IsStronglyConvex f g μ) (hν : ν ≤ μ) :
    IsStronglyConvex f g ν := fun x y => by
  have h1 := h x y
  have h2 : (ν / 2) * sqNorm (y - x) ≤ (μ / 2) * sqNorm (y - x) :=
    mul_le_mul_of_nonneg_right (by linarith) (sqNorm_nonneg _)
  linarith

/-- Strong convexity with `μ ≥ 0` implies convexity. -/
theorem convex_of_stronglyConvex (hμ : 0 ≤ μ) (h : IsStronglyConvex f g μ) : IsConvexFO f g :=
  stronglyConvex_zero_iff.mp (h.mono hμ)

theorem IsLSmooth.mono {M : ℝ} (h : IsLSmooth f g L) (hM : L ≤ M) : IsLSmooth f g M := fun x y => by
  have h1 := h x y
  have h2 : (L / 2) * sqNorm (y - x) ≤ (M / 2) * sqNorm (y - x) :=
    mul_le_mul_of_nonneg_right (by linarith) (sqNorm_nonneg _)
  linarith

theorem convexFO_add (h₁ : IsConvexFO f₁ g₁) (h₂ : IsConvexFO f₂ g₂) :
    IsConvexFO (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := fun x y => by
  dsimp only; rw [dot_add_l]; linarith [h₁ x y, h₂ x y]

theorem stronglyConvex_add (h₁ : IsStronglyConvex f₁ g₁ μ₁) (h₂ : IsStronglyConvex f₂ g₂ μ₂) :
    IsStronglyConvex (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) (μ₁ + μ₂) := fun x y => by
  dsimp only; rw [dot_add_l]; linarith [h₁ x y, h₂ x y]

theorem lsmooth_add (h₁ : IsLSmooth f₁ g₁ L₁) (h₂ : IsLSmooth f₂ g₂ L₂) :
    IsLSmooth (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) (L₁ + L₂) := fun x y => by
  dsimp only; rw [dot_add_l]; linarith [h₁ x y, h₂ x y]

theorem convexFO_smul {c : ℝ} (hc : 0 ≤ c) (h : IsConvexFO f g) :
    IsConvexFO (fun x => c * f x) (fun x => c • g x) := fun x y => by
  dsimp only; rw [dot_smul_l]
  have := mul_le_mul_of_nonneg_left (h x y) hc; linarith

theorem stronglyConvex_smul {c : ℝ} (hc : 0 ≤ c) (h : IsStronglyConvex f g μ) :
    IsStronglyConvex (fun x => c * f x) (fun x => c • g x) (c * μ) := fun x y => by
  dsimp only; rw [dot_smul_l]
  have := mul_le_mul_of_nonneg_left (h x y) hc; linarith

theorem lsmooth_smul {c : ℝ} (hc : 0 ≤ c) (h : IsLSmooth f g L) :
    IsLSmooth (fun x => c * f x) (fun x => c • g x) (c * L) := fun x y => by
  dsimp only; rw [dot_smul_l]
  have := mul_le_mul_of_nonneg_left (h x y) hc; linarith

/-- Convex quadratics: `(a/2)‖x‖²` with gradient `a x` is `a`-strongly convex. -/
theorem stronglyConvex_half_sqNorm (a : ℝ) :
    IsStronglyConvex (fun x : Fin d → ℝ => (a / 2) * sqNorm x) (fun x => a • x) a := fun x y => by
  dsimp only; rw [dot_smul_l]
  have e : a / 2 * (sqNorm y - sqNorm x - 2 * dot x (y - x)) = a / 2 * sqNorm (y - x) := by
    rw [sqNorm_sub_shift]
  linarith

/-- ... and `a`-smooth. -/
theorem lsmooth_half_sqNorm (a : ℝ) :
    IsLSmooth (fun x : Fin d → ℝ => (a / 2) * sqNorm x) (fun x => a • x) a := fun x y => by
  dsimp only; rw [dot_smul_l]
  have e : a / 2 * (sqNorm y - sqNorm x - 2 * dot x (y - x)) = a / 2 * sqNorm (y - x) := by
    rw [sqNorm_sub_shift]
  linarith

theorem convexFO_half_sqNorm {a : ℝ} (ha : 0 ≤ a) :
    IsConvexFO (fun x : Fin d → ℝ => (a / 2) * sqNorm x) (fun x => a • x) :=
  convex_of_stronglyConvex ha (stronglyConvex_half_sqNorm a)

/-- Convexity gives a monotone gradient. -/
theorem convexFO_monotone (h : IsConvexFO f g) (x y : Fin d → ℝ) :
    0 ≤ dot (g x - g y) (x - y) := by
  have h1 := h x y; have h2 := h y x
  rw [dot_sub_swap] at h1; rw [dot_sub_l]; linarith

/-- Strong convexity gives a strongly monotone gradient. -/
theorem stronglyConvex_monotone (h : IsStronglyConvex f g μ) (x y : Fin d → ℝ) :
    μ * sqNorm (x - y) ≤ dot (g x - g y) (x - y) := by
  have h1 := h x y; have h2 := h y x
  rw [dot_sub_swap, sqNorm_sub_comm] at h1; rw [dot_sub_l]; linarith

/-- First-order optimality: a stationary point of a convex function is a global minimizer. -/
theorem convexFO_global_min (h : IsConvexFO f g) {xs : Fin d → ℝ} (hg : g xs = 0)
    (y : Fin d → ℝ) : f xs ≤ f y := by
  have := h xs y; rw [hg, dot_zero_l] at this; linarith

/-- Quadratic growth around a stationary point of a strongly convex function. -/
theorem stronglyConvex_quad_growth (h : IsStronglyConvex f g μ) {xs : Fin d → ℝ} (hg : g xs = 0)
    (y : Fin d → ℝ) : (μ / 2) * sqNorm (y - xs) ≤ f y - f xs := by
  have := h xs y; rw [hg, dot_zero_l] at this; linarith

/-- A strongly convex function has at most one stationary point. -/
theorem stronglyConvex_unique_stationary (hμ : 0 < μ) (h : IsStronglyConvex f g μ)
    {a b : Fin d → ℝ} (ha : g a = 0) (hb : g b = 0) : a = b := by
  have h1 := stronglyConvex_quad_growth h ha b
  have h2 := stronglyConvex_quad_growth h hb a
  rw [sqNorm_sub_comm] at h1
  apply eq_of_sqNorm_sub_le_zero
  nlinarith [sqNorm_nonneg (a - b)]

/-- A strongly convex function has at most one global minimizer (midpoint argument). -/
theorem stronglyConvex_unique_min (hμ : 0 < μ) (h : IsStronglyConvex f g μ)
    {a b : Fin d → ℝ} (ha : ∀ y, f a ≤ f y) (hb : ∀ y, f b ≤ f y) : a = b := by
  have h1 := h ((1 / 2 : ℝ) • (a + b)) a
  have h2 := h ((1 / 2 : ℝ) • (a + b)) b
  have ea : a - (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • (a - b) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have eb : b - (1 / 2 : ℝ) • (a + b) = -((1 / 2 : ℝ) • (a - b)) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  rw [ea] at h1; rw [eb, dot_neg_r, sqNorm_neg_e] at h2
  rw [sqNorm_smul_e] at h1 h2
  have h3 := ha ((1 / 2 : ℝ) • (a + b)); have h4 := hb ((1 / 2 : ℝ) • (a + b))
  apply eq_of_sqNorm_sub_le_zero
  nlinarith [sqNorm_nonneg (a - b)]

/-- **Strong convexity implies PL**, relative to the value at any point `xs` (in particular a
minimizer): minimize the quadratic lower bound at `y = x - (1/μ) g x`. -/
theorem stronglyConvex_isPL (hμ : 0 < μ) (h : IsStronglyConvex f g μ) (xs : Fin d → ℝ) :
    IsPL f g μ (f xs) := fun x => by
  have h1 := h x xs
  have h2 := quad_lower_bound hμ (g x) (xs - x)
  have h3 : f x - f xs ≤ 1 / (2 * μ) * sqNorm (g x) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hμ.le
  have e : μ * (1 / (2 * μ) * sqNorm (g x)) = 1 / 2 * sqNorm (g x) := by
    field_simp
  linarith

/-- Under PL every stationary point attains the reference value. -/
theorem isPL_stationary (hμ : 0 < μ) {fStar : ℝ} (h : IsPL f g μ fStar) {x : Fin d → ℝ}
    (hg : g x = 0) : f x ≤ fStar := by
  have := h x; rw [hg, sqNorm_zero_eq] at this; nlinarith

/-- Co-coercivity gap: minimize `φ(z) = f z - ⟨g x, z⟩` from `y` with a `1/L` gradient step. -/
theorem cocoercive_gap (hc : IsConvexFO f g) (hs : IsLSmooth f g L) (hL : 0 < L)
    (x y : Fin d → ℝ) :
    (1 / (2 * L)) * sqNorm (g x - g y) ≤ f y - f x - dot (g x) (y - x) := by
  have hL0 : L ≠ 0 := hL.ne'
  have h1 := hc x (y - (1 / L) • (g y - g x))
  have h2 := hs y (y - (1 / L) • (g y - g x))
  have e1 : y - (1 / L) • (g y - g x) - x = (y - x) - (1 / L) • (g y - g x) := by abel
  have e2 : y - (1 / L) • (g y - g x) - y = -((1 / L) • (g y - g x)) := by abel
  rw [e1, dot_sub_r, dot_smul_r] at h1
  rw [e2, dot_neg_r, dot_smul_r, sqNorm_neg_e, sqNorm_smul_e] at h2
  have hw : dot (g y) (g y - g x) - dot (g x) (g y - g x) = sqNorm (g x - g y) := by
    have := dot_sub_l (g y) (g x) (g y - g x)
    rw [sqNorm_sub_comm, ← dot_self_eq]; linarith
  have k1 : (1 / L) * dot (g y) (g y - g x) - (1 / L) * dot (g x) (g y - g x)
      = (1 / L) * sqNorm (g x - g y) := by rw [← mul_sub, hw]
  have k2 : L / 2 * ((1 / L) ^ 2 * sqNorm (g y - g x)) = (1 / (2 * L)) * sqNorm (g x - g y) := by
    rw [sqNorm_sub_comm]; field_simp
  have k3 : (1 / L) * sqNorm (g x - g y) = 2 * ((1 / (2 * L)) * sqNorm (g x - g y)) := by
    field_simp
  linarith

/-- **Co-coercivity** of the gradient of a convex `L`-smooth function. -/
theorem cocoercive_of_smooth_convex (hc : IsConvexFO f g) (hs : IsLSmooth f g L) (hL : 0 < L) :
    IsCoCoercive g L := fun x y => by
  have h1 := cocoercive_gap hc hs hL x y
  have h2 := cocoercive_gap hc hs hL y x
  rw [sqNorm_sub_comm (g y)] at h2
  rw [dot_sub_swap] at h1
  have k : (1 / L) * sqNorm (g x - g y) = 2 * ((1 / (2 * L)) * sqNorm (g x - g y)) := by
    field_simp
  rw [dot_sub_l]; linarith

/-- Co-coercivity implies the `L`-Lipschitz gradient bound. -/
theorem gradLipschitz_of_cocoercive (hL : 0 < L) (h : IsCoCoercive g L) :
    IsGradLipschitz g L := fun x y => by
  have h1 := h x y
  have h2 := dot_le_weighted hL (g x - g y) (x - y)
  have h3 : (1 / (2 * L)) * sqNorm (g x - g y) ≤ (L / 2) * sqNorm (x - y) := by
    have k : (1 / L) * sqNorm (g x - g y) = 2 * ((1 / (2 * L)) * sqNorm (g x - g y)) := by
      field_simp
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * L)
  have e1 : 2 * L * ((1 / (2 * L)) * sqNorm (g x - g y)) = sqNorm (g x - g y) := by
    field_simp
  have e2 : 2 * L * ((L / 2) * sqNorm (x - y)) = L ^ 2 * sqNorm (x - y) := by ring
  linarith

/-- Smooth convex functions have Lipschitz gradients. -/
theorem gradLipschitz_of_smooth_convex (hc : IsConvexFO f g) (hs : IsLSmooth f g L) (hL : 0 < L) :
    IsGradLipschitz g L :=
  gradLipschitz_of_cocoercive hL (cocoercive_of_smooth_convex hc hs hL)

/-- A `μ`-strongly convex, `L`-smooth function on a nonzero space has `μ ≤ L`. -/
theorem le_of_stronglyConvex_smooth (hd : 0 < d) (hsc : IsStronglyConvex f g μ)
    (hs : IsLSmooth f g L) : μ ≤ L := by
  have h1 := hsc 0 (fun _ => 1)
  have h2 := hs 0 (fun _ => 1)
  have hpos : 0 < sqNorm ((fun _ => (1 : ℝ)) - (0 : Fin d → ℝ)) := by
    rw [sqNorm_eq_sum_sq]; simp [hd]
  nlinarith

/-- The shifted function `f - (μ/2)‖·‖²` is convex when `f` is `μ`-strongly convex. -/
theorem shifted_convex (h : IsStronglyConvex f g μ) :
    IsConvexFO (fun x => f x - (μ / 2) * sqNorm x) (fun x => g x - μ • x) := fun x y => by
  dsimp only; rw [dot_sub_l, dot_smul_l]
  have h1 := h x y
  have e : μ / 2 * (sqNorm y - sqNorm x - 2 * dot x (y - x)) = μ / 2 * sqNorm (y - x) := by
    rw [sqNorm_sub_shift]
  linarith

/-- The shifted function `f - (μ/2)‖·‖²` is `(L - μ)`-smooth when `f` is `L`-smooth. -/
theorem shifted_smooth (h : IsLSmooth f g L) :
    IsLSmooth (fun x => f x - (μ / 2) * sqNorm x) (fun x => g x - μ • x) (L - μ) := fun x y => by
  dsimp only; rw [dot_sub_l, dot_smul_l]
  have h1 := h x y
  have e : μ / 2 * (sqNorm y - sqNorm x - 2 * dot x (y - x)) = μ / 2 * sqNorm (y - x) := by
    rw [sqNorm_sub_shift]
  linarith

/-- **Nesterov's Theorem 2.1.12**, multiplied form:
`μ L ‖x - y‖² + ‖g x - g y‖² ≤ (μ + L) ⟨g x - g y, x - y⟩`. -/
theorem nesterov_mul (hμL : μ < L) (hsc : IsStronglyConvex f g μ)
    (hs : IsLSmooth f g L) (x y : Fin d → ℝ) :
    μ * L * sqNorm (x - y) + sqNorm (g x - g y) ≤ (μ + L) * dot (g x - g y) (x - y) := by
  have hLμ : 0 < L - μ := by linarith
  have hc := cocoercive_of_smooth_convex (shifted_convex hsc) (shifted_smooth (μ := μ) hs) hLμ x y
  have e1 : (g x - μ • x) - (g y - μ • y) = (g x - g y) - μ • (x - y) := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : dot ((g x - g y) - μ • (x - y)) (x - y)
      = dot (g x - g y) (x - y) - μ * sqNorm (x - y) := by
    rw [dot_sub_l (g x - g y) (μ • (x - y)) (x - y), dot_smul_l, dot_self_eq]
  have e3 : sqNorm ((g x - g y) - μ • (x - y))
      = sqNorm (g x - g y) - 2 * (μ * dot (g x - g y) (x - y)) + μ ^ 2 * sqNorm (x - y) := by
    rw [sqNorm_sub_e (g x - g y) (μ • (x - y)), dot_smul_r, sqNorm_smul_e]
  rw [e1, e3, e2] at hc
  have hc2 := mul_le_mul_of_nonneg_left hc hLμ.le
  have e4 : (L - μ) * (1 / (L - μ) * (sqNorm (g x - g y) - 2 * (μ * dot (g x - g y) (x - y))
      + μ ^ 2 * sqNorm (x - y))) = sqNorm (g x - g y) - 2 * (μ * dot (g x - g y) (x - y))
      + μ ^ 2 * sqNorm (x - y) := by
    field_simp
  rw [e4] at hc2
  nlinarith

/-- **Nesterov's Theorem 2.1.12**:
`⟨g x - g y, x - y⟩ ≥ μL/(μ+L) ‖x - y‖² + 1/(μ+L) ‖g x - g y‖²`. -/
theorem nesterov_cocoercive (hμ : 0 < μ) (hμL : μ < L) (hsc : IsStronglyConvex f g μ)
    (hs : IsLSmooth f g L) (x y : Fin d → ℝ) :
    (μ * L / (μ + L)) * sqNorm (x - y) + (1 / (μ + L)) * sqNorm (g x - g y)
      ≤ dot (g x - g y) (x - y) := by
  have hk : 0 < μ + L := by linarith
  have h := nesterov_mul hμL hsc hs x y
  have e : (μ * L / (μ + L)) * sqNorm (x - y) + (1 / (μ + L)) * sqNorm (g x - g y)
      = (μ * L * sqNorm (x - y) + sqNorm (g x - g y)) / (μ + L) := by
    field_simp
  rw [e, div_le_iff₀ hk]; linarith

/-! ## Gradient descent -/

/-- One gradient step `x - η g x`. -/
def gdStep (g : (Fin d → ℝ) → Fin d → ℝ) (η : ℝ) (x : Fin d → ℝ) : Fin d → ℝ := x - η • g x

/-- Gradient-descent iterates. -/
def gdIter (g : (Fin d → ℝ) → Fin d → ℝ) (η : ℝ) (x0 : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => x0
  | t + 1 => gdStep g η (gdIter g η x0 t)

variable {η : ℝ}

@[simp] theorem gdIter_zero (x0 : Fin d → ℝ) : gdIter g η x0 0 = x0 := rfl

@[simp] theorem gdIter_succ (x0 : Fin d → ℝ) (t : ℕ) :
    gdIter g η x0 (t + 1) = gdStep g η (gdIter g η x0 t) := rfl

theorem gdStep_sub (x z : Fin d → ℝ) : gdStep g η x - z = (x - z) - η • g x := by
  unfold gdStep; abel

/-- Fixed points of a nonzero-step GD map are exactly the stationary points. -/
theorem gdStep_eq_self_iff (hη : η ≠ 0) (x : Fin d → ℝ) : gdStep g η x = x ↔ g x = 0 := by
  simp [gdStep, sub_eq_self, hη]

/-- Distance expansion of one step:
`‖x⁺ - z‖² = ‖x - z‖² - 2η⟨g x, x - z⟩ + η²‖g x‖²`. -/
theorem sqNorm_gdStep_sub (x z : Fin d → ℝ) :
    sqNorm (gdStep g η x - z)
      = sqNorm (x - z) - 2 * η * dot (g x) (x - z) + η ^ 2 * sqNorm (g x) := by
  rw [gdStep_sub, sqNorm_sub_e (x - z) (η • g x), dot_smul_r, sqNorm_smul_e, dot_comm (x - z) (g x)]
  ring

/-- **Descent lemma** (any step size). -/
theorem descent_lemma (hs : IsLSmooth f g L) (η : ℝ) (x : Fin d → ℝ) :
    f (gdStep g η x) ≤ f x - η * (1 - L * η / 2) * sqNorm (g x) := by
  have h := hs x (gdStep g η x)
  have e : gdStep g η x - x = -(η • g x) := by unfold gdStep; abel
  rw [e, dot_neg_r, dot_smul_r, sqNorm_neg_e, sqNorm_smul_e, dot_self_eq] at h
  linarith

theorem mul_le_one_of_le_inv (hL : 0 < L) (hηL : η ≤ 1 / L) : L * η ≤ 1 := by
  rw [le_div_iff₀ hL] at hηL; linarith

/-- Descent lemma at `η ≤ 1/L`: `f x⁺ ≤ f x - (η/2)‖g x‖²`. -/
theorem descent_half (hs : IsLSmooth f g L) (hL : 0 < L) (hη : 0 ≤ η) (hηL : η ≤ 1 / L)
    (x : Fin d → ℝ) : f (gdStep g η x) ≤ f x - (η / 2) * sqNorm (g x) := by
  have h := descent_lemma hs η x
  have h1 := mul_le_one_of_le_inv hL hηL
  nlinarith [mul_nonneg (mul_nonneg hη (sub_nonneg.2 h1)) (sqNorm_nonneg (g x))]

/-- For `0 ≤ η`, `L η ≤ 2` (i.e. `η ≤ 2/L`) GD never increases the objective. -/
theorem descent_nonincrease (hs : IsLSmooth f g L) (hη : 0 ≤ η) (h2 : L * η ≤ 2)
    (x : Fin d → ℝ) : f (gdStep g η x) ≤ f x := by
  have h := descent_lemma hs η x
  nlinarith [mul_nonneg (mul_nonneg hη (by linarith : (0 : ℝ) ≤ 1 - L * η / 2)) (sqNorm_nonneg (g x))]

/-- Smoothness bounds the gradient by the suboptimality: `‖g x‖²/(2L) ≤ f x - f*`. -/
theorem smooth_grad_le_gap (hs : IsLSmooth f g L) (hL : 0 < L) {fStar : ℝ}
    (hstar : ∀ y, fStar ≤ f y) (x : Fin d → ℝ) : (1 / (2 * L)) * sqNorm (g x) ≤ f x - fStar := by
  have h := descent_lemma hs (1 / L) x
  have h2 := hstar (gdStep g (1 / L) x)
  have e : 1 / L * (1 - L * (1 / L) / 2) = 1 / (2 * L) := by field_simp; ring
  rw [e] at h; linarith

/-- A global minimizer of a smooth function is stationary. -/
theorem smooth_min_stationary (hs : IsLSmooth f g L) (hL : 0 < L) {x : Fin d → ℝ}
    (hmin : ∀ y, f x ≤ f y) : g x = 0 := by
  have h := smooth_grad_le_gap hs hL hmin x
  have h0 : sqNorm (g x) ≤ 0 := by
    have : 0 < 1 / (2 * L) := by positivity
    nlinarith [sqNorm_nonneg (g x)]
  exact (sqNorm_eq_zero_iff _).mp (le_antisymm h0 (sqNorm_nonneg _))

/-- Telescoped descent: `(η/2) ∑_{t<T} ‖g x_t‖² ≤ f x₀ - f x_T`. -/
theorem gd_sum_grad (hs : IsLSmooth f g L) (hL : 0 < L) (hη : 0 ≤ η) (hηL : η ≤ 1 / L)
    (x0 : Fin d → ℝ) (T : ℕ) :
    (η / 2) * ∑ t ∈ range T, sqNorm (g (gdIter g η x0 t)) ≤ f x0 - f (gdIter g η x0 T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, mul_add, gdIter_succ]
    have := descent_half hs hL hη hηL (gdIter g η x0 T)
    linarith

/-- **Nonconvex rate**: `∑_{t<T} ‖g x_t‖² ≤ 2 (f x₀ - f*)/η`. -/
theorem gd_nonconvex_sum (hs : IsLSmooth f g L) (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L)
    {fStar : ℝ} (hstar : ∀ y, fStar ≤ f y) (x0 : Fin d → ℝ) (T : ℕ) :
    ∑ t ∈ range T, sqNorm (g (gdIter g η x0 t)) ≤ 2 * (f x0 - fStar) / η := by
  have h := gd_sum_grad hs hL hη.le hηL x0 T
  have h2 := hstar (gdIter g η x0 T)
  rw [le_div_iff₀ hη]; linarith

/-- **Nonconvex `O(1/T)` stationarity**: some iterate has `‖g x_t‖² ≤ 2 (f x₀ - f*)/(η T)`. -/
theorem gd_nonconvex_exists (hs : IsLSmooth f g L) (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L)
    {fStar : ℝ} (hstar : ∀ y, fStar ≤ f y) (x0 : Fin d → ℝ) {T : ℕ} (hT : 0 < T) :
    ∃ t < T, sqNorm (g (gdIter g η x0 t)) ≤ 2 * (f x0 - fStar) / (η * T) := by
  have hsum := gd_nonconvex_sum hs hL hη hηL hstar x0 T
  have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have e : ∑ _t ∈ range T, 2 * (f x0 - fStar) / (η * T) = 2 * (f x0 - fStar) / η := by
    rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  obtain ⟨t, ht, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hT.ne')
    (f := fun t => sqNorm (g (gdIter g η x0 t)))
    (g := fun _ => 2 * (f x0 - fStar) / (η * T)) (by rw [e]; exact hsum)
  exact ⟨t, mem_range.mp ht, hle⟩

/-- GD with `η ≤ 1/L` decreases the objective monotonically. -/
theorem gd_monotone (hs : IsLSmooth f g L) (hL : 0 < L) (hη : 0 ≤ η) (hηL : η ≤ 1 / L)
    (x0 : Fin d → ℝ) (t : ℕ) : f (gdIter g η x0 (t + 1)) ≤ f (gdIter g η x0 t) := by
  rw [gdIter_succ]
  have := descent_half hs hL hη hηL (gdIter g η x0 t)
  nlinarith [mul_nonneg hη (sqNorm_nonneg (g (gdIter g η x0 t)))]

theorem gd_antitone (hs : IsLSmooth f g L) (hL : 0 < L) (hη : 0 ≤ η) (hηL : η ≤ 1 / L)
    (x0 : Fin d → ℝ) : Antitone (fun t => f (gdIter g η x0 t)) :=
  antitone_nat_of_succ_le fun t => gd_monotone hs hL hη hηL x0 t

/-- **Convex one-step potential decrease**:
`2η (f x⁺ - f x*) ≤ ‖x - x*‖² - ‖x⁺ - x*‖²`. -/
theorem gd_convex_step (hc : IsConvexFO f g) (hs : IsLSmooth f g L) (hL : 0 < L) (hη : 0 < η)
    (hηL : η ≤ 1 / L) (xs x : Fin d → ℝ) :
    2 * η * (f (gdStep g η x) - f xs) ≤ sqNorm (x - xs) - sqNorm (gdStep g η x - xs) := by
  have h1 := descent_half hs hL hη.le hηL x
  have h2 := hc x xs
  rw [dot_sub_swap] at h2
  have h3 : f (gdStep g η x) - f xs ≤ dot (g x) (x - xs) - (η / 2) * sqNorm (g x) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * η)
  rw [sqNorm_gdStep_sub]; linarith

/-- Telescoped convex potential. -/
theorem gd_convex_telescope (hc : IsConvexFO f g) (hs : IsLSmooth f g L) (hL : 0 < L)
    (hη : 0 < η) (hηL : η ≤ 1 / L) (xs x0 : Fin d → ℝ) (T : ℕ) :
    2 * η * ∑ t ∈ range T, (f (gdIter g η x0 (t + 1)) - f xs)
      ≤ sqNorm (x0 - xs) - sqNorm (gdIter g η x0 T - xs) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, mul_add]
    have := gd_convex_step hc hs hL hη hηL xs (gdIter g η x0 T)
    rw [gdIter_succ]
    linarith

/-- **Convex `O(1/T)` rate**: `f x_T - f x* ≤ ‖x₀ - x*‖² / (2ηT)`. -/
theorem gd_convex_rate (hc : IsConvexFO f g) (hs : IsLSmooth f g L) (hL : 0 < L) (hη : 0 < η)
    (hηL : η ≤ 1 / L) (xs x0 : Fin d → ℝ) {T : ℕ} (hT : 0 < T) :
    f (gdIter g η x0 T) - f xs ≤ sqNorm (x0 - xs) / (2 * η * T) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hanti := gd_antitone hs hL hη.le hηL x0
  have hsum : ∑ _t ∈ range T, (f (gdIter g η x0 T) - f xs)
      ≤ ∑ t ∈ range T, (f (gdIter g η x0 (t + 1)) - f xs) :=
    sum_le_sum fun t ht => by
      have := hanti (Nat.succ_le_of_lt (mem_range.mp ht))
      simp only at this; linarith
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have htel := gd_convex_telescope hc hs hL hη hηL xs x0 T
  have h2 := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 2 * η)
  rw [le_div_iff₀ (mul_pos (mul_pos two_pos hη) hTpos)]
  nlinarith [sqNorm_nonneg (gdIter g η x0 T - xs)]

/-- Convex rate at `η = 1/L`: `f x_T - f x* ≤ L ‖x₀ - x*‖² / (2T)`. -/
theorem gd_convex_rate_inv (hc : IsConvexFO f g) (hs : IsLSmooth f g L) (hL : 0 < L)
    (xs x0 : Fin d → ℝ) {T : ℕ} (hT : 0 < T) :
    f (gdIter g (1 / L) x0 T) - f xs ≤ L * sqNorm (x0 - xs) / (2 * T) := by
  have h := gd_convex_rate hc hs hL (by positivity) le_rfl xs x0 hT
  have hT0 : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have e : sqNorm (x0 - xs) / (2 * (1 / L) * T) = L * sqNorm (x0 - xs) / (2 * T) := by
    field_simp
  rwa [e] at h

/-- **PL one-step contraction**: `f x⁺ - f* ≤ (1 - μη)(f x - f*)`. -/
theorem gd_PL_step (hs : IsLSmooth f g L) (hL : 0 < L) {fStar : ℝ} (hpl : IsPL f g μ fStar)
    (hη : 0 ≤ η) (hηL : η ≤ 1 / L) (x : Fin d → ℝ) :
    f (gdStep g η x) - fStar ≤ (1 - μ * η) * (f x - fStar) := by
  have h1 := descent_half hs hL hη hηL x
  have h2 := mul_le_mul_of_nonneg_left (hpl x) hη
  nlinarith

/-- **PL linear convergence**: `f x_T - f* ≤ (1 - μη)^T (f x₀ - f*)`. -/
theorem gd_PL_rate (hs : IsLSmooth f g L) (hL : 0 < L) {fStar : ℝ} (hpl : IsPL f g μ fStar)
    (hη : 0 ≤ η) (hηL : η ≤ 1 / L) (hμη : μ * η ≤ 1) (x0 : Fin d → ℝ) (T : ℕ) :
    f (gdIter g η x0 T) - fStar ≤ (1 - μ * η) ^ T * (f x0 - fStar) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [gdIter_succ]
    calc f (gdStep g η (gdIter g η x0 T)) - fStar
        ≤ (1 - μ * η) * (f (gdIter g η x0 T) - fStar) := gd_PL_step hs hL hpl hη hηL _
      _ ≤ (1 - μ * η) * ((1 - μ * η) ^ T * (f x0 - fStar)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - μ * η) ^ (T + 1) * (f x0 - fStar) := by ring

/-- PL linear convergence at `η = 1/L`: rate `(1 - μ/L)^T`. -/
theorem gd_PL_rate_inv (hs : IsLSmooth f g L) (hL : 0 < L) {fStar : ℝ} (hpl : IsPL f g μ fStar)
    (hμL : μ ≤ L) (x0 : Fin d → ℝ) (T : ℕ) :
    f (gdIter g (1 / L) x0 T) - fStar ≤ (1 - μ / L) ^ T * (f x0 - fStar) := by
  have hμη : μ * (1 / L) ≤ 1 := by rw [mul_one_div, div_le_one hL]; exact hμL
  have h := gd_PL_rate hs hL hpl (by positivity) le_rfl hμη x0 T
  rwa [mul_one_div] at h

/-- **Strongly convex iterate contraction** at `η ≤ 1/L`:
`‖x⁺ - x*‖² ≤ (1 - μη) ‖x - x*‖²`. -/
theorem gd_sc_step (hμ : 0 ≤ μ) (hsc : IsStronglyConvex f g μ) (hs : IsLSmooth f g L) (hL : 0 < L)
    (hη : 0 < η) (hηL : η ≤ 1 / L) {xs : Fin d → ℝ} (hg : g xs = 0) (x : Fin d → ℝ) :
    sqNorm (gdStep g η x - xs) ≤ (1 - μ * η) * sqNorm (x - xs) := by
  have h1 := hsc x xs
  rw [dot_sub_swap, sqNorm_sub_comm] at h1
  have h2 := convexFO_global_min (convex_of_stronglyConvex hμ hsc) hg (gdStep g η x)
  have h3 := descent_half hs hL hη.le hηL x
  have h4 : (η / 2) * sqNorm (g x) + (μ / 2) * sqNorm (x - xs) ≤ dot (g x) (x - xs) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ 2 * η)
  rw [sqNorm_gdStep_sub]; nlinarith

/-- Strongly convex linear convergence of the iterates: `(1 - μη)^T`. -/
theorem gd_sc_rate (hμ : 0 ≤ μ) (hsc : IsStronglyConvex f g μ) (hs : IsLSmooth f g L) (hL : 0 < L)
    (hη : 0 < η) (hηL : η ≤ 1 / L) (hμη : μ * η ≤ 1) {xs : Fin d → ℝ} (hg : g xs = 0)
    (x0 : Fin d → ℝ) (T : ℕ) :
    sqNorm (gdIter g η x0 T - xs) ≤ (1 - μ * η) ^ T * sqNorm (x0 - xs) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [gdIter_succ]
    calc sqNorm (gdStep g η (gdIter g η x0 T) - xs)
        ≤ (1 - μ * η) * sqNorm (gdIter g η x0 T - xs) := gd_sc_step hμ hsc hs hL hη hηL hg _
      _ ≤ (1 - μ * η) * ((1 - μ * η) ^ T * sqNorm (x0 - xs)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - μ * η) ^ (T + 1) * sqNorm (x0 - xs) := by ring

/-- **Sharp Nesterov contraction** at `η = 2/(L + μ)`:
`‖x⁺ - x*‖² ≤ ((L - μ)/(L + μ))² ‖x - x*‖²`. -/
theorem gd_nesterov_step (hμ : 0 < μ) (hμL : μ < L) (hsc : IsStronglyConvex f g μ)
    (hs : IsLSmooth f g L) {xs : Fin d → ℝ} (hg : g xs = 0) (x : Fin d → ℝ) :
    sqNorm (gdStep g (2 / (L + μ)) x - xs) ≤ ((L - μ) / (L + μ)) ^ 2 * sqNorm (x - xs) := by
  have hk : 0 < L + μ := by linarith
  have hn := nesterov_mul hμL hsc hs x xs
  rw [hg, sub_zero] at hn
  rw [sqNorm_gdStep_sub]
  have key : ((L - μ) / (L + μ)) ^ 2 * sqNorm (x - xs)
      - (sqNorm (x - xs) - 2 * (2 / (L + μ)) * dot (g x) (x - xs)
        + (2 / (L + μ)) ^ 2 * sqNorm (g x))
      = 4 * ((μ + L) * dot (g x) (x - xs) - μ * L * sqNorm (x - xs) - sqNorm (g x))
        / (L + μ) ^ 2 := by
    field_simp; ring
  have hnn : 0 ≤ 4 * ((μ + L) * dot (g x) (x - xs) - μ * L * sqNorm (x - xs) - sqNorm (g x))
      / (L + μ) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- **Sharp Nesterov rate**: `‖x_T - x*‖² ≤ ((L - μ)/(L + μ))^(2T) ‖x₀ - x*‖²`. -/
theorem gd_nesterov_rate (hμ : 0 < μ) (hμL : μ < L) (hsc : IsStronglyConvex f g μ)
    (hs : IsLSmooth f g L) {xs : Fin d → ℝ} (hg : g xs = 0) (x0 : Fin d → ℝ) (T : ℕ) :
    sqNorm (gdIter g (2 / (L + μ)) x0 T - xs) ≤ ((L - μ) / (L + μ)) ^ (2 * T) * sqNorm (x0 - xs) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [gdIter_succ]
    calc sqNorm (gdStep g (2 / (L + μ)) (gdIter g (2 / (L + μ)) x0 T) - xs)
        ≤ ((L - μ) / (L + μ)) ^ 2 * sqNorm (gdIter g (2 / (L + μ)) x0 T - xs) :=
          gd_nesterov_step hμ hμL hsc hs hg _
      _ ≤ ((L - μ) / (L + μ)) ^ 2 * (((L - μ) / (L + μ)) ^ (2 * T) * sqNorm (x0 - xs)) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ((L - μ) / (L + μ)) ^ (2 * (T + 1)) * sqNorm (x0 - xs) := by ring

/-! ## Subgradient method -/

/-- **Subgradient one-step inequality** for `‖g‖² ≤ G²`. -/
theorem subgrad_step (hc : IsConvexFO f g) {G : ℝ} (hG : ∀ x, sqNorm (g x) ≤ G ^ 2) (hη : 0 ≤ η)
    (xs x : Fin d → ℝ) :
    2 * η * (f x - f xs) ≤ sqNorm (x - xs) - sqNorm (gdStep g η x - xs) + η ^ 2 * G ^ 2 := by
  have h1 := hc x xs
  rw [dot_sub_swap] at h1
  have h2 := mul_le_mul_of_nonneg_left (hG x) (sq_nonneg η)
  have h3 := mul_le_mul_of_nonneg_left (show f x - f xs ≤ dot (g x) (x - xs) by linarith)
    (by linarith : (0 : ℝ) ≤ 2 * η)
  rw [sqNorm_gdStep_sub]; linarith

/-- Telescoped subgradient inequality. -/
theorem subgrad_telescope (hc : IsConvexFO f g) {G : ℝ} (hG : ∀ x, sqNorm (g x) ≤ G ^ 2)
    (hη : 0 ≤ η) (xs x0 : Fin d → ℝ) (T : ℕ) :
    2 * η * ∑ t ∈ range T, (f (gdIter g η x0 t) - f xs)
      ≤ sqNorm (x0 - xs) - sqNorm (gdIter g η x0 T - xs) + η ^ 2 * G ^ 2 * T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, mul_add, gdIter_succ, Nat.cast_succ]
    have := subgrad_step hc hG hη xs (gdIter g η x0 T)
    linarith

/-- **Subgradient average bound**:
`(1/T) ∑_{t<T} (f x_t - f x*) ≤ (‖x₀ - x*‖² + η² G² T) / (2ηT)`. -/
theorem subgrad_avg (hc : IsConvexFO f g) {G : ℝ} (hG : ∀ x, sqNorm (g x) ≤ G ^ 2) (hη : 0 < η)
    (xs x0 : Fin d → ℝ) {T : ℕ} (hT : 0 < T) :
    (1 / T) * ∑ t ∈ range T, (f (gdIter g η x0 t) - f xs)
      ≤ (sqNorm (x0 - xs) + η ^ 2 * G ^ 2 * T) / (2 * η * T) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have h := subgrad_telescope hc hG hη.le xs x0 T
  have hpos : 0 < 2 * η * T := by positivity
  have e : (1 / (T : ℝ)) * ∑ t ∈ range T, (f (gdIter g η x0 t) - f xs)
      = (2 * η * ∑ t ∈ range T, (f (gdIter g η x0 t) - f xs)) / (2 * η * T) := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith [sqNorm_nonneg (gdIter g η x0 T - xs)]) hpos.le

/-- **Best iterate** of the subgradient method. -/
theorem subgrad_best (hc : IsConvexFO f g) {G : ℝ} (hG : ∀ x, sqNorm (g x) ≤ G ^ 2) (hη : 0 < η)
    (xs x0 : Fin d → ℝ) {T : ℕ} (hT : 0 < T) :
    ∃ t < T, f (gdIter g η x0 t) - f xs ≤ (sqNorm (x0 - xs) + η ^ 2 * G ^ 2 * T) / (2 * η * T) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have h := subgrad_telescope hc hG hη.le xs x0 T
  have e : ∑ _t ∈ range T, (sqNorm (x0 - xs) + η ^ 2 * G ^ 2 * T) / (2 * η * T)
      = (sqNorm (x0 - xs) + η ^ 2 * G ^ 2 * T) / (2 * η) := by
    rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  obtain ⟨t, ht, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hT.ne')
    (f := fun t => f (gdIter g η x0 t) - f xs)
    (g := fun _ => (sqNorm (x0 - xs) + η ^ 2 * G ^ 2 * T) / (2 * η * T)) (by
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sqNorm_nonneg (gdIter g η x0 T - xs)])
  exact ⟨t, mem_range.mp ht, hle⟩

/-- At the optimal step `η = R/(G√T)` the subgradient bound is `R G/√T`. -/
theorem subgrad_bound_opt {R G : ℝ} (hR : 0 < R) (hG : 0 < G) {T : ℕ} (hT : 0 < T) {r0 : ℝ}
    (hr0 : r0 ≤ R ^ 2) :
    (r0 + (R / (G * √(T : ℝ))) ^ 2 * G ^ 2 * T) / (2 * (R / (G * √(T : ℝ))) * T)
      ≤ R * G / √(T : ℝ) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨s, hs_def⟩ : ∃ s, s = √(T : ℝ) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.mpr hTpos
  have hT2 : (T : ℝ) = s ^ 2 := by rw [hs_def, Real.sq_sqrt hTpos.le]
  rw [← hs_def, hT2]
  have hR0 : R ≠ 0 := hR.ne'
  have hG0 : G ≠ 0 := hG.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hpos : 0 < 2 * (R / (G * s)) * s ^ 2 := by positivity
  have e : (R ^ 2 + (R / (G * s)) ^ 2 * G ^ 2 * s ^ 2) / (2 * (R / (G * s)) * s ^ 2) = R * G / s := by
    field_simp; ring
  calc (r0 + (R / (G * s)) ^ 2 * G ^ 2 * s ^ 2) / (2 * (R / (G * s)) * s ^ 2)
      ≤ (R ^ 2 + (R / (G * s)) ^ 2 * G ^ 2 * s ^ 2) / (2 * (R / (G * s)) * s ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) hpos.le
    _ = R * G / s := e

/-- **Optimal subgradient rate (average)**: `≤ R G/√T` at `η = R/(G√T)`. -/
theorem subgrad_optimal_avg (hc : IsConvexFO f g) {R G : ℝ} (hR : 0 < R) (hG0 : 0 < G)
    (hG : ∀ x, sqNorm (g x) ≤ G ^ 2) (xs x0 : Fin d → ℝ) (h0 : sqNorm (x0 - xs) ≤ R ^ 2)
    {T : ℕ} (hT : 0 < T) :
    (1 / T) * ∑ t ∈ range T, (f (gdIter g (R / (G * √(T : ℝ))) x0 t) - f xs)
      ≤ R * G / √(T : ℝ) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hη : 0 < R / (G * √(T : ℝ)) := by
    have := Real.sqrt_pos.mpr hTpos; positivity
  exact (subgrad_avg hc hG hη xs x0 hT).trans (subgrad_bound_opt hR hG0 hT h0)

/-- **Optimal subgradient rate (best iterate)**: some `t < T` has `f x_t - f x* ≤ R G/√T`. -/
theorem subgrad_optimal_best (hc : IsConvexFO f g) {R G : ℝ} (hR : 0 < R) (hG0 : 0 < G)
    (hG : ∀ x, sqNorm (g x) ≤ G ^ 2) (xs x0 : Fin d → ℝ) (h0 : sqNorm (x0 - xs) ≤ R ^ 2)
    {T : ℕ} (hT : 0 < T) :
    ∃ t < T, f (gdIter g (R / (G * √(T : ℝ))) x0 t) - f xs ≤ R * G / √(T : ℝ) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hη : 0 < R / (G * √(T : ℝ)) := by
    have := Real.sqrt_pos.mpr hTpos; positivity
  obtain ⟨t, ht, h⟩ := subgrad_best hc hG hη xs x0 hT
  exact ⟨t, ht, h.trans (subgrad_bound_opt hR hG0 hT h0)⟩

/-! ## Proximal operators -/

/-- Zero-order convexity. -/
def IsConvexFn (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x y (t : ℝ), 0 ≤ t → t ≤ 1 → f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y

/-- `y` is a proximal point of `f` at `v`: it minimizes `f u + (1/2)‖u - v‖²`. -/
def IsProx (f : (Fin d → ℝ) → ℝ) (v y : Fin d → ℝ) : Prop :=
  ∀ u, f y + (1 / 2) * sqNorm (y - v) ≤ f u + (1 / 2) * sqNorm (u - v)

/-- First-order convexity implies zero-order convexity. -/
theorem convexFn_of_convexFO (hc : IsConvexFO f g) : IsConvexFn f := by
  intro x y t ht0 ht1
  have hx := hc (t • x + (1 - t) • y) x
  have hy := hc (t • x + (1 - t) • y) y
  have ex : x - (t • x + (1 - t) • y) = (1 - t) • (x - y) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have ey : y - (t • x + (1 - t) • y) = (-t) • (x - y) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [ex, dot_smul_r] at hx
  rw [ey, dot_smul_r] at hy
  have h1 := mul_le_mul_of_nonneg_left hx ht0
  have h2 := mul_le_mul_of_nonneg_left hy (sub_nonneg.2 ht1)
  nlinarith

/-- **Subgradient characterization of the prox** (via a vanishing convex combination):
`f p + ⟨v - p, u - p⟩ ≤ f u`. -/
theorem prox_subgrad (hf : IsConvexFn f) {v p : Fin d → ℝ} (hp : IsProx f v p) (u : Fin d → ℝ) :
    f p + dot (v - p) (u - p) ≤ f u := by
  rw [← sub_nonpos]
  refine nonpos_of_le_mul_all (A := (1 / 2) * sqNorm (u - p))
    (mul_nonneg (by norm_num) (sqNorm_nonneg _)) ?_
  intro t ht0 ht1
  have h1 := hp (t • u + (1 - t) • p)
  have h2 := hf u p t ht0.le ht1
  have ez : t • u + (1 - t) • p - v = (p - v) + t • (u - p) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have ed : dot (p - v) (u - p) = -dot (v - p) (u - p) := by rw [← dot_neg_l, neg_sub]
  rw [ez, sqNorm_add_e, dot_smul_r, sqNorm_smul_e, ed] at h1
  have key : t * (f p + dot (v - p) (u - p) - f u) ≤ t * (t * ((1 / 2) * sqNorm (u - p))) := by
    nlinarith
  exact le_of_mul_le_mul_left key ht0

/-- The subgradient inequality is sufficient for the prox (no convexity needed). -/
theorem isProx_of_subgrad {v p : Fin d → ℝ} (h : ∀ u, f p + dot (v - p) (u - p) ≤ f u) :
    IsProx f v p := by
  intro u
  have e : u - v = (u - p) + (p - v) := by abel
  have ed : dot (u - p) (p - v) = -dot (v - p) (u - p) := by
    rw [dot_comm, ← dot_neg_l, neg_sub]
  rw [e, sqNorm_add_e, ed]
  linarith [h u, sqNorm_nonneg (u - p)]

theorem isProx_iff_subgrad (hf : IsConvexFn f) {v p : Fin d → ℝ} :
    IsProx f v p ↔ ∀ u, f p + dot (v - p) (u - p) ≤ f u :=
  ⟨prox_subgrad hf, isProx_of_subgrad⟩

/-- **Firm non-expansiveness of the prox**: `‖p_u - p_v‖² ≤ ⟨u - v, p_u - p_v⟩`. -/
theorem prox_firmly_nonexpansive (hf : IsConvexFn f) {u v pu pv : Fin d → ℝ}
    (hu : IsProx f u pu) (hv : IsProx f v pv) : sqNorm (pu - pv) ≤ dot (u - v) (pu - pv) := by
  have h1 := prox_subgrad hf hu pv
  have h2 := prox_subgrad hf hv pu
  have e := firm_identity u pu v pv
  linarith

/-- The prox is 1-Lipschitz. -/
theorem prox_lipschitz (hf : IsConvexFn f) {u v pu pv : Fin d → ℝ}
    (hu : IsProx f u pu) (hv : IsProx f v pv) : sqNorm (pu - pv) ≤ sqNorm (u - v) := by
  have h1 := prox_firmly_nonexpansive hf hu hv
  have h2 := two_dot_le (u - v) (pu - pv)
  linarith

/-- The prox of a convex function is unique. -/
theorem prox_unique (hf : IsConvexFn f) {v p q : Fin d → ℝ} (hp : IsProx f v p)
    (hq : IsProx f v q) : p = q := by
  have h := prox_firmly_nonexpansive hf hp hq
  rw [sub_self, dot_zero_l] at h
  exact eq_of_sqNorm_sub_le_zero h

/-- **Prox fixed points are exactly the global minimizers.** -/
theorem prox_fixed_iff (hf : IsConvexFn f) (x : Fin d → ℝ) : IsProx f x x ↔ ∀ u, f x ≤ f u := by
  constructor
  · intro h u
    have := prox_subgrad hf h u
    rw [sub_self, dot_zero_l] at this; linarith
  · intro h u
    rw [sub_self, sqNorm_zero_eq]
    linarith [h u, sqNorm_nonneg (u - x)]

/-- The prox of the zero function is the identity. -/
theorem prox_zero_fn (v : Fin d → ℝ) : IsProx (fun _ => (0 : ℝ)) v v := by
  intro u; rw [sub_self, sqNorm_zero_eq]; linarith [sqNorm_nonneg (u - v)]

/-- Closed-form prox of `(a/2)‖·‖²` (`a ≥ 0`): shrinkage `v / (1 + a)`. -/
theorem prox_half_sqNorm {a : ℝ} (ha : 0 ≤ a) (v : Fin d → ℝ) :
    IsProx (fun x => (a / 2) * sqNorm x) v ((1 / (1 + a)) • v) := by
  apply isProx_of_subgrad
  intro u
  have h1a : (1 + a) ≠ 0 := (by linarith : (0 : ℝ) < 1 + a).ne'
  have e : v - (1 / (1 + a)) • v = a • ((1 / (1 + a)) • v) := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  rw [e, dot_smul_l]
  set p := (1 / (1 + a)) • v
  have h := sqNorm_sub_e u p
  have h0 : 0 ≤ a * (sqNorm u - 2 * dot u p + sqNorm p) := by
    rw [← h]; exact mul_nonneg ha (sqNorm_nonneg _)
  rw [dot_sub_r, dot_comm p u, dot_self_eq]
  linarith

/-! ## Euclidean projection onto convex sets -/

/-- `p` is a Euclidean projection of `x` onto `C`. -/
def IsProj (C : Set (Fin d → ℝ)) (x p : Fin d → ℝ) : Prop :=
  p ∈ C ∧ ∀ y ∈ C, sqNorm (x - p) ≤ sqNorm (x - y)

variable {C : Set (Fin d → ℝ)}

/-- **Variational characterization of projections**: `⟨x - p, y - p⟩ ≤ 0` for all `y ∈ C`. -/
theorem isProj_iff_variational (hC : Convex ℝ C) (x p : Fin d → ℝ) :
    IsProj C x p ↔ p ∈ C ∧ ∀ y ∈ C, dot (x - p) (y - p) ≤ 0 := by
  constructor
  · rintro ⟨hp, hmin⟩
    refine ⟨hp, fun y hy => ?_⟩
    refine nonpos_of_le_mul_all (A := (1 / 2) * sqNorm (y - p))
      (mul_nonneg (by norm_num) (sqNorm_nonneg _)) ?_
    intro t ht0 ht1
    have hz : (1 - t) • p + t • y ∈ C := hC hp hy (sub_nonneg.2 ht1) ht0.le (by ring)
    have h1 := hmin _ hz
    have e : x - ((1 - t) • p + t • y) = (x - p) - t • (y - p) := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, sqNorm_sub_e (x - p) (t • (y - p)), dot_smul_r, sqNorm_smul_e] at h1
    have key : t * dot (x - p) (y - p) ≤ t * (t * ((1 / 2) * sqNorm (y - p))) := by nlinarith
    exact le_of_mul_le_mul_left key ht0
  · rintro ⟨hp, hvar⟩
    refine ⟨hp, fun y hy => ?_⟩
    have e : x - y = (x - p) - (y - p) := by abel
    rw [e, sqNorm_sub_e (x - p) (y - p)]
    linarith [hvar y hy, sqNorm_nonneg (y - p)]

/-- **Pythagorean inequality** for projections. -/
theorem proj_pythagorean (hC : Convex ℝ C) {x p y : Fin d → ℝ} (hp : IsProj C x p) (hy : y ∈ C) :
    sqNorm (x - p) + sqNorm (p - y) ≤ sqNorm (x - y) := by
  have hv := ((isProj_iff_variational hC x p).mp hp).2 y hy
  have e : x - y = (x - p) - (y - p) := by abel
  rw [e, sqNorm_sub_e (x - p) (y - p), sqNorm_sub_comm p y]
  linarith

/-- **Firm non-expansiveness of projections.** -/
theorem proj_firmly_nonexpansive (hC : Convex ℝ C) {x y p q : Fin d → ℝ} (hp : IsProj C x p)
    (hq : IsProj C y q) : sqNorm (p - q) ≤ dot (x - y) (p - q) := by
  have h1 := ((isProj_iff_variational hC x p).mp hp).2 q hq.1
  have h2 := ((isProj_iff_variational hC y q).mp hq).2 p hp.1
  have e := firm_identity x p y q
  linarith

/-- Projections are 1-Lipschitz. -/
theorem proj_lipschitz (hC : Convex ℝ C) {x y p q : Fin d → ℝ} (hp : IsProj C x p)
    (hq : IsProj C y q) : sqNorm (p - q) ≤ sqNorm (x - y) := by
  have h1 := proj_firmly_nonexpansive hC hp hq
  have h2 := two_dot_le (x - y) (p - q)
  linarith

/-- Projections onto convex sets are unique. -/
theorem proj_unique (hC : Convex ℝ C) {x p q : Fin d → ℝ} (hp : IsProj C x p) (hq : IsProj C x q) :
    p = q := by
  have h := proj_firmly_nonexpansive hC hp hq
  rw [sub_self, dot_zero_l] at h
  exact eq_of_sqNorm_sub_le_zero h

/-- Points of `C` are their own projections. -/
theorem proj_self {x : Fin d → ℝ} (hx : x ∈ C) : IsProj C x x :=
  ⟨hx, fun y _ => by rw [sub_self, sqNorm_zero_eq]; exact sqNorm_nonneg _⟩

theorem proj_self_iff (x : Fin d → ℝ) : IsProj C x x ↔ x ∈ C :=
  ⟨fun h => h.1, proj_self⟩

/-- Projection is idempotent. -/
theorem proj_idem {x p : Fin d → ℝ} (hp : IsProj C x p) : IsProj C p p := proj_self hp.1

/-- The nonnegative orthant. -/
def orthant : Set (Fin d → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem orthant_convex : Convex ℝ (orthant : Set (Fin d → ℝ)) := by
  intro x hx y hy a b ha hb _ i
  have hx' : ∀ i, 0 ≤ x i := hx
  have hy' : ∀ i, 0 ≤ y i := hy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx' i)) (mul_nonneg hb (hy' i))

/-- **Projection onto the nonnegative orthant** is coordinatewise `max (x i) 0`. -/
theorem orthant_proj (x : Fin d → ℝ) : IsProj orthant x (fun i => max (x i) 0) := by
  refine ⟨show ∀ i, 0 ≤ max (x i) 0 from fun i => le_max_right _ _, fun y hy => ?_⟩
  have hy' : ∀ i, 0 ≤ y i := hy
  rw [sqNorm_eq_sum_sq, sqNorm_eq_sum_sq]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  rcases le_total 0 (x i) with h | h
  · rw [max_eq_left h, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
  · rw [max_eq_right h]; nlinarith [hy' i]

/-! ## Fenchel conjugates -/

/-- `fs` is the Fenchel conjugate of `f` (variational specification: an upper bound of
`⟨x, s⟩ - f x` that is below every other upper bound). -/
def IsFenchelConj (f fs : (Fin d → ℝ) → ℝ) : Prop :=
  (∀ x s, dot x s ≤ f x + fs s) ∧ ∀ s M, (∀ x, dot x s - f x ≤ M) → fs s ≤ M

/-- `s` is a subgradient of `f` at `x`. -/
def IsSubgrad (f : (Fin d → ℝ) → ℝ) (x s : Fin d → ℝ) : Prop :=
  ∀ y, f x + dot s (y - x) ≤ f y

/-- **Fenchel-Young inequality.** -/
theorem fenchel_young {fs : (Fin d → ℝ) → ℝ} (h : IsFenchelConj f fs) (x s : Fin d → ℝ) :
    dot x s ≤ f x + fs s := h.1 x s

/-- The Fenchel conjugate is unique. -/
theorem fenchelConj_unique {fs ft : (Fin d → ℝ) → ℝ} (h1 : IsFenchelConj f fs)
    (h2 : IsFenchelConj f ft) : fs = ft := by
  funext s
  exact le_antisymm (h1.2 s _ fun x => by linarith [h2.1 x s])
    (h2.2 s _ fun x => by linarith [h1.1 x s])

/-- **Fenchel-Young equality case**: equality iff `s` is a subgradient of `f` at `x`. -/
theorem fenchel_young_eq_iff {fs : (Fin d → ℝ) → ℝ} (h : IsFenchelConj f fs) (x s : Fin d → ℝ) :
    dot x s = f x + fs s ↔ IsSubgrad f x s := by
  constructor
  · intro heq y
    have := h.1 y s
    rw [dot_sub_r, dot_comm s y, dot_comm s x]; linarith
  · intro hs
    have hle : fs s ≤ dot x s - f x := h.2 s _ fun y => by
      have := hs y
      rw [dot_sub_r, dot_comm s y, dot_comm s x] at this; linarith
    linarith [h.1 x s]

/-- At a subgradient the conjugate value is `⟨x, s⟩ - f x`. -/
theorem fenchelConj_eq_of_subgrad {fs : (Fin d → ℝ) → ℝ} (h : IsFenchelConj f fs) {x s : Fin d → ℝ}
    (hs : IsSubgrad f x s) : fs s = dot x s - f x := by
  have := (fenchel_young_eq_iff h x s).mpr hs; linarith

/-- Gradients of first-order convex functions are subgradients. -/
theorem isSubgrad_of_convexFO (hc : IsConvexFO f g) (x : Fin d → ℝ) : IsSubgrad f x (g x) :=
  hc x

/-- Fenchel-Young holds with equality at `s = g x`. -/
theorem fenchel_young_grad {fs : (Fin d → ℝ) → ℝ} (h : IsFenchelConj f fs) (hc : IsConvexFO f g)
    (x : Fin d → ℝ) : dot x (g x) = f x + fs (g x) :=
  (fenchel_young_eq_iff h x (g x)).mpr (isSubgrad_of_convexFO hc x)

/-- **`(1/2)‖·‖²` is self-conjugate.** -/
theorem half_sqNorm_conj :
    IsFenchelConj (fun x : Fin d → ℝ => (1 / 2) * sqNorm x) (fun s => (1 / 2) * sqNorm s) := by
  refine ⟨fun x s => ?_, fun s M hM => ?_⟩
  · dsimp only; linarith [two_dot_le x s]
  · have := hM s; dsimp only at this ⊢; rw [dot_self_eq] at this; linarith

/-- Fenchel-Young equality for `(1/2)‖·‖²` holds iff `s = x`. -/
theorem half_sqNorm_young_eq_iff (x s : Fin d → ℝ) :
    dot x s = (1 / 2) * sqNorm x + (1 / 2) * sqNorm s ↔ s = x := by
  constructor
  · intro h
    have e := sqNorm_sub_e x s
    exact (eq_of_sqNorm_sub_le_zero (by linarith)).symm
  · rintro rfl; rw [dot_self_eq]; ring

/-- Conjugate of `(a/2)‖·‖²` (`a > 0`) is `‖·‖²/(2a)`. -/
theorem scaled_sqNorm_conj {a : ℝ} (ha : 0 < a) :
    IsFenchelConj (fun x : Fin d → ℝ => (a / 2) * sqNorm x) (fun s => (1 / (2 * a)) * sqNorm s) := by
  refine ⟨fun x s => ?_, fun s M hM => ?_⟩
  · dsimp only; rw [dot_comm]; linarith [dot_le_weighted ha s x]
  · have := hM ((1 / a) • s)
    dsimp only at this ⊢
    rw [dot_smul_l, sqNorm_smul_e, dot_self_eq] at this
    have e : 1 / a * sqNorm s - a / 2 * ((1 / a) ^ 2 * sqNorm s) = 1 / (2 * a) * sqNorm s := by
      field_simp; ring
    linarith

/-- Fenchel-Young equality for `(a/2)‖·‖²` at `s = a x`. -/
theorem scaled_sqNorm_young_eq {a : ℝ} (ha : 0 < a) (x : Fin d → ℝ) :
    dot x (a • x) = (a / 2) * sqNorm x + (1 / (2 * a)) * sqNorm (a • x) := by
  rw [dot_smul_r, sqNorm_smul_e, dot_self_eq]
  field_simp; ring

/-- **Fenchel-Young for `exp`**: `x s ≤ eˣ + (s log s - s)` for `s > 0`. -/
theorem exp_young (x : ℝ) {s : ℝ} (hs : 0 < s) : x * s ≤ Real.exp x + (s * Real.log s - s) := by
  have h := Real.add_one_le_exp (x - Real.log s)
  rw [Real.exp_sub, Real.exp_log hs, le_div_iff₀ hs] at h
  nlinarith

/-- `s log s - s` is the least upper bound of `x s - eˣ` (`s > 0`). -/
theorem exp_conj_le {s M : ℝ} (hs : 0 < s) (hM : ∀ x, x * s - Real.exp x ≤ M) :
    s * Real.log s - s ≤ M := by
  have := hM (Real.log s)
  rw [Real.exp_log hs] at this; linarith

/-- The supremum `s log s - s` is attained at `x = log s`. -/
theorem exp_conj_attained {s : ℝ} (hs : 0 < s) :
    Real.log s * s - Real.exp (Real.log s) = s * Real.log s - s := by
  rw [Real.exp_log hs]; ring

/-- **Exp Fenchel-Young equality** iff `x = log s`. -/
theorem exp_young_eq_iff (x : ℝ) {s : ℝ} (hs : 0 < s) :
    x * s = Real.exp x + (s * Real.log s - s) ↔ x = Real.log s := by
  constructor
  · intro h
    by_contra hne
    have h1 := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
    rw [Real.exp_sub, Real.exp_log hs, lt_div_iff₀ hs] at h1
    nlinarith
  · rintro rfl; rw [Real.exp_log hs]; ring

/-- `exp* (0) = 0`: `-eˣ` has supremum `0`. -/
theorem exp_conj_zero {M : ℝ} (hM : ∀ x, x * 0 - Real.exp x ≤ M) : 0 ≤ M := by
  by_contra h0
  have hM0 : M < 0 := lt_of_not_ge h0
  have := hM (Real.log (-M / 2))
  rw [Real.exp_log (by linarith)] at this; linarith

/-- `exp* (s) = +∞` for `s < 0`: `x s - eˣ` is unbounded above. -/
theorem exp_conj_neg_unbounded {s : ℝ} (hs : s < 0) (M : ℝ) : ∃ x, M < x * s - Real.exp x := by
  refine ⟨(|M| + 2) / s, ?_⟩
  have hx : (|M| + 2) / s < 0 := div_neg_of_pos_of_neg (by positivity) hs
  have h1 : Real.exp ((|M| + 2) / s) ≤ 1 := Real.exp_le_one_iff.mpr hx.le
  rw [div_mul_cancel₀ _ hs.ne]
  linarith [le_abs_self M]

/-! ## Concrete examples -/

/-- `f(x) = (1/2)(4 x₀² + x₁²)`. -/
def exF (x : Fin 2 → ℝ) : ℝ := (1 / 2) * (4 * x 0 ^ 2 + x 1 ^ 2)

/-- Its gradient `(4 x₀, x₁)`. -/
def exG (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![4 * x 0, x 1]

theorem dot_fin2 (u v : Fin 2 → ℝ) : dot u v = u 0 * v 0 + u 1 * v 1 := by
  simp [dot, Fin.sum_univ_two]

theorem sqNorm_fin2 (u : Fin 2 → ℝ) : sqNorm u = u 0 ^ 2 + u 1 ^ 2 := by
  rw [sqNorm_eq_sum_sq, Fin.sum_univ_two]

theorem exG_apply (x : Fin 2 → ℝ) : exG x 0 = 4 * x 0 ∧ exG x 1 = x 1 := by
  simp [exG]

theorem ex_stronglyConvex : IsStronglyConvex exF exG 1 := by
  intro x y
  simp only [exF, dot_fin2, sqNorm_fin2, Pi.sub_apply, (exG_apply x).1, (exG_apply x).2]
  nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]

theorem ex_smooth : IsLSmooth exF exG 4 := by
  intro x y
  simp only [exF, dot_fin2, sqNorm_fin2, Pi.sub_apply, (exG_apply x).1, (exG_apply x).2]
  nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]

theorem ex_convex : IsConvexFO exF exG := convex_of_stronglyConvex zero_le_one ex_stronglyConvex

theorem ex_PL : IsPL exF exG 1 0 := by
  intro x
  simp only [exF, sqNorm_fin2, (exG_apply x).1, (exG_apply x).2]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem ex_nonneg (y : Fin 2 → ℝ) : exF 0 ≤ exF y := by
  simp only [exF, Pi.zero_apply]; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

theorem exG_zero : exG 0 = 0 := by
  ext i; fin_cases i <;> simp [exG]

/-- Condition number `κ = L/μ`. -/
def condNum (L μ : ℝ) : ℝ := L / μ

theorem ex_condNum : condNum 4 1 = 4 := by norm_num [condNum]

theorem ex_cocoercive : IsCoCoercive exG 4 :=
  cocoercive_of_smooth_convex ex_convex ex_smooth (by norm_num)

theorem ex_mu_le_L : (1 : ℝ) ≤ 4 :=
  le_of_stronglyConvex_smooth (by norm_num) ex_stronglyConvex ex_smooth

/-- Exact GD step at `η = 1/4`: `(x₀, x₁) ↦ (0, (3/4) x₁)`. -/
theorem ex_gd_quarter (x : Fin 2 → ℝ) : gdStep exG (1 / 4) x = ![0, (3 / 4) * x 1] := by
  ext i; fin_cases i <;> simp [gdStep, exG]; ring

/-- Contraction factor `3/4 = 1 - μη` at `η = 1/L = 1/4` (from the general theorem). -/
theorem ex_gd_quarter_contract (x : Fin 2 → ℝ) :
    sqNorm (gdStep exG (1 / 4) x) ≤ (3 / 4) * sqNorm x := by
  have h := gd_sc_step (η := 1 / 4) (L := 4) zero_le_one ex_stronglyConvex ex_smooth (by norm_num) (by norm_num)
    (by norm_num) exG_zero x
  have e : (1 - 1 * (1 / 4 : ℝ)) = 3 / 4 := by norm_num
  rwa [e, sub_zero, sub_zero] at h

/-- The exact value `‖x⁺‖² = (9/16) x₁²`. -/
theorem ex_gd_quarter_exact (x : Fin 2 → ℝ) :
    sqNorm (gdStep exG (1 / 4) x) = (9 / 16) * x 1 ^ 2 := by
  rw [ex_gd_quarter, sqNorm_fin2]; simp; ring

/-- Exact sharp-Nesterov step at `η = 2/(L + μ) = 2/5`: `x ↦ (-(3/5) x₀, (3/5) x₁)`. -/
theorem ex_gd_nesterov (x : Fin 2 → ℝ) :
    gdStep exG (2 / 5) x = ![-(3 / 5) * x 0, (3 / 5) * x 1] := by
  ext i; fin_cases i <;> simp [gdStep, exG] <;> ring

/-- Exact contraction `(3/5)² = 9/25`: the Nesterov rate is attained. -/
theorem ex_gd_nesterov_exact (x : Fin 2 → ℝ) :
    sqNorm (gdStep exG (2 / 5) x) = (9 / 25) * sqNorm x := by
  rw [ex_gd_nesterov, sqNorm_fin2, sqNorm_fin2]; simp; ring

/-- The general sharp-Nesterov theorem specialized to `μ = 1`, `L = 4`. -/
theorem ex_gd_nesterov_contract (x : Fin 2 → ℝ) :
    sqNorm (gdStep exG (2 / 5) x) ≤ (9 / 25) * sqNorm x := by
  have h := gd_nesterov_step (μ := 1) (L := 4) (by norm_num) (by norm_num) ex_stronglyConvex
    ex_smooth exG_zero x
  have e1 : (2 : ℝ) / (4 + 1) = 2 / 5 := by norm_num
  have e2 : (((4 : ℝ) - 1) / (4 + 1)) ^ 2 = 9 / 25 := by norm_num
  rwa [e1, e2, sub_zero, sub_zero] at h

theorem ex_gd_nesterov_rate (x0 : Fin 2 → ℝ) (T : ℕ) :
    sqNorm (gdIter exG (2 / 5) x0 T) ≤ (3 / 5) ^ (2 * T) * sqNorm x0 := by
  have h := gd_nesterov_rate (μ := 1) (L := 4) (by norm_num) (by norm_num) ex_stronglyConvex
    ex_smooth exG_zero x0 T
  have e1 : (2 : ℝ) / (4 + 1) = 2 / 5 := by norm_num
  have e2 : ((4 : ℝ) - 1) / (4 + 1) = 3 / 5 := by norm_num
  rwa [e1, e2, sub_zero, sub_zero] at h

/-- PL linear rate on the example at `η = 1/4`: `f x_T ≤ (3/4)^T f x₀`. -/
theorem ex_PL_rate (x0 : Fin 2 → ℝ) (T : ℕ) :
    exF (gdIter exG (1 / 4) x0 T) ≤ (3 / 4) ^ T * exF x0 := by
  have h := gd_PL_rate (η := 1 / 4) ex_smooth (by norm_num) ex_PL (by norm_num) (by norm_num) (by norm_num) x0 T
  have e : (1 - 1 * (1 / 4 : ℝ)) = 3 / 4 := by norm_num
  rwa [e, sub_zero, sub_zero] at h

/-- Convex `O(1/T)` rate on the example: `f x_T ≤ 4‖x₀‖²/(2T)`. -/
theorem ex_convex_rate (x0 : Fin 2 → ℝ) {T : ℕ} (hT : 0 < T) :
    exF (gdIter exG (1 / 4) x0 T) ≤ 4 * sqNorm x0 / (2 * T) := by
  have h := gd_convex_rate_inv ex_convex ex_smooth (by norm_num) 0 x0 hT
  have h0 : exF 0 = 0 := by simp [exF]
  rwa [h0, sub_zero, sub_zero] at h

theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Optimal subgradient step at `R = 2`, `G = 1`, `T = 4`: `η = R/(G√T) = 1`. -/
theorem ex_subgrad_eta : (2 : ℝ) / (1 * √((4 : ℕ) : ℝ)) = 1 := by
  rw [Nat.cast_ofNat, sqrt_four]; norm_num

/-- ... with suboptimality bound `R G/√T = 1`. -/
theorem ex_subgrad_bound : (2 : ℝ) * 1 / √((4 : ℕ) : ℝ) = 1 := by
  rw [Nat.cast_ofNat, sqrt_four]; norm_num

/-- Subgradient example: `G = 1`, `‖x₀ - x*‖ ≤ 2`, `T = 4`, `η = 1` gives a best iterate within 1. -/
theorem ex_subgrad_best (hc : IsConvexFO f g) (hG : ∀ x, sqNorm (g x) ≤ 1 ^ 2)
    (xs x0 : Fin d → ℝ) (h0 : sqNorm (x0 - xs) ≤ 2 ^ 2) :
    ∃ t < 4, f (gdIter g 1 x0 t) - f xs ≤ 1 := by
  have h := subgrad_optimal_best hc (R := 2) (G := 1) (by norm_num) (by norm_num) hG xs x0 h0
    (T := 4) (by norm_num)
  rwa [ex_subgrad_eta, ex_subgrad_bound] at h

/-- Orthant projection example: `Π(1, -2) = (1, 0)`. -/
theorem ex_orthant_proj : IsProj orthant ![(1 : ℝ), -2] ![1, 0] := by
  have h := orthant_proj ![(1 : ℝ), -2]
  have e : (fun i => max (![(1 : ℝ), -2] i) 0) = ![1, 0] := by
    ext i; fin_cases i <;> norm_num
  rwa [e] at h

/-- Firm non-expansiveness on the orthant example against `Π(0, 0) = (0, 0)`. -/
theorem ex_orthant_firm :
    sqNorm (![(1 : ℝ), 0] - 0) ≤ dot (![(1 : ℝ), -2] - 0) (![1, 0] - 0) :=
  proj_firmly_nonexpansive orthant_convex ex_orthant_proj (proj_self fun _ => le_rfl)

/-- Fenchel-Young equality for `(1/2)‖·‖²` at `x = s = (1, 2)`: `5 = 5/2 + 5/2`. -/
theorem ex_young_half : dot ![(1 : ℝ), 2] ![1, 2] = (1 / 2) * sqNorm ![(1 : ℝ), 2]
    + (1 / 2) * sqNorm ![(1 : ℝ), 2] := by
  rw [dot_fin2, sqNorm_fin2]; norm_num

/-- Fenchel-Young for `exp` is tight at `x = 0`, `s = 1`. -/
theorem ex_exp_young_eq : (0 : ℝ) * 1 = Real.exp 0 + (1 * Real.log 1 - 1) := by
  simp

/-- `exp* (1) = -1`. -/
theorem ex_exp_conj_one : (1 : ℝ) * Real.log 1 - 1 = -1 := by simp

/-- Prox of `(1/2)‖·‖²` halves the input. -/
theorem ex_prox_half (v : Fin d → ℝ) :
    IsProx (fun x => (1 / 2) * sqNorm x) v ((1 / 2 : ℝ) • v) := by
  have h := prox_half_sqNorm (a := 1) zero_le_one v
  norm_num at h ⊢; exact h

end

end StatKit.ConvexOptimization

