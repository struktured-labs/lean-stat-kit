import Mathlib

/-!
# StatKit.StochasticApproximation: gradient descent, SGD rates, Robbins-Monro

Exact, finite-dimensional convergence theory of (stochastic) gradient methods on `Fin d → ℝ`:

* Euclidean geometry (`innerProd`, `sqNorm`), `L`-smoothness, `μ`-strong convexity, and the
  Polyak-Łojasiewicz inequality `2 μ (f x - f x⋆) ≤ ‖∇f x‖²` derived from strong convexity;
* deterministic gradient descent: the descent lemma, one-step and `T`-step geometric contraction
  `f x_T - f x⋆ ≤ (1 - μ η) ^ T (f x_0 - f x⋆)` for `0 < η ≤ 1 / L`;
* exact mini-batch variance reduction `Var(ḡ_B) = σ² / B` for pairwise independent gradients;
* constant-step SGD: the linear recursion bound `r_T ≤ (1 - α) ^ T r_0 + c / α`, its asymptotic
  noise floor `c / α`, the exact one-step distance identity and the `η σ² / μ` floor;
* diminishing steps `2 / (t + 2)`: the `O(1 / T)` rate `r_T ≤ max r_0 C / (T + 1)`;
* convex SGD with averaging: the telescoped `O(1 / √T)` bound, the optimal step size and its
  exact value `√(d_0 G² / T)`, and optimality by AM-GM;
* Robbins-Monro steps `c / (t + 1)`: not summable but square summable (geometric steps are
  summable), and the exact identity Robbins-Monro iterate = running sample mean;
* concrete numerical examples.
-/

namespace StatKit.StochasticApproximation

open Finset Filter MeasureTheory ProbabilityTheory

noncomputable section

variable {d : ℕ}

/-! ## Euclidean geometry on `Fin d → ℝ` -/

/-- Euclidean inner product. -/
def innerProd (u v : Fin d → ℝ) : ℝ := ∑ i, u i * v i

/-- Squared Euclidean norm. -/
def sqNorm (v : Fin d → ℝ) : ℝ := innerProd v v

theorem innerProd_comm (u v : Fin d → ℝ) : innerProd u v = innerProd v u := by
  unfold innerProd; exact sum_congr rfl (fun i _ => mul_comm _ _)

theorem innerProd_add_left (u w v : Fin d → ℝ) :
    innerProd (u + w) v = innerProd u v + innerProd w v := by
  simp [innerProd, add_mul, sum_add_distrib]

theorem innerProd_add_right (u v w : Fin d → ℝ) :
    innerProd u (v + w) = innerProd u v + innerProd u w := by
  simp [innerProd, mul_add, sum_add_distrib]

theorem innerProd_sub_left (u w v : Fin d → ℝ) :
    innerProd (u - w) v = innerProd u v - innerProd w v := by
  simp [innerProd, sub_mul, sum_sub_distrib]

theorem innerProd_sub_right (u v w : Fin d → ℝ) :
    innerProd u (v - w) = innerProd u v - innerProd u w := by
  simp [innerProd, mul_sub, sum_sub_distrib]

theorem innerProd_smul_left (a : ℝ) (u v : Fin d → ℝ) :
    innerProd (a • u) v = a * innerProd u v := by
  simp [innerProd, mul_sum, mul_assoc]

theorem innerProd_smul_right (a : ℝ) (u v : Fin d → ℝ) :
    innerProd u (a • v) = a * innerProd u v := by
  rw [innerProd_comm, innerProd_smul_left, innerProd_comm]

theorem innerProd_zero_left (v : Fin d → ℝ) : innerProd 0 v = 0 := by simp [innerProd]

theorem sqNorm_nonneg (v : Fin d → ℝ) : 0 ≤ sqNorm v := by
  unfold sqNorm innerProd; exact sum_nonneg (fun i _ => mul_self_nonneg _)

theorem sqNorm_zero : sqNorm (0 : Fin d → ℝ) = 0 := by simp [sqNorm, innerProd]

theorem sqNorm_sub (u v : Fin d → ℝ) :
    sqNorm (u - v) = sqNorm u - 2 * innerProd u v + sqNorm v := by
  unfold sqNorm
  rw [innerProd_sub_left, innerProd_sub_right, innerProd_sub_right, innerProd_comm v u]
  ring

theorem sqNorm_add (u v : Fin d → ℝ) :
    sqNorm (u + v) = sqNorm u + 2 * innerProd u v + sqNorm v := by
  unfold sqNorm
  rw [innerProd_add_left, innerProd_add_right, innerProd_add_right, innerProd_comm v u]
  ring

theorem sqNorm_smul (a : ℝ) (v : Fin d → ℝ) : sqNorm (a • v) = a ^ 2 * sqNorm v := by
  unfold sqNorm
  rw [innerProd_smul_left, innerProd_smul_right]
  ring

theorem sqNorm_neg (v : Fin d → ℝ) : sqNorm (-v) = sqNorm v := by
  have : -v = (-1 : ℝ) • v := by simp
  rw [this, sqNorm_smul]; ring

/-- Cauchy-Schwarz-type bound `2 ⟨u, v⟩ ≤ ‖u‖² + ‖v‖²`. -/
theorem two_innerProd_le (u v : Fin d → ℝ) : 2 * innerProd u v ≤ sqNorm u + sqNorm v := by
  have h := sqNorm_nonneg (u - v)
  rw [sqNorm_sub] at h
  linarith

/-! ## Smoothness, strong convexity, Polyak-Łojasiewicz -/

/-- `L`-smoothness (quadratic upper bound) of `f` with gradient `g`. -/
def IsSmooth (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) (L : ℝ) : Prop :=
  ∀ x y, f y ≤ f x + innerProd (g x) (y - x) + (L / 2) * sqNorm (y - x)

/-- `μ`-strong convexity (quadratic lower bound) of `f` with gradient `g`. -/
def IsStronglyConvex (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) (mu : ℝ) : Prop :=
  ∀ x y, f y ≥ f x + innerProd (g x) (y - x) + (mu / 2) * sqNorm (y - x)

variable {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin d → ℝ)} {L mu eta : ℝ}

/-- The quadratic lower bound `⟨g, z⟩ + (μ/2) ‖z‖² ≥ -‖g‖² / (2μ)`, in multiplied form. -/
theorem quad_lower (mu : ℝ) (v z : Fin d → ℝ) :
    -sqNorm v ≤ 2 * mu * innerProd v z + mu ^ 2 * sqNorm z := by
  have h := sqNorm_nonneg (v + mu • z)
  rw [sqNorm_add, sqNorm_smul, innerProd_smul_right] at h
  nlinarith

/-- **Polyak-Łojasiewicz inequality** from strong convexity: `2 μ (f x - f x⋆) ≤ ‖∇f x‖²`. -/
theorem pl_of_strongly_convex (hsc : IsStronglyConvex f g mu) (hmu : 0 < mu)
    (x xstar : Fin d → ℝ) : 2 * mu * (f x - f xstar) ≤ sqNorm (g x) := by
  have h1 := hsc x xstar
  have h2 := quad_lower mu (g x) (xstar - x)
  nlinarith [mul_le_mul_of_nonneg_left h1 hmu.le]

/-- If `μ > L`, a function both `L`-smooth and `μ`-strongly convex forces every vector to have
zero norm (the space is trivial). -/
theorem sqNorm_eq_zero_of_lt (hs : IsSmooth f g L) (hsc : IsStronglyConvex f g mu) (h : L < mu)
    (v : Fin d → ℝ) : sqNorm v = 0 := by
  have h1 := hs 0 v
  have h2 := hsc 0 v
  have hs0 : sqNorm (v - 0) ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.mpr h) hc]
  rw [sub_zero] at hs0
  exact le_antisymm hs0 (sqNorm_nonneg v)

/-- `μ ≤ L` whenever some vector has nonzero norm. -/
theorem mu_le_L (hs : IsSmooth f g L) (hsc : IsStronglyConvex f g mu)
    (hne : ∃ v : Fin d → ℝ, sqNorm v ≠ 0) : mu ≤ L := by
  by_contra h
  push Not at h
  obtain ⟨v, hv⟩ := hne
  exact hv (sqNorm_eq_zero_of_lt hs hsc h v)

/-! ## Deterministic gradient descent -/

theorem gd_step_sub (x : Fin d → ℝ) (eta : ℝ) (v : Fin d → ℝ) :
    x - eta • v - x = (-eta) • v := by
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Descent lemma**: `f (x - η ∇f x) - f x ≤ -(η / 2) ‖∇f x‖²` for `0 < η ≤ 1 / L`. -/
theorem gd_descent (hs : IsSmooth f g L) (hL : 0 < L) (heta : 0 < eta) (heta1 : eta ≤ 1 / L)
    (x : Fin d → ℝ) : f (x - eta • g x) - f x ≤ -(eta / 2) * sqNorm (g x) := by
  have h := hs x (x - eta • g x)
  rw [gd_step_sub, innerProd_smul_right, sqNorm_smul] at h
  have hLe : eta * L ≤ 1 := by rwa [le_div_iff₀ hL] at heta1
  have hn := sqNorm_nonneg (g x)
  unfold sqNorm at h hn ⊢
  nlinarith [mul_le_mul_of_nonneg_left hLe (mul_nonneg heta.le hn)]

/-- **One-step GD contraction** via PL: `f x⁺ - f x⋆ ≤ (1 - μ η) (f x - f x⋆)`. -/
theorem gd_one_step_contract (hs : IsSmooth f g L) (hsc : IsStronglyConvex f g mu)
    (hL : 0 < L) (hmu : 0 < mu) (heta : 0 < eta) (heta1 : eta ≤ 1 / L) (x xstar : Fin d → ℝ) :
    f (x - eta • g x) - f xstar ≤ (1 - mu * eta) * (f x - f xstar) := by
  have h1 := gd_descent hs hL heta heta1 x
  have h2 := pl_of_strongly_convex hsc hmu x xstar
  nlinarith [mul_le_mul_of_nonneg_left h2 heta.le]

/-- Gradient-descent iterates `x_{t+1} = x_t - η ∇f x_t`. -/
def gdIter (g : (Fin d → ℝ) → (Fin d → ℝ)) (eta : ℝ) : ℕ → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, x => x
  | T + 1, x => gdIter g eta T x - eta • g (gdIter g eta T x)

theorem gdIter_zero (x0 : Fin d → ℝ) : gdIter g eta 0 x0 = x0 := rfl

theorem gdIter_succ (T : ℕ) (x0 : Fin d → ℝ) :
    gdIter g eta (T + 1) x0 = gdIter g eta T x0 - eta • g (gdIter g eta T x0) := rfl

/-- GD never increases `f` (`0 < η ≤ 1 / L`). -/
theorem gd_monotone (hs : IsSmooth f g L) (hL : 0 < L) (heta : 0 < eta) (heta1 : eta ≤ 1 / L)
    (T : ℕ) (x0 : Fin d → ℝ) : f (gdIter g eta (T + 1) x0) ≤ f (gdIter g eta T x0) := by
  have h := gd_descent hs hL heta heta1 (gdIter g eta T x0)
  have hn := sqNorm_nonneg (g (gdIter g eta T x0))
  rw [gdIter_succ]
  nlinarith [mul_nonneg heta.le hn]

/-- **Linear convergence of GD**: `f x_T - f x⋆ ≤ (1 - μ η) ^ T (f x_0 - f x⋆)`. -/
theorem gd_linear_rate (hs : IsSmooth f g L) (hsc : IsStronglyConvex f g mu)
    (hL : 0 < L) (hmu : 0 < mu) (heta : 0 < eta) (heta1 : eta ≤ 1 / L) (T : ℕ)
    (x0 xstar : Fin d → ℝ) :
    f (gdIter g eta T x0) - f xstar ≤ (1 - mu * eta) ^ T * (f x0 - f xstar) := by
  by_cases hme : mu * eta ≤ 1
  · induction T with
    | zero => simp [gdIter_zero]
    | succ T ih =>
      calc f (gdIter g eta (T + 1) x0) - f xstar
          ≤ (1 - mu * eta) * (f (gdIter g eta T x0) - f xstar) := by
            rw [gdIter_succ]; exact gd_one_step_contract hs hsc hL hmu heta heta1 _ xstar
        _ ≤ (1 - mu * eta) * ((1 - mu * eta) ^ T * (f x0 - f xstar)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - mu * eta) ^ (T + 1) * (f x0 - f xstar) := by ring
  · push Not at hme
    have hLe : eta * L ≤ 1 := by rwa [le_div_iff₀ hL] at heta1
    have hlt : L < mu := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc heta.le]
    have hfle : ∀ x y, f x ≤ f y := by
      intro x y
      have h := pl_of_strongly_convex hsc hmu x y
      rw [sqNorm_eq_zero_of_lt hs hsc hlt (g x)] at h
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hmu (sub_pos.mpr hc)]
    have h0 : f x0 - f xstar = 0 := by linarith [hfle x0 xstar, hfle xstar x0]
    rw [h0, mul_zero]
    linarith [hfle (gdIter g eta T x0) xstar]

/-- At `η = 1 / L` the GD contraction factor is `1 - μ / L`. -/
theorem gd_linear_rate_inv_L (hs : IsSmooth f g L) (hsc : IsStronglyConvex f g mu)
    (hL : 0 < L) (hmu : 0 < mu) (T : ℕ) (x0 xstar : Fin d → ℝ) :
    f (gdIter g (1 / L) T x0) - f xstar ≤ (1 - mu / L) ^ T * (f x0 - f xstar) := by
  have h := gd_linear_rate hs hsc hL hmu (by positivity) le_rfl T x0 xstar
  rwa [mul_one_div] at h

/-! ## Mini-batch variance reduction -/

section MiniBatch
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Exact mini-batch variance**: the average of `B` pairwise independent `L²` gradients with
common variance `σ2` has variance `σ2 / B`. -/
theorem minibatch_var [IsProbabilityMeasure μ] {B : ℕ} (hB : 0 < B) {X : Fin B → Ω → ℝ}
    (hL : ∀ b, MemLp (X b) 2 μ) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {σ2 : ℝ} (hvar : ∀ b, Var[X b; μ] = σ2) :
    Var[fun ω => (∑ b, X b ω) / (B : ℝ); μ] = σ2 / B := by
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hfun : (fun ω => (∑ b, X b ω) / (B : ℝ)) = fun ω => (B : ℝ)⁻¹ * (∑ b, X b) ω := by
    funext ω; rw [Finset.sum_apply, div_eq_inv_mul]
  rw [hfun, variance_const_mul, IndepFun.variance_sum (fun i _ => hL i) (fun i _ j _ hij => hind hij)]
  simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end MiniBatch

/-- Larger mini-batches never increase the variance `σ2 / B`. -/
theorem minibatch_var_le {σ2 : ℝ} (hσ : 0 ≤ σ2) {B₁ B₂ : ℕ} (hB₁ : 0 < B₁) (h : B₁ ≤ B₂) :
    σ2 / (B₂ : ℝ) ≤ σ2 / (B₁ : ℝ) := by
  have h1 : (0 : ℝ) < B₁ := by exact_mod_cast hB₁
  have h2 : (B₁ : ℝ) ≤ B₂ := by exact_mod_cast h
  exact div_le_div_of_nonneg_left hσ h1 h2

/-- Doubling the batch exactly halves the variance. -/
theorem minibatch_var_double (σ2 : ℝ) {B : ℕ} (hB : 0 < B) :
    σ2 / ((2 * B : ℕ) : ℝ) = (σ2 / B) / 2 := by
  have : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  push_cast
  field_simp

/-! ## Constant-step SGD -/

/-- **Constant-step recursion bound**: `r (t+1) ≤ (1 - α) r t + c` gives
`r T ≤ (1 - α) ^ T r 0 + c / α`. -/
theorem sgd_const_step_rec {r : ℕ → ℝ} {α c : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hc : 0 ≤ c)
    (h : ∀ t, r (t + 1) ≤ (1 - α) * r t + c) (T : ℕ) :
    r T ≤ (1 - α) ^ T * r 0 + c / α := by
  induction T with
  | zero =>
    have := div_nonneg hc hα.le
    simp only [pow_zero, one_mul]; linarith
  | succ T ih =>
    have h1 := h T
    have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα1)
    have hinv := mul_inv_cancel₀ hα.ne'
    have h3 : (1 - α) * ((1 - α) ^ T * r 0 + c / α) + c = (1 - α) ^ (T + 1) * r 0 + c / α := by
      rw [pow_succ, div_eq_mul_inv]
      linear_combination (-c) * hinv
    linarith

/-- The constant-step bound converges to the **noise floor** `c / α`. -/
theorem sgd_noise_floor_tendsto {α c : ℝ} (hα : 0 < α) (hα1 : α < 1) (r0 : ℝ) :
    Tendsto (fun T : ℕ => (1 - α) ^ T * r0 + c / α) atTop (nhds (c / α)) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - α)
    (by linarith : 1 - α < 1)).mul_const r0).add_const (c / α)
  simpa using h

/-- The noise floor `c / α` is nonnegative. -/
theorem noise_floor_nonneg {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) : 0 ≤ c / α :=
  div_nonneg hc hα.le

/-- **Exact one-step SGD distance identity**. -/
theorem sgd_dist_step (x ghat xstar : Fin d → ℝ) (eta : ℝ) :
    sqNorm (x - eta • ghat - xstar)
      = sqNorm (x - xstar) - 2 * eta * innerProd ghat (x - xstar) + eta ^ 2 * sqNorm ghat := by
  have : x - eta • ghat - xstar = (x - xstar) - eta • ghat := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, sqNorm_sub, innerProd_smul_right, sqNorm_smul, innerProd_comm (x - xstar) ghat]
  ring

/-- Under strong monotonicity `⟨g, x - x⋆⟩ ≥ μ ‖x - x⋆‖²` the deterministic part contracts:
the one-step distance is at most `(1 - 2 μ η) ‖x - x⋆‖² + η² ‖ĝ‖²`. -/
theorem sgd_dist_step_le (x ghat xstar : Fin d → ℝ) (heta : 0 ≤ eta)
    (hmon : mu * sqNorm (x - xstar) ≤ innerProd ghat (x - xstar)) :
    sqNorm (x - eta • ghat - xstar)
      ≤ (1 - 2 * mu * eta) * sqNorm (x - xstar) + eta ^ 2 * sqNorm ghat := by
  rw [sgd_dist_step]
  nlinarith [mul_le_mul_of_nonneg_left hmon heta]

/-- **Strongly convex constant-step SGD floor**: `r T ≤ (1 - μ η) ^ T r 0 + η σ2 / μ`. -/
theorem sgd_strongly_convex_floor {r : ℕ → ℝ} {sigma2 : ℝ} (hmu : 0 < mu) (heta : 0 < eta)
    (hme : mu * eta ≤ 1) (hs : 0 ≤ sigma2)
    (h : ∀ t, r (t + 1) ≤ (1 - mu * eta) * r t + eta ^ 2 * sigma2) (T : ℕ) :
    r T ≤ (1 - mu * eta) ^ T * r 0 + eta * sigma2 / mu := by
  have h1 := sgd_const_step_rec (mul_pos hmu heta) hme (by positivity) h T
  have h2 : eta ^ 2 * sigma2 / (mu * eta) = eta * sigma2 / mu := by
    rw [div_eq_div_iff (mul_pos hmu heta).ne' hmu.ne']; ring
  rwa [h2] at h1

/-- The SGD floor `η σ2 / μ` shrinks linearly with the step size. -/
theorem sgd_floor_mono {sigma2 eta1 eta2 : ℝ} (hmu : 0 < mu) (hs : 0 ≤ sigma2)
    (h : eta1 ≤ eta2) : eta1 * sigma2 / mu ≤ eta2 * sigma2 / mu := by
  apply div_le_div_of_nonneg_right _ hmu.le
  exact mul_le_mul_of_nonneg_right h hs

/-! ## Diminishing step size: `O(1 / T)` -/

/-- **Diminishing-step rate**: `r (t+1) ≤ (1 - 2/(t+2)) r t + C/(t+2)²` gives
`r T ≤ max (r 0) C / (T + 1)`. -/
theorem sgd_diminishing_rate {r : ℕ → ℝ} {C : ℝ} (_hC : 0 ≤ C) (hr0 : 0 ≤ r 0)
    (h : ∀ t : ℕ, r (t + 1) ≤ (1 - 2 / ((t : ℝ) + 2)) * r t + C / ((t : ℝ) + 2) ^ 2)
    (T : ℕ) : r T ≤ max (r 0) C / ((T : ℝ) + 1) := by
  set M := max (r 0) C with hM
  have hM0 : 0 ≤ M := le_trans hr0 (le_max_left _ _)
  induction T with
  | zero => simp only [Nat.cast_zero, zero_add, div_one]; exact le_max_left _ _
  | succ T ih =>
    have hs : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have hcoef : 0 ≤ 1 - 2 / ((T : ℝ) + 2) := by
      have : 2 / ((T : ℝ) + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have h1 := h T
    have h2 := mul_le_mul_of_nonneg_left ih hcoef
    have h3 : C / ((T : ℝ) + 2) ^ 2 ≤ M / ((T : ℝ) + 2) ^ 2 := by
      gcongr
      exact le_max_right _ _
    have key : (1 - 2 / ((T : ℝ) + 2)) * (M / ((T : ℝ) + 1)) + M / ((T : ℝ) + 2) ^ 2
        = M / ((T : ℝ) + 2) - M / (((T : ℝ) + 2) ^ 2 * ((T : ℝ) + 1)) := by
      field_simp; ring
    have h4 : 0 ≤ M / (((T : ℝ) + 2) ^ 2 * ((T : ℝ) + 1)) := by positivity
    have h5 : ((T + 1 : ℕ) : ℝ) + 1 = (T : ℝ) + 2 := by push_cast; ring
    rw [h5]
    linarith

/-- The diminishing-step bound tends to `0`. -/
theorem sgd_diminishing_tendsto (M : ℝ) :
    Tendsto (fun T : ℕ => M / ((T : ℝ) + 1)) atTop (nhds 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat M).comp (tendsto_add_atTop_nat 1)
  refine h.congr (fun T => ?_)
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]

/-- The `O(1/T)` bound for a recursion, packaged with convergence of the bound. -/
theorem sgd_diminishing_bound_tendsto {r : ℕ → ℝ} {C : ℝ} :
    Tendsto (fun T : ℕ => max (r 0) C / ((T : ℝ) + 1)) atTop (nhds 0) :=
  sgd_diminishing_tendsto _

/-- The diminishing step `2 / (t + 2)` lies in `(0, 1]`. -/
theorem dim_step_mem (t : ℕ) : 0 < 2 / ((t : ℝ) + 2) ∧ 2 / ((t : ℝ) + 2) ≤ 1 := by
  have hs : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by linarith)]; linarith

/-! ## Convex SGD with averaging: `O(1 / √T)` -/

/-- **Cesàro / Polyak-Ruppert telescoping bound**. -/
theorem sgd_cesaro_avg_bound {Δ dd : ℕ → ℝ} {G2 : ℝ} {T : ℕ} (heta : 0 < eta) (hT : 0 < T)
    (hdT : 0 ≤ dd T)
    (h : ∀ t < T, eta * Δ t ≤ (dd t - dd (t + 1)) / 2 + (eta ^ 2 / 2) * G2) :
    (∑ t ∈ range T, Δ t) / (T : ℝ) ≤ dd 0 / (2 * eta * (T : ℝ)) + eta * G2 / 2 := by
  have hsum : ∑ t ∈ range T, eta * Δ t
      ≤ ∑ t ∈ range T, ((dd t - dd (t + 1)) / 2 + (eta ^ 2 / 2) * G2) :=
    sum_le_sum (fun t ht => h t (mem_range.mp ht))
  rw [← mul_sum, sum_add_distrib, ← sum_div, sum_range_sub', sum_const, card_range,
    nsmul_eq_mul] at hsum
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [div_le_iff₀ hT']
  have e1 : (dd 0 / (2 * eta * T) + eta * G2 / 2) * T = dd 0 / (2 * eta) + eta * G2 * T / 2 := by
    field_simp
  rw [e1]
  apply le_of_mul_le_mul_left _ heta
  have e2 : eta * (dd 0 / (2 * eta) + eta * G2 * T / 2) = dd 0 / 2 + T * (eta ^ 2 / 2 * G2) := by
    field_simp
  rw [e2]
  linarith

/-- Optimal constant step size `√(d0 / (T G2))`. -/
def etaOpt (d0 G2 : ℝ) (T : ℕ) : ℝ := Real.sqrt (d0 / ((T : ℝ) * G2))

section Opt
variable {d0 G2 : ℝ} {T : ℕ}

theorem etaOpt_pos (hd : 0 < d0) (hG : 0 < G2) (hT : 0 < T) : 0 < etaOpt d0 G2 T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  exact Real.sqrt_pos.mpr (by positivity)

theorem etaOpt_sq (hd : 0 < d0) (hG : 0 < G2) (hT : 0 < T) :
    etaOpt d0 G2 T ^ 2 = d0 / ((T : ℝ) * G2) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  exact Real.sq_sqrt (by positivity)

theorem etaOpt_key (hd : 0 < d0) (hG : 0 < G2) (hT : 0 < T) :
    etaOpt d0 G2 T ^ 2 * ((T : ℝ) * G2) = d0 := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [etaOpt_sq hd hG hT]
  field_simp

/-- `√(d0 G2 / T) = η⋆ G2`. -/
theorem sqrt_rate_eq (hd : 0 < d0) (hG : 0 < G2) (hT : 0 < T) :
    Real.sqrt (d0 * G2 / T) = etaOpt d0 G2 T * G2 := by
  have hη := etaOpt_pos hd hG hT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [← Real.sqrt_sq (mul_pos hη hG).le]
  congr 1
  rw [mul_pow, etaOpt_sq hd hG hT]
  field_simp

/-- **Exact value at the optimal step**: `d0/(2 η⋆ T) + η⋆ G2 / 2 = √(d0 G2 / T)`. -/
theorem sgd_etaOpt_value (hd : 0 < d0) (hG : 0 < G2) (hT : 0 < T) :
    d0 / (2 * etaOpt d0 G2 T * T) + etaOpt d0 G2 T * G2 / 2 = Real.sqrt (d0 * G2 / T) := by
  have hη := etaOpt_pos hd hG hT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have key := etaOpt_key hd hG hT
  rw [sqrt_rate_eq hd hG hT]
  have h1 : d0 / (2 * etaOpt d0 G2 T * T) = etaOpt d0 G2 T * G2 / 2 := by
    rw [div_eq_iff (mul_pos (mul_pos two_pos hη) hT').ne']
    linear_combination -key
  rw [h1]; ring

/-- **Optimality of** `η⋆` (AM-GM): every step size gives a bound at least `√(d0 G2 / T)`. -/
theorem sgd_step_opt_le (hd : 0 < d0) (hG : 0 < G2) (hT : 0 < T) (heta : 0 < eta) :
    Real.sqrt (d0 * G2 / T) ≤ d0 / (2 * eta * T) + eta * G2 / 2 := by
  have hη := etaOpt_pos hd hG hT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have key := etaOpt_key hd hG hT
  rw [sqrt_rate_eq hd hG hT]
  set η := etaOpt d0 G2 T
  have h1 : d0 / (2 * eta * T) = η ^ 2 * G2 / (2 * eta) := by
    rw [div_eq_div_iff (mul_pos (mul_pos two_pos heta) hT').ne' (mul_pos two_pos heta).ne']
    linear_combination (-(2 * eta)) * key
  rw [h1]
  have h2 : η ^ 2 * G2 / (2 * eta) + eta * G2 / 2 - η * G2 = G2 * (η - eta) ^ 2 / (2 * eta) := by
    field_simp; ring
  have h3 : 0 ≤ G2 * (η - eta) ^ 2 / (2 * eta) :=
    div_nonneg (mul_nonneg hG.le (sq_nonneg _)) (by linarith)
  linarith

/-- The optimal bound `√(d0 G2 / T)` tends to `0` (`O(1 / √T)`). -/
theorem sgd_sqrt_rate_tendsto (d0 G2 : ℝ) :
    Tendsto (fun T : ℕ => Real.sqrt (d0 * G2 / T)) atTop (nhds 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (d0 * G2)).sqrt
  simpa using h

end Opt

/-! ## Robbins-Monro step sizes -/

/-- Robbins-Monro harmonic step `c / (t + 1)`. -/
def rmStep (c : ℝ) (t : ℕ) : ℝ := c / ((t : ℝ) + 1)

/-- Geometric step `c / 2 ^ t`. -/
def geomStep (c : ℝ) (t : ℕ) : ℝ := c / (2 : ℝ) ^ t

theorem rmStep_pos {c : ℝ} (hc : 0 < c) (t : ℕ) : 0 < rmStep c t := by
  unfold rmStep; positivity

theorem rmStep_antitone {c : ℝ} (hc : 0 ≤ c) : Antitone (rmStep c) := by
  intro s t hst
  unfold rmStep
  have : (s : ℝ) ≤ t := by exact_mod_cast hst
  gcongr

/-- **Robbins-Monro, `∑ η_t = ∞`**: harmonic steps are not summable. -/
theorem robbins_monro_not_summable {c : ℝ} (hc : 0 < c) : ¬ Summable (rmStep c) := by
  intro h
  have h1 : Summable (fun t : ℕ => 1 / ((t : ℝ) + 1)) := by
    refine (h.mul_left (1 / c)).congr (fun t => ?_)
    unfold rmStep
    field_simp
  have h2 : Summable (fun t : ℕ => 1 / (t : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine h1.congr (fun t => ?_)
    push_cast; ring
  exact Real.not_summable_one_div_natCast h2

/-- **Robbins-Monro, `∑ η_t² < ∞`**: harmonic steps are square summable. -/
theorem robbins_monro_sq_summable (c : ℝ) : Summable (fun t => (rmStep c t) ^ 2) := by
  have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr h1
    refine this.congr (fun t => ?_)
    push_cast; ring
  refine (h2.mul_left (c ^ 2)).congr (fun t => ?_)
  rw [rmStep, div_pow, mul_one_div]

/-- Geometric steps are summable (so they violate `∑ η_t = ∞`). -/
theorem geomStep_summable (c : ℝ) : Summable (geomStep c) := by
  refine (summable_geometric_two.mul_left c).congr (fun t => ?_)
  rw [geomStep, one_div, inv_pow, div_eq_mul_inv]

/-- Total geometric step budget `2 c`. -/
theorem geomStep_tsum (c : ℝ) : ∑' t, geomStep c t = 2 * c := by
  have h : (geomStep c) = fun t : ℕ => c * (1 / 2 : ℝ) ^ t := by
    funext t; rw [geomStep, one_div, inv_pow, div_eq_mul_inv]
  rw [h, tsum_mul_left, tsum_geometric_two]; ring

/-- Geometric steps fail the Robbins-Monro condition `∑ η_t = ∞`, harmonic steps satisfy it. -/
theorem geom_vs_rm {c : ℝ} (hc : 0 < c) : Summable (geomStep c) ∧ ¬ Summable (rmStep c) :=
  ⟨geomStep_summable c, robbins_monro_not_summable hc⟩

/-! ## Robbins-Monro = running sample mean -/

/-- Robbins-Monro mean-estimation iterate with step `1 / (t + 1)`. -/
def rmMean (Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - 1 / ((t : ℝ) + 1)) * rmMean Y t + (1 / ((t : ℝ) + 1)) * Y t

theorem rmMean_mul (Y : ℕ → ℝ) (T : ℕ) : (T : ℝ) * rmMean Y T = ∑ k ∈ range T, Y k := by
  induction T with
  | zero => simp [rmMean]
  | succ T ih =>
    rw [sum_range_succ, ← ih]
    simp only [rmMean]
    have h : (T : ℝ) + 1 ≠ 0 := by positivity
    have hu := mul_one_div_cancel h
    push_cast
    linear_combination (Y T - rmMean Y T) * hu

/-- **Robbins-Monro = sample mean**: `rmMean Y T = (∑_{k<T} Y k) / T` for `T > 0`. -/
theorem rmMean_eq_sampleMean (Y : ℕ → ℝ) {T : ℕ} (hT : 0 < T) :
    rmMean Y T = (∑ k ∈ range T, Y k) / (T : ℝ) := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [← rmMean_mul, mul_div_cancel_left₀ _ hT']

/-- The first Robbins-Monro mean iterate is the first observation. -/
theorem rmMean_one (Y : ℕ → ℝ) : rmMean Y 1 = Y 0 := by
  simp [rmMean]

/-- A constant stream is estimated exactly from the first step on. -/
theorem rmMean_const (a : ℝ) {T : ℕ} (hT : 0 < T) : rmMean (fun _ => a) T = a := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [rmMean_eq_sampleMean _ hT, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-! ## Concrete examples -/

/-- Constant step `α = 1/2, r0 = 8, c = 1, T = 3`: bound `= 3`. -/
theorem ex_const_step : (1 - (1 : ℝ) / 2) ^ 3 * 8 + 1 / (1 / 2) = 3 := by norm_num

/-- Noise floor `c / α = 2` at `α = 1/2, c = 1`. -/
theorem ex_noise_floor : (1 : ℝ) / (1 / 2) = 2 := by norm_num

/-- Diminishing step `r0 = 4, C = 4, T = 9`: bound `= 2 / 5`. -/
theorem ex_diminishing : max (4 : ℝ) 4 / (((9 : ℕ) : ℝ) + 1) = 2 / 5 := by norm_num

/-- `η⋆ = 1 / 6` at `d0 = 4, G2 = 9, T = 16`. -/
theorem ex_etaOpt : etaOpt 4 9 16 = 1 / 6 := by
  unfold etaOpt
  rw [show (4 : ℝ) / (((16 : ℕ) : ℝ) * 9) = (1 / 6) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Optimal `O(1/√T)` bound `√(4 · 9 / 16) = 3 / 2`. -/
theorem ex_sqrt_bound : Real.sqrt ((4 : ℝ) * 9 / 16) = 3 / 2 := by
  rw [show (4 : ℝ) * 9 / 16 = (3 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The averaged bound evaluated at `η⋆ = 1/6`: `4/(2 · (1/6) · 16) + (1/6) · 9 / 2 = 3/2`. -/
theorem ex_opt_value : (4 : ℝ) / (2 * (1 / 6) * 16) + 1 / 6 * 9 / 2 = 3 / 2 := by norm_num

/-- A suboptimal step `η = 1` gives the strictly worse bound `4/32 + 9/2 = 37/8 > 3/2`. -/
theorem ex_subopt_value : (4 : ℝ) / (2 * 1 * 16) + 1 * 9 / 2 = 37 / 8 := by norm_num

/-- Mini-batch: doubling `B = 2 → 4` halves variance `1/2 → 1/4`. -/
theorem ex_minibatch : (1 : ℝ) / 4 ≤ 1 / 2 := by norm_num

/-- Robbins-Monro running mean of `0, 1, 2, 3` is `3 / 2`. -/
theorem ex_rmMean : rmMean (fun k => (k : ℝ)) 4 = 3 / 2 := by
  rw [rmMean_eq_sampleMean _ (by norm_num)]
  simp [sum_range_succ]
  norm_num

/-- First Robbins-Monro steps at `c = 1`: `1, 1/2, 1/3`. -/
theorem ex_rmStep : rmStep 1 0 = 1 ∧ rmStep 1 1 = 1 / 2 ∧ rmStep 1 2 = 1 / 3 := by
  unfold rmStep; norm_num

end

end StatKit.StochasticApproximation
