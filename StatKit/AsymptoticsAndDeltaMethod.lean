import StatKit.BayesianNonparametrics

/-!
# StatKit.AsymptoticsAndDeltaMethod: delta method, variance stabilization, the classical test triad,
Pitman efficiency, sandwich variances, Slutsky limits, Edgeworth and Cornish-Fisher identities

Classical first-order asymptotic statistics, stated exactly. The first-order delta method is proved
as a genuine limit theorem from HasDerivAt (any scaling s_n with s_n (x_n - mu) -> Z gives
s_n (g(x_n) - g(mu)) -> g'(mu) Z), together with its multivariate HasFDerivAt version and the
second-order delta method (g'(mu) = 0: s_n^2 (g(x_n) - g(mu)) -> g''(mu) Z^2 / 2), whose key step is
an exact little-o second-order Taylor remainder proved from the mean value inequality. The delta
variance g'^2 sigma^2 gets its algebra (chain rule, inverse functions, multivariate quadratic form
with PSD covariances). Variance-stabilizing transformations are verified by HasDerivAt for the
Poisson (2 sqrt x), Binomial (2 arcsin sqrt p), scale (log), correlation (Fisher z = artanh, with
its tanh inverse), negative binomial (2 sqrt r arsinh sqrt (x / r)) and Box-Cox families. For the
Wald / score / likelihood-ratio triad: exact equality for quadratic log-likelihoods, little-o
equivalence for smooth log-likelihoods, the linear-model ordering W >= LR >= S, exact invariance
of LR and only asymptotic invariance of Wald under reparameterization (with a counterexample).
Fisher information transforms as I / g'^2; Pitman AREs (2 / pi, 3 / pi, pi^2 / 9, 3 / 2, 2,
108 / 125) are evaluated from efficacy formulas; sandwich variances B / A^2 reduce to 1 / I under
the information identity. Hermite polynomials, one- and two-term Edgeworth CDF corrections and the
Cornish-Fisher quantile expansion are treated algebraically and in their n -> infinity limits.
-/

namespace StatKit.AsymptoticsAndDeltaMethod

open Finset Filter Topology Asymptotics

noncomputable section

/-! ## 1. First-order delta variance -/

/-- Asymptotic variance d^2 s2 of g(X_n) when X_n has asymptotic variance s2 and g'(mu) = d. -/
def deltaVar (d s2 : ℝ) : ℝ := d ^ 2 * s2

theorem deltaVar_nonneg {d s2 : ℝ} (h : 0 ≤ s2) : 0 ≤ deltaVar d s2 := by
  unfold deltaVar; positivity

theorem deltaVar_pos {d s2 : ℝ} (hd : d ≠ 0) (h : 0 < s2) : 0 < deltaVar d s2 := by
  unfold deltaVar; positivity

theorem deltaVar_eq_zero_iff {d s2 : ℝ} : deltaVar d s2 = 0 ↔ d = 0 ∨ s2 = 0 := by
  unfold deltaVar; simp

theorem deltaVar_mul_left (c d s2 : ℝ) : deltaVar (c * d) s2 = c ^ 2 * deltaVar d s2 := by
  unfold deltaVar; ring

theorem deltaVar_neg (d s2 : ℝ) : deltaVar (-d) s2 = deltaVar d s2 := by
  unfold deltaVar; ring

theorem deltaVar_scale_var (d c s2 : ℝ) : deltaVar d (c * s2) = c * deltaVar d s2 := by
  unfold deltaVar; ring

theorem deltaVar_add_var (d s t : ℝ) : deltaVar d (s + t) = deltaVar d s + deltaVar d t := by
  unfold deltaVar; ring

theorem deltaVar_mono {d s t : ℝ} (h : s ≤ t) : deltaVar d s ≤ deltaVar d t := by
  unfold deltaVar; exact mul_le_mul_of_nonneg_left h (sq_nonneg d)

theorem deltaVar_mono_abs {d e s : ℝ} (hs : 0 ≤ s) (h : |d| ≤ |e|) :
    deltaVar d s ≤ deltaVar e s := by
  unfold deltaVar; exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr h) hs

/-- Chain rule: the delta variance of g o h is the delta variance of g applied to that of h. -/
theorem deltaVar_chain (g1 h1 s2 : ℝ) :
    deltaVar (g1 * h1) s2 = deltaVar g1 (deltaVar h1 s2) := by
  unfold deltaVar; ring

theorem deltaVar_comp {g h : ℝ → ℝ} {g1 h1 μ : ℝ} (s2 : ℝ) (hg : HasDerivAt g g1 (h μ))
    (hh : HasDerivAt h h1 μ) :
    HasDerivAt (g ∘ h) (g1 * h1) μ ∧ deltaVar (g1 * h1) s2 = deltaVar g1 (deltaVar h1 s2) :=
  ⟨hg.comp μ hh, deltaVar_chain g1 h1 s2⟩

theorem deltaVar_inv (d s2 : ℝ) (hd : d ≠ 0) : deltaVar (1 / d) s2 = s2 / d ^ 2 := by
  unfold deltaVar; field_simp

/-- Inverse-function transformation: the inverse has derivative 1 / f' and delta variance
s2 / f'^2. -/
theorem deltaVar_inverse_function {f g : ℝ → ℝ} {f1 a : ℝ} (s2 : ℝ) (hg : ContinuousAt g a)
    (hf : HasDerivAt f f1 (g a)) (hf1 : f1 ≠ 0) (hfg : ∀ᶠ y in 𝓝 a, f (g y) = y) :
    HasDerivAt g (1 / f1) a ∧ deltaVar (1 / f1) s2 = s2 / f1 ^ 2 := by
  refine ⟨?_, deltaVar_inv f1 s2 hf1⟩
  rw [one_div]; exact hf.of_local_left_inverse hg hf1 hfg

theorem deltaVar_inverse_roundtrip (d s2 : ℝ) (hd : d ≠ 0) :
    deltaVar d (deltaVar (1 / d) s2) = s2 := by
  unfold deltaVar; field_simp

theorem deltaVar_affine (a b μ s2 : ℝ) :
    HasDerivAt (fun x => a * x + b) a μ ∧ deltaVar a s2 = a ^ 2 * s2 := by
  refine ⟨?_, rfl⟩
  simpa using ((hasDerivAt_id' μ).const_mul a).add_const b

/-- The delta variance is the variance of the linearized limit g' Z (finite law, centered Z). -/
theorem deltaVar_eq_var_linear {m : ℕ} (w z : Fin m → ℝ) (d : ℝ) :
    ∑ i, w i * (d * z i) ^ 2 = deltaVar d (∑ i, w i * z i ^ 2) := by
  unfold deltaVar; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The delta variance at an asymptotic variance 1 / (n I) is 1 / (n I_phi). -/
theorem deltaVar_inv_sqrt {v : ℝ} (hv : 0 < v) : deltaVar (1 / Real.sqrt v) v = 1 := by
  unfold deltaVar
  rw [div_pow, Real.sq_sqrt hv.le]; field_simp

/-! ## 2. The first-order delta method as a limit theorem -/

/-- Exact slope factorization g x - g mu = phi x (x - mu) with phi the slope patched by g' at mu. -/
theorem sub_eq_slopeFun_mul (g : ℝ → ℝ) (g1 μ x : ℝ) :
    g x - g μ = Function.update (slope g μ) μ g1 x * (x - μ) := by
  by_cases hx : x = μ
  · subst hx; simp
  · rw [Function.update_of_ne hx, slope_def_field]
    have : x - μ ≠ 0 := sub_ne_zero.mpr hx
    field_simp

/-- The patched slope is continuous at mu exactly because g has derivative g1 there. -/
theorem tendsto_slopeFun {g : ℝ → ℝ} {g1 μ : ℝ} (hg : HasDerivAt g g1 μ) :
    Tendsto (Function.update (slope g μ) μ g1) (𝓝 μ) (𝓝 g1) := by
  have h := continuousAt_update_same.mpr (hasDerivAt_iff_tendsto_slope.mp hg)
  have e : Function.update (slope g μ) μ g1 μ = g1 := by simp
  rw [ContinuousAt, e] at h; exact h

/-- First-order delta method: if x_n -> mu and s_n (x_n - mu) -> Z then
s_n (g(x_n) - g(mu)) -> g'(mu) Z. -/
theorem delta_method {g : ℝ → ℝ} {g1 μ Z : ℝ} {x s : ℕ → ℝ} (hg : HasDerivAt g g1 μ)
    (hx : Tendsto x atTop (𝓝 μ)) (hs : Tendsto (fun n => s n * (x n - μ)) atTop (𝓝 Z)) :
    Tendsto (fun n => s n * (g (x n) - g μ)) atTop (𝓝 (g1 * Z)) := by
  have h1 := ((tendsto_slopeFun hg).comp hx).mul hs
  refine h1.congr (fun n => ?_)
  rw [Function.comp_apply, sub_eq_slopeFun_mul g g1 μ (x n)]; ring

/-- A root-n consistent sequence converges: sqrt n (x_n - mu) -> Z forces x_n -> mu. -/
theorem tendsto_of_sqrt_mul {x : ℕ → ℝ} {μ Z : ℝ}
    (hs : Tendsto (fun n : ℕ => Real.sqrt n * (x n - μ)) atTop (𝓝 Z)) :
    Tendsto x atTop (𝓝 μ) := by
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := hs.mul hinv
  rw [mul_zero] at h2
  have h3 : Tendsto (fun n : ℕ => x n - μ) atTop (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    field_simp
  exact tendsto_sub_nhds_zero_iff.mp h3

/-- Root-n delta method. -/
theorem delta_method_sqrt {g : ℝ → ℝ} {g1 μ Z : ℝ} {x : ℕ → ℝ} (hg : HasDerivAt g g1 μ)
    (hs : Tendsto (fun n : ℕ => Real.sqrt n * (x n - μ)) atTop (𝓝 Z)) :
    Tendsto (fun n : ℕ => Real.sqrt n * (g (x n) - g μ)) atTop (𝓝 (g1 * Z)) :=
  delta_method hg (tendsto_of_sqrt_mul hs) hs

/-- Degenerate first order: if g'(mu) = 0 the root-n limit collapses to 0. -/
theorem delta_method_degenerate {g : ℝ → ℝ} {μ Z : ℝ} {x s : ℕ → ℝ} (hg : HasDerivAt g 0 μ)
    (hx : Tendsto x atTop (𝓝 μ)) (hs : Tendsto (fun n => s n * (x n - μ)) atTop (𝓝 Z)) :
    Tendsto (fun n => s n * (g (x n) - g μ)) atTop (𝓝 0) := by
  simpa using delta_method hg hx hs

/-- Continuous mapping for plug-in derivatives: g'(x_n) -> g'(mu). -/
theorem plugin_deriv_tendsto {g1 : ℝ → ℝ} {μ : ℝ} {x : ℕ → ℝ} (hc : ContinuousAt g1 μ)
    (hx : Tendsto x atTop (𝓝 μ)) : Tendsto (fun n => g1 (x n)) atTop (𝓝 (g1 μ)) :=
  hc.tendsto.comp hx

/-- Plug-in delta variance is consistent. -/
theorem plugin_deltaVar_tendsto {g1 : ℝ → ℝ} {μ s2 : ℝ} {x : ℕ → ℝ} (hc : ContinuousAt g1 μ)
    (hx : Tendsto x atTop (𝓝 μ)) :
    Tendsto (fun n => deltaVar (g1 (x n)) s2) atTop (𝓝 (deltaVar (g1 μ) s2)) := by
  unfold deltaVar
  exact ((plugin_deriv_tendsto hc hx).pow 2).mul_const s2

/-! ## 3. Second-order delta method -/

/-- Exact second-order Taylor remainder: if g' exists near mu, g'(mu) = 0 and g'' (mu) = c then
g x - g mu - c (x - mu)^2 / 2 = o((x - mu)^2). Proved from the mean value inequality. -/
theorem taylor2_isLittleO {g g1 : ℝ → ℝ} {μ c : ℝ}
    (hg : ∀ᶠ x in 𝓝 μ, HasDerivAt g (g1 x) x) (hg1 : HasDerivAt g1 c μ) (h0 : g1 μ = 0) :
    (fun x => g x - g μ - c / 2 * (x - μ) ^ 2) =o[𝓝 μ] (fun x => (x - μ) ^ 2) := by
  have hlin : (fun x => g1 x - c * (x - μ)) =o[𝓝 μ] (fun x => x - μ) := by
    have h := hasDerivAt_iff_isLittleO.mp hg1
    have e : (fun x' => g1 x' - g1 μ - (x' - μ) • c) = (fun x => g1 x - c * (x - μ)) := by
      funext x; rw [h0, smul_eq_mul]; ring
    rw [e] at h; exact h
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((isLittleO_iff.mp hlin hε).and hg)
  filter_upwards [Metric.ball_mem_nhds μ hδ] with x hx
  have hr : |x - μ| < δ := by simpa [Real.dist_eq] using hx
  have hsub : Metric.closedBall μ |x - μ| ⊆ Metric.ball μ δ := Metric.closedBall_subset_ball hr
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => g y - g μ - c / 2 * (y - μ) ^ 2) (f' := fun y => g1 y - c * (y - μ))
    (s := Metric.closedBall μ |x - μ|) (C := ε * |x - μ|) (x := μ) (y := x) ?_ ?_
    (convex_closedBall μ _) (Metric.mem_closedBall_self (abs_nonneg _))
    (by simp [Metric.mem_closedBall, Real.dist_eq])
  · have e1 : (fun y => g y - g μ - c / 2 * (y - μ) ^ 2) μ = 0 := by simp
    simp only [e1, sub_zero, Real.norm_eq_abs] at key
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    calc |g x - g μ - c / 2 * (x - μ) ^ 2| ≤ ε * |x - μ| * |x - μ| := key
      _ = ε * |x - μ| ^ 2 := by ring
  · intro y hy
    have hy2 := (hball y (hsub hy)).2
    have hd : HasDerivAt (fun y => g y - g μ - c / 2 * (y - μ) ^ 2) (g1 y - c * (y - μ)) y := by
      have h := (hy2.sub_const (g μ)).sub ((((hasDerivAt_id' y).sub_const μ).pow 2).const_mul (c / 2))
      convert h using 1
      norm_num
      ring
    exact hd.hasDerivWithinAt
  · intro y hy
    have hy1 := (hball y (hsub hy)).1
    have hyd : ‖y - μ‖ ≤ |x - μ| := by
      rw [Real.norm_eq_abs]; simpa [Metric.mem_closedBall, Real.dist_eq] using hy
    calc ‖g1 y - c * (y - μ)‖ ≤ ε * ‖y - μ‖ := hy1
      _ ≤ ε * |x - μ| := mul_le_mul_of_nonneg_left hyd hε.le

/-- Second-order delta method: with g'(mu) = 0, g''(mu) = c and s_n (x_n - mu) -> Z,
s_n^2 (g(x_n) - g(mu)) -> c Z^2 / 2. -/
theorem delta_method_second_order {g g1 : ℝ → ℝ} {μ c Z : ℝ} {x s : ℕ → ℝ}
    (hg : ∀ᶠ y in 𝓝 μ, HasDerivAt g (g1 y) y) (hg1 : HasDerivAt g1 c μ) (h0 : g1 μ = 0)
    (hx : Tendsto x atTop (𝓝 μ)) (hs : Tendsto (fun n => s n * (x n - μ)) atTop (𝓝 Z)) :
    Tendsto (fun n => s n ^ 2 * (g (x n) - g μ)) atTop (𝓝 (c / 2 * Z ^ 2)) := by
  have ho := (taylor2_isLittleO hg hg1 h0).comp_tendsto hx
  have hsq : Tendsto (fun n => (s n * (x n - μ)) ^ 2) atTop (𝓝 (Z ^ 2)) := hs.pow 2
  have hrem : Tendsto (fun n => s n ^ 2 * (g (x n) - g μ - c / 2 * (x n - μ) ^ 2)) atTop
      (𝓝 0) := by
    have h1 : (fun n => s n ^ 2 * (g (x n) - g μ - c / 2 * (x n - μ) ^ 2)) =o[atTop]
        (fun n => s n ^ 2 * (x n - μ) ^ 2) :=
      (isBigO_refl (fun n => s n ^ 2) atTop).mul_isLittleO ho
    have h2 : (fun n => s n ^ 2 * (x n - μ) ^ 2) =O[atTop] (fun _ => (1 : ℝ)) :=
      (hsq.isBigO_one ℝ).congr_left (fun n => by ring)
    exact (isLittleO_one_iff ℝ).mp (h1.trans_isBigO h2)
  have h := hrem.add (hsq.const_mul (c / 2))
  rw [zero_add] at h
  refine h.congr (fun n => ?_)
  ring

/-- Root-n form: n (g(x_n) - g(mu)) -> g''(mu) Z^2 / 2 when sqrt n (x_n - mu) -> Z. -/
theorem delta_method_second_order_sqrt {g g1 : ℝ → ℝ} {μ c Z : ℝ} {x : ℕ → ℝ}
    (hg : ∀ᶠ y in 𝓝 μ, HasDerivAt g (g1 y) y) (hg1 : HasDerivAt g1 c μ) (h0 : g1 μ = 0)
    (hs : Tendsto (fun n : ℕ => Real.sqrt n * (x n - μ)) atTop (𝓝 Z)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (g (x n) - g μ)) atTop (𝓝 (c / 2 * Z ^ 2)) := by
  have h := delta_method_second_order hg hg1 h0 (tendsto_of_sqrt_mul hs) hs
  refine h.congr (fun n => ?_)
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Exact second-order mean for a quadratic expansion: E[a + b (X - mu) + c (X - mu)^2 / 2] =
a + c sigma^2 / 2 (finite law with mean mu, variance sigma^2): the second-order delta bias. -/
theorem second_order_mean {m : ℕ} (w x : Fin m → ℝ) (μ σ2 a b c : ℝ) (hw : ∑ i, w i = 1)
    (hm : ∑ i, w i * x i = μ) (hv : ∑ i, w i * (x i - μ) ^ 2 = σ2) :
    ∑ i, w i * (a + b * (x i - μ) + c / 2 * (x i - μ) ^ 2) = a + c / 2 * σ2 := by
  have h1 : ∑ i, w i * (x i - μ) = 0 := by
    have e : ∑ i, w i * (x i - μ) = ∑ i, w i * x i - (∑ i, w i) * μ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e, hm, hw]; ring
  have e : ∀ i, w i * (a + b * (x i - μ) + c / 2 * (x i - μ) ^ 2) =
      a * w i + b * (w i * (x i - μ)) + c / 2 * (w i * (x i - μ) ^ 2) := fun i => by ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hw, h1, hv]; ring

/-- Second-order bias of the plug-in estimator g(X): E g(X) - g(mu) = g''(mu) sigma^2 / 2 for a
quadratic g with g'(mu) = b. -/
theorem second_order_bias {m : ℕ} (w x : Fin m → ℝ) (μ σ2 a b c : ℝ) (hw : ∑ i, w i = 1)
    (hm : ∑ i, w i * x i = μ) (hv : ∑ i, w i * (x i - μ) ^ 2 = σ2) :
    ∑ i, w i * (a + b * (x i - μ) + c / 2 * (x i - μ) ^ 2) - a = c / 2 * σ2 := by
  rw [second_order_mean w x μ σ2 a b c hw hm hv]; ring

/-- Variance of the second-order limit c Z^2 / 2 for a Normal(0, sigma^2) limit (E Z^4 =
3 sigma^4): c^2 sigma^4 / 2. -/
theorem second_order_limit_var (c σ2 m4 : ℝ) (h4 : m4 = 3 * σ2 ^ 2) :
    (c / 2) ^ 2 * m4 - (c / 2 * σ2) ^ 2 = c ^ 2 * σ2 ^ 2 / 2 := by
  rw [h4]; ring

/-! ## 4. Multivariate delta method -/

/-- Quadratic form grad' S grad: the multivariate delta variance. -/
def mvDeltaVar {p : ℕ} (grad : Fin p → ℝ) (S : Fin p → Fin p → ℝ) : ℝ :=
  ∑ i, ∑ j, grad i * S i j * grad j

/-- Positive semidefinite covariance (as a quadratic form). -/
def IsPSD {p : ℕ} (S : Fin p → Fin p → ℝ) : Prop := ∀ v : Fin p → ℝ, 0 ≤ mvDeltaVar v S

theorem mvDeltaVar_smul {p : ℕ} (c : ℝ) (grad : Fin p → ℝ) (S : Fin p → Fin p → ℝ) :
    mvDeltaVar (c • grad) S = c ^ 2 * mvDeltaVar grad S := by
  unfold mvDeltaVar; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem mvDeltaVar_add_cov {p : ℕ} (grad : Fin p → ℝ) (S T : Fin p → Fin p → ℝ) :
    mvDeltaVar grad (S + T) = mvDeltaVar grad S + mvDeltaVar grad T := by
  unfold mvDeltaVar; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.add_apply]; ring)

theorem mvDeltaVar_smul_cov {p : ℕ} (c : ℝ) (grad : Fin p → ℝ) (S : Fin p → Fin p → ℝ) :
    mvDeltaVar grad (c • S) = c * mvDeltaVar grad S := by
  unfold mvDeltaVar; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- p = 1 reduces to the univariate delta variance. -/
theorem mvDeltaVar_one (grad : Fin 1 → ℝ) (S : Fin 1 → Fin 1 → ℝ) :
    mvDeltaVar grad S = deltaVar (grad 0) (S 0 0) := by
  unfold mvDeltaVar deltaVar; simp; ring

/-- Diagonal covariance: sum of grad_i^2 sigma_i^2. -/
theorem mvDeltaVar_diag {p : ℕ} (grad s : Fin p → ℝ) :
    mvDeltaVar grad (fun i j => if i = j then s i else 0) = ∑ i, grad i ^ 2 * s i := by
  unfold mvDeltaVar
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Independent coordinates: the multivariate delta variance is a sum of univariate ones. -/
theorem mvDeltaVar_diag_eq_sum_deltaVar {p : ℕ} (grad s : Fin p → ℝ) :
    mvDeltaVar grad (fun i j => if i = j then s i else 0) = ∑ i, deltaVar (grad i) (s i) := by
  rw [mvDeltaVar_diag]; rfl

/-- p = 2 with symmetric covariance: g1^2 S11 + 2 g1 g2 S12 + g2^2 S22. -/
theorem mvDeltaVar_two (grad : Fin 2 → ℝ) (S : Fin 2 → Fin 2 → ℝ) (hS : S 0 1 = S 1 0) :
    mvDeltaVar grad S = grad 0 ^ 2 * S 0 0 + 2 * grad 0 * grad 1 * S 0 1 + grad 1 ^ 2 * S 1 1 := by
  unfold mvDeltaVar; simp [Fin.sum_univ_two]; rw [hS]; ring

/-- The multivariate delta variance is the variance of the linear functional grad . Z for a
centered finite law with covariance S_ij = sum_k w_k z_ki z_kj. -/
theorem mvDeltaVar_eq_var_linear {p m : ℕ} (w : Fin m → ℝ) (z : Fin m → Fin p → ℝ)
    (a : Fin p → ℝ) :
    ∑ k, w k * (∑ i, a i * z k i) ^ 2 =
      mvDeltaVar a (fun i j => ∑ k, w k * z k i * z k j) := by
  have e : ∀ k, w k * (∑ i, a i * z k i) ^ 2 =
      ∑ i, ∑ j, a i * (w k * z k i * z k j) * a j := by
    intro k
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [e]
  unfold mvDeltaVar
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Empirical covariance matrices of nonnegatively weighted points are PSD. -/
theorem isPSD_of_weighted {p m : ℕ} (w : Fin m → ℝ) (z : Fin m → Fin p → ℝ)
    (hw : ∀ k, 0 ≤ w k) : IsPSD (fun i j => ∑ k, w k * z k i * z k j) := by
  intro v
  rw [← mvDeltaVar_eq_var_linear]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (sq_nonneg _))

/-- Multivariate delta method from a Frechet derivative: if x_n -> mu and s_n (x_n - mu) -> Z
then s_n (g(x_n) - g(mu)) -> L Z. -/
theorem mv_delta_method {p : ℕ} {g : (Fin p → ℝ) → ℝ} {L : (Fin p → ℝ) →L[ℝ] ℝ}
    {μ Z : Fin p → ℝ} {x : ℕ → Fin p → ℝ} {s : ℕ → ℝ} (hg : HasFDerivAt g L μ)
    (hx : Tendsto x atTop (𝓝 μ)) (hs : Tendsto (fun n => s n • (x n - μ)) atTop (𝓝 Z)) :
    Tendsto (fun n => s n * (g (x n) - g μ)) atTop (𝓝 (L Z)) := by
  have ho := hg.isLittleO.comp_tendsto hx
  have h1 := (isBigO_refl s atTop).smul_isLittleO ho
  have h3 : Tendsto (fun n => s n • ((fun y => g y - g μ - L (y - μ)) ∘ x) n) atTop (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp (h1.trans_isBigO (hs.isBigO_one ℝ))
  have hlin : Tendsto (fun n => L (s n • (x n - μ))) atTop (𝓝 (L Z)) :=
    (L.continuous.tendsto Z).comp hs
  have h := h3.add hlin
  rw [zero_add] at h
  refine h.congr (fun n => ?_)
  simp only [Function.comp_apply, map_smul, smul_eq_mul]; ring

/-- Directional linearization: t -> g(mu + t v) has derivative L v at 0. -/
theorem mv_directional {p : ℕ} {g : (Fin p → ℝ) → ℝ} {L : (Fin p → ℝ) →L[ℝ] ℝ}
    {μ : Fin p → ℝ} (v : Fin p → ℝ) (hg : HasFDerivAt g L μ) :
    HasDerivAt (fun t : ℝ => g (μ + t • v)) (L v) 0 := by
  have h : HasDerivAt (fun t : ℝ => μ + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add μ
  have hg2 : HasFDerivAt g L (μ + (0 : ℝ) • v) := by simpa using hg
  exact hg2.comp_hasDerivAt 0 h

/-- A gradient-represented derivative gives the gradient dot product along the limit. -/
theorem mv_delta_method_grad {p : ℕ} {g : (Fin p → ℝ) → ℝ} {L : (Fin p → ℝ) →L[ℝ] ℝ}
    {grad μ Z : Fin p → ℝ} {x : ℕ → Fin p → ℝ} {s : ℕ → ℝ} (hg : HasFDerivAt g L μ)
    (hL : ∀ v, L v = ∑ i, grad i * v i)
    (hx : Tendsto x atTop (𝓝 μ)) (hs : Tendsto (fun n => s n • (x n - μ)) atTop (𝓝 Z)) :
    Tendsto (fun n => s n * (g (x n) - g μ)) atTop (𝓝 (∑ i, grad i * Z i)) := by
  rw [← hL]; exact mv_delta_method hg hx hs

/-! ## 5. Variance-stabilizing transformations -/

/-- g stabilizes the variance function V at level c at mu: g'(mu)^2 V(mu) = c. -/
def IsVSTAt (g1 : ℝ → ℝ) (V : ℝ → ℝ) (c μ : ℝ) : Prop := deltaVar (g1 μ) (V μ) = c

/-- Two stabilizing derivatives for the same positive variance agree up to sign. -/
theorem vst_deriv_sign {a b v c : ℝ} (hv : 0 < v) (ha : deltaVar a v = c)
    (hb : deltaVar b v = c) : b = a ∨ b = -a := by
  unfold deltaVar at ha hb
  have h : b ^ 2 = a ^ 2 := by
    have := ha.trans hb.symm
    exact (mul_right_cancel₀ hv.ne' this).symm
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

/-- VST derivatives are determined by the ODE: |g'| = sqrt (c / V). -/
theorem vst_deriv_abs {a v c : ℝ} (hv : 0 < v) (ha : deltaVar a v = c) :
    |a| = Real.sqrt (c / v) := by
  unfold deltaVar at ha
  rw [← ha, mul_div_assoc, div_self hv.ne', mul_one, Real.sqrt_sq_eq_abs]

/-- Uniqueness up to an additive constant: two transformations with the same derivative
everywhere differ by a constant. -/
theorem vst_unique_up_to_const {g h g1 : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g1 x) x)
    (hh : ∀ x, HasDerivAt h (g1 x) x) : ∃ C, ∀ x, h x = g x + C := by
  have hd : ∀ x, HasDerivAt (h - g) 0 x := fun x => by
    simpa using (hh x).sub (hg x)
  have hconst := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv)
  refine ⟨h 0 - g 0, fun x => ?_⟩
  have := hconst x 0
  simp only [Pi.sub_apply] at this; linarith

/-- A transformation with derivative -g' also stabilizes: the sign ambiguity is genuine. -/
theorem vst_neg {g1 V : ℝ → ℝ} {c μ : ℝ} (h : IsVSTAt g1 V c μ) :
    IsVSTAt (fun x => -g1 x) V c μ := by
  unfold IsVSTAt at *; rw [deltaVar_neg]; exact h

/-- Poisson VST. -/
def poissonVST (x : ℝ) : ℝ := 2 * Real.sqrt x

theorem hasDerivAt_poissonVST {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt poissonVST (1 / Real.sqrt μ) μ := by
  have h := (Real.hasDerivAt_sqrt hμ.ne').const_mul 2
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  show HasDerivAt (fun x => 2 * Real.sqrt x) _ μ
  convert h using 1
  field_simp

/-- Poisson: V(mu) = mu, and 2 sqrt x has asymptotic variance exactly 1. -/
theorem poissonVST_deltaVar {μ : ℝ} (hμ : 0 < μ) : deltaVar (1 / Real.sqrt μ) μ = 1 :=
  deltaVar_inv_sqrt hμ

/-- The plain square root stabilizes the Poisson variance at 1 / 4. -/
theorem sqrt_poisson_deltaVar {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt μ)) μ ∧ deltaVar (1 / (2 * Real.sqrt μ)) μ = 1 / 4 := by
  refine ⟨Real.hasDerivAt_sqrt hμ.ne', ?_⟩
  unfold deltaVar
  rw [div_pow, mul_pow, Real.sq_sqrt hμ.le]; field_simp; ring

/-- Root-n Poisson limit: sqrt n (2 sqrt (xbar_n) - 2 sqrt mu) -> Z / sqrt mu. -/
theorem poissonVST_limit {μ Z : ℝ} {x : ℕ → ℝ} (hμ : 0 < μ)
    (hs : Tendsto (fun n : ℕ => Real.sqrt n * (x n - μ)) atTop (𝓝 Z)) :
    Tendsto (fun n : ℕ => Real.sqrt n * (poissonVST (x n) - poissonVST μ)) atTop
      (𝓝 (1 / Real.sqrt μ * Z)) :=
  delta_method_sqrt (hasDerivAt_poissonVST hμ) hs

/-- Binomial / Bernoulli VST. -/
def binomVST (p : ℝ) : ℝ := 2 * Real.arcsin (Real.sqrt p)

theorem hasDerivAt_binomVST {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt binomVST (1 / Real.sqrt (p * (1 - p))) p := by
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt p)) p := Real.hasDerivAt_sqrt h0.ne'
  have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt h0.le
  have hne1 : Real.sqrt p ≠ 1 := by
    intro h; rw [h] at hsp; linarith
  have hnem : Real.sqrt p ≠ -1 := by
    have := Real.sqrt_nonneg p; intro h; linarith
  have hc := ((Real.hasDerivAt_arcsin hnem hne1).comp p hs).const_mul 2
  show HasDerivAt (fun y => 2 * (Real.arcsin ∘ Real.sqrt) y) _ p
  refine hc.congr_deriv ?_
  rw [hsp, Real.sqrt_mul h0.le]
  have : 0 < Real.sqrt p := Real.sqrt_pos.mpr h0
  have : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  field_simp

/-- Binomial: V(p) = p (1 - p), and 2 arcsin sqrt p has asymptotic variance exactly 1. -/
theorem binomVST_deltaVar {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    deltaVar (1 / Real.sqrt (p * (1 - p))) (p * (1 - p)) = 1 :=
  deltaVar_inv_sqrt (mul_pos h0 (by linarith))

/-- arcsin sqrt p stabilizes the Bernoulli variance at 1 / 4. -/
theorem arcsin_sqrt_deltaVar {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    deltaVar (1 / (2 * Real.sqrt (p * (1 - p)))) (p * (1 - p)) = 1 / 4 := by
  have hv : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  unfold deltaVar
  rw [div_pow, mul_pow, Real.sq_sqrt hv.le]; field_simp; ring

theorem binomVST_limit {p Z : ℝ} {x : ℕ → ℝ} (h0 : 0 < p) (h1 : p < 1)
    (hs : Tendsto (fun n : ℕ => Real.sqrt n * (x n - p)) atTop (𝓝 Z)) :
    Tendsto (fun n : ℕ => Real.sqrt n * (binomVST (x n) - binomVST p)) atTop
      (𝓝 (1 / Real.sqrt (p * (1 - p)) * Z)) :=
  delta_method_sqrt (hasDerivAt_binomVST h0 h1) hs

/-- Scale-family VST (Gamma / Exponential, V(mu) = c mu^2): log. -/
theorem hasDerivAt_log_vst {μ : ℝ} (hμ : 0 < μ) : HasDerivAt Real.log (1 / μ) μ := by
  simpa [one_div] using Real.hasDerivAt_log hμ.ne'

theorem log_vst_deltaVar {μ : ℝ} (c : ℝ) (hμ : 0 < μ) : deltaVar (1 / μ) (c * μ ^ 2) = c := by
  unfold deltaVar; field_simp

theorem log_vst_limit {μ Z : ℝ} {x : ℕ → ℝ} (hμ : 0 < μ)
    (hs : Tendsto (fun n : ℕ => Real.sqrt n * (x n - μ)) atTop (𝓝 Z)) :
    Tendsto (fun n : ℕ => Real.sqrt n * (Real.log (x n) - Real.log μ)) atTop (𝓝 (1 / μ * Z)) :=
  delta_method_sqrt (hasDerivAt_log_vst hμ) hs

/-- Fisher's z-transform artanh rho. -/
def fisherZ (ρ : ℝ) : ℝ := 1 / 2 * Real.log ((1 + ρ) / (1 - ρ))

/-- Its inverse, tanh z written through exp (2 z). -/
def zInv (z : ℝ) : ℝ := (Real.exp (2 * z) - 1) / (Real.exp (2 * z) + 1)

theorem hasDerivAt_fisherZ {ρ : ℝ} (h : |ρ| < 1) :
    HasDerivAt fisherZ (1 / (1 - ρ ^ 2)) ρ := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hp : 0 < 1 + ρ := by linarith
  have hm : 0 < 1 - ρ := by linarith
  have hq := ((hasDerivAt_id' ρ).const_add 1).div ((hasDerivAt_id' ρ).const_sub 1) hm.ne'
  have hl := (hq.log (div_pos hp hm).ne').const_mul (1 / 2)
  show HasDerivAt (fun y => 1 / 2 * Real.log (((fun x : ℝ => 1 + x) / (fun x : ℝ => 1 - x) : ℝ → ℝ) y)) _ ρ
  refine hl.congr_deriv ?_
  simp only [Pi.div_apply]
  rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring]
  field_simp
  ring

/-- Correlation: V(rho) = (1 - rho^2)^2 and the z-transform has asymptotic variance exactly 1. -/
theorem fisherZ_deltaVar {ρ : ℝ} (h : |ρ| < 1) : deltaVar (1 / (1 - ρ ^ 2)) ((1 - ρ ^ 2) ^ 2) = 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  unfold deltaVar; field_simp

theorem fisherZ_limit {ρ Z : ℝ} {r : ℕ → ℝ} (h : |ρ| < 1)
    (hs : Tendsto (fun n : ℕ => Real.sqrt n * (r n - ρ)) atTop (𝓝 Z)) :
    Tendsto (fun n : ℕ => Real.sqrt n * (fisherZ (r n) - fisherZ ρ)) atTop
      (𝓝 (1 / (1 - ρ ^ 2) * Z)) :=
  delta_method_sqrt (hasDerivAt_fisherZ h) hs

theorem exp_two_fisherZ {ρ : ℝ} (h : |ρ| < 1) :
    Real.exp (2 * fisherZ ρ) = (1 + ρ) / (1 - ρ) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  unfold fisherZ
  rw [show 2 * (1 / 2 * Real.log ((1 + ρ) / (1 - ρ))) = Real.log ((1 + ρ) / (1 - ρ)) by ring]
  exact Real.exp_log (div_pos (by linarith) (by linarith))

/-- Round trip tanh (artanh rho) = rho. -/
theorem zInv_fisherZ {ρ : ℝ} (h : |ρ| < 1) : zInv (fisherZ ρ) = ρ := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hm : 1 - ρ ≠ 0 := by linarith
  unfold zInv; rw [exp_two_fisherZ h]
  have hd : (1 + ρ) / (1 - ρ) + 1 = 2 / (1 - ρ) := by field_simp; ring
  have hn : (1 + ρ) / (1 - ρ) - 1 = 2 * ρ / (1 - ρ) := by field_simp; ring
  rw [hd, hn]; field_simp

/-- Round trip artanh (tanh z) = z. -/
theorem fisherZ_zInv (z : ℝ) : fisherZ (zInv z) = z := by
  have he : 0 < Real.exp (2 * z) := Real.exp_pos _
  have h1 : Real.exp (2 * z) + 1 ≠ 0 := by positivity
  have hp : 1 + zInv z = 2 * Real.exp (2 * z) / (Real.exp (2 * z) + 1) := by
    unfold zInv; field_simp; ring
  have hm : 1 - zInv z = 2 / (Real.exp (2 * z) + 1) := by
    unfold zInv; field_simp; ring
  have hq : (1 + zInv z) / (1 - zInv z) = Real.exp (2 * z) := by
    rw [hp, hm]; field_simp
  unfold fisherZ; rw [hq, Real.log_exp]; ring

/-- zInv is the hyperbolic tangent. -/
theorem zInv_eq_tanh (z : ℝ) : zInv z = Real.tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  unfold zInv
  have h1 : Real.exp (2 * z) = Real.exp z * Real.exp z := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-z) = (Real.exp z)⁻¹ := Real.exp_neg z
  rw [h1, h2]
  have h3 : 0 < Real.exp z := Real.exp_pos z
  field_simp

theorem abs_zInv_lt_one (z : ℝ) : |zInv z| < 1 := by
  have he : 0 < Real.exp (2 * z) := Real.exp_pos _
  unfold zInv
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_one (by positivity)]; linarith

theorem fisherZ_neg {ρ : ℝ} (h : |ρ| < 1) : fisherZ (-ρ) = -fisherZ ρ := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  unfold fisherZ
  rw [show (1 + -ρ) / (1 - -ρ) = ((1 + ρ) / (1 - ρ))⁻¹ by
    rw [inv_div]; ring_nf, Real.log_inv]
  ring

theorem fisherZ_zero : fisherZ 0 = 0 := by
  unfold fisherZ; simp

/-- Negative binomial VST (V(mu) = mu + mu^2 / r). -/
def negBinVST (r x : ℝ) : ℝ := 2 * Real.sqrt r * Real.arsinh (Real.sqrt (x / r))

theorem hasDerivAt_negBinVST {r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ) :
    HasDerivAt (negBinVST r) (1 / Real.sqrt (μ + μ ^ 2 / r)) μ := by
  have hq : 0 < μ / r := div_pos hμ hr
  have hs := ((hasDerivAt_id' μ).div_const r).sqrt hq.ne'
  have hc := ((Real.hasDerivAt_arsinh _).comp μ hs).const_mul (2 * Real.sqrt r)
  show HasDerivAt (fun y => 2 * Real.sqrt r * (Real.arsinh ∘ fun y => Real.sqrt (y / r)) y) _ μ
  refine hc.congr_deriv ?_
  symm
  have ha : 0 < Real.sqrt (μ / r) := Real.sqrt_pos.mpr hq
  have hb : 0 < Real.sqrt (1 + Real.sqrt (μ / r) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hV : 0 < μ + μ ^ 2 / r := by positivity
  have hlhs : 0 < 1 / Real.sqrt (μ + μ ^ 2 / r) := by positivity
  have hrhs : 0 < 2 * Real.sqrt r * ((Real.sqrt (1 + Real.sqrt (μ / r) ^ 2))⁻¹ *
      (1 / r / (2 * Real.sqrt (μ / r)))) := by positivity
  refine (pow_left_inj₀ hlhs.le hrhs.le two_ne_zero).mp ?_
  rw [div_pow, Real.sq_sqrt hV.le, mul_pow, mul_pow, mul_pow, inv_pow, div_pow, div_pow,
    mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt (by positivity), Real.sq_sqrt hq.le]
  field_simp

theorem negBinVST_deltaVar {r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ) :
    deltaVar (1 / Real.sqrt (μ + μ ^ 2 / r)) (μ + μ ^ 2 / r) = 1 :=
  deltaVar_inv_sqrt (by positivity)

/-- Box-Cox power family. -/
def boxCox (lam x : ℝ) : ℝ := (x ^ lam - 1) / lam

theorem hasDerivAt_boxCox {lam μ : ℝ} (hl : lam ≠ 0) (hμ : 0 < μ) :
    HasDerivAt (boxCox lam) (μ ^ (lam - 1)) μ := by
  have h := ((Real.hasDerivAt_rpow_const (p := lam) (Or.inl hμ.ne')).sub_const 1).div_const lam
  show HasDerivAt (fun x => (x ^ lam - 1) / lam) _ μ
  convert h using 1
  field_simp

/-- Box-Cox: V(mu) = c mu^(2 - 2 lambda) is stabilized to c. -/
theorem boxCox_deltaVar {lam μ : ℝ} (c : ℝ) (hμ : 0 < μ) :
    deltaVar (μ ^ (lam - 1)) (c * μ ^ (2 - 2 * lam)) = c := by
  have h : (μ ^ (lam - 1)) ^ 2 * μ ^ (2 - 2 * lam) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le, ← Real.rpow_add hμ]
    rw [show (lam - 1) * ((2 : ℕ) : ℝ) + (2 - 2 * lam) = 0 by push_cast; ring, Real.rpow_zero]
  unfold deltaVar; linear_combination c * h

theorem boxCox_one (x : ℝ) : boxCox 1 x = x - 1 := by
  unfold boxCox; simp

theorem boxCox_half (x : ℝ) : boxCox (1 / 2) x = 2 * (Real.sqrt x - 1) := by
  unfold boxCox; rw [← Real.sqrt_eq_rpow]; ring

/-- Box-Cox at lambda = 1/2 is the Poisson VST up to an additive constant. -/
theorem boxCox_half_eq_poissonVST (x : ℝ) : boxCox (1 / 2) x = poissonVST x - 2 := by
  rw [boxCox_half x]; unfold poissonVST; ring

/-! ## 6. Fisher information under reparameterization -/

/-- Fisher information about phi = g(theta): I_theta / g'(theta)^2. -/
def fisherTransform (I g1 : ℝ) : ℝ := I / g1 ^ 2

/-- Fisher information of n i.i.d. observations. -/
def fisherN (n I : ℝ) : ℝ := n * I

/-- Cramer-Rao bound 1 / (n I). -/
def crBound (n I : ℝ) : ℝ := 1 / (n * I)

theorem fisherTransform_pos {I g1 : ℝ} (hI : 0 < I) (hg : g1 ≠ 0) : 0 < fisherTransform I g1 := by
  unfold fisherTransform; positivity

theorem fisherTransform_chain (I g1 h1 : ℝ) :
    fisherTransform (fisherTransform I g1) h1 = fisherTransform I (h1 * g1) := by
  unfold fisherTransform; rw [mul_pow, div_div, mul_comm (h1 ^ 2)]

theorem fisherTransform_inverse (I g1 : ℝ) (hg : g1 ≠ 0) :
    fisherTransform (fisherTransform I g1) (1 / g1) = I := by
  unfold fisherTransform; field_simp

theorem fisherTransform_id (I : ℝ) : fisherTransform I 1 = I := by
  unfold fisherTransform; simp

/-- Score chain rule: the score for phi is U / g', so its second moment is I / g'^2. -/
theorem fisherTransform_score {m : ℕ} (w u : Fin m → ℝ) (g1 : ℝ) :
    ∑ i, w i * (u i / g1) ^ 2 = fisherTransform (∑ i, w i * u i ^ 2) g1 := by
  unfold fisherTransform; rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The delta method is consistent with the Fisher information transformation. -/
theorem deltaVar_inv_fisher (I g1 : ℝ) (hI : I ≠ 0) (hg : g1 ≠ 0) :
    deltaVar g1 (1 / I) = 1 / fisherTransform I g1 := by
  unfold deltaVar fisherTransform; field_simp

theorem fisherN_add (m n I : ℝ) : fisherN (m + n) I = fisherN m I + fisherN n I := by
  unfold fisherN; ring

theorem fisherN_transform (n I g1 : ℝ) :
    fisherN n (fisherTransform I g1) = fisherTransform (fisherN n I) g1 := by
  unfold fisherN fisherTransform; ring

theorem crBound_strictAnti {I m n : ℝ} (hI : 0 < I) (hm : 0 < m) (hmn : m < n) :
    crBound n I < crBound m I := by
  unfold crBound
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

theorem deltaVar_crBound (n I g1 : ℝ) (hn : n ≠ 0) (hI : I ≠ 0) (hg : g1 ≠ 0) :
    deltaVar g1 (crBound n I) = crBound n (fisherTransform I g1) := by
  unfold deltaVar crBound fisherTransform; field_simp

/-- Bernoulli Fisher information 1 / (p (1 - p)). -/
def fisherBern (p : ℝ) : ℝ := 1 / (p * (1 - p))

/-- Under the arcsine VST the Bernoulli information is constant (= 1). -/
theorem fisherBern_binomVST {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    fisherTransform (fisherBern p) (1 / Real.sqrt (p * (1 - p))) = 1 := by
  have hv : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  unfold fisherTransform fisherBern
  rw [div_pow, Real.sq_sqrt hv.le]; field_simp

/-- Under the square-root VST the Poisson information 1 / mu is constant (= 1). -/
theorem fisherPoisson_VST {μ : ℝ} (hμ : 0 < μ) :
    fisherTransform (1 / μ) (1 / Real.sqrt μ) = 1 := by
  unfold fisherTransform
  rw [div_pow, Real.sq_sqrt hμ.le]; field_simp

/-- Exponential mean mu has information 1 / mu^2, constant under log. -/
theorem fisherExp_log {μ : ℝ} (hμ : 0 < μ) : fisherTransform (1 / μ ^ 2) (1 / μ) = 1 := by
  unfold fisherTransform; field_simp

/-- Correlation information (1 - rho^2)^(-2) becomes 1 on the z scale. -/
theorem fisherCorr_z {ρ : ℝ} (h : |ρ| < 1) :
    fisherTransform (1 / (1 - ρ ^ 2) ^ 2) (1 / (1 - ρ ^ 2)) = 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  unfold fisherTransform; field_simp

/-! ## 7. Wald, score and likelihood-ratio statistics -/

/-- Wald statistic I (thetahat - theta0)^2. -/
def waldStat (I θh θ0 : ℝ) : ℝ := I * (θh - θ0) ^ 2

/-- Score (Rao) statistic U^2 / I. -/
def scoreStat (I U : ℝ) : ℝ := U ^ 2 / I

/-- Likelihood-ratio (Wilks) statistic 2 (l(thetahat) - l(theta0)). -/
def lrStat (ℓ : ℝ → ℝ) (θh θ0 : ℝ) : ℝ := 2 * (ℓ θh - ℓ θ0)

/-- Quadratic log-likelihood with maximum value c at thetahat and curvature I. -/
def quadLogLik (c I θh θ : ℝ) : ℝ := c - I / 2 * (θ - θh) ^ 2

/-- Its score function. -/
def scoreQ (I θh θ : ℝ) : ℝ := I * (θh - θ)

theorem hasDerivAt_quadLogLik (c I θh θ : ℝ) :
    HasDerivAt (quadLogLik c I θh) (scoreQ I θh θ) θ := by
  have h := ((((hasDerivAt_id' θ).sub_const θh).pow 2).const_mul (I / 2)).const_sub c
  show HasDerivAt (fun θ => c - I / 2 * (θ - θh) ^ 2) _ θ
  refine h.congr_deriv ?_
  unfold scoreQ; norm_num; ring

theorem scoreQ_mle (I θh : ℝ) : scoreQ I θh θh = 0 := by
  unfold scoreQ; ring

theorem quadLogLik_le_max {c I θh : ℝ} (hI : 0 ≤ I) (θ : ℝ) : quadLogLik c I θh θ ≤ quadLogLik c I θh θh := by
  unfold quadLogLik; simp; positivity

theorem waldStat_nonneg {I θh θ0 : ℝ} (hI : 0 ≤ I) : 0 ≤ waldStat I θh θ0 := by
  unfold waldStat; positivity

theorem waldStat_symm (I θh θ0 : ℝ) : waldStat I θh θ0 = waldStat I θ0 θh := by
  unfold waldStat; ring

theorem waldStat_eq_zero_iff {I θh θ0 : ℝ} (hI : I ≠ 0) : waldStat I θh θ0 = 0 ↔ θh = θ0 := by
  unfold waldStat; simp [hI, sub_eq_zero]

/-- Exact triad: for a quadratic log-likelihood the Wald and score statistics coincide. -/
theorem wald_eq_score_quad {I : ℝ} (hI : I ≠ 0) (θh θ0 : ℝ) :
    waldStat I θh θ0 = scoreStat I (scoreQ I θh θ0) := by
  unfold waldStat scoreStat scoreQ; field_simp

/-- Exact triad: Wald = likelihood ratio for a quadratic log-likelihood. -/
theorem wald_eq_lr_quad (c I θh θ0 : ℝ) :
    waldStat I θh θ0 = lrStat (quadLogLik c I θh) θh θ0 := by
  unfold waldStat lrStat quadLogLik; ring

theorem triad_quad {I : ℝ} (hI : I ≠ 0) (c θh θ0 : ℝ) :
    waldStat I θh θ0 = scoreStat I (scoreQ I θh θ0) ∧
      scoreStat I (scoreQ I θh θ0) = lrStat (quadLogLik c I θh) θh θ0 :=
  ⟨wald_eq_score_quad hI θh θ0, (wald_eq_score_quad hI θh θ0).symm.trans (wald_eq_lr_quad c I θh θ0)⟩

/-- Local equivalence LR - W = o((theta0 - thetahat)^2) for a smooth log-likelihood with
l'(thetahat) = 0 and l''(thetahat) = -I. -/
theorem lr_sub_wald_isLittleO {ℓ ℓ1 : ℝ → ℝ} {θh I : ℝ}
    (hℓ : ∀ᶠ θ in 𝓝 θh, HasDerivAt ℓ (ℓ1 θ) θ) (hℓ1 : HasDerivAt ℓ1 (-I) θh) (h0 : ℓ1 θh = 0) :
    (fun θ0 => lrStat ℓ θh θ0 - waldStat I θh θ0) =o[𝓝 θh] (fun θ0 => (θ0 - θh) ^ 2) := by
  have h := (taylor2_isLittleO hℓ hℓ1 h0).const_mul_left (-2)
  refine h.congr_left (fun θ => ?_)
  unfold lrStat waldStat; ring

/-- Local equivalence S - W = o((theta0 - thetahat)^2), with score U(theta0) = l'(theta0). -/
theorem score_sub_wald_isLittleO {ℓ1 : ℝ → ℝ} {θh I : ℝ} (hI : I ≠ 0)
    (hℓ1 : HasDerivAt ℓ1 (-I) θh) (h0 : ℓ1 θh = 0) :
    (fun θ0 => scoreStat I (ℓ1 θ0) - waldStat I θh θ0) =o[𝓝 θh] (fun θ0 => (θ0 - θh) ^ 2) := by
  have hA : (fun θ0 => ℓ1 θ0 - I * (θh - θ0)) =o[𝓝 θh] (fun θ0 => θ0 - θh) := by
    have h := hasDerivAt_iff_isLittleO.mp hℓ1
    exact h.congr_left (fun θ0 => by rw [h0, smul_eq_mul]; ring)
  have h2 : (fun θ0 => 2 * I * (θh - θ0)) =O[𝓝 θh] (fun θ0 => θ0 - θh) :=
    ((isBigO_refl (fun θ0 => θ0 - θh) (𝓝 θh)).const_mul_left (-2 * I)).congr_left
      (fun θ0 => by ring)
  have hB : (fun θ0 => ℓ1 θ0 + I * (θh - θ0)) =O[𝓝 θh] (fun θ0 => θ0 - θh) :=
    (hA.isBigO.add h2).congr_left (fun θ0 => by ring)
  have hAB := (hA.mul_isBigO hB).const_mul_left (1 / I)
  refine (hAB.congr_left (fun θ0 => ?_)).congr_right (fun θ0 => by ring)
  unfold scoreStat waldStat; field_simp; ring

/-- Hence the score and likelihood-ratio statistics are also locally equivalent. -/
theorem score_sub_lr_isLittleO {ℓ ℓ1 : ℝ → ℝ} {θh I : ℝ} (hI : I ≠ 0)
    (hℓ : ∀ᶠ θ in 𝓝 θh, HasDerivAt ℓ (ℓ1 θ) θ) (hℓ1 : HasDerivAt ℓ1 (-I) θh) (h0 : ℓ1 θh = 0) :
    (fun θ0 => scoreStat I (ℓ1 θ0) - lrStat ℓ θh θ0) =o[𝓝 θh] (fun θ0 => (θ0 - θh) ^ 2) := by
  have h := (score_sub_wald_isLittleO hI hℓ1 h0).sub (lr_sub_wald_isLittleO hℓ hℓ1 h0)
  exact h.congr_left (fun θ0 => by ring)

/-- -log(1 - x) >= x on [0, 1). -/
theorem neg_log_one_sub_ge {x : ℝ} (h1 : x < 1) : x ≤ -Real.log (1 - x) := by
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - x); linarith

/-- -log(1 - x) <= x / (1 - x) on [0, 1). -/
theorem neg_log_one_sub_le {x : ℝ} (h1 : x < 1) : -Real.log (1 - x) ≤ x / (1 - x) := by
  have hp : 0 < 1 - x := by linarith
  have := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at this
  have e : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
  linarith

theorem neg_log_one_sub_gt {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : x < -Real.log (1 - x) := by
  have := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - x) (by linarith); linarith

theorem neg_log_one_sub_lt {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : -Real.log (1 - x) < x / (1 - x) := by
  have hp : 0 < 1 - x := by linarith
  have hne : (1 - x)⁻¹ ≠ 1 := by
    intro h; have := inv_eq_one.mp h; linarith
  have := Real.log_lt_sub_one_of_pos (inv_pos.mpr hp) hne
  rw [Real.log_inv] at this
  have e : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
  linarith

/-- Linear-model (normal regression) forms of the three statistics in terms of R^2. -/
def waldLM (n R2 : ℝ) : ℝ := n * (R2 / (1 - R2))
def lrLM (n R2 : ℝ) : ℝ := -(n * Real.log (1 - R2))
def scoreLM (n R2 : ℝ) : ℝ := n * R2

theorem scoreLM_le_lrLM {n R2 : ℝ} (hn : 0 ≤ n) (h1 : R2 < 1) : scoreLM n R2 ≤ lrLM n R2 := by
  unfold scoreLM lrLM
  have := mul_le_mul_of_nonneg_left (neg_log_one_sub_ge h1) hn; linarith

theorem lrLM_le_waldLM {n R2 : ℝ} (hn : 0 ≤ n) (h1 : R2 < 1) : lrLM n R2 ≤ waldLM n R2 := by
  unfold waldLM lrLM
  have := mul_le_mul_of_nonneg_left (neg_log_one_sub_le h1) hn; linarith

/-- The classical finite-sample ordering W >= LR >= S. -/
theorem wald_ge_lr_ge_score {n R2 : ℝ} (hn : 0 ≤ n) (h1 : R2 < 1) :
    scoreLM n R2 ≤ lrLM n R2 ∧ lrLM n R2 ≤ waldLM n R2 :=
  ⟨scoreLM_le_lrLM hn h1, lrLM_le_waldLM hn h1⟩

theorem wald_gt_lr_gt_score {n R2 : ℝ} (hn : 0 < n) (h0 : 0 < R2) (h1 : R2 < 1) :
    scoreLM n R2 < lrLM n R2 ∧ lrLM n R2 < waldLM n R2 := by
  unfold scoreLM lrLM waldLM
  constructor
  · have := mul_lt_mul_of_pos_left (neg_log_one_sub_gt h0 h1) hn; linarith
  · have := mul_lt_mul_of_pos_left (neg_log_one_sub_lt h0 h1) hn; linarith

theorem triadLM_zero (n : ℝ) : waldLM n 0 = 0 ∧ lrLM n 0 = 0 ∧ scoreLM n 0 = 0 := by
  unfold waldLM lrLM scoreLM; simp

/-- Wald and score in the linear model are linked by S = W / (1 + W / n). -/
theorem scoreLM_eq_wald {n R2 : ℝ} (hn : 0 < n) (h1 : R2 < 1) :
    scoreLM n R2 = waldLM n R2 / (1 + waldLM n R2 / n) := by
  have : 1 - R2 ≠ 0 := by linarith
  unfold scoreLM waldLM; field_simp; ring

/-- LR is exactly invariant under any bijective reparameterization. -/
theorem lrStat_reparam (ℓ : ℝ → ℝ) (e : ℝ ≃ ℝ) (θh θ0 : ℝ) :
    lrStat (ℓ ∘ e.symm) (e θh) (e θ0) = lrStat ℓ θh θ0 := by
  unfold lrStat; simp

/-- The linearized Wald statistic is invariant: I_phi (g'(thetahat - theta0))^2 = W. -/
theorem wald_reparam_linearized {I g1 : ℝ} (hg : g1 ≠ 0) (θh θ0 : ℝ) :
    waldStat (fisherTransform I g1) (g1 * θh) (g1 * θ0) = waldStat I θh θ0 := by
  unfold waldStat fisherTransform; field_simp

/-- Naive Wald statistic on the phi = g(theta) scale with plug-in variance g'^2 / I. -/
def naiveWaldPhi (g : ℝ → ℝ) (I g1 θh θ0 : ℝ) : ℝ := (g θh - g θ0) ^ 2 / (g1 ^ 2 / I)

/-- Asymptotic invariance: naive W_phi / W_theta -> 1 as theta0 -> thetahat. -/
theorem naiveWald_ratio_tendsto {g : ℝ → ℝ} {g1 I θh : ℝ} (hg : HasDerivAt g g1 θh)
    (hg1 : g1 ≠ 0) (hI : I ≠ 0) :
    Tendsto (fun θ0 => naiveWaldPhi g I g1 θh θ0 / waldStat I θh θ0) (𝓝[≠] θh) (𝓝 1) := by
  have hs := ((hasDerivAt_iff_tendsto_slope.mp hg).pow 2).div_const (g1 ^ 2)
  rw [div_self (pow_ne_zero 2 hg1)] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ0 hθ0
  have hne : θ0 - θh ≠ 0 := sub_ne_zero.mpr hθ0
  have hne2 : θh - θ0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ0)
  rw [slope_def_field]
  unfold naiveWaldPhi waldStat
  field_simp
  ring

/-- Finite-sample non-invariance: with g(theta) = theta^2, thetahat = 2, theta0 = 1, I = 1 the
naive phi-scale Wald statistic is 9/16 while W_theta = 1. -/
theorem naiveWald_not_invariant :
    naiveWaldPhi (fun t => t ^ 2) 1 4 2 1 = 9 / 16 ∧ waldStat 1 2 1 = 1 ∧
      naiveWaldPhi (fun t => t ^ 2) 1 4 2 1 ≠ waldStat 1 2 1 := by
  unfold naiveWaldPhi waldStat; norm_num

/-- The square map has derivative 4 at 2, so the counterexample uses the correct plug-in. -/
theorem square_deriv_two : HasDerivAt (fun t : ℝ => t ^ 2) 4 2 := by
  exact (hasDerivAt_pow 2 (2 : ℝ)).congr_deriv (by norm_num)

/-! ## 8. Pitman asymptotic relative efficiency -/

/-- ARE of T1 relative to T2: ratio v2 / v1 of asymptotic variances. -/
def pitmanARE (v1 v2 : ℝ) : ℝ := v2 / v1

/-- Squared efficacy (mu' / sigma)^2 of a test statistic. -/
def efficacy (dμ σ : ℝ) : ℝ := (dμ / σ) ^ 2

theorem pitmanARE_pos {v1 v2 : ℝ} (h1 : 0 < v1) (h2 : 0 < v2) : 0 < pitmanARE v1 v2 := by
  unfold pitmanARE; positivity

theorem pitmanARE_self {v : ℝ} (h : v ≠ 0) : pitmanARE v v = 1 := by
  unfold pitmanARE; exact div_self h

theorem pitmanARE_recip {v1 v2 : ℝ} (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) :
    pitmanARE v1 v2 * pitmanARE v2 v1 = 1 := by
  unfold pitmanARE; field_simp

theorem pitmanARE_trans {v1 v2 v3 : ℝ} (h2 : v2 ≠ 0) :
    pitmanARE v1 v3 = pitmanARE v1 v2 * pitmanARE v2 v3 := by
  unfold pitmanARE; field_simp

/-- Sample-size interpretation: equal asymptotic variances v1 / n1 = v2 / n2 force
n2 / n1 = ARE(T1, T2). -/
theorem pitmanARE_sample_size {v1 v2 n1 n2 : ℝ} (h1 : v1 ≠ 0) (hn1 : n1 ≠ 0) (hn2 : n2 ≠ 0)
    (h : v1 / n1 = v2 / n2) : n2 / n1 = pitmanARE v1 v2 := by
  unfold pitmanARE
  field_simp at h ⊢; linarith

/-- ARE as a ratio of squared efficacies. -/
theorem pitmanARE_efficacy {d1 s1 d2 s2 : ℝ} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hs1 : s1 ≠ 0)
    (hs2 : s2 ≠ 0) :
    pitmanARE (s1 ^ 2 / d1 ^ 2) (s2 ^ 2 / d2 ^ 2) = efficacy d1 s1 / efficacy d2 s2 := by
  unfold pitmanARE efficacy; field_simp

theorem pitmanARE_gt_one_iff {v1 v2 : ℝ} (h1 : 0 < v1) : 1 < pitmanARE v1 v2 ↔ v1 < v2 := by
  unfold pitmanARE; exact one_lt_div h1

/-- Asymptotic variance 1 / (4 f(m)^2) of the sample median. -/
def medianAVar (f0 : ℝ) : ℝ := 1 / (4 * f0 ^ 2)

/-- Sign test vs t-test ARE 4 sigma^2 f(0)^2. -/
def signTARE (σ2 f0 : ℝ) : ℝ := 4 * σ2 * f0 ^ 2

/-- Wilcoxon signed-rank vs t-test ARE 12 sigma^2 (int f^2)^2. -/
def wilcoxonTARE (σ2 J : ℝ) : ℝ := 12 * σ2 * J ^ 2

/-- Normal(mu, sigma^2): median variance pi sigma^2 / 2 (density 1 / (sigma sqrt (2 pi))). -/
theorem medianAVar_normal {σ : ℝ} (hσ : 0 < σ) :
    medianAVar (1 / (σ * Real.sqrt (2 * Real.pi))) = Real.pi * σ ^ 2 / 2 := by
  unfold medianAVar
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp; ring

/-- Laplace(mu, b): median variance b^2 (density 1 / (2 b)). -/
theorem medianAVar_laplace {b : ℝ} (hb : 0 < b) : medianAVar (1 / (2 * b)) = b ^ 2 := by
  unfold medianAVar; field_simp; ring

/-- Median vs mean under Normal: ARE = 2 / pi. -/
theorem are_median_mean_normal {σ : ℝ} (hσ : 0 < σ) :
    pitmanARE (medianAVar (1 / (σ * Real.sqrt (2 * Real.pi)))) (σ ^ 2) = 2 / Real.pi := by
  rw [medianAVar_normal hσ]; unfold pitmanARE
  have := Real.pi_pos
  field_simp

theorem two_div_pi_lt_one : 2 / Real.pi < 1 := by
  rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]

theorem two_div_pi_pos : 0 < 2 / Real.pi := by
  have := Real.pi_pos; positivity

/-- Median vs mean under Laplace: ARE = 2 (Var mean 2 b^2). -/
theorem are_median_mean_laplace {b : ℝ} (hb : 0 < b) :
    pitmanARE (medianAVar (1 / (2 * b))) (2 * b ^ 2) = 2 := by
  rw [medianAVar_laplace hb]; unfold pitmanARE; field_simp

/-- Sign test vs t under Normal: 2 / pi. -/
theorem signT_normal {σ : ℝ} (hσ : 0 < σ) :
    signTARE (σ ^ 2) (1 / (σ * Real.sqrt (2 * Real.pi))) = 2 / Real.pi := by
  unfold signTARE
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have := Real.pi_pos
  field_simp; ring

/-- Sign test vs t under Laplace: 2. -/
theorem signT_laplace {b : ℝ} (hb : 0 < b) : signTARE (2 * b ^ 2) (1 / (2 * b)) = 2 := by
  unfold signTARE; field_simp; ring

/-- The sign-test ARE equals the median-vs-mean ARE (same efficacy). -/
theorem signT_eq_median_are {σ2 f0 : ℝ} (hf : f0 ≠ 0) :
    signTARE σ2 f0 = pitmanARE (medianAVar f0) σ2 := by
  unfold signTARE pitmanARE medianAVar; field_simp

/-- Wilcoxon vs t under Normal: 3 / pi (int f^2 = 1 / (2 sigma sqrt pi)). -/
theorem wilcoxonT_normal {σ : ℝ} (hσ : 0 < σ) :
    wilcoxonTARE (σ ^ 2) (1 / (2 * σ * Real.sqrt Real.pi)) = 3 / Real.pi := by
  unfold wilcoxonTARE
  rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  have := Real.pi_pos
  field_simp; ring

theorem three_div_pi_gt : 9 / 10 < 3 / Real.pi := by
  rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d2]

theorem three_div_pi_lt_one : 3 / Real.pi < 1 := by
  rw [div_lt_one Real.pi_pos]; exact Real.pi_gt_three

/-- Wilcoxon vs t under the standard logistic: pi^2 / 9 (variance pi^2 / 3, int f^2 = 1 / 6). -/
theorem wilcoxonT_logistic : wilcoxonTARE (Real.pi ^ 2 / 3) (1 / 6) = Real.pi ^ 2 / 9 := by
  unfold wilcoxonTARE; ring

theorem pi_sq_div_nine_gt_one : 1 < Real.pi ^ 2 / 9 := by
  rw [one_lt_div (by norm_num)]; nlinarith [Real.pi_gt_three]

/-- Wilcoxon vs t under Laplace: 3 / 2 (variance 2 b^2, int f^2 = 1 / (4 b)). -/
theorem wilcoxonT_laplace {b : ℝ} (hb : 0 < b) : wilcoxonTARE (2 * b ^ 2) (1 / (4 * b)) = 3 / 2 := by
  unfold wilcoxonTARE; field_simp; ring

/-- Wilcoxon vs t under Uniform(0, 1): 1 (variance 1 / 12, int f^2 = 1). -/
theorem wilcoxonT_uniform : wilcoxonTARE (1 / 12) 1 = 1 := by
  unfold wilcoxonTARE; norm_num

/-- Hodges-Lehmann lower bound 108 / 125 = 0.864 for Wilcoxon vs t. -/
theorem hodgesLehmann_lt_normal : (108 : ℝ) / 125 < 3 / Real.pi := by
  rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d2]

theorem hodgesLehmann_gt : (6 : ℝ) / 7 < 108 / 125 := by norm_num

/-- The Hodges-Lehmann bound is attained by the parabolic (Epanechnikov) density
f(x) = 3 (5 - x^2) / (20 sqrt 5): variance 1, int f^2 = 3 sqrt 5 / 25. -/
theorem wilcoxonT_epanechnikov :
    wilcoxonTARE 1 (3 * Real.sqrt 5 / 25) = 108 / 125 := by
  unfold wilcoxonTARE
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Sign vs Wilcoxon under Normal: (2 / pi) / (3 / pi) = 2 / 3. -/
theorem sign_vs_wilcoxon_normal : (2 / Real.pi) / (3 / Real.pi) = 2 / 3 := by
  have := Real.pi_pos; field_simp

theorem sign_lt_wilcoxon_normal : 2 / Real.pi < 3 / Real.pi :=
  div_lt_div_of_pos_right (by norm_num) Real.pi_pos

/-! ## 9. Sandwich (Godambe / Huber-White) variance -/

/-- One-dimensional sandwich variance A^(-1) B A^(-1). -/
def sandwichVar (A B : ℝ) : ℝ := B / A ^ 2

theorem sandwichVar_nonneg {A B : ℝ} (hB : 0 ≤ B) : 0 ≤ sandwichVar A B := by
  unfold sandwichVar; positivity

/-- Information identity B = A = I: the sandwich collapses to 1 / I. -/
theorem sandwichVar_bartlett {I : ℝ} (hI : I ≠ 0) : sandwichVar I I = 1 / I := by
  unfold sandwichVar; field_simp

theorem sandwichVar_sub_model {A B : ℝ} (hA : A ≠ 0) :
    sandwichVar A B - 1 / A = (B - A) / A ^ 2 := by
  unfold sandwichVar; field_simp

/-- Under misspecification the model-based variance 1 / A understates the truth iff B > A. -/
theorem sandwichVar_gt_model_iff {A B : ℝ} (hA : 0 < A) : 1 / A < sandwichVar A B ↔ A < B := by
  rw [← sub_pos, sandwichVar_sub_model hA.ne', div_pos_iff_of_pos_right (by positivity), sub_pos]

theorem sandwichVar_lt_model_iff {A B : ℝ} (hA : 0 < A) : sandwichVar A B < 1 / A ↔ B < A := by
  rw [← sub_neg, sandwichVar_sub_model hA.ne', div_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd h (not_lt.mpr (by positivity))
    · linarith
  · intro h; right; exact ⟨by linarith, by positivity⟩

theorem sandwichVar_eq_model_iff {A B : ℝ} (hA : A ≠ 0) : sandwichVar A B = 1 / A ↔ B = A := by
  rw [← sub_eq_zero, sandwichVar_sub_model hA, div_eq_zero_iff, sub_eq_zero]
  simp [hA]

/-- Rescaling the estimating equation by c leaves the sandwich unchanged. -/
theorem sandwichVar_rescale {A B c : ℝ} (hc : c ≠ 0) :
    sandwichVar (c * A) (c ^ 2 * B) = sandwichVar A B := by
  unfold sandwichVar; rw [mul_pow]; field_simp

/-- With n observations A_n = n A, B_n = n B and the sandwich is sandwichVar A B / n. -/
theorem sandwichVar_n {A B n : ℝ} (hn : n ≠ 0) :
    sandwichVar (n * A) (n * B) = sandwichVar A B / n := by
  unfold sandwichVar; rw [mul_pow]; field_simp

/-- Matrix sandwich A^(-1) B A^(-T). -/
def sandwichMat {p : ℕ} (Ainv B : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Ainv * B * Ainv.transpose

/-- Correct specification: B = A with Ainv * A = 1 and Ainv symmetric gives Ainv. -/
theorem sandwichMat_bartlett {p : ℕ} {Ainv A : Matrix (Fin p) (Fin p) ℝ} (hinv : Ainv * A = 1)
    (hsym : Ainv.transpose = Ainv) : sandwichMat Ainv A = Ainv := by
  unfold sandwichMat; rw [hinv, Matrix.one_mul, hsym]

/-- Diagonal sandwich: coordinatewise a_i b_i a_i. -/
theorem sandwichMat_diag {p : ℕ} (a b : Fin p → ℝ) :
    sandwichMat (Matrix.diagonal a) (Matrix.diagonal b) = Matrix.diagonal (fun i => a i * b i * a i) := by
  unfold sandwichMat
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]

/-- Diagonal sandwich with a_i = 1 / A_i recovers the scalar sandwich in every coordinate. -/
theorem sandwichMat_diag_entry {p : ℕ} (A B : Fin p → ℝ) (hA : ∀ i, A i ≠ 0) (i : Fin p) :
    sandwichMat (Matrix.diagonal (fun j => 1 / A j)) (Matrix.diagonal B) i i = sandwichVar (A i) (B i) := by
  rw [sandwichMat_diag, Matrix.diagonal_apply_eq]
  unfold sandwichVar
  have := hA i; field_simp

/-- The sandwich quadratic form is B's quadratic form at Ainv^T v: PSD is preserved. -/
theorem sandwichMat_quad {p : ℕ} (Ainv B : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    v ⬝ᵥ (sandwichMat Ainv B).mulVec v =
      (Ainv.transpose.mulVec v) ⬝ᵥ B.mulVec (Ainv.transpose.mulVec v) := by
  unfold sandwichMat
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

theorem sandwichMat_psd {p : ℕ} (Ainv B : Matrix (Fin p) (Fin p) ℝ)
    (hB : ∀ u : Fin p → ℝ, 0 ≤ u ⬝ᵥ B.mulVec u) (v : Fin p → ℝ) :
    0 ≤ v ⬝ᵥ (sandwichMat Ainv B).mulVec v := by
  rw [sandwichMat_quad]; exact hB _

/-! ## 10. Slutsky-type limit laws and asymptotic linearity -/

theorem slutsky_affine {a b x : ℕ → ℝ} {a0 b0 x0 : ℝ} (ha : Tendsto a atTop (𝓝 a0))
    (hb : Tendsto b atTop (𝓝 b0)) (hx : Tendsto x atTop (𝓝 x0)) :
    Tendsto (fun n => a n * x n + b n) atTop (𝓝 (a0 * x0 + b0)) :=
  (ha.mul hx).add hb

theorem slutsky_div {a x : ℕ → ℝ} {a0 x0 : ℝ} (ha : Tendsto a atTop (𝓝 a0)) (h0 : a0 ≠ 0)
    (hx : Tendsto x atTop (𝓝 x0)) : Tendsto (fun n => x n / a n) atTop (𝓝 (x0 / a0)) :=
  hx.div ha h0

/-- Studentization: sqrt n (xbar - mu) -> Z and S_n -> sigma > 0 give the t-statistic -> Z / sigma. -/
theorem studentized_tendsto {xbar S : ℕ → ℝ} {μ σ Z : ℝ}
    (hz : Tendsto (fun n : ℕ => Real.sqrt n * (xbar n - μ)) atTop (𝓝 Z))
    (hS : Tendsto S atTop (𝓝 σ)) (hσ : 0 < σ) :
    Tendsto (fun n : ℕ => Real.sqrt n * (xbar n - μ) / S n) atTop (𝓝 (Z / σ)) :=
  hz.div hS hσ.ne'

/-- Asymptotic linearity: a leading term converging to Z plus an o(1) remainder converges to Z. -/
theorem asymptotic_linearity {t lead rem : ℕ → ℝ} {Z : ℝ} (hdec : ∀ n, t n = lead n + rem n)
    (hl : Tendsto lead atTop (𝓝 Z)) (hr : Tendsto rem atTop (𝓝 0)) :
    Tendsto t atTop (𝓝 Z) := by
  have := hl.add hr; rw [add_zero] at this
  exact this.congr (fun n => (hdec n).symm)

/-- Asymptotically equivalent sequences share limits (difference o(1)). -/
theorem tendsto_of_sub_tendsto_zero {t u : ℕ → ℝ} {Z : ℝ} (hu : Tendsto u atTop (𝓝 Z))
    (hd : Tendsto (fun n => t n - u n) atTop (𝓝 0)) : Tendsto t atTop (𝓝 Z) :=
  asymptotic_linearity (fun n => by ring) hu hd

/-- Studentized delta method: sqrt n (g(x_n) - g(mu)) / |g'(x_n)| -> Z / |g'(mu)| with
continuous g' (plug-in standard error). -/
theorem studentized_delta {g g1 : ℝ → ℝ} {μ Z : ℝ} {x : ℕ → ℝ} (hg : HasDerivAt g (g1 μ) μ)
    (hc : ContinuousAt g1 μ) (hne : g1 μ ≠ 0)
    (hs : Tendsto (fun n : ℕ => Real.sqrt n * (x n - μ)) atTop (𝓝 Z)) :
    Tendsto (fun n : ℕ => Real.sqrt n * (g (x n) - g μ) / |g1 (x n)|) atTop
      (𝓝 (g1 μ * Z / |g1 μ|)) := by
  have hx := tendsto_of_sqrt_mul hs
  have h1 := delta_method_sqrt hg hs
  have h2 : Tendsto (fun n => |g1 (x n)|) atTop (𝓝 |g1 μ|) :=
    (continuous_abs.tendsto _).comp (plugin_deriv_tendsto hc hx)
  exact h1.div h2 (abs_ne_zero.mpr hne)

/-- Plug-in confidence half-width z sqrt(deltaVar (g'(x_n)) s2 / n) has the right scale limit. -/
theorem plugin_se_tendsto {g1 : ℝ → ℝ} {μ s2 : ℝ} {x : ℕ → ℝ} (hc : ContinuousAt g1 μ)
    (hx : Tendsto x atTop (𝓝 μ)) :
    Tendsto (fun n => Real.sqrt (deltaVar (g1 (x n)) s2)) atTop
      (𝓝 (Real.sqrt (deltaVar (g1 μ) s2))) :=
  (Real.continuous_sqrt.tendsto _).comp (plugin_deltaVar_tendsto hc hx)

/-! ## 11. Hermite polynomials -/

/-- Probabilists' Hermite polynomials He_k. -/
def hermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | (k + 2), x => x * hermite (k + 1) x - ((k : ℝ) + 1) * hermite k x

theorem hermite_zero (x : ℝ) : hermite 0 x = 1 := rfl

theorem hermite_one (x : ℝ) : hermite 1 x = x := rfl

theorem hermite_succ_succ (k : ℕ) (x : ℝ) :
    hermite (k + 2) x = x * hermite (k + 1) x - ((k : ℝ) + 1) * hermite k x := rfl

/-- Three-term recurrence He_(k+1) = x He_k - k He_(k-1) for k >= 1. -/
theorem hermite_rec {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    hermite (k + 1) x = x * hermite k x - (k : ℝ) * hermite (k - 1) x := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  show x * hermite (j + 1) x - ((j : ℝ) + 1) * hermite j x = _
  simp

theorem hermite_two (x : ℝ) : hermite 2 x = x ^ 2 - 1 := by
  show x * x - (((0 : ℕ) : ℝ) + 1) * 1 = _
  push_cast; ring

theorem hermite_three (x : ℝ) : hermite 3 x = x ^ 3 - 3 * x := by
  show x * hermite 2 x - (((1 : ℕ) : ℝ) + 1) * x = _
  rw [hermite_two]; push_cast; ring

theorem hermite_four (x : ℝ) : hermite 4 x = x ^ 4 - 6 * x ^ 2 + 3 := by
  show x * hermite 3 x - (((2 : ℕ) : ℝ) + 1) * hermite 2 x = _
  rw [hermite_three, hermite_two]; push_cast; ring

theorem hermite_five (x : ℝ) : hermite 5 x = x ^ 5 - 10 * x ^ 3 + 15 * x := by
  show x * hermite 4 x - (((3 : ℕ) : ℝ) + 1) * hermite 3 x = _
  rw [hermite_four, hermite_three]; push_cast; ring

/-- Derivative He_(k+1)' = (k + 1) He_k, proved jointly for consecutive indices. -/
theorem hasDerivAt_hermite_pair (k : ℕ) :
    (∀ x, HasDerivAt (hermite (k + 1)) (((k : ℝ) + 1) * hermite k x) x) ∧
    (∀ x, HasDerivAt (hermite (k + 2)) (((k : ℝ) + 2) * hermite (k + 1) x) x) := by
  induction k with
  | zero =>
    have e1 : hermite 1 = fun x => x := by funext x; rfl
    have e2 : hermite 2 = fun x => x * x - 1 := by funext x; rw [hermite_two]; ring
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [e1]; exact (hasDerivAt_id' x).congr_deriv (by simp [hermite_zero])
    · rw [e2]
      refine (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).sub_const 1).congr_deriv ?_
      rw [hermite_one]; push_cast; ring
  | succ k ih =>
    refine ⟨fun x => (ih.2 x).congr_deriv (by push_cast; ring), fun x => ?_⟩
    have e : hermite (k + 3) = fun y => y * hermite (k + 2) y - ((k : ℝ) + 2) * hermite (k + 1) y := by
      funext y
      show y * hermite (k + 2) y - (((k + 1 : ℕ) : ℝ) + 1) * hermite (k + 1) y = _
      push_cast; ring
    show HasDerivAt (hermite (k + 3)) _ x
    rw [e]
    refine (((hasDerivAt_id' x).mul (ih.2 x)).sub ((ih.1 x).const_mul ((k : ℝ) + 2))).congr_deriv ?_
    show _ = (((k + 1 : ℕ) : ℝ) + 2) * (x * hermite (k + 1) x - ((k : ℝ) + 1) * hermite k x)
    rw [hermite_succ_succ k x]
    push_cast; ring

theorem hasDerivAt_hermite (k : ℕ) (x : ℝ) :
    HasDerivAt (hermite (k + 1)) (((k : ℝ) + 1) * hermite k x) x :=
  (hasDerivAt_hermite_pair k).1 x

/-- Derivative in the form He_k' = k He_(k-1) (all k). -/
theorem hasDerivAt_hermite_general (k : ℕ) (x : ℝ) :
    HasDerivAt (hermite k) ((k : ℝ) * hermite (k - 1) x) x := by
  cases k with
  | zero =>
    have e : hermite 0 = fun _ => 1 := by funext y; rfl
    rw [e]; simpa using hasDerivAt_const x (1 : ℝ)
  | succ k => simpa using hasDerivAt_hermite k x

/-- Parity He_k(-x) = (-1)^k He_k(x). -/
theorem hermite_neg_pair (k : ℕ) (x : ℝ) :
    hermite k (-x) = (-1) ^ k * hermite k x ∧
      hermite (k + 1) (-x) = (-1) ^ (k + 1) * hermite (k + 1) x := by
  induction k with
  | zero => simp [hermite_zero, hermite_one]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [hermite_succ_succ, hermite_succ_succ, ih.1, ih.2]; ring

theorem hermite_neg (k : ℕ) (x : ℝ) : hermite k (-x) = (-1) ^ k * hermite k x :=
  (hermite_neg_pair k x).1

theorem hermite_odd_zero (k : ℕ) : hermite (2 * k + 1) 0 = 0 := by
  have h := hermite_neg (2 * k + 1) 0
  rw [neg_zero, pow_succ, pow_mul] at h
  norm_num at h; linarith

theorem hermite_even_zero_succ (k : ℕ) :
    hermite (2 * k + 2) 0 = -((2 * k + 1 : ℕ) : ℝ) * hermite (2 * k) 0 := by
  rw [show 2 * k + 2 = 2 * k + 2 from rfl, hermite_succ_succ, show 2 * k + 1 = 2 * k + 1 from rfl,
    hermite_odd_zero]; push_cast; ring

/-! ## 12. Edgeworth expansions -/

/-- One-term Edgeworth CDF approximation with skewness g1 (abstract Phi, phi). -/
def edgeworth1 (Φ φ : ℝ → ℝ) (γ1 n z : ℝ) : ℝ := Φ z - φ z * (γ1 / (6 * Real.sqrt n)) * hermite 2 z

/-- Two-term Edgeworth CDF approximation with skewness g1 and excess kurtosis g2. -/
def edgeworth2 (Φ φ : ℝ → ℝ) (γ1 γ2 n z : ℝ) : ℝ :=
  edgeworth1 Φ φ γ1 n z - φ z * (γ2 / (24 * n) * hermite 3 z + γ1 ^ 2 / (72 * n) * hermite 5 z)

theorem edgeworth1_eq (Φ φ : ℝ → ℝ) (γ1 n z : ℝ) :
    edgeworth1 Φ φ γ1 n z = Φ z - φ z * (γ1 / (6 * Real.sqrt n)) * (z ^ 2 - 1) := by
  unfold edgeworth1; rw [hermite_two]

/-- Zero skewness removes the n^(-1/2) term. -/
theorem edgeworth1_symm (Φ φ : ℝ → ℝ) (n z : ℝ) : edgeworth1 Φ φ 0 n z = Φ z := by
  unfold edgeworth1; simp

/-- With zero skewness only the O(1/n) kurtosis term remains. -/
theorem edgeworth2_symm (Φ φ : ℝ → ℝ) (γ2 n z : ℝ) :
    edgeworth2 Φ φ 0 γ2 n z = Φ z - φ z * (γ2 / (24 * n)) * (z ^ 3 - 3 * z) := by
  unfold edgeworth2; rw [edgeworth1_symm, hermite_three]; ring

/-- Median correction: Phi(0) = 1/2 gives 1/2 + phi(0) g1 / (6 sqrt n). -/
theorem edgeworth1_zero {Φ : ℝ → ℝ} (φ : ℝ → ℝ) (hΦ : Φ 0 = 1 / 2) (γ1 n : ℝ) :
    edgeworth1 Φ φ γ1 n 0 = 1 / 2 + φ 0 * γ1 / (6 * Real.sqrt n) := by
  unfold edgeworth1; rw [hermite_two, hΦ]; ring

/-- The second-order terms vanish at the center (odd Hermite polynomials). -/
theorem edgeworth2_zero (Φ φ : ℝ → ℝ) (γ1 γ2 n : ℝ) :
    edgeworth2 Φ φ γ1 γ2 n 0 = edgeworth1 Φ φ γ1 n 0 := by
  unfold edgeworth2; rw [hermite_three, hermite_five]; ring

/-- At z = +-1 the skewness correction vanishes (He_2(+-1) = 0). -/
theorem edgeworth1_one (Φ φ : ℝ → ℝ) (γ1 n : ℝ) : edgeworth1 Φ φ γ1 n 1 = Φ 1 := by
  unfold edgeworth1; rw [hermite_two]; ring

theorem edgeworth1_neg_one (Φ φ : ℝ → ℝ) (γ1 n : ℝ) : edgeworth1 Φ φ γ1 n (-1) = Φ (-1) := by
  unfold edgeworth1; rw [hermite_two]; ring

/-- The skewness correction is antisymmetric in g1. -/
theorem edgeworth1_skew_flip (Φ φ : ℝ → ℝ) (γ1 n z : ℝ) :
    edgeworth1 Φ φ γ1 n z - Φ z = -(edgeworth1 Φ φ (-γ1) n z - Φ z) := by
  unfold edgeworth1; ring

/-- Edgeworth error bound |F_n - Phi| <= |phi| |g1| |He_2| / (6 sqrt n). -/
theorem edgeworth1_abs_sub (Φ φ : ℝ → ℝ) (γ1 z : ℝ) {n : ℝ} (hn : 0 < n) :
    |edgeworth1 Φ φ γ1 n z - Φ z| = |φ z| * |γ1| * |hermite 2 z| / (6 * Real.sqrt n) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  unfold edgeworth1
  rw [show Φ z - φ z * (γ1 / (6 * Real.sqrt n)) * hermite 2 z - Φ z =
    -(φ z * γ1 * hermite 2 z / (6 * Real.sqrt n)) by ring, abs_neg, abs_div, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 6 * Real.sqrt n)]

theorem tendsto_inv_six_sqrt : Tendsto (fun n : ℕ => 6 * Real.sqrt n) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)

theorem tendsto_div_six_sqrt (c : ℝ) : Tendsto (fun n : ℕ => c / (6 * Real.sqrt n)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_inv_six_sqrt

theorem tendsto_div_mul_n (c d : ℝ) (hd : 0 < d) : Tendsto (fun n : ℕ => c / (d * n)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hd)

/-- The Edgeworth correction vanishes as n -> infinity: F_n(z) -> Phi(z). -/
theorem edgeworth1_tendsto (Φ φ : ℝ → ℝ) (γ1 z : ℝ) :
    Tendsto (fun n : ℕ => edgeworth1 Φ φ γ1 n z) atTop (𝓝 (Φ z)) := by
  have h := (tendsto_const_nhds (x := Φ z)).sub
    (((tendsto_const_nhds (x := φ z)).mul (tendsto_div_six_sqrt γ1)).mul
      (tendsto_const_nhds (x := hermite 2 z)))
  rw [mul_zero, zero_mul, sub_zero] at h
  exact h

theorem edgeworth2_tendsto (Φ φ : ℝ → ℝ) (γ1 γ2 z : ℝ) :
    Tendsto (fun n : ℕ => edgeworth2 Φ φ γ1 γ2 n z) atTop (𝓝 (Φ z)) := by
  have h2 := (tendsto_const_nhds (x := φ z)).mul
    (((tendsto_div_mul_n γ2 24 (by norm_num)).mul (tendsto_const_nhds (x := hermite 3 z))).add
      ((tendsto_div_mul_n (γ1 ^ 2) 72 (by norm_num)).mul (tendsto_const_nhds (x := hermite 5 z))))
  have h := (edgeworth1_tendsto Φ φ γ1 z).sub h2
  rw [zero_mul, zero_mul, add_zero, mul_zero, sub_zero] at h
  exact h

/-! ## 13. Cornish-Fisher quantile expansion -/

/-- Cornish-Fisher quantile with skewness g1 and excess kurtosis g2. -/
def cfQuantile (γ1 γ2 n z : ℝ) : ℝ :=
  z + γ1 / (6 * Real.sqrt n) * (z ^ 2 - 1) + γ2 / (24 * n) * (z ^ 3 - 3 * z) -
    γ1 ^ 2 / (36 * n) * (2 * z ^ 3 - 5 * z)

/-- Hermite form of Cornish-Fisher: 2 z^3 - 5 z = 2 He_3 + He_1. -/
theorem cfQuantile_hermite (γ1 γ2 n z : ℝ) :
    cfQuantile γ1 γ2 n z = z + γ1 / (6 * Real.sqrt n) * hermite 2 z + γ2 / (24 * n) * hermite 3 z -
      γ1 ^ 2 / (36 * n) * (2 * hermite 3 z + hermite 1 z) := by
  unfold cfQuantile; rw [hermite_two, hermite_three, hermite_one]; ring

/-- Normal case: no corrections. -/
theorem cfQuantile_normal (n z : ℝ) : cfQuantile 0 0 n z = z := by
  unfold cfQuantile; simp

/-- Median shift -g1 / (6 sqrt n): opposite in sign to the skewness. -/
theorem cfQuantile_zero (γ1 γ2 n : ℝ) : cfQuantile γ1 γ2 n 0 = -γ1 / (6 * Real.sqrt n) := by
  unfold cfQuantile; ring

theorem cfQuantile_zero_neg {γ1 n : ℝ} (hγ : 0 < γ1) (hn : 0 < n) (γ2 : ℝ) :
    cfQuantile γ1 γ2 n 0 < 0 := by
  rw [cfQuantile_zero]
  have : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  apply div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- At z = 1 the first-order skewness term vanishes. -/
theorem cfQuantile_one (γ1 γ2 n : ℝ) :
    cfQuantile γ1 γ2 n 1 = 1 - γ2 / (12 * n) + γ1 ^ 2 / (12 * n) := by
  unfold cfQuantile
  by_cases hn : n = 0
  · subst hn; simp
  · field_simp; ring

theorem cfQuantile_neg_one (γ1 γ2 n : ℝ) :
    cfQuantile γ1 γ2 n (-1) = -1 + γ2 / (12 * n) - γ1 ^ 2 / (12 * n) := by
  unfold cfQuantile
  by_cases hn : n = 0
  · subst hn; simp
  · field_simp; ring

/-- Symmetric distributions: the Cornish-Fisher map is odd. -/
theorem cfQuantile_odd (γ2 n z : ℝ) : cfQuantile 0 γ2 n (-z) = -cfQuantile 0 γ2 n z := by
  unfold cfQuantile; ring

/-- Skewness enters the first-order term linearly with the sign of He_2. -/
theorem cfQuantile_skew_part (γ1 n z : ℝ) :
    cfQuantile γ1 0 n z - cfQuantile (-γ1) 0 n z = 2 * (γ1 / (6 * Real.sqrt n)) * (z ^ 2 - 1) := by
  unfold cfQuantile; ring

/-- First-order Edgeworth / Cornish-Fisher duality: the phi-weighted quantile shift cancels the
Edgeworth skewness correction. -/
theorem edgeworth_cf_duality (Φ φ : ℝ → ℝ) (γ1 n z : ℝ) :
    edgeworth1 Φ φ γ1 n z + φ z * (γ1 / (6 * Real.sqrt n) * (z ^ 2 - 1)) = Φ z := by
  unfold edgeworth1; rw [hermite_two]; ring

theorem cfQuantile_tendsto (γ1 γ2 z : ℝ) :
    Tendsto (fun n : ℕ => cfQuantile γ1 γ2 n z) atTop (𝓝 z) := by
  have h := (((tendsto_const_nhds (x := z)).add
    ((tendsto_div_six_sqrt γ1).mul (tendsto_const_nhds (x := z ^ 2 - 1)))).add
    ((tendsto_div_mul_n γ2 24 (by norm_num)).mul (tendsto_const_nhds (x := z ^ 3 - 3 * z)))).sub
    ((tendsto_div_mul_n (γ1 ^ 2) 36 (by norm_num)).mul (tendsto_const_nhds (x := 2 * z ^ 3 - 5 * z)))
  simp only [zero_mul, add_zero, sub_zero] at h
  exact h

/-! ## 14. Verified numerical examples -/

theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Poisson VST at mu = 4: value 4, derivative 1/2, asymptotic variance 1. -/
theorem example_poisson_four :
    poissonVST 4 = 4 ∧ HasDerivAt poissonVST (1 / 2) 4 ∧ deltaVar (1 / 2) 4 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold poissonVST; rw [sqrt_four]; norm_num
  · exact (hasDerivAt_poissonVST (by norm_num)).congr_deriv (by rw [sqrt_four])
  · unfold deltaVar; norm_num

/-- Binomial VST at p = 1/2: value pi / 2, derivative 2, asymptotic variance 1. -/
theorem example_binom_half :
    binomVST (1 / 2) = Real.pi / 2 ∧ HasDerivAt binomVST 2 (1 / 2) ∧ deltaVar 2 (1 / 4) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold binomVST
    have hs : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
      rw [show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by positivity)]
    rw [hs, ← Real.sin_pi_div_four,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  · refine (hasDerivAt_binomVST (by norm_num) (by norm_num)).congr_deriv ?_
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · unfold deltaVar; norm_num

theorem abs_half_lt_one : |(1 / 2 : ℝ)| < 1 := abs_lt.mpr ⟨by norm_num, by norm_num⟩

/-- Fisher z at rho = 1/2: artanh(1/2) = log 3 / 2, round trip, derivative 4/3, variance 1. -/
theorem example_fisherZ_half :
    fisherZ (1 / 2) = 1 / 2 * Real.log 3 ∧ zInv (fisherZ (1 / 2)) = 1 / 2 ∧
      HasDerivAt fisherZ (4 / 3) (1 / 2) ∧ deltaVar (4 / 3) (9 / 16) = 1 := by
  refine ⟨?_, zInv_fisherZ abs_half_lt_one, ?_, ?_⟩
  · unfold fisherZ; norm_num
  · exact (hasDerivAt_fisherZ abs_half_lt_one).congr_deriv (by norm_num)
  · unfold deltaVar; norm_num

theorem example_tanh_artanh_half : Real.tanh (fisherZ (1 / 2)) = 1 / 2 := by
  rw [← zInv_eq_tanh, zInv_fisherZ abs_half_lt_one]

/-- Linear-model triad at R^2 = 1/2: W = n, LR = n log 2, S = n / 2. -/
theorem example_triad_half (n : ℝ) :
    waldLM n (1 / 2) = n ∧ lrLM n (1 / 2) = n * Real.log 2 ∧ scoreLM n (1 / 2) = n / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold waldLM; norm_num
  · unfold lrLM; rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  · unfold scoreLM; ring

theorem example_triad_half_order {n : ℝ} (hn : 0 < n) : n / 2 < n * Real.log 2 ∧ n * Real.log 2 < n := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> nlinarith

/-- Pitman AREs side by side: 2/pi < 108/125 < 3/pi < 1 < 3/2 < 2 and pi^2/9 > 1. -/
theorem example_are_chain :
    2 / Real.pi < 108 / 125 ∧ (108 : ℝ) / 125 < 3 / Real.pi ∧ 3 / Real.pi < 1 ∧
      1 < Real.pi ^ 2 / 9 ∧ (1 : ℝ) < 3 / 2 ∧ (3 : ℝ) / 2 < 2 := by
  refine ⟨?_, hodgesLehmann_lt_normal, three_div_pi_lt_one, pi_sq_div_nine_gt_one, by norm_num,
    by norm_num⟩
  rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]

/-- Laplace: the median needs half the sample size of the mean. -/
theorem example_laplace_sample_size {n1 n2 b : ℝ} (hb : 0 < b) (hn1 : n1 ≠ 0) (hn2 : n2 ≠ 0)
    (h : medianAVar (1 / (2 * b)) / n1 = 2 * b ^ 2 / n2) : n2 / n1 = 2 := by
  rw [pitmanARE_sample_size (by rw [medianAVar_laplace hb]; positivity) hn1 hn2 h,
    are_median_mean_laplace hb]

/-- Misspecification: A = 2, B = 8 give sandwich 2, four times the model-based 1/2. -/
theorem example_sandwich :
    sandwichVar 2 8 = 2 ∧ sandwichVar 2 8 = 4 * (1 / 2) ∧ (1 : ℝ) / 2 < sandwichVar 2 8 := by
  unfold sandwichVar; norm_num

theorem example_hermite_zero :
    hermite 2 0 = -1 ∧ hermite 3 0 = 0 ∧ hermite 4 0 = 3 ∧ hermite 5 0 = 0 := by
  rw [hermite_two, hermite_three, hermite_four, hermite_five]; norm_num

theorem example_hermite_one :
    hermite 2 1 = 0 ∧ hermite 3 1 = -2 ∧ hermite 4 1 = -2 ∧ hermite 5 1 = 6 := by
  rw [hermite_two, hermite_three, hermite_four, hermite_five]; norm_num

theorem example_hermite_two :
    hermite 2 2 = 3 ∧ hermite 3 2 = 2 ∧ hermite 4 2 = -5 ∧ hermite 5 2 = -18 := by
  rw [hermite_two, hermite_three, hermite_four, hermite_five]; norm_num

/-- Cornish-Fisher values: z = 2 with skewness 1 at n = 1 and n = 4, and kurtosis 1 at n = 1. -/
theorem example_cf_two :
    cfQuantile 1 0 1 2 = 7 / 3 ∧ cfQuantile 1 0 4 2 = 53 / 24 ∧ cfQuantile 0 1 1 2 = 25 / 12 := by
  unfold cfQuantile
  rw [sqrt_four, Real.sqrt_one]; norm_num

theorem example_cf_zero : cfQuantile 1 0 4 0 = -1 / 12 := by
  rw [cfQuantile_zero, sqrt_four]; norm_num

theorem example_cf_one : cfQuantile 1 1 1 1 = 1 := by
  rw [cfQuantile_one]; norm_num

theorem example_edgeworth_center {Φ : ℝ → ℝ} (φ : ℝ → ℝ) (hΦ : Φ 0 = 1 / 2) :
    edgeworth1 Φ φ 1 4 0 = 1 / 2 + φ 0 / 12 := by
  rw [edgeworth1_zero φ hΦ, sqrt_four]; ring

/-- Box-Cox at lambda = 1/2 and mu = 4: derivative 1/2, variance stabilized to c. -/
theorem example_boxCox_half : HasDerivAt (boxCox (1 / 2)) (1 / 2) 4 := by
  refine (hasDerivAt_boxCox (by norm_num) (by norm_num)).congr_deriv ?_
  rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
    ← Real.sqrt_eq_rpow, sqrt_four]; norm_num

theorem example_log_two : deltaVar (1 / 2) (1 * 2 ^ 2) = 1 := log_vst_deltaVar 1 (by norm_num)

/-- Negative binomial with r = 1 at mu = 1: V = 2, derivative 1 / sqrt 2, variance 1. -/
theorem example_negBin_one :
    HasDerivAt (negBinVST 1) (1 / Real.sqrt 2) 1 ∧ deltaVar (1 / Real.sqrt 2) 2 = 1 := by
  refine ⟨(hasDerivAt_negBinVST (by norm_num) (by norm_num)).congr_deriv (by norm_num),
    deltaVar_inv_sqrt (by norm_num)⟩

end

end StatKit.AsymptoticsAndDeltaMethod
