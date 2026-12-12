/- NEGATIVE PROBE (must FAIL to compile): wrong convex-optimization claims.
   True: f(x) = (1/2)(4 x0^2 + x1^2) with gradient (4 x0, x1) is exactly 1-strongly convex and 4-smooth
   (not 2-smooth, not 2-strongly convex); GD at eta = 2/5 contracts ||x||^2 by exactly (3/5)^2 = 9/25;
   Fenchel-Young is dot x s <= f x + f* s (not reversed); the orthant projection of (1, -2) is (1, 0);
   exp*(1) = 1 log 1 - 1 = -1; the subgradient bound R G / sqrt T at R = 2, G = 1, T = 4 is 1.
   Each claim below is intentionally false. -/
import StatKit.ConvexOptimization
open StatKit.ConvexOptimization StatKit.PCAAndLowRank

/-- Wrong smoothness constant (true: L = 4; fails at x = 0, y = (1, 0)). -/
theorem wrong_smooth_L2 : IsLSmooth exF exG 2 := by
  intro x y
  simp only [exF, dot_fin2, sqNorm_fin2, Pi.sub_apply, (exG_apply x).1, (exG_apply x).2]
  nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]

/-- Wrong strong-convexity constant (true: mu = 1; fails at x = 0, y = (0, 1)). -/
theorem wrong_sc_mu2 : IsStronglyConvex exF exG 2 := by
  intro x y
  simp only [exF, dot_fin2, sqNorm_fin2, Pi.sub_apply, (exG_apply x).1, (exG_apply x).2]
  nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]

/-- GD contraction better than the sharp (3/5)^2 = 9/25 on (1, 1) at eta = 2/5. -/
theorem wrong_nesterov_rate :
    sqNorm (gdStep exG (2 / 5) ![(1 : ℝ), 1]) ≤ (8 / 25) * sqNorm ![(1 : ℝ), 1] := by
  rw [ex_gd_nesterov_exact, sqNorm_fin2]
  norm_num

/-- Reversed Fenchel-Young for (1/2)||.||^2 at x = (1, 0), s = 0 (true: 0 <= 1/2). -/
theorem wrong_young_reversed :
    (1 / 2) * sqNorm ![(1 : ℝ), 0] + (1 / 2) * sqNorm ![(0 : ℝ), 0] ≤ dot ![(1 : ℝ), 0] ![0, 0] := by
  rw [dot_fin2, sqNorm_fin2, sqNorm_fin2]
  norm_num

/-- Wrong orthant projection of (1, -2) (true: (1, 0); (0, 0) loses to y = (1, 0)). -/
theorem wrong_orthant_proj : IsProj orthant ![(1 : ℝ), -2] ![0, 0] := by
  refine ⟨show ∀ i, (0 : ℝ) ≤ ![(0 : ℝ), 0] i from fun i => by fin_cases i <;> simp, fun y hy => ?_⟩
  have hy' : ∀ i, 0 ≤ y i := hy
  rw [sqNorm_fin2, sqNorm_fin2]
  simp
  nlinarith [hy' 0, hy' 1]

/-- Wrong exponential conjugate value (true: exp*(1) = -1). -/
theorem wrong_exp_conj_one : (1 : ℝ) * Real.log 1 - 1 = 0 := by
  simp

/-- Wrong optimal subgradient bound (true: R G / sqrt T = 1 at R = 2, G = 1, T = 4). -/
theorem wrong_subgrad_bound : (2 : ℝ) * 1 / √((4 : ℕ) : ℝ) = 1 / 2 := by
  rw [ex_subgrad_bound]
  norm_num
