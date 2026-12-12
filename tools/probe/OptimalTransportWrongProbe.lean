/- NEGATIVE PROBE (must FAIL to compile): wrong optimal-transport claims.
   True: on p = (3/4, 1/4), q = (1/4, 3/4) the total variation distance is exactly 1/2 (and TV is
   never above 1 for probability vectors); the maximal coupling attains TV exactly; the
   rearrangement inequality says the sorted pairing maximizes sum x_i y_sigma(i); on the grid
   (0, 1, 3) with p = (1/2, 1/2, 0), q = (0, 1/2, 1/2) the W_1 cost of the monotone coupling equals
   the CDF L^1 bound 3/2 (and no coupling beats it).
   Each claim below is intentionally false. -/
import StatKit.OptimalTransport
open StatKit.OptimalTransport

/-- TV of the two-point example equals 1/4 (false: it is 1/2). -/
theorem wrong_tv_value : tvDist ex2p ex2q = 1 / 4 := by
  rw [ex2_tv]

/-- The maximal coupling beats TV (false: it attains TV exactly). -/
theorem wrong_max_cost_lt {n : ℕ} {p q : Fin n → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    transportCost discCost (maxCoupling p q) < tvDist p q := by
  rw [transportCost_maxCoupling hp hq]

/-- TV above 1 on a concrete pair (false: it is 1/2 <= 1). -/
theorem wrong_tv_gt_one : tvDist ex2p ex2q > 1 := by
  rw [ex2_tv]; norm_num

/-- Rearrangement reversed on x = (0, 2), y = (0, 3) with the swap (false: 6 > 0). -/
theorem wrong_rearrangement :
    ∑ i : Fin 2, (![0, 2] : Fin 2 → ℝ) i * (![0, 3] : Fin 2 → ℝ) i
      ≤ ∑ i : Fin 2, (![0, 2] : Fin 2 → ℝ) i * (![0, 3] : Fin 2 → ℝ) (Equiv.swap 0 1 i) := by
  simp [Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- W_1 of the monotone coupling strictly below the CDF L^1 bound (false: both are 3/2). -/
theorem wrong_w1_lt_cdf :
    transportCost (fun i j => |ex3x i - ex3x j|) ex3π
      < ∑ k : Fin (3 - 1), (ex3x (hi k) - ex3x (lo k)) * |cdf ex3p (lo k) - cdf ex3q (lo k)| := by
  rw [ex3_cost, ex3_cdf]; norm_num
