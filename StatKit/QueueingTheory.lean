import StatKit.ExtremeValueTheory

/-!
# StatKit.QueueingTheory: Little's law, M/M/1, M/M/1/K, Erlang B / C, Pollaczek-Khinchine,
Kingman, Jackson networks

Classical queueing theory, stated exactly. Little's law holds identically on any finite sample
path (L_T = lambda_T W_T, with the area written as the integral of the number-in-system process),
and the steady-state decomposition L = lambda W, L_q = lambda W_q, W = W_q + 1 / mu, L = L_q + rho
is packaged as a reusable structure. The M/M/1 queue gets its geometric stationary law with
detailed / global balance, exact normalization and tails as tsums, the mean rho / (1 - rho), second
moment rho (1 + rho) / (1 - rho)^2, variance rho / (1 - rho)^2 and queue length rho^2 / (1 - rho)
as exact infinite sums, Little's law, strict monotonicity and heavy-traffic blow-up, and the
sojourn (Exp(mu - lambda)) and waiting (atom 1 - rho at 0) time laws with means and variance as
improper integrals. M/M/1/K: truncated geometric law (rho /= 1 and the uniform rho = 1 case),
blocking probability, flow balance lambda (1 - p_B) = mu (1 - pi_0), throughput <= min(lambda, mu),
strict decrease of blocking in K and convergence to M/M/1. M/M/c/c: truncated Poisson law, the
exact Erlang-B recursion, carried traffic = busy servers < c, strict monotonicity in c and a.
M/M/c: Erlang C, its exact relation to Erlang B, B < C, the c = 1 reduction, W_q = C / (c mu -
lambda) and resource pooling (M/M/2 vs one fast server vs two separate queues). M/G/1:
Pollaczek-Khinchine (M/M/1, M/D/1 exact halving, M/E_k/1 monotone interpolation, variability
always hurts) and Kingman's G/G/1 formula. Jackson networks: product-form normalization over
ℕ^m, total mean sum_i rho_i / (1 - rho_i), network Little's law, flow conservation, tandem and
feedback specializations. Section 8 has exact numerical checks.
-/

namespace StatKit.QueueingTheory

open Finset Filter Topology MeasureTheory

noncomputable section

/-! ## 1. Little's law -/

/-- Total area under the number-in-system curve of a finite sample path. -/
def pathArea {n : ℕ} (a d : Fin n → ℝ) : ℝ := ∑ i, (d i - a i)

/-- Time-average number in system over the horizon [0, T]. -/
def pathL {n : ℕ} (a d : Fin n → ℝ) (T : ℝ) : ℝ := pathArea a d / T

/-- Empirical arrival rate N / T. -/
def pathLam (n : ℕ) (T : ℝ) : ℝ := (n : ℝ) / T

/-- Empirical mean sojourn time (1 / N) sum (d_i - a_i). -/
def pathW {n : ℕ} (a d : Fin n → ℝ) : ℝ := (1 / (n : ℝ)) * pathArea a d

/-- Exact finite-horizon sample-path Little's law L_T = lambda_T W_T. -/
theorem little_sample_path {n : ℕ} (a d : Fin n → ℝ) {T : ℝ} (hn : 0 < n) (hT : T ≠ 0) :
    pathL a d T = pathLam n T * pathW a d := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold pathL pathLam pathW
  field_simp

theorem pathArea_nonneg {n : ℕ} (a d : Fin n → ℝ) (had : ∀ i, a i ≤ d i) : 0 ≤ pathArea a d :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (had i)

theorem pathArea_le {n : ℕ} (a d : Fin n → ℝ) {T : ℝ} (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, d i ≤ T) :
    pathArea a d ≤ n * T := by
  unfold pathArea
  calc ∑ i, (d i - a i) ≤ ∑ _i : Fin n, T :=
        Finset.sum_le_sum fun i _ => by linarith [ha i, hd i]
    _ = n * T := by simp

theorem pathL_nonneg {n : ℕ} (a d : Fin n → ℝ) {T : ℝ} (hT : 0 < T) (had : ∀ i, a i ≤ d i) :
    0 ≤ pathL a d T := div_nonneg (pathArea_nonneg a d had) hT.le

/-- The time-average number in system never exceeds the number of customers. -/
theorem pathL_le {n : ℕ} (a d : Fin n → ℝ) {T : ℝ} (hT : 0 < T) (ha : ∀ i, 0 ≤ a i)
    (hd : ∀ i, d i ≤ T) : pathL a d T ≤ n := by
  unfold pathL
  rw [div_le_iff₀ hT]
  exact pathArea_le a d ha hd

theorem pathW_nonneg {n : ℕ} (a d : Fin n → ℝ) (had : ∀ i, a i ≤ d i) : 0 ≤ pathW a d :=
  mul_nonneg (by positivity) (pathArea_nonneg a d had)

/-- The mean sojourn time of customers inside [0, T] is at most T. -/
theorem pathW_le {n : ℕ} (a d : Fin n → ℝ) {T : ℝ} (hn : 0 < n) (ha : ∀ i, 0 ≤ a i)
    (hd : ∀ i, d i ≤ T) : pathW a d ≤ T := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold pathW
  rw [one_div, inv_mul_le_iff₀ hn']
  exact pathArea_le a d ha hd

/-- The area is the integral over [0, T] of the number-in-system process
N(t) = sum_i 1{a_i <= t <= d_i}. -/
theorem integral_numberInSystem {n : ℕ} (a d : Fin n → ℝ) {T : ℝ} (ha : ∀ i, 0 ≤ a i)
    (had : ∀ i, a i ≤ d i) (hd : ∀ i, d i ≤ T) :
    ∫ t in Set.Icc 0 T, (∑ i, (Set.Icc (a i) (d i)).indicator (fun _ => (1 : ℝ)) t)
      = pathArea a d := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ measurableSet_Icc, measureReal_restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc (ha i) (hd i)), Real.volume_real_Icc_of_le (had i),
      smul_eq_mul, mul_one]
  · intro i _
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Icc

/-- Little's law with the area written as the integral of the number-in-system process. -/
theorem little_integral_form {n : ℕ} (a d : Fin n → ℝ) {T : ℝ} (hn : 0 < n) (hT : 0 < T)
    (ha : ∀ i, 0 ≤ a i) (had : ∀ i, a i ≤ d i) (hd : ∀ i, d i ≤ T) :
    (1 / T) * ∫ t in Set.Icc 0 T, (∑ i, (Set.Icc (a i) (d i)).indicator (fun _ => (1 : ℝ)) t)
      = pathLam n T * pathW a d := by
  rw [integral_numberInSystem a d ha had hd, ← little_sample_path a d hn hT.ne', pathL]
  ring

/-! ### Steady-state Little decomposition -/

/-- Steady-state relations: W = W_q + 1 / mu, L = lambda W, L_q = lambda W_q. -/
structure LittleSystem (lam μ L Lq W Wq : ℝ) : Prop where
  hW : W = Wq + 1 / μ
  hL : L = lam * W
  hLq : Lq = lam * Wq

theorem LittleSystem.L_eq {lam μ L Lq W Wq : ℝ} (h : LittleSystem lam μ L Lq W Wq) :
    L = Lq + lam / μ := by
  rw [h.hL, h.hLq, h.hW]; ring

/-- Expected number in service L_s = L - L_q = lambda / mu = rho. -/
theorem LittleSystem.Ls_eq {lam μ L Lq W Wq : ℝ} (h : LittleSystem lam μ L Lq W Wq) :
    L - Lq = lam / μ := by
  rw [h.L_eq]; ring

theorem LittleSystem.W_eq_L_div {lam μ L Lq W Wq : ℝ} (h : LittleSystem lam μ L Lq W Wq)
    (hl : lam ≠ 0) : W = L / lam := by
  rw [h.hL]; field_simp

theorem LittleSystem.Wq_eq_Lq_div {lam μ L Lq W Wq : ℝ} (h : LittleSystem lam μ L Lq W Wq)
    (hl : lam ≠ 0) : Wq = Lq / lam := by
  rw [h.hLq]; field_simp

theorem LittleSystem.W_sub_Wq {lam μ L Lq W Wq : ℝ} (h : LittleSystem lam μ L Lq W Wq) :
    W - Wq = 1 / μ := by
  rw [h.hW]; ring

/-- Any (W_q, lambda, mu) builds a consistent Little system. -/
theorem littleSystem_of (lam μ Wq : ℝ) :
    LittleSystem lam μ (lam * (Wq + 1 / μ)) (lam * Wq) (Wq + 1 / μ) Wq :=
  ⟨rfl, rfl, rfl⟩

/-! ## 2. The M/M/1 queue -/

theorem norm_lt_one_of {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : ‖ρ‖ < 1 := by
  rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith

/-- Stationary law of the M/M/1 queue length: (1 - rho) rho^k. -/
def mm1Pi (ρ : ℝ) (k : ℕ) : ℝ := (1 - ρ) * ρ ^ k

theorem mm1Pi_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (k : ℕ) : 0 ≤ mm1Pi ρ k :=
  mul_nonneg (by linarith) (pow_nonneg h0 k)

theorem mm1Pi_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (k : ℕ) : 0 < mm1Pi ρ k :=
  mul_pos (by linarith) (pow_pos h0 k)

/-- Traffic intensity rho = lambda / mu lies in (0, 1) iff 0 < lambda < mu. -/
theorem traffic_mem_Ioo {lam μ : ℝ} (hl : 0 < lam) (hlμ : lam < μ) :
    0 < lam / μ ∧ lam / μ < 1 := by
  have hμ : 0 < μ := hl.trans hlμ
  exact ⟨div_pos hl hμ, (div_lt_one hμ).mpr hlμ⟩

theorem traffic_lt_one_iff {lam μ : ℝ} (hμ : 0 < μ) : lam / μ < 1 ↔ lam < μ := div_lt_one hμ

/-- Detailed balance lambda pi_k = mu pi_(k+1). -/
theorem mm1_detailed_balance {lam μ : ℝ} (hμ : μ ≠ 0) (k : ℕ) :
    lam * mm1Pi (lam / μ) k = μ * mm1Pi (lam / μ) (k + 1) := by
  unfold mm1Pi; rw [pow_succ]; field_simp

/-- Global balance (lambda + mu) pi_(k+1) = lambda pi_k + mu pi_(k+2). -/
theorem mm1_global_balance {lam μ : ℝ} (hμ : μ ≠ 0) (k : ℕ) :
    (lam + μ) * mm1Pi (lam / μ) (k + 1)
      = lam * mm1Pi (lam / μ) k + μ * mm1Pi (lam / μ) (k + 2) := by
  have h1 := mm1_detailed_balance (lam := lam) hμ k
  have h2 := mm1_detailed_balance (lam := lam) hμ (k + 1)
  linarith

/-- Boundary balance lambda pi_0 = mu pi_1. -/
theorem mm1_boundary_balance {lam μ : ℝ} (hμ : μ ≠ 0) :
    lam * mm1Pi (lam / μ) 0 = μ * mm1Pi (lam / μ) 1 := mm1_detailed_balance hμ 0

theorem mm1Pi_succ (ρ : ℝ) (k : ℕ) : mm1Pi ρ (k + 1) = ρ * mm1Pi ρ k := by
  unfold mm1Pi; ring

theorem mm1Pi_hasSum {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : HasSum (mm1Pi ρ) 1 := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - ρ)
  rw [mul_inv_cancel₀ (sub_pos.mpr h1).ne'] at h
  exact h

/-- Exact normalization sum_k pi_k = 1. -/
theorem mm1Pi_tsum {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : ∑' k, mm1Pi ρ k = 1 :=
  (mm1Pi_hasSum h0 h1).tsum_eq

/-- Idle probability pi_0 = 1 - rho. -/
theorem mm1Pi_zero (ρ : ℝ) : mm1Pi ρ 0 = 1 - ρ := by simp [mm1Pi]

/-- Busy probability 1 - pi_0 = rho. -/
theorem mm1_busy (ρ : ℝ) : 1 - mm1Pi ρ 0 = ρ := by rw [mm1Pi_zero]; ring

/-- Finite partial sums sum_(k < n) pi_k = 1 - rho^n. -/
theorem mm1Pi_partial (ρ : ℝ) (n : ℕ) : ∑ k ∈ range n, mm1Pi ρ k = 1 - ρ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; unfold mm1Pi; ring

/-- Tail probability P(N >= n) = sum_k pi_(k+n) = rho^n. -/
theorem mm1_tail {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) :
    ∑' k, mm1Pi ρ (k + n) = ρ ^ n := by
  have h := (mm1Pi_hasSum h0 h1).mul_left (ρ ^ n)
  rw [mul_one] at h
  refine HasSum.tsum_eq ?_
  convert h using 1
  funext k; unfold mm1Pi; ring

/-- The tail is the complement of the partial sum. -/
theorem mm1_tail_eq_one_sub {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) :
    ∑' k, mm1Pi ρ (k + n) = 1 - ∑ k ∈ range n, mm1Pi ρ k := by
  rw [mm1_tail h0 h1, mm1Pi_partial]; ring

/-- Probability of more than n customers is strictly decreasing in n. -/
theorem mm1_tail_strictAnti {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (n : ℕ) :
    ∑' k, mm1Pi ρ (k + (n + 1)) < ∑' k, mm1Pi ρ (k + n) := by
  rw [mm1_tail h0.le h1, mm1_tail h0.le h1]
  exact pow_lt_pow_right_of_lt_one₀ h0 h1 (Nat.lt_succ_self n)

/-! ### Moments of the M/M/1 queue length -/

/-- Mean system size L = rho / (1 - rho). -/
def mm1L (ρ : ℝ) : ℝ := ρ / (1 - ρ)

/-- Mean queue length L_q = rho^2 / (1 - rho). -/
def mm1Lq (ρ : ℝ) : ℝ := ρ ^ 2 / (1 - ρ)

/-- Variance of the system size rho / (1 - rho)^2. -/
def mm1VarN (ρ : ℝ) : ℝ := ρ / (1 - ρ) ^ 2

theorem mm1_mean_hasSum {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * mm1Pi ρ k) (mm1L ρ) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one_of h0 h1)).mul_left (1 - ρ)
  have hne : (1 - ρ) ≠ 0 := (sub_pos.mpr h1).ne'
  convert h using 1
  · funext k; simp only [mm1Pi]; ring
  · unfold mm1L; field_simp

/-- Exact mean E[N] = sum_k k pi_k = rho / (1 - rho). -/
theorem mm1_mean {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∑' k : ℕ, (k : ℝ) * mm1Pi ρ k = ρ / (1 - ρ) := (mm1_mean_hasSum h0 h1).tsum_eq

/-- sum_k k^2 r^k = r (1 + r) / (1 - r)^3. -/
theorem hasSum_sq_mul_geometric {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * r ^ k) (r * (1 + r) / (1 - r) ^ 3) := by
  have hn := norm_lt_one_of h0 h1
  obtain ⟨S, hS⟩ := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have h1s := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h0s := hasSum_geometric_of_lt_one h0 h1
  have hshift : HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ (k + 1)) S := by
    have := (hasSum_nat_add_iff' 1).mpr hS
    simpa using this
  have hcomb : HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ (k + 1))
      (r * S + 2 * r * (r / (1 - r) ^ 2) + r * (1 - r)⁻¹) := by
    have := ((hS.mul_left r).add (h1s.mul_left (2 * r))).add (h0s.mul_left r)
    convert this using 1
    funext k; ring
  have hEq := hshift.unique hcomb
  have hne : (1 - r) ≠ 0 := (sub_pos.mpr h1).ne'
  have hX : 2 * r * (r / (1 - r) ^ 2) + r * (1 - r)⁻¹ = r * (1 + r) / (1 - r) ^ 2 := by
    field_simp; ring
  have h2 : S * (1 - r) = r * (1 + r) / (1 - r) ^ 2 := by linarith
  rw [eq_div_iff (pow_ne_zero 2 hne)] at h2
  have hS3 : S = r * (1 + r) / (1 - r) ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hne)]
    calc S * (1 - r) ^ 3 = S * (1 - r) * (1 - r) ^ 2 := by ring
      _ = r * (1 + r) := h2
  rw [← hS3]; exact hS

/-- Exact second moment E[N^2] = rho (1 + rho) / (1 - rho)^2. -/
theorem mm1_second_moment_hasSum {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * mm1Pi ρ k) (ρ * (1 + ρ) / (1 - ρ) ^ 2) := by
  have h := (hasSum_sq_mul_geometric h0 h1).mul_left (1 - ρ)
  have hne : (1 - ρ) ≠ 0 := (sub_pos.mpr h1).ne'
  convert h using 1
  · funext k; simp only [mm1Pi]; ring
  · field_simp

theorem mm1_second_moment {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∑' k : ℕ, (k : ℝ) ^ 2 * mm1Pi ρ k = ρ * (1 + ρ) / (1 - ρ) ^ 2 :=
  (mm1_second_moment_hasSum h0 h1).tsum_eq

/-- Exact variance Var(N) = E[N^2] - E[N]^2 = rho / (1 - rho)^2. -/
theorem mm1_variance {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    (∑' k : ℕ, (k : ℝ) ^ 2 * mm1Pi ρ k) - (∑' k : ℕ, (k : ℝ) * mm1Pi ρ k) ^ 2 = mm1VarN ρ := by
  have hne : (1 - ρ) ≠ 0 := (sub_pos.mpr h1).ne'
  rw [mm1_second_moment h0 h1, mm1_mean h0 h1, mm1VarN]
  field_simp; ring

/-- Variance exceeds the mean (overdispersion of the geometric law): Var(N) = L / (1 - rho). -/
theorem mm1VarN_eq (ρ : ℝ) : mm1VarN ρ = mm1L ρ / (1 - ρ) := by
  unfold mm1VarN mm1L; rw [div_div, sq]

theorem mm1_Lq_hasSum {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun k : ℕ => ((k - 1 : ℕ) : ℝ) * mm1Pi ρ k) (mm1Lq ρ) := by
  have hm := (mm1_mean_hasSum h0 h1).mul_left ρ
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.zero_sub, Nat.cast_zero, zero_mul, sub_zero,
    Nat.add_sub_cancel]
  have hne : (1 - ρ) ≠ 0 := (sub_pos.mpr h1).ne'
  convert hm using 1
  · funext k; simp only [mm1Pi]; ring
  · unfold mm1Lq mm1L; field_simp

/-- Exact mean queue length L_q = sum_k (k - 1)_+ pi_k = rho^2 / (1 - rho). -/
theorem mm1_Lq {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∑' k : ℕ, ((k - 1 : ℕ) : ℝ) * mm1Pi ρ k = ρ ^ 2 / (1 - ρ) := (mm1_Lq_hasSum h0 h1).tsum_eq

/-- L = L_q + rho (one customer in service with probability rho). -/
theorem mm1L_eq_Lq_add (ρ : ℝ) (h1 : ρ ≠ 1) : mm1L ρ = mm1Lq ρ + ρ := by
  have hne : (1 - ρ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  unfold mm1L mm1Lq; field_simp; ring

theorem mm1Lq_eq_rho_mul (ρ : ℝ) : mm1Lq ρ = ρ * mm1L ρ := by
  unfold mm1Lq mm1L; ring

/-- Mean sojourn time W = 1 / (mu - lambda). -/
def mm1W (lam μ : ℝ) : ℝ := 1 / (μ - lam)

/-- Mean waiting time in queue W_q = lambda / (mu (mu - lambda)). -/
def mm1Wq (lam μ : ℝ) : ℝ := lam / (μ * (μ - lam))

theorem mm1Wq_eq_rho_div (lam μ : ℝ) : mm1Wq lam μ = (lam / μ) / (μ - lam) := by
  unfold mm1Wq; rw [div_div]

/-- Little's law for the M/M/1 queue: L = lambda W. -/
theorem mm1_little_L {lam μ : ℝ} (hμ : μ ≠ 0) (hlμ : lam ≠ μ) :
    mm1L (lam / μ) = lam * mm1W lam μ := by
  have h : μ - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlμ)
  unfold mm1L mm1W
  rw [one_sub_div hμ]; field_simp

/-- Little's law for the queue: L_q = lambda W_q. -/
theorem mm1_little_Lq {lam μ : ℝ} (hμ : μ ≠ 0) (hlμ : lam ≠ μ) :
    mm1Lq (lam / μ) = lam * mm1Wq lam μ := by
  have h : μ - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlμ)
  unfold mm1Lq mm1Wq
  rw [one_sub_div hμ]; field_simp

/-- W = W_q + 1 / mu. -/
theorem mm1W_eq_Wq_add {lam μ : ℝ} (hμ : μ ≠ 0) (hlμ : lam ≠ μ) :
    mm1W lam μ = mm1Wq lam μ + 1 / μ := by
  have h : μ - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlμ)
  unfold mm1W mm1Wq; field_simp; ring

/-- The M/M/1 quantities form a Little system. -/
theorem mm1_littleSystem {lam μ : ℝ} (hμ : μ ≠ 0) (hlμ : lam ≠ μ) :
    LittleSystem lam μ (mm1L (lam / μ)) (mm1Lq (lam / μ)) (mm1W lam μ) (mm1Wq lam μ) :=
  ⟨mm1W_eq_Wq_add hμ hlμ, mm1_little_L hμ hlμ, mm1_little_Lq hμ hlμ⟩

theorem mm1W_pos {lam μ : ℝ} (hlμ : lam < μ) : 0 < mm1W lam μ :=
  one_div_pos.mpr (sub_pos.mpr hlμ)

theorem mm1Wq_pos {lam μ : ℝ} (hl : 0 < lam) (hlμ : lam < μ) : 0 < mm1Wq lam μ :=
  div_pos hl (mul_pos (hl.trans hlμ) (sub_pos.mpr hlμ))

/-- The waiting time is strictly shorter than the sojourn time. -/
theorem mm1Wq_lt_W {lam μ : ℝ} (hl : 0 < lam) (hlμ : lam < μ) : mm1Wq lam μ < mm1W lam μ := by
  have hμ : 0 < μ := hl.trans hlμ
  rw [mm1W_eq_Wq_add hμ.ne' hlμ.ne]
  linarith [one_div_pos.mpr hμ]

theorem mm1L_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : 0 < mm1L ρ := div_pos h0 (by linarith)

theorem mm1Lq_lt_L {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : mm1Lq ρ < mm1L ρ := by
  rw [mm1L_eq_Lq_add ρ h1.ne]; linarith

/-! ### Monotonicity and heavy-traffic blow-up -/

theorem mm1L_strictMonoOn : StrictMonoOn mm1L (Set.Ico 0 1) := by
  intro a ha b hb hab
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have h1b : 0 < 1 - b := by linarith [hb.2]
  unfold mm1L
  rw [div_lt_div_iff₀ h1a h1b]
  nlinarith

theorem mm1Lq_strictMonoOn : StrictMonoOn mm1Lq (Set.Ico 0 1) := by
  intro a ha b hb hab
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have h1b : 0 < 1 - b := by linarith [hb.2]
  have hb0 : 0 < b := lt_of_le_of_lt ha.1 hab
  unfold mm1Lq
  rw [div_lt_div_iff₀ h1a h1b]
  have : 0 < (b - a) * (a + b * (1 - a)) := mul_pos (by linarith) (by nlinarith [ha.1])
  nlinarith

theorem mm1VarN_strictMonoOn : StrictMonoOn mm1VarN (Set.Ico 0 1) := by
  intro a ha b hb hab
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have h1b : 0 < 1 - b := by linarith [hb.2]
  unfold mm1VarN
  rw [div_lt_div_iff₀ (pow_pos h1a 2) (pow_pos h1b 2)]
  have : 0 < (b - a) * (1 - a * b) := mul_pos (by linarith) (by nlinarith [ha.1, hb.2])
  nlinarith

theorem mm1W_strictMonoOn (μ : ℝ) : StrictMonoOn (fun lam => mm1W lam μ) (Set.Iio μ) := by
  intro a ha b hb hab
  simp only [mm1W]
  exact one_div_lt_one_div_of_lt (sub_pos.mpr hb) (by linarith)

theorem mm1Wq_strictMonoOn {μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (fun lam => mm1Wq lam μ) (Set.Ico 0 μ) := by
  intro a ha b hb hab
  have h1a : 0 < μ * (μ - a) := mul_pos hμ (by linarith [ha.2])
  have h1b : 0 < μ * (μ - b) := mul_pos hμ (by linarith [hb.2])
  simp only [mm1Wq]
  rw [div_lt_div_iff₀ h1a h1b]
  nlinarith [mul_pos (mul_pos hμ hμ) (sub_pos.mpr hab)]

/-- (c - x)^(-1) diverges as x increases to c. -/
theorem tendsto_inv_sub_atTop (c : ℝ) : Tendsto (fun x => (c - x)⁻¹) (𝓝[<] c) atTop := by
  have h : Tendsto (fun x => c - x) (𝓝[<] c) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun x => c - x) (𝓝 c) (𝓝 (c - c)) :=
        (continuous_const.sub continuous_id).tendsto c
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x hx => Set.mem_Ioi.mpr (sub_pos.mpr hx)
  exact tendsto_inv_nhdsGT_zero.comp h

theorem tendsto_div_one_sub_atTop {f : ℝ → ℝ} {c : ℝ} (hf : Tendsto f (𝓝[<] 1) (𝓝 c))
    (hc : 0 < c) : Tendsto (fun ρ => f ρ / (1 - ρ)) (𝓝[<] 1) atTop := by
  simp only [div_eq_mul_inv]
  exact hf.pos_mul_atTop hc (tendsto_inv_sub_atTop 1)

/-- Heavy traffic: L -> infinity as rho -> 1-. -/
theorem mm1L_tendsto_atTop : Tendsto mm1L (𝓝[<] 1) atTop := by
  have hf : Tendsto (fun ρ : ℝ => ρ) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact tendsto_div_one_sub_atTop hf one_pos

theorem mm1Lq_tendsto_atTop : Tendsto mm1Lq (𝓝[<] 1) atTop := by
  have hf : Tendsto (fun ρ : ℝ => ρ ^ 2) (𝓝[<] 1) (𝓝 1) := by
    have := ((continuous_pow 2).tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  exact tendsto_div_one_sub_atTop hf one_pos

theorem mm1W_tendsto_atTop (μ : ℝ) : Tendsto (fun lam => mm1W lam μ) (𝓝[<] μ) atTop := by
  simp only [mm1W, one_div]
  exact tendsto_inv_sub_atTop μ

theorem mm1Wq_tendsto_atTop {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun lam => mm1Wq lam μ) (𝓝[<] μ) atTop := by
  have hf : Tendsto (fun lam : ℝ => lam / μ) (𝓝[<] μ) (𝓝 1) := by
    have : Tendsto (fun lam : ℝ => lam / μ) (𝓝 μ) (𝓝 (μ / μ)) :=
      (continuous_id.div_const μ).tendsto μ
    rw [div_self hμ.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := hf.pos_mul_atTop one_pos (tendsto_inv_sub_atTop μ)
  refine h.congr (fun lam => ?_)
  simp only [mm1Wq]; field_simp

/-- Exact heavy-traffic scaling (1 - rho) L = rho. -/
theorem mm1_scaled_L {ρ : ℝ} (h1 : ρ ≠ 1) : (1 - ρ) * mm1L ρ = ρ := by
  have hne : (1 - ρ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  unfold mm1L; field_simp

theorem mm1_scaled_L_tendsto : Tendsto (fun ρ => (1 - ρ) * mm1L ρ) (𝓝[<] 1) (𝓝 1) := by
  have h : Tendsto (fun ρ : ℝ => ρ) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (mm1_scaled_L (ne_of_lt hρ)).symm

/-- Heavy-traffic scaling of the variance: (1 - rho)^2 Var(N) = rho. -/
theorem mm1_scaled_Var {ρ : ℝ} (h1 : ρ ≠ 1) : (1 - ρ) ^ 2 * mm1VarN ρ = ρ := by
  have hne : (1 - ρ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  unfold mm1VarN; field_simp

/-! ### Sojourn and waiting time distributions -/

/-- Survival of the M/M/1 sojourn time, S ~ Exp(mu - lambda). -/
def mm1SojournSurv (lam μ t : ℝ) : ℝ := Real.exp (-(μ - lam) * t)

/-- Survival of the M/M/1 FCFS waiting time: P(W_q > t) = rho exp(-(mu - lambda) t). -/
def mm1WaitSurv (lam μ t : ℝ) : ℝ := (lam / μ) * Real.exp (-(μ - lam) * t)

theorem mm1SojournSurv_zero (lam μ : ℝ) : mm1SojournSurv lam μ 0 = 1 := by
  simp [mm1SojournSurv]

theorem mm1SojournSurv_pos (lam μ t : ℝ) : 0 < mm1SojournSurv lam μ t := Real.exp_pos _

theorem mm1SojournSurv_lt_one {lam μ t : ℝ} (hlμ : lam < μ) (ht : 0 < t) :
    mm1SojournSurv lam μ t < 1 := by
  unfold mm1SojournSurv
  rw [← Real.exp_zero, Real.exp_lt_exp]
  have : 0 < (μ - lam) * t := mul_pos (sub_pos.mpr hlμ) ht
  linarith

/-- Memorylessness of the sojourn time. -/
theorem mm1SojournSurv_add (lam μ s t : ℝ) :
    mm1SojournSurv lam μ (s + t) = mm1SojournSurv lam μ s * mm1SojournSurv lam μ t := by
  unfold mm1SojournSurv; rw [← Real.exp_add]; ring_nf

theorem mm1SojournSurv_strictAnti {lam μ : ℝ} (hlμ : lam < μ) :
    StrictAnti (mm1SojournSurv lam μ) := by
  intro s t hst
  unfold mm1SojournSurv
  rw [Real.exp_lt_exp]
  have := sub_pos.mpr hlμ
  nlinarith

theorem mm1SojournSurv_tendsto_zero {lam μ : ℝ} (hlμ : lam < μ) :
    Tendsto (mm1SojournSurv lam μ) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => -(μ - lam) * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
  exact Real.tendsto_exp_atBot.comp h

/-- The sojourn-time density is (mu - lambda) exp(-(mu - lambda) t). -/
theorem mm1Sojourn_hasDerivAt_cdf (lam μ t : ℝ) :
    HasDerivAt (fun t => 1 - mm1SojournSurv lam μ t) ((μ - lam) * mm1SojournSurv lam μ t) t := by
  have h : HasDerivAt (fun t => 1 - Real.exp (-(μ - lam) * t)) _ t :=
    ((hasDerivAt_id' t).const_mul (-(μ - lam))).exp.const_sub 1
  unfold mm1SojournSurv
  convert h using 1
  ring

theorem integral_exp_neg_mul_Ioi {θ : ℝ} (hθ : 0 < θ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-θ * t) = 1 / θ := by
  rw [integral_exp_mul_Ioi (by linarith) 0]
  simp

/-- Mean sojourn time as an integral of the survival function equals W = 1 / (mu - lambda). -/
theorem integral_mm1SojournSurv {lam μ : ℝ} (hlμ : lam < μ) :
    ∫ t in Set.Ioi (0 : ℝ), mm1SojournSurv lam μ t = mm1W lam μ :=
  integral_exp_neg_mul_Ioi (sub_pos.mpr hlμ)

/-- Antiderivative of 2 t exp(-theta t). -/
def expSecondAntideriv (θ t : ℝ) : ℝ := -(2 * t / θ + 2 / θ ^ 2) * Real.exp (-θ * t)

theorem hasDerivAt_expSecondAntideriv {θ : ℝ} (hθ : θ ≠ 0) (t : ℝ) :
    HasDerivAt (expSecondAntideriv θ) (2 * t * Real.exp (-θ * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(2 * t / θ + 2 / θ ^ 2)) (-(2 * 1 / θ)) t :=
    ((((hasDerivAt_id' t).const_mul 2).div_const θ).add_const (2 / θ ^ 2)).neg
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-θ * t)) (Real.exp (-θ * t) * (-θ * 1)) t :=
    ((hasDerivAt_id' t).const_mul (-θ)).exp
  have h := h1.mul h2
  unfold expSecondAntideriv
  convert h using 1
  field_simp; ring

theorem integral_two_mul_exp_neg_mul_Ioi {θ : ℝ} (hθ : 0 < θ) :
    ∫ t in Set.Ioi (0 : ℝ), 2 * t * Real.exp (-θ * t) = 2 / θ ^ 2 := by
  have hlim : Tendsto (expSecondAntideriv θ) atTop (𝓝 0) := by
    have hθt : Tendsto (fun t : ℝ => θ * t) atTop atTop := Tendsto.const_mul_atTop hθ tendsto_id
    have e1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hθt
    have e0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hθt
    have t3 := (e1.const_mul (-(2 / θ ^ 2))).add (e0.const_mul (-(2 / θ ^ 2)))
    rw [mul_zero, add_zero] at t3
    refine t3.congr (fun t => ?_)
    simp only [Function.comp_apply, expSecondAntideriv, pow_one, pow_zero, one_mul]
    rw [show -θ * t = -(θ * t) by ring]
    field_simp; ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hasDerivAt_expSecondAntideriv hθ.ne' t)
    (fun t ht => by
      have : 0 < t := ht
      positivity) hlim]
  simp [expSecondAntideriv]

/-- Sojourn-time second moment int 2 t P(S > t) dt = 2 / (mu - lambda)^2. -/
theorem integral_two_mul_mm1SojournSurv {lam μ : ℝ} (hlμ : lam < μ) :
    ∫ t in Set.Ioi (0 : ℝ), 2 * t * mm1SojournSurv lam μ t = 2 / (μ - lam) ^ 2 :=
  integral_two_mul_exp_neg_mul_Ioi (sub_pos.mpr hlμ)

/-- Sojourn-time variance 1 / (mu - lambda)^2 = W^2. -/
theorem mm1_sojourn_variance {lam μ : ℝ} (hlμ : lam < μ) :
    (∫ t in Set.Ioi (0 : ℝ), 2 * t * mm1SojournSurv lam μ t)
      - (∫ t in Set.Ioi (0 : ℝ), mm1SojournSurv lam μ t) ^ 2 = 1 / (μ - lam) ^ 2 := by
  have h : μ - lam ≠ 0 := (sub_pos.mpr hlμ).ne'
  rw [integral_two_mul_mm1SojournSurv hlμ, integral_mm1SojournSurv hlμ, mm1W]
  field_simp; ring

theorem mm1WaitSurv_zero {lam μ : ℝ} : mm1WaitSurv lam μ 0 = lam / μ := by
  simp [mm1WaitSurv]

/-- Atom of the waiting time at zero: P(W_q = 0) = 1 - rho = pi_0. -/
theorem mm1Wait_atom (lam μ : ℝ) : 1 - mm1WaitSurv lam μ 0 = mm1Pi (lam / μ) 0 := by
  rw [mm1WaitSurv_zero, mm1Pi_zero]

/-- Conditional on waiting, the wait is Exp(mu - lambda). -/
theorem mm1WaitSurv_eq (lam μ t : ℝ) :
    mm1WaitSurv lam μ t = (lam / μ) * mm1SojournSurv lam μ t := rfl

theorem mm1WaitSurv_le_sojourn {lam μ t : ℝ} (hl : 0 ≤ lam) (hlμ : lam < μ) :
    mm1WaitSurv lam μ t ≤ mm1SojournSurv lam μ t := by
  rw [mm1WaitSurv_eq]
  have hμ : 0 < μ := lt_of_le_of_lt hl hlμ
  have : lam / μ ≤ 1 := (div_le_one hμ).mpr hlμ.le
  have := mm1SojournSurv_pos lam μ t
  nlinarith

/-- Mean waiting time as an integral: int_0^infinity P(W_q > t) dt = rho / (mu - lambda) = W_q. -/
theorem integral_mm1WaitSurv {lam μ : ℝ} (hlμ : lam < μ) :
    ∫ t in Set.Ioi (0 : ℝ), mm1WaitSurv lam μ t = mm1Wq lam μ := by
  unfold mm1WaitSurv
  rw [integral_const_mul, integral_exp_neg_mul_Ioi (sub_pos.mpr hlμ), mm1Wq_eq_rho_div]
  ring

theorem mm1WaitSurv_tendsto_zero {lam μ : ℝ} (hlμ : lam < μ) :
    Tendsto (mm1WaitSurv lam μ) atTop (𝓝 0) := by
  have h := (mm1SojournSurv_tendsto_zero hlμ).const_mul (lam / μ)
  rw [mul_zero] at h
  exact h

/-! ## 3. The M/M/1/K finite-capacity queue -/

/-- Geometric normaliser G_n(rho) = sum_(j < n) rho^j. -/
def geomSum (ρ : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, ρ ^ j

/-- Truncated geometric stationary law of the M/M/1/K queue on {0, ..., K}. -/
def mm1kPi (ρ : ℝ) (K k : ℕ) : ℝ := ρ ^ k / geomSum ρ (K + 1)

/-- Blocking probability p_B = pi_K (PASTA: an arrival finds the system full). -/
def mm1kBlock (ρ : ℝ) (K : ℕ) : ℝ := mm1kPi ρ K K

theorem geomSum_succ (ρ : ℝ) (n : ℕ) : geomSum ρ (n + 1) = geomSum ρ n + ρ ^ n := by
  unfold geomSum; rw [sum_range_succ]

theorem geomSum_mul_add (ρ : ℝ) (n : ℕ) : ρ * geomSum ρ n + 1 = geomSum ρ (n + 1) := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
    rw [geomSum_succ ρ (n + 1)]
    rw [geomSum_succ ρ n] at ih ⊢
    rw [pow_succ]
    linear_combination ih

theorem geomSum_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (n : ℕ) : 0 ≤ geomSum ρ n :=
  Finset.sum_nonneg fun j _ => pow_nonneg h0 j

theorem one_le_geomSum {ρ : ℝ} (h0 : 0 ≤ ρ) (K : ℕ) : 1 ≤ geomSum ρ (K + 1) := by
  rw [← geomSum_mul_add]
  have := mul_nonneg h0 (geomSum_nonneg h0 K)
  linarith

theorem geomSum_pos {ρ : ℝ} (h0 : 0 ≤ ρ) (K : ℕ) : 0 < geomSum ρ (K + 1) :=
  lt_of_lt_of_le one_pos (one_le_geomSum h0 K)

theorem geomSum_one (n : ℕ) : geomSum 1 n = n := by simp [geomSum]

/-- Closed form (1 - rho^n) / (1 - rho) for rho /= 1. -/
theorem geomSum_closed {ρ : ℝ} (h1 : ρ ≠ 1) (n : ℕ) : geomSum ρ n = (1 - ρ ^ n) / (1 - ρ) := by
  have hne : (1 - ρ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [eq_div_iff hne]
  have h := geomSum_mul_add ρ n
  rw [geomSum_succ] at h
  linarith

theorem mm1kPi_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (K k : ℕ) : 0 ≤ mm1kPi ρ K k :=
  div_nonneg (pow_nonneg h0 k) (geomSum_pos h0 K).le

theorem mm1kPi_pos {ρ : ℝ} (h0 : 0 < ρ) (K k : ℕ) : 0 < mm1kPi ρ K k :=
  div_pos (pow_pos h0 k) (geomSum_pos h0.le K)

/-- Exact finite normalization sum_(k <= K) pi_k = 1. -/
theorem mm1kPi_sum {ρ : ℝ} (h0 : 0 ≤ ρ) (K : ℕ) : ∑ k ∈ range (K + 1), mm1kPi ρ K k = 1 := by
  unfold mm1kPi
  rw [← Finset.sum_div]
  exact div_self (geomSum_pos h0 K).ne'

/-- Detailed balance lambda pi_k = mu pi_(k+1) inside the finite state space. -/
theorem mm1k_detailed_balance {lam μ : ℝ} (hμ : μ ≠ 0) (K k : ℕ) :
    lam * mm1kPi (lam / μ) K k = μ * mm1kPi (lam / μ) K (k + 1) := by
  unfold mm1kPi
  rw [pow_succ, mul_div_assoc', mul_div_assoc', mul_comm μ, mul_assoc, div_mul_cancel₀ _ hμ,
    mul_comm]

/-- Ratio form pi_(k+1) = rho pi_k. -/
theorem mm1kPi_succ (ρ : ℝ) (K k : ℕ) : mm1kPi ρ K (k + 1) = ρ * mm1kPi ρ K k := by
  unfold mm1kPi; rw [pow_succ]; ring

/-- Closed form pi_k = (1 - rho) rho^k / (1 - rho^(K+1)) for rho /= 1. -/
theorem mm1kPi_closed {ρ : ℝ} (h1 : ρ ≠ 1) (K k : ℕ) :
    mm1kPi ρ K k = (1 - ρ) * ρ ^ k / (1 - ρ ^ (K + 1)) := by
  have hne : (1 - ρ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  unfold mm1kPi
  rw [geomSum_closed h1, div_div_eq_mul_div, mul_comm]

/-- At rho = 1 the stationary law is uniform 1 / (K + 1). -/
theorem mm1kPi_one (K k : ℕ) : mm1kPi 1 K k = 1 / ((K : ℝ) + 1) := by
  unfold mm1kPi; rw [geomSum_one, one_pow]; push_cast; ring

/-- Blocking probability p_B = (1 - rho) rho^K / (1 - rho^(K+1)). -/
theorem mm1kBlock_closed {ρ : ℝ} (h1 : ρ ≠ 1) (K : ℕ) :
    mm1kBlock ρ K = (1 - ρ) * ρ ^ K / (1 - ρ ^ (K + 1)) := mm1kPi_closed h1 K K

theorem mm1kBlock_one (K : ℕ) : mm1kBlock 1 K = 1 / ((K : ℝ) + 1) := mm1kPi_one K K

theorem mm1kBlock_le_pow {ρ : ℝ} (h0 : 0 ≤ ρ) (K : ℕ) : mm1kBlock ρ K ≤ ρ ^ K :=
  div_le_self (pow_nonneg h0 K) (one_le_geomSum h0 K)

theorem mm1kBlock_lt_one {ρ : ℝ} (h0 : 0 ≤ ρ) (K : ℕ) (hK : 0 < K) : mm1kBlock ρ K < 1 := by
  unfold mm1kBlock mm1kPi
  rw [div_lt_one (geomSum_pos h0 K)]
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_lt hK
  rw [show 0 + K' + 1 = K' + 1 by ring, geomSum_succ, ← geomSum_mul_add]
  have := mul_nonneg h0 (geomSum_nonneg h0 K')
  linarith

/-- Blocking is strictly decreasing in the capacity K (any rho > 0). -/
theorem mm1kBlock_strictAnti {ρ : ℝ} (h0 : 0 < ρ) (K : ℕ) : mm1kBlock ρ (K + 1) < mm1kBlock ρ K := by
  unfold mm1kBlock mm1kPi
  rw [div_lt_div_iff₀ (geomSum_pos h0.le (K + 1)) (geomSum_pos h0.le K), ← geomSum_mul_add ρ (K + 1),
    pow_succ]
  have := pow_pos h0 K
  nlinarith

/-- p_B -> 0 as K -> infinity when rho < 1. -/
theorem mm1kBlock_tendsto_zero {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Tendsto (mm1kBlock ρ) atTop (𝓝 0) :=
  squeeze_zero (fun K => mm1kPi_nonneg h0 K K) (fun K => mm1kBlock_le_pow h0 K)
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)

/-- At rho = 1 blocking 1 / (K + 1) -> 0 as well. -/
theorem mm1kBlock_one_tendsto_zero : Tendsto (mm1kBlock 1) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine h.congr (fun K => ?_)
  rw [mm1kBlock_one]

/-- As K -> infinity the M/M/1/K law converges to the M/M/1 law (rho < 1). -/
theorem mm1kPi_tendsto_mm1Pi {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (k : ℕ) :
    Tendsto (fun K => mm1kPi ρ K k) atTop (𝓝 (mm1Pi ρ k)) := by
  have hG : Tendsto (fun K => geomSum ρ (K + 1)) atTop (𝓝 (1 - ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one h0 h1).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hne : (1 - ρ)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.mpr h1).ne'
  have h : Tendsto (fun K => ρ ^ k / geomSum ρ (K + 1)) atTop (𝓝 (ρ ^ k / (1 - ρ)⁻¹)) :=
    tendsto_const_nhds.div hG hne
  rw [show mm1Pi ρ k = ρ ^ k / (1 - ρ)⁻¹ by unfold mm1Pi; rw [div_inv_eq_mul, mul_comm]]
  exact h

/-- Flow balance: effective arrival rate lambda (1 - p_B) equals throughput mu (1 - pi_0). -/
theorem mm1k_flow_balance {ρ : ℝ} (h0 : 0 ≤ ρ) (μ : ℝ) (K : ℕ) :
    (μ * ρ) * (1 - mm1kBlock ρ K) = μ * (1 - mm1kPi ρ K 0) := by
  have hG := (geomSum_pos h0 K).ne'
  have hs := geomSum_succ ρ K
  have hm := geomSum_mul_add ρ K
  unfold mm1kBlock mm1kPi
  rw [pow_zero, one_sub_div hG, one_sub_div hG]
  rw [show geomSum ρ (K + 1) - ρ ^ K = geomSum ρ K by linarith,
    show geomSum ρ (K + 1) - 1 = ρ * geomSum ρ K by linarith]
  ring

/-- Effective arrival rate lambda_eff = lambda (1 - p_B). -/
def mm1kLamEff (lam μ : ℝ) (K : ℕ) : ℝ := lam * (1 - mm1kBlock (lam / μ) K)

theorem mm1kLamEff_eq_throughput {lam μ : ℝ} (hl : 0 ≤ lam) (hμ : 0 < μ) (K : ℕ) :
    mm1kLamEff lam μ K = μ * (1 - mm1kPi (lam / μ) K 0) := by
  have h := mm1k_flow_balance (div_nonneg hl hμ.le) μ K
  rw [mul_div_cancel₀ _ hμ.ne'] at h
  exact h

theorem mm1kLamEff_le_lam {lam μ : ℝ} (hl : 0 ≤ lam) (hμ : 0 < μ) (K : ℕ) :
    mm1kLamEff lam μ K ≤ lam := by
  unfold mm1kLamEff
  have := mm1kPi_nonneg (div_nonneg hl hμ.le) K K
  unfold mm1kBlock
  nlinarith

theorem mm1kLamEff_le_mu {lam μ : ℝ} (hl : 0 ≤ lam) (hμ : 0 < μ) (K : ℕ) :
    mm1kLamEff lam μ K ≤ μ := by
  rw [mm1kLamEff_eq_throughput hl hμ]
  have := mm1kPi_nonneg (div_nonneg hl hμ.le) K 0
  nlinarith

/-- Throughput never exceeds min(lambda, mu). -/
theorem mm1kLamEff_le_min {lam μ : ℝ} (hl : 0 ≤ lam) (hμ : 0 < μ) (K : ℕ) :
    mm1kLamEff lam μ K ≤ min lam μ :=
  le_min (mm1kLamEff_le_lam hl hμ K) (mm1kLamEff_le_mu hl hμ K)

theorem mm1kLamEff_nonneg {lam μ : ℝ} (hl : 0 ≤ lam) (hμ : 0 < μ) (K : ℕ) :
    0 ≤ mm1kLamEff lam μ K := by
  unfold mm1kLamEff mm1kBlock
  have := mm1kPi_nonneg (div_nonneg hl hμ.le) K K
  have : mm1kPi (lam / μ) K K ≤ 1 := by
    rw [← mm1kPi_sum (div_nonneg hl hμ.le) K]
    exact Finset.single_le_sum (fun k _ => mm1kPi_nonneg (div_nonneg hl hμ.le) K k)
      (Finset.self_mem_range_succ K)
  nlinarith

/-- Lost-traffic rate lambda p_B -> 0 as K -> infinity when lambda < mu. -/
theorem mm1kLamEff_tendsto {lam μ : ℝ} (hl : 0 ≤ lam) (hμ : 0 < μ) (hlμ : lam < μ) :
    Tendsto (mm1kLamEff lam μ) atTop (𝓝 lam) := by
  have h := ((mm1kBlock_tendsto_zero (div_nonneg hl hμ.le) ((div_lt_one hμ).mpr hlμ)).const_sub
    1).const_mul lam
  rw [sub_zero, mul_one] at h
  exact h

/-! ## 4. The M/M/c/c loss system: Erlang B -/

/-- Erlang normaliser sum_(j <= c) a^j / j!. -/
def erlangSum (c : ℕ) (a : ℝ) : ℝ := ∑ j ∈ range (c + 1), a ^ j / (j.factorial : ℝ)

/-- Truncated Poisson stationary law of the M/M/c/c system. -/
def erlangPi (c : ℕ) (a : ℝ) (k : ℕ) : ℝ := (a ^ k / (k.factorial : ℝ)) / erlangSum c a

/-- Erlang-B blocking probability B(c, a) = (a^c / c!) / sum_(j <= c) a^j / j!. -/
def erlangB (c : ℕ) (a : ℝ) : ℝ := erlangPi c a c

theorem erlang_term_succ (a : ℝ) (k : ℕ) :
    a ^ (k + 1) / ((k + 1).factorial : ℝ) = a / ((k : ℝ) + 1) * (a ^ k / (k.factorial : ℝ)) := by
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  push_cast
  field_simp

theorem erlang_term_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ a ^ k / (k.factorial : ℝ) := by
  positivity

theorem erlangSum_succ (c : ℕ) (a : ℝ) :
    erlangSum (c + 1) a = erlangSum c a + a ^ (c + 1) / ((c + 1).factorial : ℝ) := by
  unfold erlangSum; rw [sum_range_succ]

theorem one_le_erlangSum {a : ℝ} (ha : 0 ≤ a) (c : ℕ) : 1 ≤ erlangSum c a := by
  unfold erlangSum
  have h := Finset.single_le_sum (f := fun j => a ^ j / (j.factorial : ℝ))
    (fun j _ => erlang_term_nonneg ha j) (Finset.mem_range.mpr (Nat.succ_pos c))
  simpa using h

theorem erlangSum_pos {a : ℝ} (ha : 0 ≤ a) (c : ℕ) : 0 < erlangSum c a :=
  lt_of_lt_of_le one_pos (one_le_erlangSum ha c)

theorem erlangPi_nonneg {a : ℝ} (ha : 0 ≤ a) (c k : ℕ) : 0 ≤ erlangPi c a k :=
  div_nonneg (erlang_term_nonneg ha k) (erlangSum_pos ha c).le

theorem erlangPi_pos {a : ℝ} (ha : 0 < a) (c k : ℕ) : 0 < erlangPi c a k :=
  div_pos (by positivity) (erlangSum_pos ha.le c)

/-- Exact normalization of the truncated Poisson law. -/
theorem erlangPi_sum {a : ℝ} (ha : 0 ≤ a) (c : ℕ) : ∑ k ∈ range (c + 1), erlangPi c a k = 1 := by
  unfold erlangPi
  rw [← Finset.sum_div]
  exact div_self (erlangSum_pos ha c).ne'

/-- Detailed balance lambda pi_k = (k + 1) mu pi_(k+1) (k + 1 busy servers). -/
theorem erlang_detailed_balance {lam μ : ℝ} (hμ : μ ≠ 0) (c k : ℕ) :
    lam * erlangPi c (lam / μ) k = (((k : ℝ) + 1) * μ) * erlangPi c (lam / μ) (k + 1) := by
  unfold erlangPi
  rw [erlang_term_succ]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem erlangB_zero (a : ℝ) : erlangB 0 a = 1 := by
  simp [erlangB, erlangPi, erlangSum]

theorem erlangB_pos {a : ℝ} (ha : 0 < a) (c : ℕ) : 0 < erlangB c a := erlangPi_pos ha c c

theorem erlangB_le_one {a : ℝ} (ha : 0 ≤ a) (c : ℕ) : erlangB c a ≤ 1 := by
  rw [← erlangPi_sum ha c]
  exact Finset.single_le_sum (fun k _ => erlangPi_nonneg ha c k) (Finset.self_mem_range_succ c)

theorem erlangB_lt_one {a : ℝ} (ha : 0 ≤ a) (c : ℕ) (hc : 0 < c) : erlangB c a < 1 := by
  rw [← erlangPi_sum ha c, sum_range_succ]
  have h0 : 0 < ∑ k ∈ range c, erlangPi c a k := by
    have h := Finset.single_le_sum (f := fun k => erlangPi c a k)
      (fun k _ => erlangPi_nonneg ha c k) (Finset.mem_range.mpr hc)
    have hp : 0 < erlangPi c a 0 := div_pos (by simp) (erlangSum_pos ha c)
    linarith
  unfold erlangB
  linarith

/-- Exact Erlang-B recursion B(c + 1, a) = a B(c, a) / ((c + 1) + a B(c, a)). -/
theorem erlangB_succ {a : ℝ} (ha : 0 < a) (c : ℕ) :
    erlangB (c + 1) a = a * erlangB c a / (((c : ℝ) + 1) + a * erlangB c a) := by
  have hB := erlangB_pos ha c
  have hden : ((c : ℝ) + 1) + a * erlangB c a ≠ 0 := by positivity
  have hS := (erlangSum_pos ha.le c).ne'
  have hc1 : (c : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hden]
  unfold erlangB erlangPi
  rw [erlangSum_succ, erlang_term_succ]
  have hS1 : erlangSum c a + a / ((c : ℝ) + 1) * (a ^ c / (c.factorial : ℝ)) ≠ 0 := by
    have := erlang_term_nonneg ha.le c
    have := erlangSum_pos ha.le c
    positivity
  rw [div_mul_eq_mul_div, div_eq_iff hS1]
  field_simp

/-- Carried traffic is at most the number of servers: a (1 - B(c, a)) <= c. -/
theorem erlang_carried_step {a : ℝ} (ha : 0 < a) (c : ℕ) (h : a * (1 - erlangB c a) ≤ c) :
    a * (1 - erlangB (c + 1) a) < ((c + 1 : ℕ) : ℝ) := by
  have hB := erlangB_pos ha c
  have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  have hden : 0 < ((c : ℝ) + 1) + a * erlangB c a := by positivity
  rw [erlangB_succ ha, one_sub_div hden.ne', add_sub_cancel_right, mul_div_assoc', div_lt_iff₀ hden]
  push_cast
  have hpos : 0 < ((c : ℝ) + 1) + a * erlangB c a - a := by linarith
  nlinarith [mul_pos hc1 hpos]

theorem erlang_carried_le {a : ℝ} (ha : 0 < a) : ∀ c : ℕ, a * (1 - erlangB c a) ≤ c
  | 0 => by simp [erlangB_zero]
  | c + 1 => (erlang_carried_step ha c (erlang_carried_le ha c)).le

/-- Expected number of busy servers is strictly below capacity: a (1 - B(c, a)) < c for c >= 1. -/
theorem erlang_carried_lt {a : ℝ} (ha : 0 < a) {c : ℕ} (hc : 1 ≤ c) : a * (1 - erlangB c a) < c := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  exact erlang_carried_step ha c' (erlang_carried_le ha c')

/-- Sum_(k <= n) k a^k / k! = a sum_(k < n) a^k / k!. -/
theorem erlang_mean_terms (a : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℝ) * (a ^ k / (k.factorial : ℝ))
      = a * ∑ k ∈ range n, a ^ k / (k.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, erlang_term_succ]
    have hk : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

/-- Carried traffic = expected number of busy servers: sum_k k pi_k = a (1 - B(c, a)). -/
theorem erlang_busy_servers {a : ℝ} (ha : 0 ≤ a) (c : ℕ) :
    ∑ k ∈ range (c + 1), (k : ℝ) * erlangPi c a k = a * (1 - erlangB c a) := by
  have hS := (erlangSum_pos ha c).ne'
  unfold erlangB erlangPi
  rw [show ∑ k ∈ range (c + 1), (k : ℝ) * (a ^ k / (k.factorial : ℝ) / erlangSum c a)
      = (∑ k ∈ range (c + 1), (k : ℝ) * (a ^ k / (k.factorial : ℝ))) / erlangSum c a by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring]
  rw [erlang_mean_terms, one_sub_div hS]
  unfold erlangSum
  rw [sum_range_succ]; ring

/-- Erlang B is strictly decreasing in the number of servers. -/
theorem erlangB_succ_lt {a : ℝ} (ha : 0 < a) (c : ℕ) : erlangB (c + 1) a < erlangB c a := by
  have hB := erlangB_pos ha c
  have hden : 0 < ((c : ℝ) + 1) + a * erlangB c a := by positivity
  have h := erlang_carried_le ha c
  rw [erlangB_succ ha, div_lt_iff₀ hden]
  have hpos : 0 < ((c : ℝ) + 1) + a * erlangB c a - a := by linarith
  nlinarith [mul_pos hB hpos]

theorem erlangB_strictAnti {a : ℝ} (ha : 0 < a) : StrictAnti (fun c => erlangB c a) :=
  strictAnti_nat_of_succ_lt (erlangB_succ_lt ha)

/-- B(c, a) <= a^c / c!, hence B(c, a) -> 0 as c -> infinity. -/
theorem erlangB_le_term {a : ℝ} (ha : 0 ≤ a) (c : ℕ) : erlangB c a ≤ a ^ c / (c.factorial : ℝ) :=
  div_le_self (erlang_term_nonneg ha c) (one_le_erlangSum ha c)

theorem erlangB_tendsto_zero {a : ℝ} (ha : 0 ≤ a) : Tendsto (fun c => erlangB c a) atTop (𝓝 0) :=
  squeeze_zero (fun c => erlangPi_nonneg ha c c) (fun c => erlangB_le_term ha c)
    (FloorSemiring.tendsto_pow_div_factorial_atTop a)

/-- Inverse recursion 1 / B(c + 1, a) = 1 + (c + 1) / a * (1 / B(c, a)). -/
theorem erlangB_inv_succ {a : ℝ} (ha : 0 < a) (c : ℕ) :
    1 / erlangB (c + 1) a = 1 + ((c : ℝ) + 1) / a * (1 / erlangB c a) := by
  have hB := (erlangB_pos ha c).ne'
  have hden : ((c : ℝ) + 1) + a * erlangB c a ≠ 0 := by
    have := erlangB_pos ha c; positivity
  rw [erlangB_succ ha]
  field_simp
  ring

theorem erlangB_inv_anti {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ c : ℕ, 1 / erlangB c b ≤ 1 / erlangB c a
  | 0 => by simp [erlangB_zero]
  | c + 1 => by
    have hb : 0 < b := ha.trans hab
    rw [erlangB_inv_succ ha, erlangB_inv_succ hb]
    have ih := erlangB_inv_anti ha hab c
    have hIb : 0 ≤ 1 / erlangB c b := (one_div_pos.mpr (erlangB_pos hb c)).le
    have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
    have h1 : ((c : ℝ) + 1) / b ≤ ((c : ℝ) + 1) / a := div_le_div_of_nonneg_left hc1.le ha hab.le
    have := mul_le_mul h1 ih hIb (div_pos hc1 ha).le
    linarith

/-- Erlang B is strictly increasing in the offered traffic a (c >= 1). -/
theorem erlangB_strictMono_traffic {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℕ} (hc : 1 ≤ c) :
    erlangB c a < erlangB c b := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  have hb : 0 < b := ha.trans hab
  have hlt : 1 / erlangB (c' + 1) b < 1 / erlangB (c' + 1) a := by
    rw [erlangB_inv_succ ha, erlangB_inv_succ hb]
    have ih := erlangB_inv_anti ha hab c'
    have hIb : 0 < 1 / erlangB c' b := one_div_pos.mpr (erlangB_pos hb c')
    have hc1 : (0 : ℝ) < (c' : ℝ) + 1 := by positivity
    have h1 : ((c' : ℝ) + 1) / b < ((c' : ℝ) + 1) / a := div_lt_div_of_pos_left hc1 ha hab
    have e1 := mul_lt_mul_of_pos_right h1 hIb
    have e2 := mul_le_mul_of_nonneg_left ih (div_pos hc1 ha).le
    linarith
  exact (one_div_lt_one_div (erlangB_pos hb _) (erlangB_pos ha _)).mp hlt

/-! ## 5. The M/M/c queue: Erlang C -/

/-- Lower Erlang sum sum_(k < c) a^k / k!. -/
def erlangLow (c : ℕ) (a : ℝ) : ℝ := ∑ k ∈ range c, a ^ k / (k.factorial : ℝ)

/-- M/M/c normalising constant Z(c, a) = sum_(k < c) a^k / k! + (a^c / c!) / (1 - rho). -/
def erlangZ (c : ℕ) (a : ℝ) : ℝ :=
  erlangLow c a + (a ^ c / (c.factorial : ℝ)) * (1 / (1 - a / c))

/-- Erlang-C delay probability C(c, a) = ((a^c / c!) / (1 - rho)) / Z(c, a). -/
def erlangC (c : ℕ) (a : ℝ) : ℝ := ((a ^ c / (c.factorial : ℝ)) / (1 - a / c)) / erlangZ c a

theorem erlangSum_eq_low_add (c : ℕ) (a : ℝ) :
    erlangSum c a = erlangLow c a + a ^ c / (c.factorial : ℝ) := by
  unfold erlangSum erlangLow; rw [sum_range_succ]

theorem one_le_erlangLow {a : ℝ} (ha : 0 ≤ a) {c : ℕ} (hc : 1 ≤ c) : 1 ≤ erlangLow c a := by
  unfold erlangLow
  have h := Finset.single_le_sum (f := fun j => a ^ j / (j.factorial : ℝ))
    (fun j _ => erlang_term_nonneg ha j) (Finset.mem_range.mpr hc)
  simpa using h

theorem erlangB_eq_low (c : ℕ) (a : ℝ) :
    erlangB c a = (a ^ c / (c.factorial : ℝ)) / (erlangLow c a + a ^ c / (c.factorial : ℝ)) := by
  unfold erlangB erlangPi; rw [erlangSum_eq_low_add]

theorem erlangC_alg {s t c a : ℝ} (hc : 0 < c) (hca : a < c) :
    (t / (1 - a / c)) / (s + t * (1 / (1 - a / c))) = t * c / ((c - a) * s + t * c) := by
  have hu : 0 < c - a := sub_pos.mpr hca
  have h1 : 1 - a / c = (c - a) / c := by field_simp
  rw [h1, div_div_eq_mul_div, one_div_div, mul_div_assoc',
    show s + t * c / (c - a) = ((c - a) * s + t * c) / (c - a) by field_simp,
    div_div_div_cancel_right₀ hu.ne']

/-- Closed form C(c, a) = (a^c / c!) c / ((c - a) sum_(k < c) a^k / k! + (a^c / c!) c). -/
theorem erlangC_closed {a : ℝ} {c : ℕ} (hc : 1 ≤ c) (hac : a < c) :
    erlangC c a = (a ^ c / (c.factorial : ℝ)) * c
      / ((c - a) * erlangLow c a + (a ^ c / (c.factorial : ℝ)) * c) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  unfold erlangC erlangZ
  exact erlangC_alg hc0 hac

theorem erlangC_alg_B {s t c a : ℝ} (hs : 0 < s) (ht : 0 < t) :
    t * c / ((c - a) * s + t * c) = c * (t / (s + t)) / (c - a * (1 - t / (s + t))) := by
  have hst : s + t ≠ 0 := by positivity
  rw [one_sub_div hst, add_sub_cancel_right,
    show c - a * (s / (s + t)) = ((c - a) * s + t * c) / (s + t) by field_simp; ring,
    mul_div_assoc', div_div_div_cancel_right₀ hst, mul_comm c t]

/-- Exact relation to Erlang B: C = c B / (c - a (1 - B)). -/
theorem erlangC_eq_erlangB {a : ℝ} (ha : 0 < a) {c : ℕ} (hc : 1 ≤ c) (hac : a < c) :
    erlangC c a = c * erlangB c a / (c - a * (1 - erlangB c a)) := by
  rw [erlangC_closed hc hac, erlangB_eq_low]
  exact erlangC_alg_B (lt_of_lt_of_le one_pos (one_le_erlangLow ha.le hc)) (by positivity)

theorem erlangC_pos {a : ℝ} (ha : 0 < a) {c : ℕ} (hc : 1 ≤ c) (hac : a < c) : 0 < erlangC c a := by
  rw [erlangC_closed hc hac]
  have hs := one_le_erlangLow ha.le hc
  have hu : (0 : ℝ) < c - a := sub_pos.mpr hac
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have ht : 0 < a ^ c / (c.factorial : ℝ) := by positivity
  have : 0 < (c - a) * erlangLow c a := mul_pos hu (by linarith)
  positivity

theorem erlangC_lt_one {a : ℝ} (ha : 0 < a) {c : ℕ} (hc : 1 ≤ c) (hac : a < c) : erlangC c a < 1 := by
  rw [erlangC_closed hc hac]
  have hs := one_le_erlangLow ha.le hc
  have hu : (0 : ℝ) < c - a := sub_pos.mpr hac
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have ht : 0 < a ^ c / (c.factorial : ℝ) := by positivity
  have h1 : 0 < (c - a) * erlangLow c a := mul_pos hu (by linarith)
  rw [div_lt_one (by positivity)]
  linarith

/-- Erlang B < Erlang C: a delay system queues more often than a loss system blocks. -/
theorem erlangB_lt_erlangC {a : ℝ} (ha : 0 < a) {c : ℕ} (hc : 1 ≤ c) (hac : a < c) :
    erlangB c a < erlangC c a := by
  rw [erlangC_closed hc hac, erlangB_eq_low]
  have hs := one_le_erlangLow ha.le hc
  have hu : (0 : ℝ) < c - a := sub_pos.mpr hac
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  set s := erlangLow c a
  set t := a ^ c / (c.factorial : ℝ)
  have ht : 0 < t := by positivity
  have h1 : 0 < (c - a) * s := mul_pos hu (by linarith)
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_pos (mul_pos ha ht) (by linarith : (0 : ℝ) < s)]

/-- Single server: C(1, a) = a = rho. -/
theorem erlangC_one {a : ℝ} (ha : a < 1) : erlangC 1 a = a := by
  rw [erlangC_closed le_rfl (by exact_mod_cast ha)]
  simp [erlangLow]

/-- Two servers: C(2, a) = a^2 / (2 + a). -/
theorem erlangC_two {a : ℝ} (ha : 0 ≤ a) (ha2 : a < 2) : erlangC 2 a = a ^ 2 / (2 + a) := by
  rw [erlangC_closed (by norm_num) (by exact_mod_cast ha2)]
  simp [erlangLow, sum_range_succ, Nat.factorial]
  have : (2 : ℝ) + a ≠ 0 := by linarith
  field_simp
  ring

/-- Mean queue length of M/M/c: L_q = C(c, a) rho / (1 - rho), rho = a / c. -/
def mmcLq (c : ℕ) (a : ℝ) : ℝ := erlangC c a * (a / c) / (1 - a / c)

/-- Mean wait W_q = L_q / lambda. -/
def mmcWq (c : ℕ) (lam μ : ℝ) : ℝ := mmcLq c (lam / μ) / lam

/-- Mean sojourn W = W_q + 1 / mu. -/
def mmcW (c : ℕ) (lam μ : ℝ) : ℝ := mmcWq c lam μ + 1 / μ

/-- Mean number in system L = L_q + a. -/
def mmcL (c : ℕ) (lam μ : ℝ) : ℝ := mmcLq c (lam / μ) + lam / μ

/-- Little's law holds for the M/M/c formulas. -/
theorem mmc_littleSystem (c : ℕ) {lam μ : ℝ} (hl : lam ≠ 0) :
    LittleSystem lam μ (mmcL c lam μ) (mmcLq c (lam / μ)) (mmcW c lam μ) (mmcWq c lam μ) := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold mmcL mmcW mmcWq; field_simp
  · unfold mmcWq; field_simp

theorem mmcLq_pos {a : ℝ} (ha : 0 < a) {c : ℕ} (hc : 1 ≤ c) (hac : a < c) : 0 < mmcLq c a := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have h1 : 0 < 1 - a / c := by rw [sub_pos, div_lt_one hc0]; exact hac
  have := erlangC_pos ha hc hac
  unfold mmcLq; positivity

/-- W_q = C(c, a) / (c mu - lambda). -/
theorem mmcWq_eq {lam μ : ℝ} (hl : 0 < lam) (hμ : 0 < μ) {c : ℕ} (hc : 1 ≤ c)
    (hcap : lam < c * μ) : mmcWq c lam μ = erlangC c (lam / μ) / (c * μ - lam) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hu : 0 < (c : ℝ) * μ - lam := sub_pos.mpr hcap
  have h1 : 1 - lam / μ / c = ((c : ℝ) * μ - lam) / (c * μ) := by field_simp
  unfold mmcWq mmcLq
  rw [h1]
  field_simp

/-- M/M/c with c = 1 recovers M/M/1: L_q = a^2 / (1 - a). -/
theorem mmcLq_one {a : ℝ} (ha : a < 1) : mmcLq 1 a = mm1Lq a := by
  unfold mmcLq mm1Lq; rw [erlangC_one ha]; simp; ring

theorem mmcWq_one {lam μ : ℝ} (hl : 0 < lam) (hlμ : lam < μ) : mmcWq 1 lam μ = mm1Wq lam μ := by
  have hμ : 0 < μ := hl.trans hlμ
  have hlt : lam / μ < 1 := (div_lt_one hμ).mpr hlμ
  unfold mmcWq
  rw [mmcLq_one hlt, mm1_little_Lq hμ.ne' hlμ.ne]
  field_simp

theorem mmcW_one {lam μ : ℝ} (hl : 0 < lam) (hlμ : lam < μ) : mmcW 1 lam μ = mm1W lam μ := by
  have hμ : 0 < μ := hl.trans hlμ
  unfold mmcW; rw [mmcWq_one hl hlμ, mm1W_eq_Wq_add hμ.ne' hlμ.ne]

theorem mmcL_one {lam μ : ℝ} (hl : 0 < lam) (hlμ : lam < μ) : mmcL 1 lam μ = mm1L (lam / μ) := by
  have hμ : 0 < μ := hl.trans hlμ
  unfold mmcL
  rw [mmcLq_one ((div_lt_one hμ).mpr hlμ), mm1L_eq_Lq_add _ ((div_lt_one hμ).mpr hlμ).ne]

/-- M/M/2 waiting time W_q = lambda^2 / (mu (2 mu - lambda) (2 mu + lambda)). -/
theorem mmcWq_two {lam μ : ℝ} (hl : 0 < lam) (hμ : 0 < μ) (hcap : lam < 2 * μ) :
    mmcWq 2 lam μ = lam ^ 2 / (μ * (2 * μ - lam) * (2 * μ + lam)) := by
  have hu : 0 < 2 * μ - lam := by linarith
  have ha2 : lam / μ < 2 := by rw [div_lt_iff₀ hμ]; linarith
  rw [mmcWq_eq hl hμ (by norm_num) (by push_cast; exact hcap), erlangC_two (by positivity) ha2]
  push_cast
  field_simp

/-- M/M/2 sojourn time W = 4 mu / ((2 mu - lambda) (2 mu + lambda)). -/
theorem mmcW_two {lam μ : ℝ} (hl : 0 < lam) (hμ : 0 < μ) (hcap : lam < 2 * μ) :
    mmcW 2 lam μ = 4 * μ / ((2 * μ - lam) * (2 * μ + lam)) := by
  have hu : 0 < 2 * μ - lam := by linarith
  have hu' : 2 * μ - lam ≠ 0 := hu.ne'
  have hv : 2 * μ + lam ≠ 0 := by positivity
  have hμ' : μ ≠ 0 := hμ.ne'
  unfold mmcW; rw [mmcWq_two hl hμ hcap]
  have h1 : μ * (2 * μ - lam) * (2 * μ + lam) ≠ 0 := mul_ne_zero (mul_ne_zero hμ' hu') hv
  rw [div_add_div _ _ h1 hμ', div_eq_div_iff (mul_ne_zero h1 hμ') (mul_ne_zero hu' hv)]
  ring

/-- Resource pooling I: one fast server (rate 2 mu) beats two servers (rate mu each) on sojourn time. -/
theorem pooled_fast_lt_mm2_W {lam μ : ℝ} (hl : 0 < lam) (hμ : 0 < μ) (hcap : lam < 2 * μ) :
    mm1W lam (2 * μ) < mmcW 2 lam μ := by
  have hu : 0 < 2 * μ - lam := by linarith
  rw [mmcW_two hl hμ hcap, mm1W, div_lt_div_iff₀ hu (by positivity)]
  nlinarith

/-- Resource pooling II: but M/M/2 has a shorter queueing delay than the fast M/M/1. -/
theorem mm2_Wq_lt_pooled_fast {lam μ : ℝ} (hl : 0 < lam) (hμ : 0 < μ) (hcap : lam < 2 * μ) :
    mmcWq 2 lam μ < mm1Wq lam (2 * μ) := by
  have hu : 0 < 2 * μ - lam := by linarith
  rw [mmcWq_two hl hμ hcap, mm1Wq, div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < lam * μ * (2 * μ - lam) * (2 * μ - lam) := by positivity
  nlinarith

/-- Resource pooling III: M/M/2 beats two separate M/M/1 queues (each fed lambda / 2) on sojourn. -/
theorem mm2_W_lt_separate {lam μ : ℝ} (hl : 0 < lam) (hμ : 0 < μ) (hcap : lam < 2 * μ) :
    mmcW 2 lam μ < mm1W (lam / 2) μ := by
  have hu : 0 < 2 * μ - lam := by linarith
  have hu2 : 0 < μ - lam / 2 := by linarith
  rw [mmcW_two hl hμ hcap, mm1W, div_lt_div_iff₀ (by positivity) hu2]
  nlinarith

/-- ... and on queueing delay. -/
theorem mm2_Wq_lt_separate {lam μ : ℝ} (hl : 0 < lam) (hμ : 0 < μ) (hcap : lam < 2 * μ) :
    mmcWq 2 lam μ < mm1Wq (lam / 2) μ := by
  have hu : 0 < 2 * μ - lam := by linarith
  have hu2 : 0 < μ - lam / 2 := by linarith
  rw [mmcWq_two hl hμ hcap, mm1Wq, div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < lam * μ * μ * (2 * μ - lam) := by positivity
  nlinarith

/-! ## 6. M/G/1: Pollaczek-Khinchine, and Kingman's G/G/1 approximation -/

/-- Second moment of service E[S^2] = sigma^2 + 1 / mu^2. -/
def pkES2 (μ σ2 : ℝ) : ℝ := σ2 + 1 / μ ^ 2

/-- Squared coefficient of variation of service c_s^2 = sigma^2 mu^2. -/
def pkCs2 (μ σ2 : ℝ) : ℝ := σ2 * μ ^ 2

/-- Pollaczek-Khinchine mean wait W_q = lambda E[S^2] / (2 (1 - rho)). -/
def pkWq (lam μ σ2 : ℝ) : ℝ := lam * pkES2 μ σ2 / (2 * (1 - lam / μ))

def pkLq (lam μ σ2 : ℝ) : ℝ := lam * pkWq lam μ σ2

def pkW (lam μ σ2 : ℝ) : ℝ := pkWq lam μ σ2 + 1 / μ

def pkL (lam μ σ2 : ℝ) : ℝ := lam / μ + pkLq lam μ σ2

/-- P-K mean queue length in terms of rho and c_s^2. -/
def pkLqCs (ρ cs2 : ℝ) : ℝ := ρ ^ 2 * (1 + cs2) / (2 * (1 - ρ))

theorem pkES2_eq (μ σ2 : ℝ) (hμ : μ ≠ 0) : pkES2 μ σ2 = (1 + pkCs2 μ σ2) / μ ^ 2 := by
  unfold pkES2 pkCs2; field_simp; ring

theorem pkCs2_nonneg {μ σ2 : ℝ} (hσ : 0 ≤ σ2) : 0 ≤ pkCs2 μ σ2 := mul_nonneg hσ (sq_nonneg μ)

/-- W_q = (rho / (mu (1 - rho))) ((1 + c_s^2) / 2). -/
theorem pkWq_eq_cs {lam μ : ℝ} (σ2 : ℝ) (hμ : μ ≠ 0) :
    pkWq lam μ σ2 = (lam / μ) / (μ * (1 - lam / μ)) * ((1 + pkCs2 μ σ2) / 2) := by
  unfold pkWq
  rw [pkES2_eq μ σ2 hμ]
  rcases eq_or_ne (1 - lam / μ) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- L_q = rho^2 (1 + c_s^2) / (2 (1 - rho)). -/
theorem pkLq_eq_cs {lam μ : ℝ} (σ2 : ℝ) (hμ : μ ≠ 0) :
    pkLq lam μ σ2 = pkLqCs (lam / μ) (pkCs2 μ σ2) := by
  unfold pkLq pkLqCs
  rw [pkWq_eq_cs σ2 hμ]
  rcases eq_or_ne (1 - lam / μ) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- The P-K formulas satisfy Little's law: L = lambda W, L_q = lambda W_q. -/
theorem pk_littleSystem (lam μ σ2 : ℝ) :
    LittleSystem lam μ (pkL lam μ σ2) (pkLq lam μ σ2) (pkW lam μ σ2) (pkWq lam μ σ2) := by
  refine ⟨rfl, ?_, rfl⟩
  unfold pkL pkW pkLq; ring

/-- Exponential service (c_s^2 = 1) recovers M/M/1. -/
theorem pkLqCs_one (ρ : ℝ) : pkLqCs ρ 1 = mm1Lq ρ := by
  unfold pkLqCs mm1Lq
  rcases eq_or_ne (1 - ρ) 0 with h | h
  · rw [h]; simp
  · field_simp; ring

theorem pkWq_exponential {lam μ : ℝ} (hμ : μ ≠ 0) (hlμ : lam ≠ μ) :
    pkWq lam μ (1 / μ ^ 2) = mm1Wq lam μ := by
  have h : μ - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlμ)
  unfold pkWq pkES2 mm1Wq
  rw [one_sub_div hμ]
  field_simp
  ring

theorem pkLq_exponential {lam μ : ℝ} (hμ : μ ≠ 0) (hlμ : lam ≠ μ) :
    pkLq lam μ (1 / μ ^ 2) = mm1Lq (lam / μ) := by
  unfold pkLq; rw [pkWq_exponential hμ hlμ, mm1_little_Lq hμ hlμ]

/-- M/D/1 (c_s^2 = 0): L_q = rho^2 / (2 (1 - rho)). -/
theorem pkLqCs_zero (ρ : ℝ) : pkLqCs ρ 0 = ρ ^ 2 / (2 * (1 - ρ)) := by
  unfold pkLqCs; ring

/-- Exact halving: the M/D/1 queue is half the M/M/1 queue. -/
theorem md1_half_Lq (ρ : ℝ) : pkLqCs ρ 0 = mm1Lq ρ / 2 := by
  unfold pkLqCs mm1Lq
  rw [add_zero, mul_one, div_div, mul_comm (1 - ρ) 2]

theorem md1_half_Wq {lam μ : ℝ} (hμ : μ ≠ 0) (hlμ : lam ≠ μ) :
    pkWq lam μ 0 = mm1Wq lam μ / 2 := by
  have h : μ - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlμ)
  unfold pkWq pkES2 mm1Wq
  rw [one_sub_div hμ]
  field_simp
  ring

/-- Erlang-k service (c_s^2 = 1 / k): L_q = ((k + 1) / (2 k)) rho^2 / (1 - rho). -/
theorem pkLqCs_erlang (ρ : ℝ) {k : ℝ} (hk : k ≠ 0) :
    pkLqCs ρ (1 / k) = ((k + 1) / (2 * k)) * (ρ ^ 2 / (1 - ρ)) := by
  unfold pkLqCs
  rcases eq_or_ne (1 - ρ) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- Variability always hurts: L_q is strictly increasing in c_s^2. -/
theorem pkLqCs_strictMono {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : StrictMono (pkLqCs ρ) := by
  intro x y hxy
  unfold pkLqCs
  have hd : 0 < 2 * (1 - ρ) := by linarith
  rw [div_lt_div_iff_of_pos_right hd]
  have := pow_pos h0 2
  nlinarith

theorem pkWq_strictMono {lam μ : ℝ} (hl : 0 < lam) (hlμ : lam < μ) :
    StrictMono (pkWq lam μ) := by
  intro x y hxy
  have hμ : 0 < μ := hl.trans hlμ
  have hd : 0 < 2 * (1 - lam / μ) := by
    have := (div_lt_one hμ).mpr hlμ; linarith
  unfold pkWq pkES2
  rw [div_lt_div_iff_of_pos_right hd]
  nlinarith

/-- M/D/1 <= M/G/1 for any service variance. -/
theorem md1_le_pk {ρ cs2 : ℝ} (h1 : ρ < 1) (hc : 0 ≤ cs2) :
    pkLqCs ρ 0 ≤ pkLqCs ρ cs2 := by
  unfold pkLqCs
  have hd : 0 < 2 * (1 - ρ) := by linarith
  apply div_le_div_of_nonneg_right _ hd.le
  have := sq_nonneg ρ
  nlinarith

/-- M/E_k/1 queue lengths strictly decrease in k. -/
theorem mek1_strictAnti {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {k : ℕ} (hk : 1 ≤ k) :
    pkLqCs ρ (1 / ((k : ℝ) + 1)) < pkLqCs ρ (1 / (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  exact pkLqCs_strictMono h0 h1 (one_div_lt_one_div_of_lt hk0 (by linarith))

/-- M/E_k/1 sits between M/D/1 and M/M/1. -/
theorem mek1_between {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {k : ℕ} (hk : 1 < k) :
    pkLqCs ρ 0 < pkLqCs ρ (1 / (k : ℝ)) ∧ pkLqCs ρ (1 / (k : ℝ)) < mm1Lq ρ := by
  have hk0 : (1 : ℝ) < k := by exact_mod_cast hk
  refine ⟨pkLqCs_strictMono h0 h1 (by positivity), ?_⟩
  rw [← pkLqCs_one]
  exact pkLqCs_strictMono h0 h1 ((div_lt_one (by linarith)).mpr hk0)

/-- M/E_k/1 -> M/D/1 as k -> infinity. -/
theorem mek1_tendsto_md1 (ρ : ℝ) :
    Tendsto (fun k : ℕ => pkLqCs ρ (1 / (k : ℝ))) atTop (𝓝 (pkLqCs ρ 0)) := by
  have h : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 := (h.const_mul (ρ ^ 2 / (2 * (1 - ρ)))).const_add (ρ ^ 2 / (2 * (1 - ρ)))
  convert h2 using 1
  · funext k; unfold pkLqCs; ring
  · unfold pkLqCs; ring_nf

/-- P-K heavy traffic: L_q -> infinity as rho -> 1-. -/
theorem pkLqCs_tendsto_atTop {cs2 : ℝ} (hc : 0 ≤ cs2) :
    Tendsto (fun ρ => pkLqCs ρ cs2) (𝓝[<] 1) atTop := by
  have hf : Tendsto (fun ρ : ℝ => ρ ^ 2 * (1 + cs2) / 2) (𝓝[<] 1) (𝓝 ((1 + cs2) / 2)) := by
    have : Tendsto (fun ρ : ℝ => ρ ^ 2 * (1 + cs2) / 2) (𝓝 1) (𝓝 (1 ^ 2 * (1 + cs2) / 2)) :=
      (((continuous_pow 2).mul continuous_const).div_const 2).tendsto 1
    rw [one_pow, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine (tendsto_div_one_sub_atTop hf (by linarith)).congr (fun ρ => ?_)
  unfold pkLqCs; rw [div_div, mul_comm 2 (1 - ρ)]

/-- Kingman's VUT approximation W_q = ((c_a^2 + c_s^2) / 2) (rho / (1 - rho)) (1 / mu). -/
def kingmanWq (ρ μ ca2 cs2 : ℝ) : ℝ := ((ca2 + cs2) / 2) * (ρ / (1 - ρ)) * (1 / μ)

/-- Poisson arrivals (c_a^2 = 1): Kingman is exactly Pollaczek-Khinchine. -/
theorem kingman_poisson_eq_pk {lam μ : ℝ} (σ2 : ℝ) (hμ : μ ≠ 0) :
    kingmanWq (lam / μ) μ 1 (pkCs2 μ σ2) = pkWq lam μ σ2 := by
  rw [pkWq_eq_cs σ2 hμ]
  unfold kingmanWq
  rcases eq_or_ne (1 - lam / μ) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- c_a^2 = c_s^2 = 1: Kingman is exactly M/M/1. -/
theorem kingman_mm1 {lam μ : ℝ} (hμ : μ ≠ 0) (hlμ : lam ≠ μ) :
    kingmanWq (lam / μ) μ 1 1 = mm1Wq lam μ := by
  have h : μ - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlμ)
  unfold kingmanWq mm1Wq
  rw [one_sub_div hμ]
  field_simp
  ring

/-- D/D/1: no variability, no waiting. -/
theorem kingman_dd1 (ρ μ : ℝ) : kingmanWq ρ μ 0 0 = 0 := by simp [kingmanWq]

/-- Kingman with c_a^2 = 1, c_s^2 = 0 (M/D/1) is half of M/M/1. -/
theorem kingman_md1_half (ρ μ : ℝ) : kingmanWq ρ μ 1 0 = kingmanWq ρ μ 1 1 / 2 := by
  unfold kingmanWq; ring

theorem kingman_symm (ρ μ ca2 cs2 : ℝ) : kingmanWq ρ μ ca2 cs2 = kingmanWq ρ μ cs2 ca2 := by
  unfold kingmanWq; ring

theorem kingman_nonneg {ρ μ ca2 cs2 : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hμ : 0 < μ) (ha : 0 ≤ ca2)
    (hs : 0 ≤ cs2) : 0 ≤ kingmanWq ρ μ ca2 cs2 := by
  have : 0 < 1 - ρ := by linarith
  unfold kingmanWq; positivity

theorem kingman_strictMono_ca2 {ρ μ cs2 : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hμ : 0 < μ) :
    StrictMono (fun ca2 => kingmanWq ρ μ ca2 cs2) := by
  intro x y hxy
  have hk : 0 < ρ / (1 - ρ) * (1 / μ) := by
    have : 0 < 1 - ρ := by linarith
    positivity
  simp only [kingmanWq]
  rw [mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith) hk

theorem kingman_strictMono_cs2 {ρ μ ca2 : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hμ : 0 < μ) :
    StrictMono (fun cs2 => kingmanWq ρ μ ca2 cs2) := by
  intro x y hxy
  simp only
  rw [kingman_symm, kingman_symm ρ μ ca2 y]
  exact kingman_strictMono_ca2 h0 h1 hμ hxy

theorem kingman_strictMonoOn_rho {μ ca2 cs2 : ℝ} (hμ : 0 < μ) (hv : 0 < ca2 + cs2) :
    StrictMonoOn (fun ρ => kingmanWq ρ μ ca2 cs2) (Set.Ico 0 1) := by
  intro a ha b hb hab
  have h := mm1L_strictMonoOn ha hb hab
  unfold mm1L at h
  simp only [kingmanWq]
  have hk : 0 < (ca2 + cs2) / 2 := by positivity
  have hm : 0 < 1 / μ := by positivity
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h hk) hm

/-- Kingman's approximation diverges in heavy traffic. -/
theorem kingman_tendsto_atTop {μ ca2 cs2 : ℝ} (hμ : 0 < μ) (hv : 0 < ca2 + cs2) :
    Tendsto (fun ρ => kingmanWq ρ μ ca2 cs2) (𝓝[<] 1) atTop := by
  have hk : 0 < (ca2 + cs2) / 2 * (1 / μ) := by positivity
  refine (Tendsto.const_mul_atTop hk mm1L_tendsto_atTop).congr (fun ρ => ?_)
  unfold kingmanWq mm1L; ring

/-- Kingman queue length via Little: lambda W_q = ((c_a^2 + c_s^2) / 2) rho^2 / (1 - rho). -/
theorem kingman_little {ρ μ ca2 cs2 : ℝ} (hμ : μ ≠ 0) :
    (ρ * μ) * kingmanWq ρ μ ca2 cs2 = ((ca2 + cs2) / 2) * (ρ ^ 2 / (1 - ρ)) := by
  unfold kingmanWq
  field_simp

/-! ## 7. Jackson open queueing networks -/

/-- A product of summable nonnegative families over the finite product ℕ^m sums to the product
of the sums (proved by induction on m through `Fin.consEquiv`). -/
theorem summable_mul_of_nonneg_aux {ι κ : Type*} (f : ι → ℝ) (g : κ → ℝ) (hf : Summable f)
    (hg : Summable g) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ k, 0 ≤ g k) :
    Summable fun x : ι × κ => f x.1 * g x.2 :=
  hf.mul_of_nonneg hg (fun i => hf0 i) (fun k => hg0 k)

theorem hasSum_mul_aux {ι κ : Type*} (f : ι → ℝ) (g : κ → ℝ) {s t : ℝ} (hf : HasSum f s)
    (hg : HasSum g t) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ k, 0 ≤ g k) :
    HasSum (fun x : ι × κ => f x.1 * g x.2) (s * t) :=
  hf.mul hg (summable_mul_of_nonneg_aux f g hf.summable hg.summable hf0 hg0)

theorem hasSum_pi_prod (m : ℕ) : ∀ (f : Fin m → ℕ → ℝ) (s : Fin m → ℝ), (∀ i k, 0 ≤ f i k) →
    (∀ i, HasSum (f i) (s i)) → HasSum (fun n : Fin m → ℕ => ∏ i, f i (n i)) (∏ i, s i) := by
  induction m with
  | zero =>
    intro f s _ _
    simp
  | succ m ih =>
    intro f s h0 hs
    have ih' := ih (fun i => f i.succ) (fun i => s i.succ) (fun i k => h0 _ k) (fun i => hs _)
    have hg : HasSum (fun n : Fin m → ℕ => ∏ i : Fin m, f i.succ (n i)) (∏ i : Fin m, s i.succ) := ih'
    have h00 : HasSum (f 0) (s 0) := hs 0
    have hg0 : ∀ n : Fin m → ℕ, 0 ≤ ∏ i : Fin m, f i.succ (n i) :=
      fun n => Finset.prod_nonneg fun (i : Fin m) _ => h0 i.succ (n i)
    have hm := hasSum_mul_aux (f 0) (fun n : Fin m → ℕ => ∏ i : Fin m, f i.succ (n i)) h00 hg
      (fun k => h0 0 k) hg0
    have he : (fun x : ℕ × (Fin m → ℕ) => f 0 x.1 * ∏ i : Fin m, f i.succ (x.2 i))
        = (fun n : Fin (m + 1) → ℕ => ∏ i, f i (n i)) ∘ (Fin.consEquiv (fun _ => ℕ)) := by
      funext x
      rcases x with ⟨k, n⟩
      simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
    rw [he, (Fin.consEquiv (fun _ => ℕ)).hasSum_iff, ← Fin.prod_univ_succ] at hm
    exact hm

/-- Traffic equations lambda_j = gamma_j + sum_i lambda_i P_ij. -/
def jacksonTraffic {m : ℕ} (γ : Fin m → ℝ) (P : Fin m → Fin m → ℝ) (lam : Fin m → ℝ) : Prop :=
  ∀ j, lam j = γ j + ∑ i, lam i * P i j

/-- Jackson product-form stationary law pi(n) = prod_i (1 - rho_i) rho_i^(n_i). -/
def jacksonPi {m : ℕ} (ρ : Fin m → ℝ) (n : Fin m → ℕ) : ℝ := ∏ i, mm1Pi (ρ i) (n i)

/-- Total expected number of jobs in the network, sum_i rho_i / (1 - rho_i). -/
def jacksonL {m : ℕ} (ρ : Fin m → ℝ) : ℝ := ∑ i, mm1L (ρ i)

/-- Network mean sojourn time W_net = L_net / sum_i gamma_i. -/
def jacksonW {m : ℕ} (ρ γ : Fin m → ℝ) : ℝ := jacksonL ρ / ∑ i, γ i

theorem jacksonPi_nonneg {m : ℕ} {ρ : Fin m → ℝ} (h0 : ∀ i, 0 ≤ ρ i) (h1 : ∀ i, ρ i ≤ 1)
    (n : Fin m → ℕ) : 0 ≤ jacksonPi ρ n :=
  Finset.prod_nonneg fun i _ => mm1Pi_nonneg (h0 i) (h1 i) (n i)

theorem jacksonPi_pos {m : ℕ} {ρ : Fin m → ℝ} (h0 : ∀ i, 0 < ρ i) (h1 : ∀ i, ρ i < 1)
    (n : Fin m → ℕ) : 0 < jacksonPi ρ n :=
  Finset.prod_pos fun i _ => mm1Pi_pos (h0 i) (h1 i) (n i)

/-- Exact normalization of the product form over ℕ^m. -/
theorem jacksonPi_hasSum {m : ℕ} {ρ : Fin m → ℝ} (h0 : ∀ i, 0 ≤ ρ i) (h1 : ∀ i, ρ i < 1) :
    HasSum (jacksonPi ρ) 1 := by
  have h := hasSum_pi_prod m (fun i => mm1Pi (ρ i)) (fun _ => 1)
    (fun i k => mm1Pi_nonneg (h0 i) (h1 i).le k) (fun i => mm1Pi_hasSum (h0 i) (h1 i))
  simp only [Finset.prod_const_one] at h
  exact h

theorem jacksonPi_tsum {m : ℕ} {ρ : Fin m → ℝ} (h0 : ∀ i, 0 ≤ ρ i) (h1 : ∀ i, ρ i < 1) :
    ∑' n, jacksonPi ρ n = 1 := (jacksonPi_hasSum h0 h1).tsum_eq

/-- Product-form local balance: adding a job at node i multiplies pi by rho_i. -/
theorem jacksonPi_update {m : ℕ} (ρ : Fin m → ℝ) (n : Fin m → ℕ) (i : Fin m) :
    jacksonPi ρ (Function.update n i (n i + 1)) = ρ i * jacksonPi ρ n := by
  unfold jacksonPi
  rw [← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase univ (fun j => mm1Pi (ρ j) (n j)) (mem_univ i)]
  rw [Function.update_self, mm1Pi_succ,
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  ring

/-- Marginal mean of node i under the product form: E[N_i] = rho_i / (1 - rho_i). -/
theorem jackson_node_mean {m : ℕ} {ρ : Fin m → ℝ} (h0 : ∀ i, 0 ≤ ρ i) (h1 : ∀ i, ρ i < 1)
    (i : Fin m) : HasSum (fun n : Fin m → ℕ => (n i : ℝ) * jacksonPi ρ n) (mm1L (ρ i)) := by
  have h := hasSum_pi_prod m
    (fun j k => if j = i then (k : ℝ) * mm1Pi (ρ j) k else mm1Pi (ρ j) k)
    (fun j => if j = i then mm1L (ρ j) else 1)
    (fun j k => by
      have := mm1Pi_nonneg (h0 j) (h1 j).le k
      split_ifs <;> positivity)
    (fun j => by
      split_ifs with hj
      · exact mm1_mean_hasSum (h0 j) (h1 j)
      · exact mm1Pi_hasSum (h0 j) (h1 j))
  rw [Finset.prod_ite_eq' univ i] at h
  simp only [mem_univ, ↓reduceIte] at h
  convert h using 1
  funext n
  unfold jacksonPi
  rw [← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase univ (fun j => if j = i then (n j : ℝ) * mm1Pi (ρ j) (n j)
      else mm1Pi (ρ j) (n j)) (mem_univ i)]
  rw [Finset.prod_congr rfl fun j hj => ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hj)),
    ite_eq_left_of_eq_true _ _ (eq_self i)]
  ring

/-- Expected total number of jobs E[sum_i N_i] = sum_i rho_i / (1 - rho_i). -/
theorem jackson_total_mean {m : ℕ} {ρ : Fin m → ℝ} (h0 : ∀ i, 0 ≤ ρ i) (h1 : ∀ i, ρ i < 1) :
    HasSum (fun n : Fin m → ℕ => (∑ i, (n i : ℝ)) * jacksonPi ρ n) (jacksonL ρ) := by
  have h := hasSum_sum (s := univ) fun i _ => jackson_node_mean h0 h1 i
  convert h using 1
  · funext n
    rw [Finset.sum_mul]
  · rfl

/-- Network Little's law L_net = (sum_i gamma_i) W_net. -/
theorem jackson_little {m : ℕ} (ρ γ : Fin m → ℝ) (hγ : ∑ i, γ i ≠ 0) :
    jacksonL ρ = (∑ i, γ i) * jacksonW ρ γ := by
  unfold jacksonW; field_simp

theorem jacksonL_nonneg {m : ℕ} {ρ : Fin m → ℝ} (h0 : ∀ i, 0 ≤ ρ i) (h1 : ∀ i, ρ i < 1) :
    0 ≤ jacksonL ρ :=
  Finset.sum_nonneg fun i _ => div_nonneg (h0 i) (by linarith [h1 i])

/-- L_net as a sum of per-node Little's laws: sum_i lambda_i / (mu_i - lambda_i). -/
theorem jacksonL_eq_sum_W {m : ℕ} {lam μ : Fin m → ℝ} (hμ : ∀ i, μ i ≠ 0) (hlμ : ∀ i, lam i ≠ μ i) :
    jacksonL (fun i => lam i / μ i) = ∑ i, lam i * mm1W (lam i) (μ i) :=
  Finset.sum_congr rfl fun i _ => mm1_little_L (hμ i) (hlμ i)

/-- Flow conservation summed over nodes. -/
theorem jackson_flow_sum {m : ℕ} {γ : Fin m → ℝ} {P : Fin m → Fin m → ℝ} {lam : Fin m → ℝ}
    (h : jacksonTraffic γ P lam) : ∑ j, lam j = ∑ j, γ j + ∑ i, lam i * ∑ j, P i j := by
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- Throughput in = throughput out: sum_i lambda_i q_i = sum_i gamma_i, q_i the exit probability. -/
theorem jackson_exit_balance {m : ℕ} {γ : Fin m → ℝ} {P : Fin m → Fin m → ℝ} {lam q : Fin m → ℝ}
    (h : jacksonTraffic γ P lam) (hq : ∀ i, ∑ j, P i j = 1 - q i) :
    ∑ i, lam i * q i = ∑ j, γ j := by
  have hf := jackson_flow_sum h
  simp_rw [hq, mul_sub, mul_one, Finset.sum_sub_distrib] at hf
  linarith

/-- External arrivals are a lower bound for the total arrival rate. -/
theorem jackson_lam_ge_gamma {m : ℕ} {γ : Fin m → ℝ} {P : Fin m → Fin m → ℝ} {lam : Fin m → ℝ}
    (h : jacksonTraffic γ P lam) (hl : ∀ i, 0 ≤ lam i) (hP : ∀ i j, 0 ≤ P i j) (j : Fin m) :
    γ j ≤ lam j := by
  rw [h j]
  have := Finset.sum_nonneg fun i (_ : i ∈ univ) => mul_nonneg (hl i) (hP i j)
  linarith

/-! ### Tandem M/M/1 -> M/M/1 -/

/-- Routing of the two-node tandem: node 0 feeds node 1, which exits. -/
def tandemP : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![0, 0]]

theorem tandem_traffic (lam : ℝ) : jacksonTraffic ![lam, 0] tandemP ![lam, lam] := by
  intro j; fin_cases j <;> simp [Fin.sum_univ_two, tandemP]

/-- The tandem traffic equations have the unique solution lambda_1 = lambda_2 = lambda. -/
theorem tandem_traffic_unique {lam : ℝ} {x : Fin 2 → ℝ} (h : jacksonTraffic ![lam, 0] tandemP x) :
    x = ![lam, lam] := by
  have h0 := h 0
  have h1 := h 1
  simp [Fin.sum_univ_two, tandemP] at h0 h1
  funext j; fin_cases j
  · simpa using h0
  · simp; rw [h1, h0]

/-- Tandem product form: independent geometric marginals. -/
theorem tandem_product (ρ : Fin 2 → ℝ) (n : Fin 2 → ℕ) :
    jacksonPi ρ n = mm1Pi (ρ 0) (n 0) * mm1Pi (ρ 1) (n 1) := by
  unfold jacksonPi; rw [Fin.prod_univ_two]

/-- Tandem end-to-end sojourn W = 1 / (mu_1 - lambda) + 1 / (mu_2 - lambda). -/
theorem tandem_W {lam : ℝ} {μ : Fin 2 → ℝ} (hl : 0 < lam) (h0 : lam < μ 0) (h1 : lam < μ 1) :
    jacksonW (fun i => ![lam, lam] i / μ i) ![lam, 0]
      = 1 / (μ 0 - lam) + 1 / (μ 1 - lam) := by
  have hμ : ∀ i, μ i ≠ 0 := by
    intro i; fin_cases i
    · exact (hl.trans h0).ne'
    · exact (hl.trans h1).ne'
  have hlμ : ∀ i, ![lam, lam] i ≠ μ i := by
    intro i; fin_cases i
    · exact h0.ne
    · exact h1.ne
  unfold jacksonW
  rw [jacksonL_eq_sum_W hμ hlμ]
  simp [Fin.sum_univ_two, mm1W]
  field_simp

/-! ### Single node with Bernoulli feedback -/

/-- Total arrival rate with feedback probability p: lambda = gamma / (1 - p). -/
def feedbackLam (γ p : ℝ) : ℝ := γ / (1 - p)

theorem feedback_traffic (γ : ℝ) {p : ℝ} (hp : p < 1) :
    jacksonTraffic (fun _ : Fin 1 => γ) (fun _ _ => p) (fun _ => feedbackLam γ p) := by
  intro j
  have : (1 : ℝ) - p ≠ 0 := by linarith
  simp [feedbackLam]
  field_simp
  ring

/-- Uniqueness: any solution of lambda = gamma + lambda p is gamma / (1 - p). -/
theorem feedback_traffic_unique {γ p : ℝ} (hp : p < 1) {x : Fin 1 → ℝ}
    (h : jacksonTraffic (fun _ : Fin 1 => γ) (fun _ _ => p) x) : x 0 = feedbackLam γ p := by
  have h0 := h 0
  simp at h0
  have : (1 : ℝ) - p ≠ 0 := by linarith
  unfold feedbackLam
  rw [eq_div_iff this]
  linarith

/-- Mean number of visits lambda / gamma = 1 / (1 - p). -/
theorem feedback_visits {γ p : ℝ} (hγ : γ ≠ 0) (hp : p < 1) : feedbackLam γ p / γ = 1 / (1 - p) := by
  have : (1 : ℝ) - p ≠ 0 := by linarith
  unfold feedbackLam; field_simp

/-- Stability lambda < mu iff gamma < (1 - p) mu. -/
theorem feedback_stable_iff {γ p μ : ℝ} (hp : p < 1) : feedbackLam γ p < μ ↔ γ < (1 - p) * μ := by
  unfold feedbackLam
  rw [div_lt_iff₀ (by linarith), mul_comm]

/-- Mean total sojourn per external customer 1 / ((1 - p) mu - gamma). -/
theorem feedback_sojourn {γ p μ : ℝ} (hγ : 0 < γ) (hp : p < 1) (hs : γ < (1 - p) * μ) :
    mm1L (feedbackLam γ p / μ) / γ = 1 / ((1 - p) * μ - γ) := by
  have h1p : 0 < 1 - p := by linarith
  have hμ : 0 < μ := by
    by_contra hc
    have := not_lt.mp hc
    nlinarith
  have hu : 0 < (1 - p) * μ - γ := by linarith
  have hlt : feedbackLam γ p < μ := (feedback_stable_iff hp).mpr hs
  rw [mm1_little_L hμ.ne' hlt.ne, mm1W]
  unfold feedbackLam
  have h2 : μ - γ / (1 - p) = ((1 - p) * μ - γ) / (1 - p) := by field_simp
  rw [h2]
  field_simp

/-- Visits times per-visit sojourn: (1 / (1 - p)) (1 / (mu - lambda)) = 1 / ((1 - p) mu - gamma). -/
theorem feedback_sojourn_visits {γ p μ : ℝ} (hp : p < 1) (hs : γ < (1 - p) * μ) :
    (1 / (1 - p)) * mm1W (feedbackLam γ p) μ = 1 / ((1 - p) * μ - γ) := by
  have h1p : 0 < 1 - p := by linarith
  have hu : 0 < (1 - p) * μ - γ := by linarith
  unfold mm1W feedbackLam
  have h2 : μ - γ / (1 - p) = ((1 - p) * μ - γ) / (1 - p) := by field_simp
  rw [h2]
  field_simp

/-! ## 8. Verified numerical examples -/

theorem ex_path_L : pathL ![0, 1] ![2, 3] 4 = 1 := by norm_num [pathL, pathArea, Fin.sum_univ_two]

theorem ex_path_little : pathLam 2 4 * pathW ![(0 : ℝ), 1] ![2, 3] = 1 := by
  norm_num [pathLam, pathW, pathArea, Fin.sum_univ_two]

theorem ex_mm1_rho : (2 : ℝ) / 4 = 1 / 2 := by norm_num

theorem ex_mm1_L : mm1L (2 / 4) = 1 := by norm_num [mm1L]

theorem ex_mm1_Lq : mm1Lq (2 / 4) = 1 / 2 := by norm_num [mm1Lq]

theorem ex_mm1_W : mm1W 2 4 = 1 / 2 := by norm_num [mm1W]

theorem ex_mm1_Wq : mm1Wq 2 4 = 1 / 4 := by norm_num [mm1Wq]

theorem ex_mm1_Var : mm1VarN (2 / 4) = 2 := by norm_num [mm1VarN]

theorem ex_mm1_mean_tsum : ∑' k : ℕ, (k : ℝ) * mm1Pi (1 / 2) k = 1 := by
  rw [mm1_mean (by norm_num) (by norm_num)]; norm_num

theorem ex_mm1_var_tsum :
    (∑' k : ℕ, (k : ℝ) ^ 2 * mm1Pi (1 / 2) k) - (∑' k : ℕ, (k : ℝ) * mm1Pi (1 / 2) k) ^ 2 = 2 := by
  rw [mm1_variance (by norm_num) (by norm_num)]; norm_num [mm1VarN]

theorem ex_mm1_Lq_tsum : ∑' k : ℕ, ((k - 1 : ℕ) : ℝ) * mm1Pi (1 / 2) k = 1 / 2 := by
  rw [mm1_Lq (by norm_num) (by norm_num)]; norm_num

theorem ex_mm1_tail : ∑' k, mm1Pi (1 / 2) (k + 3) = 1 / 8 := by
  rw [mm1_tail (by norm_num) (by norm_num)]; norm_num

theorem ex_mm1_waitSurv_integral : ∫ t in Set.Ioi (0 : ℝ), mm1WaitSurv 2 4 t = 1 / 4 := by
  rw [integral_mm1WaitSurv (by norm_num)]; norm_num [mm1Wq]

theorem ex_mm1k_block : mm1kBlock (1 / 2) 2 = 1 / 7 := by
  norm_num [mm1kBlock, mm1kPi, geomSum, sum_range_succ]

theorem ex_mm1k_block_one : mm1kBlock 1 2 = 1 / 3 := by
  rw [mm1kBlock_one]; norm_num

theorem ex_erlangB_1_1 : erlangB 1 1 = 1 / 2 := by
  norm_num [erlangB, erlangPi, erlangSum, sum_range_succ, Nat.factorial]

theorem ex_erlangB_2_1 : erlangB 2 1 = 1 / 5 := by
  norm_num [erlangB, erlangPi, erlangSum, sum_range_succ, Nat.factorial]

/-- The same value from the recursion B(2, 1) = 1 B(1, 1) / (2 + 1 B(1, 1)). -/
theorem ex_erlangB_rec : erlangB 2 1 = 1 / 5 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, erlangB_succ one_pos, ex_erlangB_1_1]; norm_num

theorem ex_erlangC_2_1 : erlangC 2 1 = 1 / 3 := by
  rw [erlangC_two (by norm_num) (by norm_num)]; norm_num

theorem ex_erlangB_lt_C : erlangB 2 1 < erlangC 2 1 := by
  rw [ex_erlangB_2_1, ex_erlangC_2_1]; norm_num

theorem ex_erlangC_via_B : erlangC 2 1 = 2 * erlangB 2 1 / (2 - 1 * (1 - erlangB 2 1)) := by
  rw [ex_erlangB_2_1, ex_erlangC_2_1]; norm_num

theorem ex_mm2_Wq : mmcWq 2 1 1 = 1 / 3 := by
  rw [mmcWq_two (by norm_num) (by norm_num) (by norm_num)]; norm_num

theorem ex_mm2_W : mmcW 2 1 1 = 4 / 3 := by
  rw [mmcW_two (by norm_num) (by norm_num) (by norm_num)]; norm_num

theorem ex_pooling : mm1W 1 2 = 1 ∧ mm1W (1 / 2) 1 = 2 := by
  constructor <;> norm_num [mm1W]

theorem ex_md1_vs_mm1 : pkLqCs (1 / 2) 0 = 1 / 4 ∧ mm1Lq (1 / 2) = 1 / 2 := by
  constructor <;> norm_num [pkLqCs, mm1Lq]

theorem ex_me21 : pkLqCs (1 / 2) (1 / 2) = 3 / 8 := by norm_num [pkLqCs]

theorem ex_kingman_dd1 : kingmanWq (1 / 2) 1 0 0 = 0 := kingman_dd1 _ _

theorem ex_kingman_mm1 : kingmanWq (1 / 2) 1 1 1 = 1 := by norm_num [kingmanWq]

theorem ex_tandem : jacksonW (fun i => ![(1 : ℝ), 1] i / ![2, 3] i) ![1, 0] = 3 / 2 := by
  rw [tandem_W (μ := ![2, 3]) one_pos (by norm_num) (by norm_num)]; norm_num

theorem ex_feedback_lam : feedbackLam 1 (1 / 2) = 2 := by norm_num [feedbackLam]

theorem ex_feedback_sojourn : mm1L (feedbackLam 1 (1 / 2) / 4) / 1 = 1 := by
  rw [feedback_sojourn one_pos (by norm_num) (by norm_num)]; norm_num

end

end StatKit.QueueingTheory
