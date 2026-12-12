/- NEGATIVE PROBE (must FAIL to compile): wrong queueing-theory claims.
   True values: M/M/1 at rho = 1/2 has L = 1, L_q = 1/2, Var(N) = 2 and sum_k k pi_k = 1; M/M/1/2 at
   rho = 1/2 blocks with probability 1/7; Erlang B(2, 1) = 1/5 and Erlang C(2, 1) = 1/3, so B < C;
   M/D/1 halves the M/M/1 queue (1/4 vs 1/2 at rho = 1/2); Pollaczek-Khinchine with c_s^2 = 1 at
   rho = 1/2 gives L_q = 1/2; feedback p = 1/2 doubles the arrival rate (gamma = 1 -> lambda = 2).
   Each claim below is intentionally false. -/
import StatKit.QueueingTheory
open StatKit.QueueingTheory

/-- Wrong M/M/1 mean system size (true value 1). -/
theorem wrong_mm1_L : mm1L (2 / 4) = 2 := by
  unfold mm1L
  norm_num

/-- Wrong M/M/1 mean queue length (true value 1/2). -/
theorem wrong_mm1_Lq : mm1Lq (1 / 2) = 1 := by
  unfold mm1Lq
  norm_num

/-- Wrong M/M/1 variance: Poisson-like Var = mean (true value 2). -/
theorem wrong_mm1_var : mm1VarN (1 / 2) = 1 := by
  unfold mm1VarN
  norm_num

/-- Wrong mean as an exact infinite sum (true value 1). -/
theorem wrong_mm1_mean_tsum : ∑' k : ℕ, (k : ℝ) * mm1Pi (1 / 2) k = 2 := by
  rw [mm1_mean (by norm_num) (by norm_num)]
  norm_num

/-- Wrong M/M/1/2 blocking probability (true value 1/7). -/
theorem wrong_mm1k_block : mm1kBlock (1 / 2) 2 = 1 / 4 := by
  rw [ex_mm1k_block]
  norm_num

/-- Wrong Erlang B(2, 1) (true value 1/5). -/
theorem wrong_erlangB : erlangB 2 1 = 1 / 4 := by
  rw [ex_erlangB_2_1]
  norm_num

/-- Wrong Erlang C(2, 1) (true value 1/3). -/
theorem wrong_erlangC : erlangC 2 1 = 1 / 2 := by
  rw [erlangC_two (by norm_num) (by norm_num)]
  norm_num

/-- Wrong ordering: delay probability below blocking probability (true: B < C). -/
theorem wrong_C_le_B : erlangC 2 1 ≤ erlangB 2 1 := by
  rw [ex_erlangC_2_1, ex_erlangB_2_1]
  norm_num

/-- Wrong: M/D/1 equals M/M/1 (true: exact halving 1/4 vs 1/2). -/
theorem wrong_md1_no_halving : pkLqCs (1 / 2) 0 = mm1Lq (1 / 2) := by
  unfold pkLqCs mm1Lq
  norm_num

/-- Wrong Pollaczek-Khinchine queue length with exponential service (true value 1/2). -/
theorem wrong_pk : pkLqCs (1 / 2) 1 = 1 / 4 := by
  unfold pkLqCs
  norm_num

/-- Wrong feedback arrival rate gamma (1 + p) (true value gamma / (1 - p) = 2). -/
theorem wrong_feedback : feedbackLam 1 (1 / 2) = 3 / 2 := by
  unfold feedbackLam
  norm_num
