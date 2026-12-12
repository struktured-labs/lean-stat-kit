import StatKit.ReliabilityAndLifeTesting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# StatKit.SequentialAndSPRT: sequential analysis, Wald's SPRT, anytime-valid inference,
# group sequential designs and change-point detection

Section 1: likelihood ratios Lambda_n = prod f_1(x_i) / f_0(x_i) and the log-likelihood-ratio random
walk S_n = sum Z_i: multiplicative / additive identities, S_n = log Lambda_n, swapping H_0 and H_1
(Lambda_n inverts, S_n negates), scaling, monotonicity, linear growth bounds, and the drift of Z:
E_1[Z] = KL(P_1 || P_0) >= 0 and E_0[Z] = -KL(P_0 || P_1) <= 0 (Gibbs), strict when P_1 /= P_0.
Section 2: Wald boundaries A = (1 - beta) / alpha, B = beta / (1 - alpha): 0 < B < 1 < A, swap
symmetry, monotonicity, the universal stopping-region inequalities P_0(R) <= P_1(R) / A and
P_1(C) <= B P_0(C), and the error-rate consequences alpha' / (1 - beta') <= 1 / A,
beta' / (1 - alpha') <= B, alpha' + beta' <= alpha + beta, with tightness without overshoot.
Section 3: moment generating function M(h) = E[exp(h Z)] of a finite-support increment: M(0) = 1,
convexity, strict convexity, M'(0) = E[Z], the cumulant generating function with psi(0) = 0,
psi'(0) = E[Z] and midpoint convexity (Cauchy-Schwarz), the tangent bound M(h) >= 1 + h E[Z] forcing
the nonzero root h_0 of M(h) = 1 to have sign opposite to E[Z], h_0 = 1 under H_0 and h_0 = -1 under
H_1 with uniqueness by strict convexity. Wald's OC function L(h) = (A^h - 1) / (A^h - B^h): range
(0, 1), continuity at h = 0, L(1) = (A - 1) / (A - B), L(-1) = B (A - 1) / (A - B), the reflection
L(-h) = B^h L(h), and the exact values 1 - alpha and beta at Wald's boundaries. Wald's ASN formula
with its exact H_0 / H_1 forms (binary KL numerators), positivity and boundary-ratio bounds.
Section 4: parametric SPRTs: Bernoulli (slope strictly between p_0 and p_1, acceptance / rejection
lines), Gaussian (Gaussian density ratio, slope (mu_0 + mu_1) / 2, expected LLR by Gaussian
integration, KL = (mu_1 - mu_0)^2 / (2 sigma^2), root h(mu), ASN), Poisson (logarithmic-mean slope,
exact KL) and exponential life tests (total-time-on-test boundaries, exact KL).
Section 5: anytime-valid inference: e-values, Markov / Ville bounds, mixtures and sequential products
of e-values, e-to-p calibration, the p-to-e calibrators kappa p^(kappa - 1), a finite-horizon Ville
inequality for nonnegative supermartingales on a finite filtered space, the normal-mixture test
martingale and its confidence-sequence radius (exact equivalence, positivity, decay to 0), and the
Kelly optimality of the likelihood ratio (growth rate KL(P_1 || P_0), uniquely).
Section 6: group sequential designs: alpha-spending functions, telescoping increments, union-bound
familywise error control, Pocock-type log spending (strictly increasing, concave, above linear),
the power family alpha t^gamma and O'Brien-Fleming boundaries C / sqrt t.
Section 7: CUSUM W_{n+1} = max(0, W_n + Z_{n+1}) (nonnegativity, maximum-suffix characterisation,
monotonicity, Lipschitz bound, reset) and Shiryaev-Roberts R_{n+1} = (1 + R_n) Lambda_{n+1}
(sum-of-likelihood-ratio formula, E_0[R_n] = n on product path spaces, and the exact sandwich
exp(W_n) <= 1 + R_n, R_n <= n exp(W_n)).
Section 8: worked numerical examples.
-/

namespace StatKit.SequentialAndSPRT

open Finset MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ## Section 1: likelihood ratios and log-likelihood-ratio random walks -/

section LR

variable {X : Type*}

/-- Per-observation likelihood ratio f_1(x) / f_0(x). -/
def lr (f0 f1 : X → ℝ) (x : X) : ℝ := f1 x / f0 x

/-- Per-observation log-likelihood ratio Z = log (f_1(x) / f_0(x)). -/
def llr (f0 f1 : X → ℝ) (x : X) : ℝ := Real.log (f1 x / f0 x)

/-- Sequential likelihood ratio Lambda_n = prod_{i < n} f_1(x_i) / f_0(x_i). -/
def lrProd (f0 f1 : X → ℝ) (x : ℕ → X) (n : ℕ) : ℝ := ∏ i ∈ range n, lr f0 f1 (x i)

/-- Log-likelihood-ratio random walk S_n = sum_{i < n} Z_i. -/
def llrSum (f0 f1 : X → ℝ) (x : ℕ → X) (n : ℕ) : ℝ := ∑ i ∈ range n, llr f0 f1 (x i)

variable {f0 f1 : X → ℝ}

theorem lrProd_zero (x : ℕ → X) : lrProd f0 f1 x 0 = 1 := by simp [lrProd]

theorem llrSum_zero (x : ℕ → X) : llrSum f0 f1 x 0 = 0 := by simp [llrSum]

theorem lrProd_succ (x : ℕ → X) (n : ℕ) :
    lrProd f0 f1 x (n + 1) = lrProd f0 f1 x n * lr f0 f1 (x n) := by
  simp [lrProd, prod_range_succ]

theorem llrSum_succ (x : ℕ → X) (n : ℕ) :
    llrSum f0 f1 x (n + 1) = llrSum f0 f1 x n + llr f0 f1 (x n) := by
  simp [llrSum, sum_range_succ]

theorem lr_pos (h0 : ∀ y, 0 < f0 y) (h1 : ∀ y, 0 < f1 y) (y : X) : 0 < lr f0 f1 y :=
  div_pos (h1 y) (h0 y)

theorem lrProd_pos (h0 : ∀ y, 0 < f0 y) (h1 : ∀ y, 0 < f1 y) (x : ℕ → X) (n : ℕ) :
    0 < lrProd f0 f1 x n :=
  prod_pos fun i _ => lr_pos h0 h1 (x i)

theorem exp_llr (h0 : ∀ y, 0 < f0 y) (h1 : ∀ y, 0 < f1 y) (y : X) :
    Real.exp (llr f0 f1 y) = lr f0 f1 y :=
  Real.exp_log (lr_pos h0 h1 y)

theorem llr_eq_sub (h0 : ∀ y, 0 < f0 y) (h1 : ∀ y, 0 < f1 y) (y : X) :
    llr f0 f1 y = Real.log (f1 y) - Real.log (f0 y) :=
  Real.log_div (h1 y).ne' (h0 y).ne'

/-- S_n = log Lambda_n. -/
theorem llrSum_eq_log_lrProd (h0 : ∀ y, 0 < f0 y) (h1 : ∀ y, 0 < f1 y) (x : ℕ → X) (n : ℕ) :
    llrSum f0 f1 x n = Real.log (lrProd f0 f1 x n) := by
  unfold llrSum lrProd
  rw [Real.log_prod (fun i _ => (lr_pos h0 h1 (x i)).ne')]
  rfl

/-- Lambda_n = exp S_n. -/
theorem lrProd_eq_exp_llrSum (h0 : ∀ y, 0 < f0 y) (h1 : ∀ y, 0 < f1 y) (x : ℕ → X) (n : ℕ) :
    lrProd f0 f1 x n = Real.exp (llrSum f0 f1 x n) := by
  rw [llrSum_eq_log_lrProd h0 h1, Real.exp_log (lrProd_pos h0 h1 x n)]

/-- Swapping the hypotheses inverts the likelihood ratio. -/
theorem lrProd_swap (x : ℕ → X) (n : ℕ) : lrProd f1 f0 x n = (lrProd f0 f1 x n)⁻¹ := by
  unfold lrProd lr
  rw [← prod_inv_distrib]
  exact prod_congr rfl fun i _ => (inv_div _ _).symm

theorem llr_swap (y : X) : llr f1 f0 y = - llr f0 f1 y := by
  unfold llr
  rw [← Real.log_inv, inv_div]

/-- Swapping the hypotheses negates the log-likelihood-ratio walk. -/
theorem llrSum_swap (x : ℕ → X) (n : ℕ) : llrSum f1 f0 x n = - llrSum f0 f1 x n := by
  unfold llrSum
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => llr_swap (x i)

theorem lrProd_swap_mul (h0 : ∀ y, 0 < f0 y) (h1 : ∀ y, 0 < f1 y) (x : ℕ → X) (n : ℕ) :
    lrProd f1 f0 x n * lrProd f0 f1 x n = 1 := by
  rw [lrProd_swap]
  exact inv_mul_cancel₀ (lrProd_pos h0 h1 x n).ne'

theorem lrProd_add (x : ℕ → X) (m n : ℕ) :
    lrProd f0 f1 x (m + n) = lrProd f0 f1 x m * ∏ i ∈ range n, lr f0 f1 (x (m + i)) := by
  unfold lrProd
  rw [prod_range_add]

theorem llrSum_add (x : ℕ → X) (m n : ℕ) :
    llrSum f0 f1 x (m + n) = llrSum f0 f1 x m + ∑ i ∈ range n, llr f0 f1 (x (m + i)) := by
  unfold llrSum
  rw [sum_range_add]

theorem llr_self (h0 : ∀ y, 0 < f0 y) (y : X) : llr f0 f0 y = 0 := by
  unfold llr
  rw [div_self (h0 y).ne', Real.log_one]

theorem llrSum_self (h0 : ∀ y, 0 < f0 y) (x : ℕ → X) (n : ℕ) : llrSum f0 f0 x n = 0 := by
  unfold llrSum
  exact sum_eq_zero fun i _ => llr_self h0 (x i)

theorem lrProd_self (h0 : ∀ y, 0 < f0 y) (x : ℕ → X) (n : ℕ) : lrProd f0 f0 x n = 1 := by
  unfold lrProd lr
  exact prod_eq_one fun i _ => div_self (h0 (x i)).ne'

theorem llrSum_mono_of_nonneg (x : ℕ → X) (hZ : ∀ i, 0 ≤ llr f0 f1 (x i)) :
    Monotone (llrSum f0 f1 x) :=
  monotone_nat_of_le_succ fun n => by rw [llrSum_succ]; linarith [hZ n]

theorem llrSum_anti_of_nonpos (x : ℕ → X) (hZ : ∀ i, llr f0 f1 (x i) ≤ 0) :
    Antitone (llrSum f0 f1 x) :=
  antitone_nat_of_succ_le fun n => by rw [llrSum_succ]; linarith [hZ n]

theorem lrProd_mono_of_one_le (h0 : ∀ y, 0 < f0 y) (h1 : ∀ y, 0 < f1 y) (x : ℕ → X)
    (hL : ∀ i, 1 ≤ lr f0 f1 (x i)) : Monotone (lrProd f0 f1 x) :=
  monotone_nat_of_le_succ fun n => by
    rw [lrProd_succ]
    exact le_mul_of_one_le_right (lrProd_pos h0 h1 x n).le (hL n)

/-- Linear growth envelope: increments in [a, b] give n a <= S_n <= n b. -/
theorem llrSum_bounds (x : ℕ → X) {a b : ℝ} (ha : ∀ i, a ≤ llr f0 f1 (x i))
    (hb : ∀ i, llr f0 f1 (x i) ≤ b) (n : ℕ) :
    n * a ≤ llrSum f0 f1 x n ∧ llrSum f0 f1 x n ≤ n * b := by
  constructor
  · have := sum_le_sum (s := range n) fun i (_ : i ∈ range n) => ha i
    simpa [llrSum] using this
  · have := sum_le_sum (s := range n) fun i (_ : i ∈ range n) => hb i
    simpa [llrSum] using this

/-- Increments bounded below by c > 0 push the walk past any level (the SPRT stops). -/
theorem llrSum_exceeds (x : ℕ → X) {c : ℝ} (hc : 0 < c) (h : ∀ i, c ≤ llr f0 f1 (x i)) (a : ℝ) :
    ∃ n : ℕ, a ≤ llrSum f0 f1 x n := by
  obtain ⟨n, hn⟩ := exists_nat_ge (a / c)
  refine ⟨n, ?_⟩
  have h1 : n * c ≤ llrSum f0 f1 x n := by
    have := sum_le_sum (s := range n) fun i (_ : i ∈ range n) => h i
    simpa [llrSum] using this
  have h2 : a ≤ n * c := by rwa [div_le_iff₀ hc] at hn
  linarith

/-- Increments bounded above by -c < 0 push the walk below any level. -/
theorem llrSum_falls_below (x : ℕ → X) {c : ℝ} (hc : 0 < c) (h : ∀ i, llr f0 f1 (x i) ≤ -c)
    (b : ℝ) : ∃ n : ℕ, llrSum f0 f1 x n ≤ b := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-b / c)
  refine ⟨n, ?_⟩
  have h1 : llrSum f0 f1 x n ≤ n * -c := by
    have := sum_le_sum (s := range n) fun i (_ : i ∈ range n) => h i
    simpa [llrSum] using this
  have h2 : -b ≤ n * c := by rwa [div_le_iff₀ hc] at hn
  linarith

theorem lrProd_le_pow (h0 : ∀ y, 0 < f0 y) (h1 : ∀ y, 0 < f1 y) (x : ℕ → X) {c : ℝ}
    (hc : ∀ i, lr f0 f1 (x i) ≤ c) (n : ℕ) : lrProd f0 f1 x n ≤ c ^ n := by
  induction n with
  | zero => simp [lrProd]
  | succ n ih =>
    rw [lrProd_succ, pow_succ]
    have hc0 : 0 ≤ c := (lr_pos h0 h1 (x 0)).le.trans (hc 0)
    exact mul_le_mul ih (hc n) (lr_pos h0 h1 (x n)).le (pow_nonneg hc0 n)

/-- Scaling the alternative density by c multiplies Lambda_n by c^n. -/
theorem lrProd_scale (x : ℕ → X) (c : ℝ) (n : ℕ) :
    lrProd f0 (fun z => c * f1 z) x n = c ^ n * lrProd f0 f1 x n := by
  unfold lrProd lr
  simp_rw [mul_div_assoc]
  rw [prod_mul_distrib, prod_const, card_range]

theorem llr_scale (h0 : ∀ y, 0 < f0 y) (h1 : ∀ y, 0 < f1 y) {c : ℝ} (hc : 0 < c) (y : X) :
    llr f0 (fun z => c * f1 z) y = Real.log c + llr f0 f1 y := by
  unfold llr
  rw [mul_div_assoc, Real.log_mul hc.ne' (div_pos (h1 y) (h0 y)).ne']

theorem llrSum_scale (h0 : ∀ y, 0 < f0 y) (h1 : ∀ y, 0 < f1 y) {c : ℝ} (hc : 0 < c)
    (x : ℕ → X) (n : ℕ) :
    llrSum f0 (fun z => c * f1 z) x n = n * Real.log c + llrSum f0 f1 x n := by
  unfold llrSum
  simp_rw [llr_scale h0 h1 hc]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]

end LR

section KL

variable {Ω : Type*} [Fintype Ω]

/-- A strictly positive probability mass function on a finite space. -/
def IsPosPMF (P : Ω → ℝ) : Prop := (∀ ω, 0 < P ω) ∧ ∑ ω, P ω = 1

/-- Kullback-Leibler divergence KL(P || Q) = sum P log (P / Q). -/
def kl (P Q : Ω → ℝ) : ℝ := ∑ ω, P ω * Real.log (P ω / Q ω)

/-- Expectation under a mass function. -/
def expect (P g : Ω → ℝ) : ℝ := ∑ ω, P ω * g ω

theorem univ_nonempty_of_sum_eq_one {P : Ω → ℝ} (hP : ∑ ω, P ω = 1) :
    (univ : Finset Ω).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  rw [hne, sum_empty] at hP
  exact zero_ne_one hP

theorem kl_eq_neg (P Q : Ω → ℝ) : kl P Q = - ∑ ω, P ω * Real.log (Q ω / P ω) := by
  unfold kl
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_neg, ← Real.log_inv, inv_div]

/-- Gibbs: sum P log (Q / P) <= 0. -/
theorem sum_log_ratio_le {P Q : Ω → ℝ} (hP : IsPosPMF P) (hQ : IsPosPMF Q) :
    ∑ ω, P ω * Real.log (Q ω / P ω) ≤ 0 := by
  have key : ∀ ω, P ω * Real.log (Q ω / P ω) ≤ Q ω - P ω := fun ω => by
    have hp := hP.1 ω
    have hq := hQ.1 ω
    have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    calc P ω * Real.log (Q ω / P ω) ≤ P ω * (Q ω / P ω - 1) := mul_le_mul_of_nonneg_left h hp.le
      _ = Q ω - P ω := by rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hp.ne', mul_one]
  calc ∑ ω, P ω * Real.log (Q ω / P ω) ≤ ∑ ω, (Q ω - P ω) := sum_le_sum fun ω _ => key ω
    _ = 0 := by rw [sum_sub_distrib, hP.2, hQ.2, sub_self]

/-- KL(P || Q) >= 0. -/
theorem kl_nonneg {P Q : Ω → ℝ} (hP : IsPosPMF P) (hQ : IsPosPMF Q) : 0 ≤ kl P Q := by
  rw [kl_eq_neg]
  linarith [sum_log_ratio_le hP hQ]

/-- KL(P || Q) > 0 when P /= Q. -/
theorem kl_pos {P Q : Ω → ℝ} (hP : IsPosPMF P) (hQ : IsPosPMF Q) (hne : P ≠ Q) : 0 < kl P Q := by
  obtain ⟨ω0, hω0⟩ := Function.ne_iff.1 hne
  have key : ∀ ω, P ω * Real.log (Q ω / P ω) ≤ Q ω - P ω := fun ω => by
    have hp := hP.1 ω
    have hq := hQ.1 ω
    have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    calc P ω * Real.log (Q ω / P ω) ≤ P ω * (Q ω / P ω - 1) := mul_le_mul_of_nonneg_left h hp.le
      _ = Q ω - P ω := by rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hp.ne', mul_one]
  have strict : P ω0 * Real.log (Q ω0 / P ω0) < Q ω0 - P ω0 := by
    have hp := hP.1 ω0
    have hq := hQ.1 ω0
    have hne1 : Q ω0 / P ω0 ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq hp.ne']
      exact fun h => hω0 h.symm
    have h := Real.log_lt_sub_one_of_pos (div_pos hq hp) hne1
    calc P ω0 * Real.log (Q ω0 / P ω0) < P ω0 * (Q ω0 / P ω0 - 1) := mul_lt_mul_of_pos_left h hp
      _ = Q ω0 - P ω0 := by rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hp.ne', mul_one]
  have hlt : ∑ ω, P ω * Real.log (Q ω / P ω) < ∑ ω, (Q ω - P ω) :=
    sum_lt_sum (fun ω _ => key ω) ⟨ω0, mem_univ _, strict⟩
  rw [sum_sub_distrib, hP.2, hQ.2, sub_self] at hlt
  rw [kl_eq_neg]
  linarith

theorem kl_self (P : Ω → ℝ) (hP : ∀ ω, 0 < P ω) : kl P P = 0 := by
  unfold kl
  exact sum_eq_zero fun ω _ => by rw [div_self (hP ω).ne', Real.log_one, mul_zero]

theorem kl_eq_zero_iff {P Q : Ω → ℝ} (hP : IsPosPMF P) (hQ : IsPosPMF Q) : kl P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    by_contra hne
    exact (kl_pos hP hQ hne).ne' h
  · rintro rfl
    exact kl_self P hP.1

/-- Drift under H_1: E_1[Z] = KL(P_1 || P_0). -/
theorem expect_llr_alt (P0 P1 : Ω → ℝ) : expect P1 (llr P0 P1) = kl P1 P0 := rfl

/-- Drift under H_0: E_0[Z] = -KL(P_0 || P_1). -/
theorem expect_llr_null (P0 P1 : Ω → ℝ) : expect P0 (llr P0 P1) = - kl P0 P1 := by
  unfold expect llr kl
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_neg, ← Real.log_inv, inv_div]

theorem drift_alt_nonneg {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1) :
    0 ≤ expect P1 (llr P0 P1) :=
  kl_nonneg h1 h0

theorem drift_alt_pos {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1) (hne : P1 ≠ P0) :
    0 < expect P1 (llr P0 P1) :=
  kl_pos h1 h0 hne

theorem drift_null_nonpos {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1) :
    expect P0 (llr P0 P1) ≤ 0 := by
  rw [expect_llr_null]
  linarith [kl_nonneg h0 h1]

theorem drift_null_neg {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1) (hne : P0 ≠ P1) :
    expect P0 (llr P0 P1) < 0 := by
  rw [expect_llr_null]
  linarith [kl_pos h0 h1 hne]

/-- E_0[Lambda] = 1: the likelihood ratio has unit mean under H_0. -/
theorem expect_lr_null {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1) :
    expect P0 (lr P0 P1) = 1 := by
  unfold expect lr
  rw [← h1.2]
  exact sum_congr rfl fun ω _ => by rw [mul_div_assoc', mul_div_cancel_left₀ _ (h0.1 ω).ne']

end KL

/-! ## Section 2: Wald boundaries and universal error-rate bounds -/

section Wald

/-- Wald's upper (rejection) boundary A = (1 - beta) / alpha. -/
def waldA (α β : ℝ) : ℝ := (1 - β) / α

/-- Wald's lower (acceptance) boundary B = beta / (1 - alpha). -/
def waldB (α β : ℝ) : ℝ := β / (1 - α)

/-- Admissible nominal error rates: alpha, beta > 0 and alpha + beta < 1. -/
structure WaldErr (α β : ℝ) : Prop where
  pos_α : 0 < α
  pos_β : 0 < β
  sum_lt : α + β < 1

variable {α β : ℝ}

theorem WaldErr.swap (h : WaldErr α β) : WaldErr β α := ⟨h.pos_β, h.pos_α, by linarith [h.sum_lt]⟩

theorem WaldErr.α_lt_one (h : WaldErr α β) : α < 1 := by linarith [h.sum_lt, h.pos_β]

theorem WaldErr.β_lt_one (h : WaldErr α β) : β < 1 := by linarith [h.sum_lt, h.pos_α]

theorem waldB_pos (h : WaldErr α β) : 0 < waldB α β := div_pos h.pos_β (by linarith [h.α_lt_one])

theorem waldB_lt_one (h : WaldErr α β) : waldB α β < 1 :=
  (div_lt_one (by linarith [h.α_lt_one])).2 (by linarith [h.sum_lt])

theorem one_lt_waldA (h : WaldErr α β) : 1 < waldA α β :=
  (one_lt_div h.pos_α).2 (by linarith [h.sum_lt])

theorem waldA_pos (h : WaldErr α β) : 0 < waldA α β := lt_trans one_pos (one_lt_waldA h)

theorem waldB_lt_waldA (h : WaldErr α β) : waldB α β < waldA α β :=
  (waldB_lt_one h).trans (one_lt_waldA h)

theorem log_waldB_neg (h : WaldErr α β) : Real.log (waldB α β) < 0 :=
  Real.log_neg (waldB_pos h) (waldB_lt_one h)

theorem log_waldA_pos (h : WaldErr α β) : 0 < Real.log (waldA α β) :=
  Real.log_pos (one_lt_waldA h)

theorem log_waldB_lt_log_waldA (h : WaldErr α β) :
    Real.log (waldB α β) < Real.log (waldA α β) :=
  (log_waldB_neg h).trans (log_waldA_pos h)

/-- Swapping (alpha, beta) exchanges A with 1 / B. -/
theorem waldA_swap (α β : ℝ) : waldA β α = 1 / waldB α β := by
  unfold waldA waldB
  rw [one_div_div]

theorem waldB_swap (α β : ℝ) : waldB β α = 1 / waldA α β := by
  unfold waldA waldB
  rw [one_div_div]

theorem log_waldA_swap (α β : ℝ) : Real.log (waldA β α) = - Real.log (waldB α β) := by
  rw [waldA_swap, one_div, Real.log_inv]

theorem waldA_strictAnti_alpha {α α' : ℝ} (hα : 0 < α) (hαα' : α < α') (hβ : β < 1) :
    waldA α' β < waldA α β := by
  unfold waldA
  rw [div_lt_div_iff₀ (by linarith) hα]
  nlinarith

theorem waldA_strictAnti_beta {β β' : ℝ} (hα : 0 < α) (hββ' : β < β') :
    waldA α β' < waldA α β := by
  unfold waldA
  rw [div_lt_div_iff₀ hα hα]
  nlinarith

theorem waldB_strictMono_beta {β β' : ℝ} (hα : α < 1) (hββ' : β < β') :
    waldB α β < waldB α β' := by
  unfold waldB
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem waldB_strictMono_alpha {α α' : ℝ} (hβ : 0 < β) (hαα' : α < α') (hα' : α' < 1) :
    waldB α β < waldB α' β := by
  unfold waldB
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

variable {Ω : Type*}

/-- Wald's rejection inequality: Lambda >= A on the rejection region R gives P_0(R) <= P_1(R) / A. -/
theorem wald_reject_bound {P0 P1 : Ω → ℝ} {R : Finset Ω} {A : ℝ} (hA : 0 < A)
    (hR : ∀ ω ∈ R, A * P0 ω ≤ P1 ω) : ∑ ω ∈ R, P0 ω ≤ (1 / A) * ∑ ω ∈ R, P1 ω := by
  rw [mul_sum]
  refine sum_le_sum fun ω hω => ?_
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hA]
  linarith [hR ω hω]

theorem wald_reject_le_inv {P0 P1 : Ω → ℝ} {R : Finset Ω} {A : ℝ} (hA : 0 < A)
    (hR : ∀ ω ∈ R, A * P0 ω ≤ P1 ω) (h1 : ∑ ω ∈ R, P1 ω ≤ 1) : ∑ ω ∈ R, P0 ω ≤ 1 / A := by
  have := wald_reject_bound hA hR
  have h2 : (1 / A) * ∑ ω ∈ R, P1 ω ≤ 1 / A * 1 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- Ratio form of the rejection inequality, Lambda = P_1 / P_0 >= A on R. -/
theorem wald_reject_bound_ratio {P0 P1 : Ω → ℝ} {R : Finset Ω} {A : ℝ} (hA : 0 < A)
    (hP0 : ∀ ω, 0 < P0 ω) (hR : ∀ ω ∈ R, A ≤ P1 ω / P0 ω) :
    ∑ ω ∈ R, P0 ω ≤ (1 / A) * ∑ ω ∈ R, P1 ω :=
  wald_reject_bound hA fun ω hω => by
    have := hR ω hω
    rw [le_div_iff₀ (hP0 ω)] at this
    linarith

/-- Wald's acceptance inequality: Lambda <= B on the acceptance region C gives P_1(C) <= B P_0(C). -/
theorem wald_accept_bound {P0 P1 : Ω → ℝ} {C : Finset Ω} {B : ℝ}
    (hC : ∀ ω ∈ C, P1 ω ≤ B * P0 ω) : ∑ ω ∈ C, P1 ω ≤ B * ∑ ω ∈ C, P0 ω := by
  rw [mul_sum]
  exact sum_le_sum hC

theorem wald_accept_le {P0 P1 : Ω → ℝ} {C : Finset Ω} {B : ℝ} (hB : 0 ≤ B)
    (hC : ∀ ω ∈ C, P1 ω ≤ B * P0 ω) (h0 : ∑ ω ∈ C, P0 ω ≤ 1) : ∑ ω ∈ C, P1 ω ≤ B := by
  have := wald_accept_bound hC
  have h2 : B * ∑ ω ∈ C, P0 ω ≤ B * 1 := mul_le_mul_of_nonneg_left h0 hB
  linarith

theorem wald_accept_bound_ratio {P0 P1 : Ω → ℝ} {C : Finset Ω} {B : ℝ}
    (hP0 : ∀ ω, 0 < P0 ω) (hC : ∀ ω ∈ C, P1 ω / P0 ω ≤ B) :
    ∑ ω ∈ C, P1 ω ≤ B * ∑ ω ∈ C, P0 ω :=
  wald_accept_bound fun ω hω => by
    have := hC ω hω
    rw [div_le_iff₀ (hP0 ω)] at this
    linarith

/-- Actual error rates: alpha' / (1 - beta') <= 1 / A. -/
theorem wald_error_ratio_alpha {a b A : ℝ} (hA : 0 < A) (hb : b < 1) (h : A * a ≤ 1 - b) :
    a / (1 - b) ≤ 1 / A := by
  rw [div_le_div_iff₀ (by linarith) hA]
  linarith

/-- Actual error rates: beta' / (1 - alpha') <= B. -/
theorem wald_error_ratio_beta {a b B : ℝ} (ha : a < 1) (h : b ≤ B * (1 - a)) :
    b / (1 - a) ≤ B := by
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Wald's classical consequence: alpha' + beta' <= alpha + beta. -/
theorem wald_error_sum (h : WaldErr α β) {a b : ℝ}
    (hR : waldA α β * a ≤ 1 - b) (hC : b ≤ waldB α β * (1 - a)) : a + b ≤ α + β := by
  unfold waldA at hR
  unfold waldB at hC
  rw [div_mul_eq_mul_div, div_le_iff₀ h.pos_α] at hR
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith [h.α_lt_one])] at hC
  nlinarith

/-- alpha' <= alpha / (1 - beta). -/
theorem wald_alpha_le (h : WaldErr α β) {a b : ℝ} (hb : 0 ≤ b) (hR : waldA α β * a ≤ 1 - b) :
    a ≤ α / (1 - β) := by
  unfold waldA at hR
  rw [div_mul_eq_mul_div, div_le_iff₀ h.pos_α] at hR
  rw [le_div_iff₀ (by linarith [h.β_lt_one])]
  nlinarith [h.pos_α]

/-- beta' <= beta / (1 - alpha). -/
theorem wald_beta_le (h : WaldErr α β) {a b : ℝ} (ha : 0 ≤ a) (hC : b ≤ waldB α β * (1 - a)) :
    b ≤ β / (1 - α) := by
  unfold waldB at hC
  have hB : 0 ≤ β / (1 - α) := (div_pos h.pos_β (by linarith [h.α_lt_one])).le
  nlinarith

/-- Tightness without overshoot: alpha' = alpha, beta' = beta satisfy both Wald bounds with equality. -/
theorem wald_tight_reject (h : WaldErr α β) : waldA α β * α = 1 - β := by
  unfold waldA
  field_simp [h.pos_α.ne']

theorem wald_tight_accept (h : WaldErr α β) : β = waldB α β * (1 - α) := by
  unfold waldB
  have : (1 - α) ≠ 0 := by linarith [h.α_lt_one]
  field_simp

end Wald

/-! ## Section 3: moment generating functions, Wald's identity, OC and ASN -/

section MGF

variable {Ω : Type*} [Fintype Ω]

/-- M(h) = E[exp(h Z)]. -/
def mgf (P Z : Ω → ℝ) (h : ℝ) : ℝ := ∑ ω, P ω * Real.exp (h * Z ω)

/-- psi(h) = log E[exp(h Z)]. -/
def cgf (P Z : Ω → ℝ) (h : ℝ) : ℝ := Real.log (mgf P Z h)

variable {P Z : Ω → ℝ}

theorem mgf_zero (hP : ∑ ω, P ω = 1) : mgf P Z 0 = 1 := by simp [mgf, hP]

theorem mgf_pos (hP : IsPosPMF P) (h : ℝ) : 0 < mgf P Z h :=
  sum_pos (fun ω _ => mul_pos (hP.1 ω) (Real.exp_pos _)) (univ_nonempty_of_sum_eq_one hP.2)

theorem cgf_zero (hP : ∑ ω, P ω = 1) : cgf P Z 0 = 0 := by
  rw [cgf, mgf_zero hP, Real.log_one]

/-- Tangent-line bound M(h) >= 1 + h E[Z]. -/
theorem one_add_mul_expect_le_mgf (hP0 : ∀ ω, 0 ≤ P ω) (hP : ∑ ω, P ω = 1) (h : ℝ) :
    1 + h * expect P Z ≤ mgf P Z h := by
  have key : ∀ ω, P ω * (1 + h * Z ω) ≤ P ω * Real.exp (h * Z ω) := fun ω =>
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (h * Z ω)]) (hP0 ω)
  calc 1 + h * expect P Z = ∑ ω, P ω + h * ∑ ω, P ω * Z ω := by rw [hP]; rfl
    _ = ∑ ω, P ω * (1 + h * Z ω) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun ω _ => by ring
    _ ≤ mgf P Z h := sum_le_sum fun ω _ => key ω

/-- Jensen lower bound psi(h) >= h E[Z]. -/
theorem mul_expect_le_cgf (hP : IsPosPMF P) (h : ℝ) : h * expect P Z ≤ cgf P Z h := by
  have hle : ∀ ω, P ω * (h * Z ω) ≤ P ω * Real.log (Real.exp (h * Z ω)) := fun ω => by
    rw [Real.log_exp]
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := univ) (w := P)
    (p := fun ω => Real.exp (h * Z ω)) (fun ω _ => (hP.1 ω).le) hP.2
    (fun ω _ => Real.exp_pos _)
  simp only [smul_eq_mul] at hconc
  unfold cgf mgf expect
  calc h * ∑ ω, P ω * Z ω = ∑ ω, P ω * Real.log (Real.exp (h * Z ω)) := by
        rw [mul_sum]
        exact sum_congr rfl fun ω _ => by rw [Real.log_exp]; ring
    _ ≤ _ := hconc

/-- A root M(h) = 1 satisfies h E[Z] <= 0. -/
theorem root_mul_expect_nonpos (hP0 : ∀ ω, 0 ≤ P ω) (hP : ∑ ω, P ω = 1) {h : ℝ}
    (hroot : mgf P Z h = 1) : h * expect P Z ≤ 0 := by
  have := one_add_mul_expect_le_mgf (Z := Z) hP0 hP h
  linarith

/-- Negative drift forces the nonzero root to be positive. -/
theorem root_pos_of_drift_neg (hP0 : ∀ ω, 0 ≤ P ω) (hP : ∑ ω, P ω = 1) {h : ℝ}
    (hroot : mgf P Z h = 1) (hne : h ≠ 0) (hE : expect P Z < 0) : 0 < h := by
  have := root_mul_expect_nonpos hP0 hP hroot
  rcases lt_or_gt_of_ne hne with hh | hh
  · nlinarith
  · exact hh

/-- Positive drift forces the nonzero root to be negative. -/
theorem root_neg_of_drift_pos (hP0 : ∀ ω, 0 ≤ P ω) (hP : ∑ ω, P ω = 1) {h : ℝ}
    (hroot : mgf P Z h = 1) (hne : h ≠ 0) (hE : 0 < expect P Z) : h < 0 := by
  have := root_mul_expect_nonpos hP0 hP hroot
  rcases lt_or_gt_of_ne hne with hh | hh
  · exact hh
  · nlinarith

/-- Under H_0 the LLR increment has M(1) = E_0[f_1 / f_0] = 1. -/
theorem mgf_llr_null_one {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1) :
    mgf P0 (llr P0 P1) 1 = 1 := by
  unfold mgf llr
  calc ∑ ω, P0 ω * Real.exp (1 * Real.log (P1 ω / P0 ω)) = ∑ ω, P1 ω :=
        sum_congr rfl fun ω _ => by
          rw [one_mul, Real.exp_log (div_pos (h1.1 ω) (h0.1 ω)), mul_div_assoc',
            mul_div_cancel_left₀ _ (h0.1 ω).ne']
    _ = 1 := h1.2

/-- Under H_1 the LLR increment has M(-1) = E_1[f_0 / f_1] = 1. -/
theorem mgf_llr_alt_neg_one {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1) :
    mgf P1 (llr P0 P1) (-1) = 1 := by
  unfold mgf llr
  calc ∑ ω, P1 ω * Real.exp (-1 * Real.log (P1 ω / P0 ω)) = ∑ ω, P0 ω :=
        sum_congr rfl fun ω _ => by
          rw [neg_one_mul, ← Real.log_inv, inv_div, Real.exp_log (div_pos (h0.1 ω) (h1.1 ω)),
            mul_div_assoc', mul_div_cancel_left₀ _ (h1.1 ω).ne']
    _ = 1 := h0.2

theorem cgf_llr_null_one {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1) :
    cgf P0 (llr P0 P1) 1 = 0 := by
  rw [cgf, mgf_llr_null_one h0 h1, Real.log_one]

theorem cgf_llr_alt_neg_one {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1) :
    cgf P1 (llr P0 P1) (-1) = 0 := by
  rw [cgf, mgf_llr_alt_neg_one h0 h1, Real.log_one]

theorem hasDerivAt_mgf (h : ℝ) :
    HasDerivAt (mgf P Z) (∑ ω, P ω * (Z ω * Real.exp (h * Z ω))) h := by
  have hd : ∀ ω ∈ (univ : Finset Ω), HasDerivAt (fun t => P ω * Real.exp (t * Z ω))
      (P ω * (Z ω * Real.exp (h * Z ω))) h := by
    intro ω _
    have h1 : HasDerivAt (fun t => t * Z ω) (Z ω) h := hasDerivAt_mul_const (Z ω)
    have h2 := (h1.exp).const_mul (P ω)
    convert h2 using 1
    ring
  have := HasDerivAt.sum hd
  convert this using 1
  funext t
  simp only [mgf, Finset.sum_apply]

/-- M'(0) = E[Z]. -/
theorem hasDerivAt_mgf_zero : HasDerivAt (mgf P Z) (expect P Z) 0 := by
  have := hasDerivAt_mgf (P := P) (Z := Z) 0
  simpa [expect] using this

/-- psi'(0) = E[Z]. -/
theorem hasDerivAt_cgf_zero (hP : ∑ ω, P ω = 1) : HasDerivAt (cgf P Z) (expect P Z) 0 := by
  have := (hasDerivAt_mgf_zero (P := P) (Z := Z)).log (by rw [mgf_zero hP]; exact one_ne_zero)
  rw [mgf_zero hP, div_one] at this
  exact this

/-- M is convex. -/
theorem convexOn_mgf (hP0 : ∀ ω, 0 ≤ P ω) : ConvexOn ℝ Set.univ (mgf P Z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [mgf, smul_eq_mul, mul_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := convexOn_exp.2 (Set.mem_univ (x * Z ω)) (Set.mem_univ (y * Z ω)) ha hb hab
  simp only [smul_eq_mul] at this
  have e : (a * x + b * y) * Z ω = a * (x * Z ω) + b * (y * Z ω) := by ring
  rw [e]
  nlinarith [hP0 ω, this]

/-- M is strictly convex when P > 0 and Z is not identically 0. -/
theorem strictConvexOn_mgf (hP : ∀ ω, 0 < P ω) (hZ : ∃ ω, Z ω ≠ 0) :
    StrictConvexOn ℝ Set.univ (mgf P Z) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  obtain ⟨ω0, hω0⟩ := hZ
  simp only [mgf, smul_eq_mul, mul_sum]
  rw [← sum_add_distrib]
  apply sum_lt_sum
  · intro ω _
    have := convexOn_exp.2 (Set.mem_univ (x * Z ω)) (Set.mem_univ (y * Z ω)) ha.le hb.le hab
    simp only [smul_eq_mul] at this
    have e : (a * x + b * y) * Z ω = a * (x * Z ω) + b * (y * Z ω) := by ring
    rw [e]
    nlinarith [hP ω, this]
  · refine ⟨ω0, mem_univ _, ?_⟩
    have hne : x * Z ω0 ≠ y * Z ω0 := fun h => hxy (mul_right_cancel₀ hω0 h)
    have := strictConvexOn_exp.2 (Set.mem_univ (x * Z ω0)) (Set.mem_univ (y * Z ω0)) hne ha hb hab
    simp only [smul_eq_mul] at this
    have e : (a * x + b * y) * Z ω0 = a * (x * Z ω0) + b * (y * Z ω0) := by ring
    rw [e]
    nlinarith [hP ω0, this]

/-- Midpoint convexity of psi via Cauchy-Schwarz: M((x + y) / 2)^2 <= M(x) M(y). -/
theorem mgf_midpoint_sq_le (hP0 : ∀ ω, 0 ≤ P ω) (x y : ℝ) :
    mgf P Z ((x + y) / 2) ^ 2 ≤ mgf P Z x * mgf P Z y := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Ω)
    (fun ω => Real.sqrt (P ω) * Real.exp (x * Z ω / 2))
    (fun ω => Real.sqrt (P ω) * Real.exp (y * Z ω / 2))
  have e1 : ∀ ω, Real.sqrt (P ω) * Real.exp (x * Z ω / 2) *
      (Real.sqrt (P ω) * Real.exp (y * Z ω / 2)) = P ω * Real.exp ((x + y) / 2 * Z ω) := by
    intro ω
    have hs : Real.sqrt (P ω) * Real.sqrt (P ω) = P ω := Real.mul_self_sqrt (hP0 ω)
    have he : Real.exp (x * Z ω / 2) * Real.exp (y * Z ω / 2) = Real.exp ((x + y) / 2 * Z ω) := by
      rw [← Real.exp_add]; ring_nf
    calc _ = (Real.sqrt (P ω) * Real.sqrt (P ω)) *
          (Real.exp (x * Z ω / 2) * Real.exp (y * Z ω / 2)) := by ring
      _ = _ := by rw [hs, he]
  have e2 : ∀ (t : ℝ) ω, (Real.sqrt (P ω) * Real.exp (t * Z ω / 2)) ^ 2 =
      P ω * Real.exp (t * Z ω) := by
    intro t ω
    rw [mul_pow, Real.sq_sqrt (hP0 ω), ← Real.exp_nat_mul]
    ring_nf
  simp only [e1, e2] at key
  exact key

theorem cgf_midpoint_le (hP : IsPosPMF P) (x y : ℝ) :
    cgf P Z ((x + y) / 2) ≤ (cgf P Z x + cgf P Z y) / 2 := by
  have h := mgf_midpoint_sq_le (Z := Z) (fun ω => (hP.1 ω).le) x y
  have hm := mgf_pos (Z := Z) hP ((x + y) / 2)
  have hx := mgf_pos (Z := Z) hP x
  have hy := mgf_pos (Z := Z) hP y
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul hx.ne' hy.ne'] at hl
  unfold cgf
  push_cast at hl
  linarith

/-- Root structure of a strictly convex function with f(0) = f(a) = 1, a > 0. -/
theorem strictConvex_two_roots {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f) {a : ℝ} (ha : 0 < a)
    (h0 : f 0 = 1) (hfa : f a = 1) :
    (∀ h, 0 < h → h < a → f h < 1) ∧ (∀ h, a < h → 1 < f h) ∧ (∀ h, h < 0 → 1 < f h) := by
  refine ⟨fun h hh hha => ?_, fun h hah => ?_, fun h hh => ?_⟩
  · have ht : 0 < h / a := div_pos hh ha
    have ht1 : 0 < 1 - h / a := by rw [sub_pos, div_lt_one ha]; exact hha
    have := hf.2 (Set.mem_univ 0) (Set.mem_univ a) ha.ne ht1 ht (by ring)
    have e : (1 - h / a) • (0 : ℝ) + (h / a) • a = h := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ ha.ne']
    rw [e, smul_eq_mul, smul_eq_mul, h0, hfa] at this
    linarith
  · have hpos : 0 < h := ha.trans hah
    have ht : 0 < a / h := div_pos ha hpos
    have ht1 : 0 < 1 - a / h := by rw [sub_pos, div_lt_one hpos]; exact hah
    have := hf.2 (Set.mem_univ 0) (Set.mem_univ h) hpos.ne ht1 ht (by ring)
    have e : (1 - a / h) • (0 : ℝ) + (a / h) • h = a := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hpos.ne']
    rw [e, smul_eq_mul, smul_eq_mul, h0, hfa] at this
    nlinarith
  · have hd : 0 < a - h := by linarith
    have ht : 0 < a / (a - h) := div_pos ha hd
    have ht1 : 0 < -h / (a - h) := div_pos (by linarith) hd
    have hsum : a / (a - h) + -h / (a - h) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hd.ne']; ring
    have := hf.2 (Set.mem_univ h) (Set.mem_univ a) (by linarith : h ≠ a) ht ht1 hsum
    have e : (a / (a - h)) • h + (-h / (a - h)) • a = 0 := by
      rw [smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      rw [div_eq_zero_iff]; left; ring
    rw [e, smul_eq_mul, smul_eq_mul, h0, hfa] at this
    nlinarith

theorem strictConvex_root_iff {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f) {a : ℝ} (ha : 0 < a)
    (h0 : f 0 = 1) (hfa : f a = 1) (h : ℝ) : f h = 1 ↔ h = 0 ∨ h = a := by
  obtain ⟨H1, H2, H3⟩ := strictConvex_two_roots hf ha h0 hfa
  constructor
  · intro hh
    rcases lt_trichotomy h 0 with h1 | h1 | h1
    · exact absurd hh (H3 h h1).ne'
    · exact Or.inl h1
    · rcases lt_trichotomy h a with h2 | h2 | h2
      · exact absurd hh (H1 h h1 h2).ne
      · exact Or.inr h2
      · exact absurd hh (H2 h h2).ne'
  · rintro (rfl | rfl)
    · exact h0
    · exact hfa

theorem llr_ne_zero_of_ne {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1) (hne : P0 ≠ P1) :
    ∃ ω, llr P0 P1 ω ≠ 0 := by
  by_contra hall
  simp only [not_exists, ne_eq, not_not] at hall
  apply hne
  funext ω
  have := hall ω
  unfold llr at this
  have h := Real.exp_log (div_pos (h1.1 ω) (h0.1 ω))
  rw [this, Real.exp_zero, eq_comm, div_eq_one_iff_eq (h0.1 ω).ne'] at h
  exact h.symm

/-- Under H_0 (P_0 /= P_1) the roots of M(h) = 1 are exactly h = 0 and h_0 = 1. -/
theorem mgf_llr_null_root_iff {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1)
    (hne : P0 ≠ P1) (h : ℝ) : mgf P0 (llr P0 P1) h = 1 ↔ h = 0 ∨ h = 1 :=
  strictConvex_root_iff (strictConvexOn_mgf h0.1 (llr_ne_zero_of_ne h0 h1 hne)) one_pos
    (mgf_zero h0.2) (mgf_llr_null_one h0 h1) h

/-- Under H_0, M(h) < 1 strictly between the two roots. -/
theorem mgf_llr_null_lt_one {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1)
    (hne : P0 ≠ P1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) : mgf P0 (llr P0 P1) h < 1 :=
  (strictConvex_two_roots (strictConvexOn_mgf h0.1 (llr_ne_zero_of_ne h0 h1 hne)) one_pos
    (mgf_zero h0.2) (mgf_llr_null_one h0 h1)).1 h hh0 hh1

theorem mgf_neg_arg (P Z : Ω → ℝ) (h : ℝ) : mgf P (fun ω => - Z ω) h = mgf P Z (-h) := by
  unfold mgf
  exact sum_congr rfl fun ω _ => by ring_nf

/-- Under H_1 (P_0 /= P_1) the roots of M(h) = 1 are exactly h = 0 and h_0 = -1. -/
theorem mgf_llr_alt_root_iff {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1)
    (hne : P0 ≠ P1) (h : ℝ) : mgf P1 (llr P0 P1) h = 1 ↔ h = 0 ∨ h = -1 := by
  have e : llr P0 P1 = fun ω => - llr P1 P0 ω := by
    funext ω; rw [llr_swap]
  rw [e, mgf_neg_arg, mgf_llr_null_root_iff h1 h0 (Ne.symm hne) (-h)]
  constructor
  · rintro (h' | h')
    · left; linarith
    · right; linarith
  · rintro (h' | h')
    · left; rw [h', neg_zero]
    · right; rw [h', neg_neg]

end MGF

section OC

/-- Wald's OC approximation L(h) = (A^h - 1) / (A^h - B^h), with L(0) = log A / (log A - log B). -/
def ocL (A B h : ℝ) : ℝ :=
  if h = 0 then Real.log A / (Real.log A - Real.log B) else (A ^ h - 1) / (A ^ h - B ^ h)

variable {A B : ℝ}

theorem ocL_zero (A B : ℝ) : ocL A B 0 = Real.log A / (Real.log A - Real.log B) := by
  simp [ocL]

theorem ocL_of_ne {h : ℝ} (hh : h ≠ 0) : ocL A B h = (A ^ h - 1) / (A ^ h - B ^ h) := by
  simp [ocL, hh]

/-- 0 < L(h) < 1 for every h. -/
theorem ocL_pos_lt_one (hA : 1 < A) (hB0 : 0 < B) (hB1 : B < 1) (h : ℝ) :
    0 < ocL A B h ∧ ocL A B h < 1 := by
  rcases lt_trichotomy h 0 with hh | hh | hh
  · rw [ocL_of_ne hh.ne]
    have h1 : A ^ h < 1 := Real.rpow_lt_one_of_one_lt_of_neg hA hh
    have h2 : 1 < B ^ h := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hB0 hB1 hh
    rw [← neg_div_neg_eq]
    constructor
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
  · rw [hh, ocL_zero]
    have ha := Real.log_pos hA
    have hb := Real.log_neg hB0 hB1
    constructor
    · exact div_pos ha (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
  · rw [ocL_of_ne hh.ne']
    have h1 : 1 < A ^ h := Real.one_lt_rpow hA hh
    have h2 : B ^ h < 1 := Real.rpow_lt_one hB0.le hB1 hh
    constructor
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith

/-- Algebraic reflection identity behind L(-h) = B^h L(h). -/
theorem inv_ratio_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    (x⁻¹ - 1) / (x⁻¹ - y⁻¹) = y * (x - 1) / (x - y) := by
  have h1 : x⁻¹ - y⁻¹ ≠ 0 := sub_ne_zero.2 fun e => hxy (inv_injective e)
  have h2 : x - y ≠ 0 := sub_ne_zero.2 hxy
  rw [div_eq_div_iff h1 h2]
  have ha : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  have hb : y * y⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
  linear_combination (1 - y) * ha + (x - 1) * hb

theorem ocL_one (A B : ℝ) : ocL A B 1 = (A - 1) / (A - B) := by
  rw [ocL_of_ne one_ne_zero, Real.rpow_one, Real.rpow_one]

theorem one_sub_ocL_one (hAB : A ≠ B) : 1 - ocL A B 1 = (1 - B) / (A - B) := by
  rw [ocL_one]
  have h : A - B ≠ 0 := sub_ne_zero.2 hAB
  rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
  ring

theorem ocL_neg_one (hA : 0 < A) (hB : 0 < B) (hAB : A ≠ B) :
    ocL A B (-1) = B * (A - 1) / (A - B) := by
  rw [ocL_of_ne (by norm_num), Real.rpow_neg_one, Real.rpow_neg_one]
  exact inv_ratio_identity hA hB hAB

/-- Reflection: L(-h) = B^h L(h). -/
theorem ocL_neg (hA : 1 < A) (hB0 : 0 < B) (hB1 : B < 1) {h : ℝ} (hh : h ≠ 0) :
    ocL A B (-h) = B ^ h * ocL A B h := by
  have hA0 : 0 < A := by linarith
  have hx : 0 < A ^ h := Real.rpow_pos_of_pos hA0 h
  have hy : 0 < B ^ h := Real.rpow_pos_of_pos hB0 h
  have hxy : A ^ h ≠ B ^ h := by
    intro e
    have := (ocL_pos_lt_one hA hB0 hB1 h).1
    rw [ocL_of_ne hh, e, sub_self, div_zero] at this
    exact lt_irrefl 0 this
  rw [ocL_of_ne (neg_ne_zero.2 hh), ocL_of_ne hh, Real.rpow_neg hA0.le, Real.rpow_neg hB0.le,
    inv_ratio_identity hx hy hxy]
  ring

theorem ocL_neg_lt (hA : 1 < A) (hB0 : 0 < B) (hB1 : B < 1) {h : ℝ} (hh : 0 < h) :
    ocL A B (-h) < ocL A B h := by
  rw [ocL_neg hA hB0 hB1 hh.ne']
  have hL := (ocL_pos_lt_one hA hB0 hB1 h).1
  have hb : B ^ h < 1 := Real.rpow_lt_one hB0.le hB1 hh
  nlinarith

/-- Continuity of L at h = 0: (A^h - 1) / (A^h - B^h) -> log A / (log A - log B). -/
theorem tendsto_ocL_zero (hA : 1 < A) (hB0 : 0 < B) (hB1 : B < 1) :
    Tendsto (ocL A B) (𝓝[≠] 0) (𝓝 (ocL A B 0)) := by
  have hA0 : 0 < A := by linarith
  have hla := Real.log_pos hA
  have hlb := Real.log_neg hB0 hB1
  have ha : HasDerivAt (fun t => Real.exp (Real.log A * t)) (Real.log A) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log A)).exp
    simpa using this
  have hb : HasDerivAt (fun t => Real.exp (Real.log B * t)) (Real.log B) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log B)).exp
    simpa using this
  have hga := hasDerivAt_iff_tendsto_slope_zero.1 ha
  have hgb := hasDerivAt_iff_tendsto_slope_zero.1 hb
  have hq := hga.div (hga.sub hgb) (by linarith)
  rw [ocL_zero]
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [ocL_of_ne ht', Real.rpow_def_of_pos hA0, Real.rpow_def_of_pos hB0]
  simp only [Pi.div_apply, smul_eq_mul, zero_add, mul_zero, Real.exp_zero]
  have hu : Real.exp (Real.log A * t) - Real.exp (Real.log B * t) ≠ 0 := by
    intro e
    have := Real.exp_injective (sub_eq_zero.1 e)
    have : (Real.log A - Real.log B) * t = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact ht' h
  have hden : t⁻¹ * (Real.exp (Real.log A * t) - 1) - t⁻¹ * (Real.exp (Real.log B * t) - 1) ≠ 0 := by
    rw [show t⁻¹ * (Real.exp (Real.log A * t) - 1) - t⁻¹ * (Real.exp (Real.log B * t) - 1) =
      t⁻¹ * (Real.exp (Real.log A * t) - Real.exp (Real.log B * t)) by ring]
    exact mul_ne_zero (inv_ne_zero ht') hu
  rw [div_eq_div_iff hden hu]
  ring

variable {α β : ℝ}

/-- At Wald's boundaries, L(1) = 1 - alpha (acceptance probability under H_0). -/
theorem ocL_wald_one (h : WaldErr α β) : ocL (waldA α β) (waldB α β) 1 = 1 - α := by
  rw [ocL_one, div_eq_iff (sub_ne_zero.2 (waldB_lt_waldA h).ne')]
  unfold waldA waldB
  have hα : α * α⁻¹ = 1 := mul_inv_cancel₀ h.pos_α.ne'
  have hc : (1 - α) * (1 - α)⁻¹ = 1 := mul_inv_cancel₀ (by linarith [h.α_lt_one])
  linear_combination (1 - β) * hα + β * hc

/-- At Wald's boundaries, L(-1) = beta (acceptance probability under H_1). -/
theorem ocL_wald_neg_one (h : WaldErr α β) : ocL (waldA α β) (waldB α β) (-1) = β := by
  rw [ocL_neg_one (waldA_pos h) (waldB_pos h) (waldB_lt_waldA h).ne',
    div_eq_iff (sub_ne_zero.2 (waldB_lt_waldA h).ne')]
  unfold waldA waldB
  have hα : α * α⁻¹ = 1 := mul_inv_cancel₀ h.pos_α.ne'
  have hc : (1 - α) * (1 - α)⁻¹ = 1 := mul_inv_cancel₀ (by linarith [h.α_lt_one])
  linear_combination β * (1 - β) * α⁻¹ * hc + β * (1 - β) * (1 - α)⁻¹ * hα

theorem one_sub_ocL_wald_one (h : WaldErr α β) : 1 - ocL (waldA α β) (waldB α β) 1 = α := by
  rw [ocL_wald_one h]; ring

end OC

section ASN

/-- Binary Kullback-Leibler divergence. -/
def bkl (p q : ℝ) : ℝ := p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

theorem bkl_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ bkl p q := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ) < 1 - q) (by linarith : (0:ℝ) < 1 - p))
  have e1 : Real.log (p / q) = - Real.log (q / p) := by rw [← Real.log_inv, inv_div]
  have e2 : Real.log ((1 - p) / (1 - q)) = - Real.log ((1 - q) / (1 - p)) := by
    rw [← Real.log_inv, inv_div]
  have m1 : p * (q / p - 1) = q - p := by rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hp0.ne', mul_one]
  have m2 : (1 - p) * ((1 - q) / (1 - p) - 1) = p - q := by
    rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ (by linarith : (1:ℝ) - p ≠ 0)]; ring
  unfold bkl
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le, mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - p)]

theorem bkl_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hne : p ≠ q) :
    0 < bkl p q := by
  have hne1 : q / p ≠ 1 := by rw [Ne, div_eq_one_iff_eq hp0.ne']; exact fun h => hne h.symm
  have h1 := Real.log_lt_sub_one_of_pos (div_pos hq0 hp0) hne1
  have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ) < 1 - q) (by linarith : (0:ℝ) < 1 - p))
  have e1 : Real.log (p / q) = - Real.log (q / p) := by rw [← Real.log_inv, inv_div]
  have e2 : Real.log ((1 - p) / (1 - q)) = - Real.log ((1 - q) / (1 - p)) := by
    rw [← Real.log_inv, inv_div]
  have m1 : p * (q / p - 1) = q - p := by rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hp0.ne', mul_one]
  have m2 : (1 - p) * ((1 - q) / (1 - p) - 1) = p - q := by
    rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ (by linarith : (1:ℝ) - p ≠ 0)]; ring
  unfold bkl
  rw [e1, e2]
  nlinarith [mul_lt_mul_of_pos_left h1 hp0, mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - p)]

/-- Wald's ASN approximation E[N] = (L log B + (1 - L) log A) / E[Z]. -/
def asn (A B L μ : ℝ) : ℝ := (L * Real.log B + (1 - L) * Real.log A) / μ

/-- Zero-drift ASN E[N] = -(log A log B) / Var(Z). -/
def asnZeroDrift (A B v : ℝ) : ℝ := -(Real.log A * Real.log B) / v

variable {α β : ℝ}

theorem asnZeroDrift_pos (h : WaldErr α β) {v : ℝ} (hv : 0 < v) :
    0 < asnZeroDrift (waldA α β) (waldB α β) v := by
  unfold asnZeroDrift
  have := mul_neg_of_pos_of_neg (log_waldA_pos h) (log_waldB_neg h)
  exact div_pos (by linarith) hv

/-- H_0 numerator: (1 - alpha) log B + alpha log A = -KL(Ber(1 - alpha) || Ber(beta)). -/
theorem wald_null_numerator (α β : ℝ) :
    (1 - α) * Real.log (waldB α β) + α * Real.log (waldA α β) = - bkl (1 - α) β := by
  have e1 : Real.log (β / (1 - α)) = - Real.log ((1 - α) / β) := by rw [← Real.log_inv, inv_div]
  have e2 : Real.log ((1 - β) / α) = - Real.log (α / (1 - β)) := by rw [← Real.log_inv, inv_div]
  unfold bkl waldA waldB
  rw [e1, e2, show (1:ℝ) - (1 - α) = α by ring]
  ring

/-- H_1 numerator: (1 - beta) log A + beta log B = KL(Ber(1 - beta) || Ber(alpha)). -/
theorem wald_alt_numerator (α β : ℝ) :
    (1 - β) * Real.log (waldA α β) + β * Real.log (waldB α β) = bkl (1 - β) α := by
  unfold bkl waldA waldB
  rw [show (1:ℝ) - (1 - β) = β by ring]

theorem wald_null_numerator_neg (h : WaldErr α β) :
    (1 - α) * Real.log (waldB α β) + α * Real.log (waldA α β) < 0 := by
  rw [wald_null_numerator]
  have := bkl_pos (p := 1 - α) (q := β) (by linarith [h.α_lt_one]) (by linarith [h.pos_α])
    h.pos_β h.β_lt_one (by intro e; linarith [h.sum_lt])
  linarith

theorem wald_alt_numerator_pos (h : WaldErr α β) :
    0 < (1 - β) * Real.log (waldA α β) + β * Real.log (waldB α β) := by
  rw [wald_alt_numerator]
  exact bkl_pos (by linarith [h.β_lt_one]) (by linarith [h.pos_β]) h.pos_α h.α_lt_one
    (by intro e; linarith [h.sum_lt])

/-- Exact ASN under H_0: E_0[N] = (alpha log A + (1 - alpha) log B) / (-KL(P_0 || P_1)). -/
theorem asn_null_eq (α β K0 : ℝ) :
    asn (waldA α β) (waldB α β) (1 - α) (-K0) =
      (α * Real.log (waldA α β) + (1 - α) * Real.log (waldB α β)) / (-K0) := by
  unfold asn
  rw [show (1:ℝ) - (1 - α) = α by ring]
  ring

theorem asn_null_eq_bkl (α β K0 : ℝ) :
    asn (waldA α β) (waldB α β) (1 - α) (-K0) = bkl (1 - α) β / K0 := by
  unfold asn
  rw [show (1:ℝ) - (1 - α) = α by ring, wald_null_numerator, neg_div_neg_eq]

theorem asn_null_pos (h : WaldErr α β) {K0 : ℝ} (hK : 0 < K0) :
    0 < asn (waldA α β) (waldB α β) (1 - α) (-K0) := by
  rw [asn_null_eq_bkl]
  exact div_pos (bkl_pos (by linarith [h.α_lt_one]) (by linarith [h.pos_α]) h.pos_β h.β_lt_one
    (by intro e; linarith [h.sum_lt])) hK

/-- Exact ASN under H_1: E_1[N] = ((1 - beta) log A + beta log B) / KL(P_1 || P_0). -/
theorem asn_alt_eq (α β K1 : ℝ) :
    asn (waldA α β) (waldB α β) β K1 =
      ((1 - β) * Real.log (waldA α β) + β * Real.log (waldB α β)) / K1 := by
  unfold asn
  ring

theorem asn_alt_eq_bkl (α β K1 : ℝ) :
    asn (waldA α β) (waldB α β) β K1 = bkl (1 - β) α / K1 := by
  rw [asn_alt_eq, wald_alt_numerator]

theorem asn_alt_pos (h : WaldErr α β) {K1 : ℝ} (hK : 0 < K1) :
    0 < asn (waldA α β) (waldB α β) β K1 := by
  rw [asn_alt_eq]
  exact div_pos (wald_alt_numerator_pos h) hK

/-- Boundary-ratio bound: E_1[N] <= log A / KL(P_1 || P_0). -/
theorem asn_alt_le (h : WaldErr α β) {K1 : ℝ} (hK : 0 < K1) :
    asn (waldA α β) (waldB α β) β K1 ≤ Real.log (waldA α β) / K1 := by
  rw [asn_alt_eq]
  apply div_le_div_of_nonneg_right _ hK.le
  have hb := log_waldB_neg h
  have ha := log_waldA_pos h
  nlinarith [h.pos_β]

/-- Boundary-ratio bound: E_0[N] <= -log B / KL(P_0 || P_1). -/
theorem asn_null_le (h : WaldErr α β) {K0 : ℝ} (hK : 0 < K0) :
    asn (waldA α β) (waldB α β) (1 - α) (-K0) ≤ - Real.log (waldB α β) / K0 := by
  unfold asn
  rw [show (1:ℝ) - (1 - α) = α by ring, div_neg, neg_div]
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ hK.le
  have hb := log_waldB_neg h
  have ha := log_waldA_pos h
  nlinarith [h.pos_α]

end ASN

/-! ## Section 4: parametric SPRTs with linear continuation boundaries -/

section Bernoulli

/-- Bernoulli pair 0 < p_0 < p_1 < 1. -/
structure BernPair (p0 p1 : ℝ) : Prop where
  pos : 0 < p0
  lt : p0 < p1
  lt_one : p1 < 1

/-- G = log ((1 - p_0) / (1 - p_1)). -/
def bernG (p0 p1 : ℝ) : ℝ := Real.log ((1 - p0) / (1 - p1))

/-- D = log (p_1 (1 - p_0) / (p_0 (1 - p_1))). -/
def bernD (p0 p1 : ℝ) : ℝ := Real.log (p1 * (1 - p0) / (p0 * (1 - p1)))

/-- Common slope s = G / D of the acceptance and rejection lines. -/
def bernSlope (p0 p1 : ℝ) : ℝ := bernG p0 p1 / bernD p0 p1

/-- Acceptance intercept h_0 = log B / D. -/
def bernLo (p0 p1 B : ℝ) : ℝ := Real.log B / bernD p0 p1

/-- Rejection intercept h_1 = log A / D. -/
def bernHi (p0 p1 A : ℝ) : ℝ := Real.log A / bernD p0 p1

/-- S_n after k successes in n Bernoulli trials. -/
def bernLLR (p0 p1 n k : ℝ) : ℝ := k * Real.log (p1 / p0) + (n - k) * Real.log ((1 - p1) / (1 - p0))

/-- Bernoulli mass function on Bool. -/
def bernPmf (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

variable {p0 p1 : ℝ}

theorem bernD_eq (h : BernPair p0 p1) : bernD p0 p1 = Real.log (p1 / p0) + bernG p0 p1 := by
  unfold bernD bernG
  rw [mul_div_mul_comm, Real.log_mul (div_pos (by linarith [h.lt, h.pos]) h.pos).ne'
    (div_pos (by linarith [h.lt, h.lt_one]) (by linarith [h.lt_one])).ne']

theorem bernG_pos (h : BernPair p0 p1) : 0 < bernG p0 p1 :=
  Real.log_pos ((one_lt_div (by linarith [h.lt_one])).2 (by linarith [h.lt]))

theorem bern_log_ratio_pos (h : BernPair p0 p1) : 0 < Real.log (p1 / p0) :=
  Real.log_pos ((one_lt_div h.pos).2 h.lt)

theorem bernD_pos (h : BernPair p0 p1) : 0 < bernD p0 p1 := by
  rw [bernD_eq h]
  linarith [bernG_pos h, bern_log_ratio_pos h]

theorem bernLLR_eq (h : BernPair p0 p1) (n k : ℝ) :
    bernLLR p0 p1 n k = k * bernD p0 p1 - n * bernG p0 p1 := by
  rw [bernD_eq h]
  unfold bernLLR bernG
  have : Real.log ((1 - p1) / (1 - p0)) = - Real.log ((1 - p0) / (1 - p1)) := by
    rw [← Real.log_inv, inv_div]
  rw [this]
  ring

/-- The per-trial LLR of Bernoulli mass functions. -/
theorem llr_bernPmf (b : Bool) :
    llr (bernPmf p0) (bernPmf p1) b =
      if b then Real.log (p1 / p0) else Real.log ((1 - p1) / (1 - p0)) := by
  cases b <;> simp [llr, bernPmf]

/-- KL of Bernoulli mass functions is the binary KL. -/
theorem kl_bernPmf : kl (bernPmf p1) (bernPmf p0) = bkl p1 p0 := by
  simp [kl, bernPmf, bkl]

/-- Summing per-trial LLRs over 0/1 data gives S_n = bernLLR n (sum x). -/
theorem bern_sum_llr (x : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (x i * Real.log (p1 / p0) + (1 - x i) * Real.log ((1 - p1) / (1 - p0))) =
      bernLLR p0 p1 n (∑ i ∈ range n, x i) := by
  unfold bernLLR
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, mul_one]

/-- The slope lies strictly above p_0 (equivalent to KL(p_0 || p_1) > 0). -/
theorem bernSlope_gt (h : BernPair p0 p1) : p0 < bernSlope p0 p1 := by
  unfold bernSlope
  rw [lt_div_iff₀ (bernD_pos h), bernD_eq h]
  have hk := bkl_pos h.pos (by linarith [h.lt, h.lt_one]) (by linarith [h.pos, h.lt])
    h.lt_one h.lt.ne
  unfold bkl at hk
  have e1 : Real.log (p0 / p1) = - Real.log (p1 / p0) := by rw [← Real.log_inv, inv_div]
  rw [e1] at hk
  unfold bernG
  linarith

/-- The slope lies strictly below p_1 (equivalent to KL(p_1 || p_0) > 0). -/
theorem bernSlope_lt (h : BernPair p0 p1) : bernSlope p0 p1 < p1 := by
  unfold bernSlope
  rw [div_lt_iff₀ (bernD_pos h), bernD_eq h]
  have hk := bkl_pos (p := p1) (q := p0) (by linarith [h.pos, h.lt]) h.lt_one h.pos
    (by linarith [h.lt, h.lt_one]) h.lt.ne'
  unfold bkl at hk
  have e2 : Real.log ((1 - p1) / (1 - p0)) = - Real.log ((1 - p0) / (1 - p1)) := by
    rw [← Real.log_inv, inv_div]
  rw [e2] at hk
  unfold bernG
  linarith

theorem bernLo_neg (h : BernPair p0 p1) {B : ℝ} (hB0 : 0 < B) (hB1 : B < 1) : bernLo p0 p1 B < 0 :=
  div_neg_of_neg_of_pos (Real.log_neg hB0 hB1) (bernD_pos h)

theorem bernHi_pos (h : BernPair p0 p1) {A : ℝ} (hA : 1 < A) : 0 < bernHi p0 p1 A :=
  div_pos (Real.log_pos hA) (bernD_pos h)

theorem bern_width (h : BernPair p0 p1) {A B : ℝ} (hA : 1 < A) (hB0 : 0 < B) (hB1 : B < 1) :
    0 < bernHi p0 p1 A - bernLo p0 p1 B := by
  linarith [bernLo_neg h hB0 hB1, bernHi_pos h hA]

/-- Continuation region: log B < S_n < log A iff h_0 + s n < k < h_1 + s n. -/
theorem bern_continue_iff (h : BernPair p0 p1) (A B n k : ℝ) :
    (Real.log B < bernLLR p0 p1 n k ∧ bernLLR p0 p1 n k < Real.log A) ↔
      (bernLo p0 p1 B + bernSlope p0 p1 * n < k ∧ k < bernHi p0 p1 A + bernSlope p0 p1 * n) := by
  have hD := bernD_pos h
  have e1 : bernLo p0 p1 B + bernSlope p0 p1 * n = (Real.log B + n * bernG p0 p1) / bernD p0 p1 := by
    unfold bernLo bernSlope; ring
  have e2 : bernHi p0 p1 A + bernSlope p0 p1 * n = (Real.log A + n * bernG p0 p1) / bernD p0 p1 := by
    unfold bernHi bernSlope; ring
  rw [bernLLR_eq h, e1, e2, div_lt_iff₀ hD, lt_div_iff₀ hD]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- Rejection: S_n >= log A iff k >= h_1 + s n. -/
theorem bern_reject_iff (h : BernPair p0 p1) (A n k : ℝ) :
    Real.log A ≤ bernLLR p0 p1 n k ↔ bernHi p0 p1 A + bernSlope p0 p1 * n ≤ k := by
  have hD := bernD_pos h
  have e2 : bernHi p0 p1 A + bernSlope p0 p1 * n = (Real.log A + n * bernG p0 p1) / bernD p0 p1 := by
    unfold bernHi bernSlope; ring
  rw [bernLLR_eq h, e2, div_le_iff₀ hD]
  constructor <;> intro h1 <;> linarith

/-- Acceptance: S_n <= log B iff k <= h_0 + s n. -/
theorem bern_accept_iff (h : BernPair p0 p1) (B n k : ℝ) :
    bernLLR p0 p1 n k ≤ Real.log B ↔ k ≤ bernLo p0 p1 B + bernSlope p0 p1 * n := by
  have hD := bernD_pos h
  have e1 : bernLo p0 p1 B + bernSlope p0 p1 * n = (Real.log B + n * bernG p0 p1) / bernD p0 p1 := by
    unfold bernLo bernSlope; ring
  rw [bernLLR_eq h, e1, le_div_iff₀ hD]
  constructor <;> intro h1 <;> linarith

/-- Expected Bernoulli LLR per trial under success probability p. -/
theorem bern_expected_llr (h : BernPair p0 p1) (p : ℝ) :
    p * Real.log (p1 / p0) + (1 - p) * Real.log ((1 - p1) / (1 - p0)) =
      bernD p0 p1 * (p - bernSlope p0 p1) := by
  have := bernLLR_eq h 1 p
  unfold bernLLR at this
  unfold bernSlope
  rw [mul_sub, mul_div_cancel₀ _ (bernD_pos h).ne']
  linarith

/-- The drift vanishes exactly at p = s, is negative below and positive above. -/
theorem bern_drift_sign (h : BernPair p0 p1) (p : ℝ) :
    (0 < p * Real.log (p1 / p0) + (1 - p) * Real.log ((1 - p1) / (1 - p0)) ↔ bernSlope p0 p1 < p) := by
  rw [bern_expected_llr h]
  constructor
  · intro hp; by_contra hc; push Not at hc
    nlinarith [bernD_pos h]
  · intro hp; exact mul_pos (bernD_pos h) (by linarith)

end Bernoulli

section Gaussian

/-- Gaussian per-observation LLR ((x - mu_0)^2 - (x - mu_1)^2) / (2 sigma^2). -/
def gaussLLR (μ0 μ1 σ x : ℝ) : ℝ := ((x - μ0) ^ 2 - (x - μ1) ^ 2) / (2 * σ ^ 2)

/-- Gaussian LLR walk after n observations with total T. -/
def gaussWalk (μ0 μ1 σ n T : ℝ) : ℝ := (μ1 - μ0) / σ ^ 2 * (T - n * ((μ0 + μ1) / 2))

/-- Gaussian root h(mu) = (mu_0 + mu_1 - 2 mu) / (mu_1 - mu_0). -/
def gaussRoot (μ0 μ1 μ : ℝ) : ℝ := (μ0 + μ1 - 2 * μ) / (μ1 - μ0)

/-- Gaussian KL (mu_1 - mu_0)^2 / (2 sigma^2). -/
def gaussKL (μ0 μ1 σ : ℝ) : ℝ := (μ1 - μ0) ^ 2 / (2 * σ ^ 2)

variable {μ0 μ1 σ : ℝ}

theorem gaussLLR_affine (x : ℝ) :
    gaussLLR μ0 μ1 σ x = (μ1 - μ0) / σ ^ 2 * (x - (μ0 + μ1) / 2) := by
  unfold gaussLLR
  ring

/-- The Gaussian density ratio: normalising constants cancel. -/
theorem log_gaussianPDF_ratio (v : NNReal) (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal μ1 v x / gaussianPDFReal μ0 v x) =
      ((x - μ0) ^ 2 - (x - μ1) ^ 2) / (2 * v) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hs : (Real.sqrt (2 * Real.pi * v))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  unfold gaussianPDFReal
  rw [mul_div_mul_left _ _ hs, ← Real.exp_sub, Real.log_exp]
  ring

theorem sum_gaussLLR (x : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, gaussLLR μ0 μ1 σ (x i) = gaussWalk μ0 μ1 σ n (∑ i ∈ range n, x i) := by
  simp_rw [gaussLLR_affine]
  unfold gaussWalk
  rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]

/-- Continuation region in terms of the running total: slope (mu_0 + mu_1) / 2,
intercepts (sigma^2 / (mu_1 - mu_0)) log B and (sigma^2 / (mu_1 - mu_0)) log A. -/
theorem gauss_continue_iff (hσ : 0 < σ) (hμ : μ0 < μ1) (n T a b : ℝ) :
    (b < gaussWalk μ0 μ1 σ n T ∧ gaussWalk μ0 μ1 σ n T < a) ↔
      (n * ((μ0 + μ1) / 2) + σ ^ 2 / (μ1 - μ0) * b < T ∧
        T < n * ((μ0 + μ1) / 2) + σ ^ 2 / (μ1 - μ0) * a) := by
  have hc : 0 < (μ1 - μ0) / σ ^ 2 := div_pos (by linarith) (by positivity)
  have e : ∀ y, σ ^ 2 / (μ1 - μ0) * y = y / ((μ1 - μ0) / σ ^ 2) := fun y => by
    rw [div_div_eq_mul_div]; ring
  unfold gaussWalk
  rw [e, e]
  constructor
  · rintro ⟨h1, h2⟩
    have k1 : b / ((μ1 - μ0) / σ ^ 2) < T - n * ((μ0 + μ1) / 2) := by
      rw [div_lt_iff₀ hc]; linarith
    have k2 : T - n * ((μ0 + μ1) / 2) < a / ((μ1 - μ0) / σ ^ 2) := by
      rw [lt_div_iff₀ hc]; linarith
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have k1 : b / ((μ1 - μ0) / σ ^ 2) < T - n * ((μ0 + μ1) / 2) := by linarith
    have k2 : T - n * ((μ0 + μ1) / 2) < a / ((μ1 - μ0) / σ ^ 2) := by linarith
    rw [div_lt_iff₀ hc] at k1
    rw [lt_div_iff₀ hc] at k2
    constructor <;> linarith

/-- Expected Gaussian LLR under N(mu, v), by Gaussian integration. -/
theorem gauss_expected_llr (μ : ℝ) (v : NNReal) :
    ∫ x, gaussLLR μ0 μ1 σ x ∂(gaussianReal μ v) = (μ1 - μ0) / σ ^ 2 * (μ - (μ0 + μ1) / 2) := by
  simp_rw [gaussLLR_affine]
  have hi : Integrable (fun x : ℝ => x) (gaussianReal μ v) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  rw [integral_const_mul, integral_sub hi (integrable_const _), integral_id_gaussianReal]
  simp

/-- KL(N(mu_1) || N(mu_0)) = (mu_1 - mu_0)^2 / (2 sigma^2) = E_1[Z]. -/
theorem gauss_kl_alt (v : NNReal) :
    ∫ x, gaussLLR μ0 μ1 σ x ∂(gaussianReal μ1 v) = gaussKL μ0 μ1 σ := by
  rw [gauss_expected_llr, gaussKL]
  ring

/-- E_0[Z] = -(mu_1 - mu_0)^2 / (2 sigma^2). -/
theorem gauss_kl_null (v : NNReal) :
    ∫ x, gaussLLR μ0 μ1 σ x ∂(gaussianReal μ0 v) = - gaussKL μ0 μ1 σ := by
  rw [gauss_expected_llr, gaussKL]
  ring

theorem gaussKL_pos (hσ : σ ≠ 0) (hμ : μ0 ≠ μ1) : 0 < gaussKL μ0 μ1 σ := by
  unfold gaussKL
  have : 0 < (μ1 - μ0) ^ 2 := by
    have : μ1 - μ0 ≠ 0 := sub_ne_zero.2 (Ne.symm hμ)
    positivity
  positivity

/-- Wald's root equation for Gaussian increments Z ~ N(m_Z, s_Z^2): h m_Z + h^2 s_Z^2 / 2 = 0
at h = h(mu). -/
theorem gauss_root_identity (hμ : μ0 ≠ μ1) (μ : ℝ) :
    gaussRoot μ0 μ1 μ * ((μ1 - μ0) / σ ^ 2 * (μ - (μ0 + μ1) / 2)) +
      gaussRoot μ0 μ1 μ ^ 2 * ((μ1 - μ0) ^ 2 / σ ^ 2) / 2 = 0 := by
  unfold gaussRoot
  have hd : (μ1 - μ0) * (μ1 - μ0)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm hμ))
  linear_combination ((μ0 + μ1 - 2 * μ) * (μ - (μ0 + μ1) / 2) +
    (μ0 + μ1 - 2 * μ) ^ 2 * ((μ1 - μ0) * (μ1 - μ0)⁻¹ + 1) / 2) / σ ^ 2 * hd

theorem gaussRoot_null (hμ : μ0 ≠ μ1) : gaussRoot μ0 μ1 μ0 = 1 := by
  unfold gaussRoot
  rw [show μ0 + μ1 - 2 * μ0 = μ1 - μ0 by ring, div_self (sub_ne_zero.2 (Ne.symm hμ))]

theorem gaussRoot_alt (hμ : μ0 ≠ μ1) : gaussRoot μ0 μ1 μ1 = -1 := by
  unfold gaussRoot
  rw [show μ0 + μ1 - 2 * μ1 = -(μ1 - μ0) by ring, neg_div, div_self (sub_ne_zero.2 (Ne.symm hμ))]

theorem gaussRoot_mid : gaussRoot μ0 μ1 ((μ0 + μ1) / 2) = 0 := by
  unfold gaussRoot
  rw [show μ0 + μ1 - 2 * ((μ0 + μ1) / 2) = 0 by ring, zero_div]

/-- Gaussian ASN under H_1 with Wald boundaries. -/
theorem gauss_asn_alt {α β : ℝ} (hσ : σ ≠ 0) (hμ : μ0 ≠ μ1) :
    asn (waldA α β) (waldB α β) β (gaussKL μ0 μ1 σ) =
      2 * σ ^ 2 * bkl (1 - β) α / (μ1 - μ0) ^ 2 := by
  rw [asn_alt_eq_bkl, gaussKL]
  have : (μ1 - μ0) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hμ))
  field_simp

theorem gauss_asn_null {α β : ℝ} (hσ : σ ≠ 0) (hμ : μ0 ≠ μ1) :
    asn (waldA α β) (waldB α β) (1 - α) (- gaussKL μ0 μ1 σ) =
      2 * σ ^ 2 * bkl (1 - α) β / (μ1 - μ0) ^ 2 := by
  rw [asn_null_eq_bkl, gaussKL]
  have : (μ1 - μ0) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hμ))
  field_simp

end Gaussian

section Poisson

/-- Poisson per-observation LLR x log (lambda_1 / lambda_0) - (lambda_1 - lambda_0). -/
def poisLLR (l0 l1 x : ℝ) : ℝ := x * Real.log (l1 / l0) - (l1 - l0)

/-- Logarithmic-mean slope (lambda_1 - lambda_0) / log (lambda_1 / lambda_0). -/
def poisSlope (l0 l1 : ℝ) : ℝ := (l1 - l0) / Real.log (l1 / l0)

/-- KL(Poi(lambda_1) || Poi(lambda_0)). -/
def poisKL (l0 l1 : ℝ) : ℝ := l1 * Real.log (l1 / l0) - (l1 - l0)

variable {l0 l1 : ℝ}

/-- The Poisson mass-function ratio. -/
theorem log_poisson_ratio (h0 : 0 < l0) (h1 : 0 < l1) (k : ℕ) :
    Real.log ((Real.exp (-l1) * l1 ^ k / k.factorial) / (Real.exp (-l0) * l0 ^ k / k.factorial)) =
      poisLLR l0 l1 k := by
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have p1 : Real.exp (-l1) * l1 ^ k ≠ 0 := by positivity
  have p0 : Real.exp (-l0) * l0 ^ k ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ hf, Real.log_div p1 p0,
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow, poisLLR, Real.log_div h1.ne' h0.ne']
  ring

theorem poisKL_eq_expected (l0 l1 : ℝ) : poisLLR l0 l1 l1 = poisKL l0 l1 := rfl

/-- The logarithmic mean lies strictly above lambda_0. -/
theorem poisSlope_gt (h0 : 0 < l0) (h01 : l0 < l1) : l0 < poisSlope l0 l1 := by
  have hr : 0 < Real.log (l1 / l0) := Real.log_pos ((one_lt_div h0).2 h01)
  have hl := Real.log_lt_sub_one_of_pos (div_pos (by linarith) h0)
    (ne_of_gt ((one_lt_div h0).2 h01))
  have m : l0 * (l1 / l0 - 1) = l1 - l0 := by
    rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ h0.ne', mul_one]
  rw [poisSlope, lt_div_iff₀ hr]
  nlinarith [mul_lt_mul_of_pos_left hl h0]

/-- The logarithmic mean lies strictly below lambda_1. -/
theorem poisSlope_lt (h0 : 0 < l0) (h01 : l0 < l1) : poisSlope l0 l1 < l1 := by
  have h1 : 0 < l1 := by linarith
  have hr : 0 < Real.log (l1 / l0) := Real.log_pos ((one_lt_div h0).2 h01)
  have hne : l0 / l1 ≠ 1 := by rw [Ne, div_eq_one_iff_eq h1.ne']; exact h01.ne
  have hl := Real.log_lt_sub_one_of_pos (div_pos h0 h1) hne
  have e : Real.log (l1 / l0) = - Real.log (l0 / l1) := by rw [← Real.log_inv, inv_div]
  have m : l1 * (l0 / l1 - 1) = l0 - l1 := by
    rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ h1.ne', mul_one]
  rw [poisSlope, div_lt_iff₀ hr, e]
  nlinarith [mul_lt_mul_of_pos_left hl h1]

theorem poisKL_pos (h0 : 0 < l0) (h01 : l0 < l1) : 0 < poisKL l0 l1 := by
  have hr : 0 < Real.log (l1 / l0) := Real.log_pos ((one_lt_div h0).2 h01)
  have := poisSlope_lt h0 h01
  rw [poisSlope, div_lt_iff₀ hr] at this
  unfold poisKL
  linarith

/-- Null drift: E_0[Z] = -KL(Poi(lambda_0) || Poi(lambda_1)) < 0. -/
theorem pois_null_drift_neg (h0 : 0 < l0) (h01 : l0 < l1) : poisLLR l0 l1 l0 < 0 := by
  have hr : 0 < Real.log (l1 / l0) := Real.log_pos ((one_lt_div h0).2 h01)
  have := poisSlope_gt h0 h01
  rw [poisSlope, lt_div_iff₀ hr] at this
  unfold poisLLR
  linarith

/-- Poisson continuation region in the running total T. -/
theorem pois_continue_iff (h0 : 0 < l0) (h01 : l0 < l1) (n T a b : ℝ) :
    (b < T * Real.log (l1 / l0) - n * (l1 - l0) ∧ T * Real.log (l1 / l0) - n * (l1 - l0) < a) ↔
      (poisSlope l0 l1 * n + b / Real.log (l1 / l0) < T ∧
        T < poisSlope l0 l1 * n + a / Real.log (l1 / l0)) := by
  have hr : 0 < Real.log (l1 / l0) := Real.log_pos ((one_lt_div h0).2 h01)
  have e1 : poisSlope l0 l1 * n + b / Real.log (l1 / l0) = (b + n * (l1 - l0)) / Real.log (l1 / l0) := by
    unfold poisSlope; ring
  have e2 : poisSlope l0 l1 * n + a / Real.log (l1 / l0) = (a + n * (l1 - l0)) / Real.log (l1 / l0) := by
    unfold poisSlope; ring
  rw [e1, e2, div_lt_iff₀ hr, lt_div_iff₀ hr]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

end Poisson

section Exponential

/-- Exponential life-test LLR log (lambda_1 / lambda_0) - (lambda_1 - lambda_0) t. -/
def expLLR (l0 l1 t : ℝ) : ℝ := Real.log (l1 / l0) - (l1 - l0) * t

/-- Slope log (lambda_1 / lambda_0) / (lambda_1 - lambda_0) in total time on test. -/
def expSlope (l0 l1 : ℝ) : ℝ := Real.log (l1 / l0) / (l1 - l0)

/-- KL(Exp(lambda_1) || Exp(lambda_0)) = log (lambda_1 / lambda_0) + lambda_0 / lambda_1 - 1. -/
def expKL (l0 l1 : ℝ) : ℝ := Real.log (l1 / l0) + l0 / l1 - 1

variable {l0 l1 : ℝ}

theorem log_exp_density_ratio (h0 : 0 < l0) (h1 : 0 < l1) (t : ℝ) :
    Real.log ((l1 * Real.exp (-(l1 * t))) / (l0 * Real.exp (-(l0 * t)))) = expLLR l0 l1 t := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul h1.ne' (Real.exp_pos _).ne',
    Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, expLLR,
    Real.log_div h1.ne' h0.ne']
  ring

/-- KL is the expected LLR at the mean lifetime 1 / lambda_1. -/
theorem expKL_eq_expected (h1 : 0 < l1) : expLLR l0 l1 (1 / l1) = expKL l0 l1 := by
  unfold expLLR expKL
  field_simp
  ring

theorem expSlope_gt (h0 : 0 < l0) (h01 : l0 < l1) : 1 / l1 < expSlope l0 l1 := by
  have h1 : 0 < l1 := by linarith
  have hne : l0 / l1 ≠ 1 := by rw [Ne, div_eq_one_iff_eq h1.ne']; exact h01.ne
  have hl := Real.log_lt_sub_one_of_pos (div_pos h0 h1) hne
  have e : Real.log (l1 / l0) = - Real.log (l0 / l1) := by rw [← Real.log_inv, inv_div]
  rw [expSlope, div_lt_div_iff₀ h1 (by linarith), e, one_mul]
  have m : l1 * (l0 / l1 - 1) = l0 - l1 := by
    rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ h1.ne', mul_one]
  nlinarith [mul_lt_mul_of_pos_left hl h1]

theorem expSlope_lt (h0 : 0 < l0) (h01 : l0 < l1) : expSlope l0 l1 < 1 / l0 := by
  have hl := Real.log_lt_sub_one_of_pos (div_pos (by linarith) h0) (ne_of_gt ((one_lt_div h0).2 h01))
  rw [expSlope, div_lt_div_iff₀ (by linarith) h0, one_mul]
  have m : l0 * (l1 / l0 - 1) = l1 - l0 := by
    rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ h0.ne', mul_one]
  nlinarith [mul_lt_mul_of_pos_left hl h0]

theorem expKL_pos (h0 : 0 < l0) (h01 : l0 < l1) : 0 < expKL l0 l1 := by
  have h1 : 0 < l1 := by linarith
  have := expSlope_gt h0 h01
  rw [expSlope, div_lt_div_iff₀ h1 (by linarith), one_mul] at this
  unfold expKL
  have e : l0 / l1 = 1 - (l1 - l0) / l1 := by field_simp; ring
  rw [e]
  have : (l1 - l0) / l1 < Real.log (l1 / l0) := by rw [div_lt_iff₀ h1]; linarith
  linarith

/-- Continuation region in total time on test T. -/
theorem exp_continue_iff (h01 : l0 < l1) (n T a b : ℝ) :
    (b < n * Real.log (l1 / l0) - (l1 - l0) * T ∧ n * Real.log (l1 / l0) - (l1 - l0) * T < a) ↔
      ((n * Real.log (l1 / l0) - a) / (l1 - l0) < T ∧ T < (n * Real.log (l1 / l0) - b) / (l1 - l0)) := by
  have hd : 0 < l1 - l0 := by linarith
  rw [div_lt_iff₀ hd, lt_div_iff₀ hd]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

theorem exp_sum_llr (t : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, expLLR l0 l1 (t i) = n * Real.log (l1 / l0) - (l1 - l0) * ∑ i ∈ range n, t i := by
  unfold expLLR
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]

end Exponential

/-! ## Section 5: anytime-valid inference -/

section EValues

variable {Ω : Type*} [Fintype Ω]

/-- An e-value for a null mass function P: nonnegative with E_P[E] <= 1. -/
def IsEVal (P E : Ω → ℝ) : Prop := (∀ ω, 0 ≤ E ω) ∧ ∑ ω, P ω * E ω ≤ 1

variable {P : Ω → ℝ}

/-- Markov / Ville at a single time: P(E >= 1 / a) <= a. -/
theorem evalue_markov (hP : ∀ ω, 0 ≤ P ω) {E : Ω → ℝ} (hE : IsEVal P E) {a : ℝ} (ha : 0 < a) :
    ∑ ω ∈ univ.filter (fun ω => 1 / a ≤ E ω), P ω ≤ a := by
  calc ∑ ω ∈ univ.filter (fun ω => 1 / a ≤ E ω), P ω
      ≤ ∑ ω ∈ univ.filter (fun ω => 1 / a ≤ E ω), a * (P ω * E ω) := by
        refine sum_le_sum fun ω hω => ?_
        have h1 := (mem_filter.1 hω).2
        have h2 : 1 ≤ a * E ω := by
          have := mul_le_mul_of_nonneg_left h1 ha.le
          rwa [mul_one_div_cancel ha.ne'] at this
        nlinarith [hP ω]
    _ ≤ ∑ ω, a * (P ω * E ω) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun ω _ _ => mul_nonneg ha.le (mul_nonneg (hP ω) (hE.1 ω)))
    _ = a * ∑ ω, P ω * E ω := by rw [mul_sum]
    _ ≤ a * 1 := mul_le_mul_of_nonneg_left hE.2 ha.le
    _ = a := mul_one a

/-- Convex combinations of e-values are e-values. -/
theorem IsEVal.convex {E1 E2 : Ω → ℝ} (h1 : IsEVal P E1) (h2 : IsEVal P E2) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : IsEVal P (fun ω => t * E1 ω + (1 - t) * E2 ω) := by
  refine ⟨fun ω => by nlinarith [h1.1 ω, h2.1 ω], ?_⟩
  have e : ∑ ω, P ω * (t * E1 ω + (1 - t) * E2 ω) =
      t * ∑ ω, P ω * E1 ω + (1 - t) * ∑ ω, P ω * E2 ω := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun ω _ => by ring
  rw [e]
  nlinarith [h1.2, h2.2]

/-- Finite mixtures of e-values are e-values. -/
theorem IsEVal.mixture {ι : Type*} [Fintype ι] {E : ι → Ω → ℝ} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hE : ∀ i, IsEVal P (E i)) : IsEVal P (fun ω => ∑ i, w i * E i ω) := by
  refine ⟨fun ω => sum_nonneg fun i _ => mul_nonneg (hw i) ((hE i).1 ω), ?_⟩
  calc ∑ ω, P ω * ∑ i, w i * E i ω = ∑ i, w i * ∑ ω, P ω * E i ω := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ i, w i * 1 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hE i).2 (hw i)
    _ = 1 := by simp [hw1]

/-- Sequential products: an e-value times a conditionally valid e-value is an e-value. -/
theorem IsEVal.seq_prod {Ω1 Ω2 : Type*} [Fintype Ω1] [Fintype Ω2] {p : Ω1 → ℝ} {q : Ω1 → Ω2 → ℝ}
    {E1 : Ω1 → ℝ} {E2 : Ω1 → Ω2 → ℝ} (hp : ∀ a, 0 ≤ p a) (hE1 : IsEVal p E1)
    (hE2 : ∀ a, IsEVal (q a) (E2 a)) :
    IsEVal (fun ab : Ω1 × Ω2 => p ab.1 * q ab.1 ab.2) (fun ab => E1 ab.1 * E2 ab.1 ab.2) := by
  refine ⟨fun ab => mul_nonneg (hE1.1 _) ((hE2 _).1 _), ?_⟩
  simp only [Fintype.sum_prod_type]
  calc ∑ a, ∑ b, p a * q a b * (E1 a * E2 a b) = ∑ a, p a * E1 a * ∑ b, q a b * E2 a b := by
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by ring
    _ ≤ ∑ a, p a * E1 a * 1 :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hE2 a).2 (mul_nonneg (hp a) (hE1.1 a))
    _ ≤ 1 := by simpa using hE1.2

/-- Products of independent e-values are e-values. -/
theorem IsEVal.indep_prod {Ω1 Ω2 : Type*} [Fintype Ω1] [Fintype Ω2] {p : Ω1 → ℝ} {q : Ω2 → ℝ}
    {E1 : Ω1 → ℝ} {E2 : Ω2 → ℝ} (hp : ∀ a, 0 ≤ p a) (hE1 : IsEVal p E1) (hE2 : IsEVal q E2) :
    IsEVal (fun ab : Ω1 × Ω2 => p ab.1 * q ab.2) (fun ab => E1 ab.1 * E2 ab.2) :=
  IsEVal.seq_prod (q := fun _ => q) (E2 := fun _ => E2) hp hE1 fun _ => hE2

/-- The likelihood ratio P_1 / P_0 is an e-value for P_0, with mean exactly 1. -/
theorem lr_isEVal {P0 P1 : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1) :
    IsEVal P0 (fun ω => P1 ω / P0 ω) := by
  refine ⟨fun ω => (div_pos (h1.1 ω) (h0.1 ω)).le, le_of_eq ?_⟩
  have := expect_lr_null h0 h1
  unfold expect lr at this
  exact this

/-- E-to-p calibration p = min(1, 1 / E) (with p = 1 when E <= 1). -/
def eToP (e : ℝ) : ℝ := if e ≤ 1 then 1 else 1 / e

theorem eToP_eq_min {e : ℝ} (he : 0 < e) : eToP e = min 1 (1 / e) := by
  unfold eToP
  split_ifs with h
  · exact (min_eq_left (by rw [le_div_iff₀ he]; linarith)).symm
  · push Not at h
    exact (min_eq_right (by rw [div_le_iff₀ he]; linarith)).symm

theorem eToP_le_one (e : ℝ) : eToP e ≤ 1 := by
  unfold eToP
  split_ifs with h
  · exact le_rfl
  · push Not at h
    rw [div_le_iff₀ (by linarith)]; linarith

theorem eToP_pos (e : ℝ) : 0 < eToP e := by
  unfold eToP
  split_ifs with h
  · exact one_pos
  · push Not at h
    exact div_pos one_pos (by linarith)

/-- The calibrated p-value is valid: P(p <= a) <= a. -/
theorem eToP_valid (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) {E : Ω → ℝ} (hE : IsEVal P E)
    {a : ℝ} (ha : 0 < a) : ∑ ω ∈ univ.filter (fun ω => eToP (E ω) ≤ a), P ω ≤ a := by
  rcases lt_or_ge a 1 with h | h
  · calc ∑ ω ∈ univ.filter (fun ω => eToP (E ω) ≤ a), P ω
        ≤ ∑ ω ∈ univ.filter (fun ω => 1 / a ≤ E ω), P ω := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro ω hω
            simp only [mem_filter, mem_univ, true_and] at hω ⊢
            unfold eToP at hω
            split_ifs at hω with h1
            · linarith
            · push Not at h1
              rw [div_le_iff₀ (by linarith)] at hω
              rw [div_le_iff₀ ha]
              linarith
          · intro ω _ _; exact hP ω
      _ ≤ a := evalue_markov hP hE ha
  · calc ∑ ω ∈ univ.filter (fun ω => eToP (E ω) ≤ a), P ω ≤ ∑ ω, P ω :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun ω _ _ => hP ω)
      _ ≤ a := by rw [hP1]; exact h

/-- p-to-e calibrator kappa p^(kappa - 1). -/
def calib (κ p : ℝ) : ℝ := κ * p ^ (κ - 1)

/-- The calibrator integrates to 1 over (0, 1]: it turns a uniform p-value into an e-value. -/
theorem integral_calib {κ : ℝ} (hκ : 0 < κ) : ∫ p in (0 : ℝ)..1, calib κ p = 1 := by
  unfold calib
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.one_rpow, Real.zero_rpow hκ.ne', sub_zero, mul_one_div_cancel hκ.ne']

theorem calib_nonneg {κ p : ℝ} (hκ : 0 ≤ κ) (hp : 0 ≤ p) : 0 ≤ calib κ p :=
  mul_nonneg hκ (Real.rpow_nonneg hp _)

/-- For kappa <= 1 the calibrator is at least kappa on (0, 1]. -/
theorem calib_ge {κ p : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    κ ≤ calib κ p := by
  unfold calib
  have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp0 hp1 (by linarith : κ - 1 ≤ 0)
  nlinarith

/-- For kappa < 1 the calibrator is strictly decreasing on (0, infinity). -/
theorem calib_strictAnti {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    StrictAntiOn (calib κ) (Set.Ioi 0) := by
  intro x hx y _ hxy
  unfold calib
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx hxy (by linarith)) hκ0

end EValues

section Ville

variable {Ω : Type*} [Fintype Ω] {Xs : Type*}

/-- A Boolean event determined by the first k observations. -/
def Determined (obs : ℕ → Ω → Xs) (k : ℕ) (A : Ω → Bool) : Prop :=
  ∀ ω ω', (∀ i < k, obs i ω = obs i ω') → A ω = A ω'

/-- M_k depends only on the first k observations. -/
def Adapted (obs : ℕ → Ω → Xs) (M : ℕ → Ω → ℝ) : Prop :=
  ∀ k ω ω', (∀ i < k, obs i ω = obs i ω') → M k ω = M k ω'

/-- Supermartingale: E[M_(k+1) 1_A] <= E[M_k 1_A] for every A determined by time k. -/
def IsSupermart (P : Ω → ℝ) (obs : ℕ → Ω → Xs) (M : ℕ → Ω → ℝ) : Prop :=
  Adapted obs M ∧ ∀ k (A : Ω → Bool), Determined obs k A →
    ∑ ω, (if A ω then P ω * M (k + 1) ω else 0) ≤ ∑ ω, (if A ω then P ω * M k ω else 0)

/-- The path has stayed strictly below c up to (excluding) time k. -/
def below (M : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) (ω : Ω) : Bool := decide (∀ j < k, M j ω < c)

/-- Ville potential: c P(hit before k) + E[M_k; not hit before k]. -/
def villeD (P : Ω → ℝ) (M : ℕ → Ω → ℝ) (c : ℝ) (k : ℕ) : ℝ :=
  ∑ ω, (if below M c k ω then 0 else c * P ω) + ∑ ω, (if below M c k ω then P ω * M k ω else 0)

variable {P : Ω → ℝ} {obs : ℕ → Ω → Xs} {M : ℕ → Ω → ℝ} {c : ℝ}

omit [Fintype Ω] in
theorem below_zero (ω : Ω) : below M c 0 ω = true := by simp [below]

omit [Fintype Ω] in
theorem below_succ (k : ℕ) (ω : Ω) :
    below M c (k + 1) ω = (below M c k ω && decide (M k ω < c)) := by
  unfold below
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact h1 j h
    · rw [h]; exact h2

omit [Fintype Ω] in
theorem below_eq_false_iff (k : ℕ) (ω : Ω) : below M c k ω = false ↔ ∃ j < k, c ≤ M j ω := by
  unfold below
  simp only [decide_eq_false_iff_not, not_forall, not_lt, exists_prop]

omit [Fintype Ω] in
theorem below_determined (hM : Adapted obs M) (k : ℕ) : Determined obs k (below M c (k + 1)) := by
  intro ω ω' h
  have e : ∀ j < k + 1, M j ω = M j ω' := fun j hj => hM j ω ω' fun i hi => h i (by omega)
  unfold below
  rw [decide_eq_decide]
  constructor
  · intro H j hj; rw [← e j hj]; exact H j hj
  · intro H j hj; rw [e j hj]; exact H j hj

theorem villeD_zero : villeD P M c 0 = ∑ ω, P ω * M 0 ω := by
  simp [villeD, below_zero]

/-- The Ville potential is nonincreasing in time. -/
theorem villeD_succ_le (hP : ∀ ω, 0 ≤ P ω) (hM : IsSupermart P obs M) (k : ℕ) :
    villeD P M c (k + 1) ≤ villeD P M c k := by
  unfold villeD
  have key : ∀ ω, (if below M c (k + 1) ω then 0 else c * P ω) +
      (if below M c (k + 1) ω then P ω * M k ω else 0) ≤
      (if below M c k ω then 0 else c * P ω) + (if below M c k ω then P ω * M k ω else 0) := by
    intro ω
    rw [below_succ]
    cases hb : below M c k ω
    · simp
    · by_cases hm : M k ω < c
      · simp [hm]
      · have hm' := not_lt.1 hm
        simp [hm]
        nlinarith [hP ω]
  have hsum := sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => key ω
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hsm := hM.2 k (below M c (k + 1)) (below_determined hM.1 k)
  linarith

/-- Finite-horizon Ville inequality: c P(max_(k <= n) M_k >= c) <= E[M_0]. -/
theorem ville_finite (hP : ∀ ω, 0 ≤ P ω) (hM : IsSupermart P obs M) (hM0 : ∀ k ω, 0 ≤ M k ω)
    (n : ℕ) : c * ∑ ω, (if below M c (n + 1) ω then 0 else P ω) ≤ ∑ ω, P ω * M 0 ω := by
  have hanti : ∀ m, villeD P M c m ≤ villeD P M c 0 := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (villeD_succ_le hP hM m).trans ih
  have h1 := hanti (n + 1)
  rw [villeD_zero] at h1
  unfold villeD at h1
  have h2 : 0 ≤ ∑ ω, (if below M c (n + 1) ω then P ω * M (n + 1) ω else 0) :=
    sum_nonneg fun ω _ => by
      split_ifs
      · exact mul_nonneg (hP ω) (hM0 _ ω)
      · exact le_rfl
  have h3 : c * ∑ ω, (if below M c (n + 1) ω then 0 else P ω) =
      ∑ ω, (if below M c (n + 1) ω then 0 else c * P ω) := by
    rw [mul_sum]
    exact sum_congr rfl fun ω _ => by split_ifs <;> simp
  linarith

/-- Ville in the hitting-set form: P(exists k <= n, M_k >= c) <= E[M_0] / c. -/
theorem ville_hit_le (hP : ∀ ω, 0 ≤ P ω) (hM : IsSupermart P obs M) (hM0 : ∀ k ω, 0 ≤ M k ω)
    (hc : 0 < c) (n : ℕ) :
    ∑ ω ∈ univ.filter (fun ω => ∃ j < n + 1, c ≤ M j ω), P ω ≤ (∑ ω, P ω * M 0 ω) / c := by
  have h := ville_finite (c := c) hP hM hM0 n
  have e : ∑ ω ∈ univ.filter (fun ω => ∃ j < n + 1, c ≤ M j ω), P ω =
      ∑ ω, (if below M c (n + 1) ω then 0 else P ω) := by
    rw [sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h1 : ∃ j < n + 1, c ≤ M j ω
    · have hf : below M c (n + 1) ω = false := (below_eq_false_iff (n + 1) ω).2 h1
      simp only [h1, hf, Bool.false_eq_true, ↓reduceIte]
    · have ht : below M c (n + 1) ω = true := by
        cases hb : below M c (n + 1) ω
        · exact absurd ((below_eq_false_iff (n + 1) ω).1 hb) h1
        · rfl
      simp only [h1, ht, ↓reduceIte]
  rw [e, le_div_iff₀ hc]
  linarith

/-- Anytime-valid test: a test supermartingale with M_0 = 1 crosses 1 / a with probability <= a. -/
theorem ville_test (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) (hM : IsSupermart P obs M)
    (hM0 : ∀ k ω, 0 ≤ M k ω) (hstart : ∀ ω, M 0 ω = 1) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ ω ∈ univ.filter (fun ω => ∃ j < n + 1, 1 / a ≤ M j ω), P ω ≤ a := by
  have h := ville_hit_le hP hM hM0 (c := 1 / a) (by positivity) n
  simp only [hstart, mul_one, hP1, one_div_one_div] at h
  simpa using h

end Ville

section Mixture

/-- Normal-mixture test martingale at time n with centred sum S = sum (X_i - mu). -/
def mixMart (σ ρ : ℝ) (n : ℕ) (S : ℝ) : ℝ :=
  (Real.sqrt (1 + n * ρ ^ 2))⁻¹ * Real.exp (ρ ^ 2 * S ^ 2 / (2 * σ ^ 2 * (1 + n * ρ ^ 2)))

/-- Anytime-valid confidence-sequence radius. -/
def csRadius (σ ρ α : ℝ) (n : ℕ) : ℝ :=
  σ / n * Real.sqrt ((n + (ρ ^ 2)⁻¹) * Real.log ((1 + n * ρ ^ 2) / α ^ 2))

variable {σ ρ α : ℝ}

theorem mixMart_pos (n : ℕ) (S : ℝ) : 0 < mixMart σ ρ n S := by
  unfold mixMart
  have : 0 < Real.sqrt (1 + n * ρ ^ 2) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem mixMart_time_zero (S : ℝ) : mixMart σ ρ 0 S = Real.exp (ρ ^ 2 * S ^ 2 / (2 * σ ^ 2)) := by
  simp [mixMart]

theorem mixMart_centre_le_one (n : ℕ) : mixMart σ ρ n 0 ≤ 1 := by
  unfold mixMart
  have h1 : 1 ≤ Real.sqrt (1 + n * ρ ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg ρ, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Real.exp_zero, mul_one]
  exact inv_le_one_of_one_le₀ h1

theorem mixMart_mono_abs (n : ℕ) {S T : ℝ} (h : |S| ≤ |T|) : mixMart σ ρ n S ≤ mixMart σ ρ n T := by
  unfold mixMart
  have hS : S ^ 2 ≤ T ^ 2 := by rw [← sq_abs S, ← sq_abs T]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Real.sqrt_nonneg _))
  apply Real.exp_le_exp.2
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hS (sq_nonneg ρ)

theorem mix_log_pos (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    0 < Real.log ((1 + n * ρ ^ 2) / α ^ 2) := by
  apply Real.log_pos
  rw [one_lt_div (by positivity)]
  have : α ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg ρ, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem csRadius_pos (hσ : 0 < σ) (hρ : 0 < ρ) (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 0 < n) :
    0 < csRadius σ ρ α n := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL := mix_log_pos (ρ := ρ) hα0 hα1 n
  unfold csRadius
  exact mul_pos (div_pos hσ hnr) (Real.sqrt_pos.2 (mul_pos (by positivity) hL))

/-- Exact duality: M_n(mu) < 1 / alpha iff |Xbar_n - mu| < r_n(alpha). -/
theorem mixMart_lt_iff (hσ : 0 < σ) (hρ : 0 < ρ) (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 0 < n)
    (xbar μ : ℝ) :
    mixMart σ ρ n (n * (xbar - μ)) < 1 / α ↔ |xbar - μ| < csRadius σ ρ α n := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hv : 0 < 1 + (n : ℝ) * ρ ^ 2 := by positivity
  have hsv : 0 < Real.sqrt (1 + n * ρ ^ 2) := Real.sqrt_pos.2 hv
  have hL := mix_log_pos (ρ := ρ) hα0 hα1 n
  have hr := csRadius_pos hσ hρ hα0 hα1 hn
  have hk : 0 < ρ ^ 2 * (n : ℝ) ^ 2 := by positivity
  have hlog : Real.log (Real.sqrt (1 + n * ρ ^ 2) / α) =
      Real.log ((1 + n * ρ ^ 2) / α ^ 2) / 2 := by
    rw [Real.log_div hsv.ne' hα0.ne', Real.log_sqrt hv.le, Real.log_div hv.ne' (by positivity),
      Real.log_pow]
    push_cast
    ring
  have s1 : mixMart σ ρ n (n * (xbar - μ)) < 1 / α ↔
      ρ ^ 2 * (n * (xbar - μ)) ^ 2 / (2 * σ ^ 2 * (1 + n * ρ ^ 2)) <
        Real.log ((1 + n * ρ ^ 2) / α ^ 2) / 2 := by
    rw [← hlog, Real.lt_log_iff_exp_lt (div_pos hsv hα0)]
    unfold mixMart
    rw [inv_mul_eq_div, div_lt_div_iff₀ hsv hα0, one_mul, lt_div_iff₀ hα0]
  have s2 : ρ ^ 2 * (n * (xbar - μ)) ^ 2 / (2 * σ ^ 2 * (1 + n * ρ ^ 2)) <
        Real.log ((1 + n * ρ ^ 2) / α ^ 2) / 2 ↔
      (xbar - μ) ^ 2 * (ρ ^ 2 * n ^ 2) <
        σ ^ 2 * (1 + n * ρ ^ 2) * Real.log ((1 + n * ρ ^ 2) / α ^ 2) := by
    rw [div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have key : csRadius σ ρ α n ^ 2 * (ρ ^ 2 * n ^ 2) =
      σ ^ 2 * (1 + n * ρ ^ 2) * Real.log ((1 + n * ρ ^ 2) / α ^ 2) := by
    unfold csRadius
    rw [mul_pow, Real.sq_sqrt (mul_pos (by positivity) hL).le]
    have hn' : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hnr.ne'
    have hρ' : ρ ^ 2 * (ρ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linear_combination (σ ^ 2 * Real.log ((1 + n * ρ ^ 2) / α ^ 2) *
        (((n : ℝ) * (n : ℝ)⁻¹ + 1) * n * ρ ^ 2 + ((n : ℝ) * (n : ℝ)⁻¹ + 1))) * hn' +
      (σ ^ 2 * Real.log ((1 + n * ρ ^ 2) / α ^ 2) * ((n : ℝ) * (n : ℝ)⁻¹) ^ 2) * hρ'
  rw [s1, s2, ← key]
  constructor
  · intro h
    have h' : (xbar - μ) ^ 2 < csRadius σ ρ α n ^ 2 := lt_of_mul_lt_mul_right h hk.le
    rw [← sq_lt_sq₀ (abs_nonneg _) hr.le, sq_abs]
    exact h'
  · intro h
    have h' := (sq_lt_sq₀ (abs_nonneg _) hr.le).2 h
    rw [sq_abs] at h'
    exact mul_lt_mul_of_pos_right h' hk

/-- O(sqrt(log n / n)) envelope: r_n(alpha) <= sigma sqrt((1 + rho^-2) log((1 + n rho^2) / alpha^2) / n). -/
theorem csRadius_le (hσ : 0 < σ) (hρ : 0 < ρ) (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    csRadius σ ρ α n ≤
      σ * Real.sqrt ((1 + (ρ ^ 2)⁻¹) * Real.log ((1 + n * ρ ^ 2) / α ^ 2) / n) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL := mix_log_pos (ρ := ρ) hα0 hα1 n
  have hq : 0 < (ρ ^ 2)⁻¹ := by positivity
  have e : σ / n * Real.sqrt ((n + (ρ ^ 2)⁻¹) * Real.log ((1 + n * ρ ^ 2) / α ^ 2)) =
      σ * Real.sqrt ((n + (ρ ^ 2)⁻¹) * Real.log ((1 + n * ρ ^ 2) / α ^ 2) / n ^ 2) := by
    rw [Real.sqrt_div (mul_pos (by positivity) hL).le, Real.sqrt_sq hn0.le]
    ring
  unfold csRadius
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hσ.le
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (by positivity) hn0]
  have h1 : (n + (ρ ^ 2)⁻¹) * n ≤ (1 + (ρ ^ 2)⁻¹) * n ^ 2 := by
    nlinarith [mul_nonneg hq.le (mul_nonneg hn0.le (by linarith : (0:ℝ) ≤ n - 1))]
  nlinarith [mul_le_mul_of_nonneg_left h1 hL.le]

end Mixture

section Kelly

variable {Ω : Type*} [Fintype Ω]

/-- Kelly / log-optimality: every positive e-value has growth E_1[log E] <= KL(P_1 || P_0). -/
theorem kelly_le {P0 P1 E : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1) (hEpos : ∀ ω, 0 < E ω)
    (hE : ∑ ω, P0 ω * E ω ≤ 1) : ∑ ω, P1 ω * Real.log (E ω) ≤ kl P1 P0 := by
  have key : ∀ ω, P1 ω * Real.log (E ω) - P1 ω * Real.log (P1 ω / P0 ω) ≤ E ω * P0 ω - P1 ω := by
    intro ω
    have hp1 := h1.1 ω
    have hp0 := h0.1 ω
    have he := hEpos ω
    have e : Real.log (E ω) - Real.log (P1 ω / P0 ω) = Real.log (E ω * P0 ω / P1 ω) := by
      rw [Real.log_div (by positivity) hp1.ne', Real.log_mul he.ne' hp0.ne',
        Real.log_div hp1.ne' hp0.ne']
      ring
    have hl := Real.log_le_sub_one_of_pos (show 0 < E ω * P0 ω / P1 ω by positivity)
    calc P1 ω * Real.log (E ω) - P1 ω * Real.log (P1 ω / P0 ω)
        = P1 ω * Real.log (E ω * P0 ω / P1 ω) := by rw [← e]; ring
      _ ≤ P1 ω * (E ω * P0 ω / P1 ω - 1) := mul_le_mul_of_nonneg_left hl hp1.le
      _ = E ω * P0 ω - P1 ω := by
        rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hp1.ne', mul_one]
  have hs := sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => key ω
  rw [sum_sub_distrib, sum_sub_distrib, h1.2] at hs
  have hc : ∑ ω, E ω * P0 ω = ∑ ω, P0 ω * E ω := sum_congr rfl fun ω _ => mul_comm _ _
  unfold kl
  linarith

/-- Uniqueness: any positive e-value other than P_1 / P_0 has strictly smaller growth. -/
theorem kelly_lt {P0 P1 E : Ω → ℝ} (h0 : IsPosPMF P0) (h1 : IsPosPMF P1) (hEpos : ∀ ω, 0 < E ω)
    (hE : ∑ ω, P0 ω * E ω ≤ 1) (hne : ∃ ω, E ω ≠ P1 ω / P0 ω) :
    ∑ ω, P1 ω * Real.log (E ω) < kl P1 P0 := by
  obtain ⟨ω0, hω0⟩ := hne
  have bound : ∀ ω, Real.log (E ω) - Real.log (P1 ω / P0 ω) = Real.log (E ω * P0 ω / P1 ω) := by
    intro ω
    rw [Real.log_div (mul_pos (hEpos ω) (h0.1 ω)).ne' (h1.1 ω).ne',
      Real.log_mul (hEpos ω).ne' (h0.1 ω).ne', Real.log_div (h1.1 ω).ne' (h0.1 ω).ne']
    ring
  have m : ∀ ω, P1 ω * (E ω * P0 ω / P1 ω - 1) = E ω * P0 ω - P1 ω := fun ω => by
    rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ (h1.1 ω).ne', mul_one]
  have key : ∀ ω, P1 ω * Real.log (E ω) - P1 ω * Real.log (P1 ω / P0 ω) ≤ E ω * P0 ω - P1 ω := by
    intro ω
    have hl := Real.log_le_sub_one_of_pos
      (show 0 < E ω * P0 ω / P1 ω from div_pos (mul_pos (hEpos ω) (h0.1 ω)) (h1.1 ω))
    rw [← m, ← mul_sub, bound]
    exact mul_le_mul_of_nonneg_left hl (h1.1 ω).le
  have strict : P1 ω0 * Real.log (E ω0) - P1 ω0 * Real.log (P1 ω0 / P0 ω0) <
      E ω0 * P0 ω0 - P1 ω0 := by
    have hne1 : E ω0 * P0 ω0 / P1 ω0 ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq (h1.1 ω0).ne']
      intro h
      apply hω0
      rw [eq_div_iff (h0.1 ω0).ne']
      exact h
    have hl := Real.log_lt_sub_one_of_pos
      (show 0 < E ω0 * P0 ω0 / P1 ω0 from div_pos (mul_pos (hEpos ω0) (h0.1 ω0)) (h1.1 ω0)) hne1
    rw [← m, ← mul_sub, bound]
    exact mul_lt_mul_of_pos_left hl (h1.1 ω0)
  have hs := sum_lt_sum (fun ω (_ : ω ∈ (univ : Finset Ω)) => key ω) ⟨ω0, mem_univ _, strict⟩
  rw [sum_sub_distrib, sum_sub_distrib, h1.2] at hs
  have hc : ∑ ω, E ω * P0 ω = ∑ ω, P0 ω * E ω := sum_congr rfl fun ω _ => mul_comm _ _
  unfold kl
  linarith

/-- The likelihood ratio attains the optimal growth rate KL(P_1 || P_0). -/
theorem kelly_attained (P0 P1 : Ω → ℝ) :
    ∑ ω, P1 ω * Real.log (P1 ω / P0 ω) = kl P1 P0 := rfl

end Kelly

/-! ## Section 6: group sequential designs and alpha spending -/

section Spending

/-- A Lan-DeMets alpha-spending function on information time [0, 1]. -/
structure IsSpendingFn (α : ℝ) (f : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  one : f 1 = α
  mono : MonotoneOn f (Set.Icc 0 1)

variable {α : ℝ} {f : ℝ → ℝ}

theorem IsSpendingFn.nonneg (hf : IsSpendingFn α f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ f t := by
  have := hf.mono ⟨le_rfl, zero_le_one⟩ ht ht.1
  rwa [hf.zero] at this

theorem IsSpendingFn.le_alpha (hf : IsSpendingFn α f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f t ≤ α := by
  have := hf.mono ht ⟨zero_le_one, le_rfl⟩ ht.2
  rwa [hf.one] at this

theorem IsSpendingFn.alpha_nonneg (hf : IsSpendingFn α f) : 0 ≤ α := by
  have := hf.nonneg (t := 1) ⟨zero_le_one, le_rfl⟩
  rwa [hf.one] at this

/-- Incremental spend at look k: f(t_(k+1)) - f(t_k). -/
def spendInc (f : ℝ → ℝ) (t : ℕ → ℝ) (k : ℕ) : ℝ := f (t (k + 1)) - f (t k)

theorem spendInc_nonneg (hf : IsSpendingFn α f) {t : ℕ → ℝ} (ht : Monotone t) (h0 : 0 ≤ t 0)
    (h1 : ∀ k, t k ≤ 1) (k : ℕ) : 0 ≤ spendInc f t k := by
  unfold spendInc
  have hk : t k ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.trans (ht (Nat.zero_le k)), h1 k⟩
  have hk1 : t (k + 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.trans (ht (Nat.zero_le _)), h1 _⟩
  linarith [hf.mono hk hk1 (ht (Nat.le_succ k))]

/-- Telescoping: the increments over K looks sum to f(t_K) - f(t_0). -/
theorem sum_spendInc (f : ℝ → ℝ) (t : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ range K, spendInc f t k = f (t K) - f (t 0) :=
  sum_range_sub (fun k => f (t k)) K

/-- With t_0 = 0 and t_K = 1 the increments spend exactly alpha. -/
theorem sum_spendInc_eq_alpha (hf : IsSpendingFn α f) {t : ℕ → ℝ} {K : ℕ} (h0 : t 0 = 0)
    (hK : t K = 1) : ∑ k ∈ range K, spendInc f t k = α := by
  rw [sum_spendInc, hK, h0, hf.one, hf.zero, sub_zero]

theorem cumulative_spend_le (hf : IsSpendingFn α f) {t : ℕ → ℝ} (h0 : t 0 = 0)
    (ht : ∀ k, t k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : ∑ j ∈ range k, spendInc f t j ≤ α := by
  rw [sum_spendInc, h0, hf.zero, sub_zero]
  exact hf.le_alpha (ht k)

/-- Union bound on a finite space. -/
theorem union_bound {Ω ι : Type*} [DecidableEq Ω] [DecidableEq ι] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (s : Finset ι) (R : ι → Finset Ω) :
    ∑ ω ∈ s.biUnion R, P ω ≤ ∑ i ∈ s, ∑ ω ∈ R i, P ω := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h := sum_union_inter (s₁ := R a) (s₂ := s.biUnion R) (f := P)
    have hnn : 0 ≤ ∑ ω ∈ R a ∩ s.biUnion R, P ω := sum_nonneg fun ω _ => hP ω
    linarith

/-- Familywise error control: if look k rejects with null probability at most its increment, the
probability of ever rejecting over K looks is at most alpha. -/
theorem gsd_fwer {Ω : Type*} [DecidableEq Ω] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (hf : IsSpendingFn α f) {t : ℕ → ℝ} {K : ℕ} (h0 : t 0 = 0) (hK : t K = 1) (R : ℕ → Finset Ω)
    (hR : ∀ k ∈ range K, ∑ ω ∈ R k, P ω ≤ spendInc f t k) :
    ∑ ω ∈ (range K).biUnion R, P ω ≤ α := by
  calc ∑ ω ∈ (range K).biUnion R, P ω ≤ ∑ k ∈ range K, ∑ ω ∈ R k, P ω := union_bound hP _ R
    _ ≤ ∑ k ∈ range K, spendInc f t k := sum_le_sum hR
    _ = α := sum_spendInc_eq_alpha hf h0 hK

/-- Pocock-type spending alpha log(1 + (e - 1) t). -/
def pocockSpend (α t : ℝ) : ℝ := α * Real.log (1 + (Real.exp 1 - 1) * t)

theorem e_sub_one_pos : 0 < Real.exp 1 - 1 := by
  have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
  linarith

theorem pocock_arg_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + (Real.exp 1 - 1) * t := by
  nlinarith [e_sub_one_pos]

theorem pocock_zero (α : ℝ) : pocockSpend α 0 = 0 := by simp [pocockSpend]

theorem pocock_one (α : ℝ) : pocockSpend α 1 = α := by simp [pocockSpend]

theorem pocock_strictMono (hα : 0 < α) : StrictMonoOn (pocockSpend α) (Set.Icc 0 1) := by
  intro x hx y _ hxy
  unfold pocockSpend
  apply mul_lt_mul_of_pos_left _ hα
  exact Real.log_lt_log (pocock_arg_pos hx.1) (by nlinarith [e_sub_one_pos])

theorem pocock_isSpending (hα : 0 ≤ α) : IsSpendingFn α (pocockSpend α) := by
  refine ⟨pocock_zero α, pocock_one α, fun x hx y _ hxy => ?_⟩
  unfold pocockSpend
  apply mul_le_mul_of_nonneg_left _ hα
  exact Real.log_le_log (pocock_arg_pos hx.1) (by nlinarith [e_sub_one_pos])

/-- Pocock-type spending is concave on [0, 1]. -/
theorem pocock_concave (hα : 0 ≤ α) : ConcaveOn ℝ (Set.Icc 0 1) (pocockSpend α) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [pocockSpend, smul_eq_mul]
  have hux := pocock_arg_pos hx.1
  have huy := pocock_arg_pos hy.1
  have := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 hux) (Set.mem_Ioi.2 huy) ha hb hab
  simp only [smul_eq_mul] at this
  have e : 1 + (Real.exp 1 - 1) * (a * x + b * y) =
      a * (1 + (Real.exp 1 - 1) * x) + b * (1 + (Real.exp 1 - 1) * y) := by
    linear_combination (-1 : ℝ) * hab
  rw [e]
  nlinarith [this, hα]

/-- Pocock-type spending front-loads: alpha t <= alpha log(1 + (e - 1) t). -/
theorem pocock_ge_linear (hα : 0 ≤ α) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    α * t ≤ pocockSpend α t := by
  have := (pocock_concave hα).2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)
    ht.1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, pocock_zero, pocock_one] at this
  linarith

/-- Power-family spending alpha t^gamma. -/
def powerSpend (α γ t : ℝ) : ℝ := α * t ^ γ

theorem powerSpend_zero {γ : ℝ} (hγ : 0 < γ) : powerSpend α γ 0 = 0 := by
  simp [powerSpend, Real.zero_rpow hγ.ne']

theorem powerSpend_one (γ : ℝ) : powerSpend α γ 1 = α := by simp [powerSpend]

theorem powerSpend_isSpending (hα : 0 ≤ α) {γ : ℝ} (hγ : 0 < γ) :
    IsSpendingFn α (powerSpend α γ) :=
  ⟨powerSpend_zero hγ, powerSpend_one γ, fun _ hx _ _ hxy =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hxy hγ.le) hα⟩

theorem powerSpend_linear (t : ℝ) : powerSpend α 1 t = α * t := by simp [powerSpend]

/-- gamma = 2: the Kim-DeMets quadratic spending function. -/
theorem powerSpend_kimDeMets (t : ℝ) : powerSpend α 2 t = α * t ^ 2 := by
  simp [powerSpend]

/-- Larger gamma spends less early: t^gamma_2 <= t^gamma_1 for gamma_1 <= gamma_2. -/
theorem powerSpend_anti_gamma (hα : 0 ≤ α) {t γ1 γ2 : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hγ1 : 0 ≤ γ1) (h12 : γ1 ≤ γ2) : powerSpend α γ2 t ≤ powerSpend α γ1 t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' ht.1 ht.2 hγ1 h12) hα

theorem powerSpend_strict_gamma (hα : 0 < α) {t γ1 γ2 : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (h12 : γ1 < γ2) : powerSpend α γ2 t < powerSpend α γ1 t :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt ht0 ht1 h12) hα

/-- Pocock-type spending dominates every power family with gamma >= 1. -/
theorem pocock_ge_power (hα : 0 ≤ α) {t γ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hγ : 1 ≤ γ) :
    powerSpend α γ t ≤ pocockSpend α t := by
  have h1 := powerSpend_anti_gamma hα ht zero_le_one hγ
  rw [powerSpend_linear] at h1
  exact h1.trans (pocock_ge_linear hα ht)

/-- O'Brien-Fleming boundary C / sqrt(t). -/
def obfBound (C t : ℝ) : ℝ := C / Real.sqrt t

theorem obf_one (C : ℝ) : obfBound C 1 = C := by simp [obfBound]

theorem obf_strictAnti {C : ℝ} (hC : 0 < C) : StrictAntiOn (obfBound C) (Set.Ioi 0) :=
  fun _ hx _ _ hxy => div_lt_div_of_pos_left hC (Real.sqrt_pos.2 hx) (Real.sqrt_lt_sqrt (le_of_lt hx) hxy)

/-- Early conservatism: every interim OBF boundary exceeds the final one. -/
theorem obf_early_gt {C t : ℝ} (hC : 0 < C) (ht0 : 0 < t) (ht1 : t < 1) : C < obfBound C t := by
  have := obf_strictAnti hC ht0 (Set.mem_Ioi.2 one_pos) ht1
  rwa [obf_one] at this

theorem obf_ratio {C s t : ℝ} (hC : C ≠ 0) :
    obfBound C s / obfBound C t = Real.sqrt t / Real.sqrt s := by
  unfold obfBound
  rw [div_div_div_eq, mul_comm (Real.sqrt s) C, mul_div_mul_left _ _ hC]

/-- OBF versus a constant (Pocock) boundary c: OBF is larger exactly when t < (C / c)^2. -/
theorem obf_gt_const_iff {C c t : ℝ} (hC : 0 < C) (hc : 0 < c) (ht : 0 < t) :
    c < obfBound C t ↔ t < (C / c) ^ 2 := by
  rw [obfBound, lt_div_iff₀ (Real.sqrt_pos.2 ht), mul_comm, ← lt_div_iff₀ hc,
    Real.sqrt_lt' (div_pos hC hc)]

/-- If the final OBF critical value is below the Pocock constant, OBF is less conservative at
the end. -/
theorem obf_final_lt_const {C c : ℝ} (h : C < c) : obfBound C 1 < c := by
  rw [obf_one]; exact h

end Spending

/-! ## Section 7: CUSUM and Shiryaev-Roberts change-point detection -/

section CUSUM

/-- Partial sums S_n = sum_{i < n} Z_i. -/
def walk (Z : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, Z i

/-- Page's CUSUM: W_0 = 0, W_(n+1) = max(0, W_n + Z_n). -/
def cusum (Z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max 0 (cusum Z n + Z n)

variable {Z Z' : ℕ → ℝ}

theorem walk_zero (Z : ℕ → ℝ) : walk Z 0 = 0 := by simp [walk]

theorem walk_succ (Z : ℕ → ℝ) (n : ℕ) : walk Z (n + 1) = walk Z n + Z n := sum_range_succ _ _

theorem cusum_zero (Z : ℕ → ℝ) : cusum Z 0 = 0 := rfl

theorem cusum_succ (Z : ℕ → ℝ) (n : ℕ) : cusum Z (n + 1) = max 0 (cusum Z n + Z n) := rfl

theorem cusum_nonneg (Z : ℕ → ℝ) (n : ℕ) : 0 ≤ cusum Z n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

/-- Reset: W_(n+1) = 0 when W_n + Z_n <= 0. -/
theorem cusum_reset {n : ℕ} (h : cusum Z n + Z n ≤ 0) : cusum Z (n + 1) = 0 := max_eq_left h

theorem cusum_continue {n : ℕ} (h : 0 ≤ cusum Z n + Z n) : cusum Z (n + 1) = cusum Z n + Z n :=
  max_eq_right h

theorem cusum_succ_ge (n : ℕ) : cusum Z n + Z n ≤ cusum Z (n + 1) := le_max_right _ _

/-- Every suffix sum S_n - S_k (k <= n) is below W_n. -/
theorem walk_sub_le_cusum (Z : ℕ → ℝ) (n : ℕ) : ∀ k ≤ n, walk Z n - walk Z k ≤ cusum Z n := by
  induction n with
  | zero => intro k hk; rw [Nat.le_zero.1 hk, sub_self]; exact le_rfl
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · have h1 := ih k (by omega)
      have h2 := le_max_right 0 (cusum Z n + Z n)
      rw [cusum_succ, walk_succ]
      linarith
    · rw [show k = n + 1 by omega, sub_self]
      exact cusum_nonneg Z _

/-- W_n is attained by some suffix sum. -/
theorem exists_walk_sub_eq_cusum (Z : ℕ → ℝ) (n : ℕ) : ∃ k ≤ n, cusum Z n = walk Z n - walk Z k := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp [cusum, walk]⟩
  | succ n ih =>
    obtain ⟨k, hk, e⟩ := ih
    rcases le_total (cusum Z n + Z n) 0 with h | h
    · exact ⟨n + 1, le_rfl, by rw [cusum_reset h, sub_self]⟩
    · exact ⟨k, by omega, by rw [cusum_continue h, walk_succ, e]; ring⟩

/-- Maximum-suffix characterisation W_n = max_(0 <= k <= n) (S_n - S_k). -/
theorem cusum_eq_sup (Z : ℕ → ℝ) (n : ℕ) :
    cusum Z n = (range (n + 1)).sup' ⟨0, mem_range.2 (Nat.succ_pos n)⟩ (fun k => walk Z n - walk Z k) := by
  apply le_antisymm
  · obtain ⟨k, hk, e⟩ := exists_walk_sub_eq_cusum Z n
    rw [e]
    exact le_sup'_of_le _ (mem_range.2 (by omega)) le_rfl
  · exact sup'_le _ _ fun k hk => walk_sub_le_cusum Z n k (by simp at hk; omega)

theorem walk_le_cusum (Z : ℕ → ℝ) (n : ℕ) : walk Z n ≤ cusum Z n := by
  have := walk_sub_le_cusum Z n 0 (Nat.zero_le n)
  rwa [walk_zero, sub_zero] at this

/-- Monotonicity in the increments. -/
theorem cusum_mono (h : ∀ i, Z i ≤ Z' i) (n : ℕ) : cusum Z n ≤ cusum Z' n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact max_le_max le_rfl (add_le_add ih (h n))

/-- Lipschitz stability: |W_n - W'_n| <= sum |Z_i - Z'_i|. -/
theorem cusum_lipschitz (n : ℕ) : |cusum Z n - cusum Z' n| ≤ ∑ i ∈ range n, |Z i - Z' i| := by
  induction n with
  | zero => simp [cusum]
  | succ n ih =>
    rw [cusum_succ, cusum_succ, sum_range_succ]
    have h1 := abs_max_sub_max_le_max (0 : ℝ) (cusum Z n + Z n) 0 (cusum Z' n + Z' n)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (cusum Z n + Z n - (cusum Z' n + Z' n)))] at h1
    have h2 : |cusum Z n + Z n - (cusum Z' n + Z' n)| ≤ |cusum Z n - cusum Z' n| + |Z n - Z' n| := by
      rw [show cusum Z n + Z n - (cusum Z' n + Z' n) = (cusum Z n - cusum Z' n) + (Z n - Z' n) by ring]
      exact abs_add_le _ _
    linarith

theorem cusum_eq_zero_of_nonpos (h : ∀ i, Z i ≤ 0) (n : ℕ) : cusum Z n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact cusum_reset (by rw [ih]; linarith [h n])

theorem cusum_eq_walk_of_nonneg (h : ∀ i, 0 ≤ Z i) (n : ℕ) : cusum Z n = walk Z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cusum_continue (by rw [ih]; linarith [h n, cusum_nonneg Z n, ih]), ih, walk_succ]

/-- Shiryaev-Roberts: R_0 = 0, R_(n+1) = (1 + R_n) Lambda_n. -/
def sr (L : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 + sr L n) * L n

variable {L L' : ℕ → ℝ}

theorem sr_zero (L : ℕ → ℝ) : sr L 0 = 0 := rfl

theorem sr_succ (L : ℕ → ℝ) (n : ℕ) : sr L (n + 1) = (1 + sr L n) * L n := rfl

theorem sr_nonneg (hL : ∀ n, 0 ≤ L n) (n : ℕ) : 0 ≤ sr L n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact mul_nonneg (by linarith) (hL n)

/-- Sum-of-likelihood-ratios formula R_n = sum_(k < n) prod_(k <= j < n) Lambda_j. -/
theorem sr_eq_sum (L : ℕ → ℝ) (n : ℕ) : sr L n = ∑ k ∈ range n, ∏ j ∈ Ico k n, L j := by
  induction n with
  | zero => simp [sr]
  | succ n ih =>
    rw [sr_succ, ih, sum_range_succ, Nat.Ico_succ_singleton, prod_singleton]
    have h : ∑ k ∈ range n, ∏ j ∈ Ico k (n + 1), L j = ∑ k ∈ range n, (∏ j ∈ Ico k n, L j) * L n :=
      sum_congr rfl fun k hk => prod_Ico_succ_top (by simp at hk; omega) _
    rw [h, ← sum_mul]
    ring

theorem sr_mono (hL : ∀ n, 0 ≤ L n) (h : ∀ n, L n ≤ L' n) (n : ℕ) : sr L n ≤ sr L' n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [sr_succ, sr_succ]
    exact mul_le_mul (by linarith) (h n) (hL n) (by linarith [sr_nonneg hL n, ih])

/-- With Lambda_j = exp(Z_j): R_n = sum_(k < n) exp(S_n - S_k). -/
theorem sr_exp_eq (Z : ℕ → ℝ) (n : ℕ) :
    sr (fun j => Real.exp (Z j)) n = ∑ k ∈ range n, Real.exp (walk Z n - walk Z k) := by
  rw [sr_eq_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← Real.exp_sum, walk, walk, sum_Ico_eq_sub _ (by simp at hk; omega)]

theorem sr_exp_pos (Z : ℕ → ℝ) {n : ℕ} (hn : 0 < n) : 0 < sr (fun j => Real.exp (Z j)) n := by
  rw [sr_exp_eq]
  exact sum_pos (fun k _ => Real.exp_pos _) (nonempty_range_iff.2 hn.ne')

/-- CUSUM / Shiryaev-Roberts sandwich, lower half: exp(W_n) <= 1 + R_n. -/
theorem exp_cusum_le (Z : ℕ → ℝ) (n : ℕ) :
    Real.exp (cusum Z n) ≤ 1 + sr (fun j => Real.exp (Z j)) n := by
  obtain ⟨k, hk, e⟩ := exists_walk_sub_eq_cusum Z n
  have hR := sr_nonneg (L := fun j => Real.exp (Z j)) (fun j => (Real.exp_pos _).le) n
  rcases Nat.lt_or_ge k n with h | h
  · rw [sr_exp_eq, e]
    have : Real.exp (walk Z n - walk Z k) ≤ ∑ j ∈ range n, Real.exp (walk Z n - walk Z j) :=
      single_le_sum (f := fun j => Real.exp (walk Z n - walk Z j)) (fun j _ => (Real.exp_pos _).le)
        (mem_range.2 h)
    linarith
  · rw [e, show k = n by omega, sub_self, Real.exp_zero]
    linarith

/-- Upper half: R_n <= n exp(W_n). -/
theorem sr_le_mul_exp_cusum (Z : ℕ → ℝ) (n : ℕ) :
    sr (fun j => Real.exp (Z j)) n ≤ n * Real.exp (cusum Z n) := by
  rw [sr_exp_eq]
  calc ∑ k ∈ range n, Real.exp (walk Z n - walk Z k) ≤ ∑ _k ∈ range n, Real.exp (cusum Z n) :=
        sum_le_sum fun k hk => Real.exp_le_exp.2 (walk_sub_le_cusum Z n k (by simp at hk; omega))
    _ = n * Real.exp (cusum Z n) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- A positive CUSUM statistic is dominated by log R_n. -/
theorem cusum_le_log_sr (Z : ℕ → ℝ) {n : ℕ} (hpos : 0 < cusum Z n) :
    cusum Z n ≤ Real.log (sr (fun j => Real.exp (Z j)) n) := by
  obtain ⟨k, hk, e⟩ := exists_walk_sub_eq_cusum Z n
  have hkn : k < n := by
    rcases Nat.lt_or_ge k n with h | h
    · exact h
    · rw [e, show k = n by omega, sub_self] at hpos; exact absurd hpos (lt_irrefl 0)
  have hn : 0 < n := by omega
  rw [Real.le_log_iff_exp_le (sr_exp_pos Z hn), sr_exp_eq, e]
  exact single_le_sum (f := fun j => Real.exp (walk Z n - walk Z j)) (fun j _ => (Real.exp_pos _).le)
    (mem_range.2 hkn)

theorem log_sr_le (Z : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    Real.log (sr (fun j => Real.exp (Z j)) n) ≤ Real.log n + cusum Z n := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [← Real.log_exp (cusum Z n), ← Real.log_mul hnr.ne' (Real.exp_pos _).ne']
  exact Real.log_le_log (sr_exp_pos Z hn) (sr_le_mul_exp_cusum Z n)

end CUSUM

section SRPath

variable {X : Type*} [Fintype X]

/-- Product mass function on paths of length n. -/
def pathProb (p : X → ℝ) (n : ℕ) (ω : Fin n → X) : ℝ := ∏ i, p (ω i)

/-- Likelihood ratio of observation j along a path (1 past the horizon). -/
def pathLR (ℓ : X → ℝ) (n : ℕ) (ω : Fin n → X) (j : ℕ) : ℝ := if h : j < n then ℓ (ω ⟨j, h⟩) else 1

/-- Under i.i.d. H_0 with E_0[Lambda] = 1, every product of distinct likelihood ratios has mean 1. -/
theorem expect_prod_subset {p ℓ : X → ℝ} (hp : ∑ x, p x = 1) (hℓ : ∑ x, p x * ℓ x = 1) {n : ℕ}
    (S : Finset (Fin n)) : ∑ ω : Fin n → X, pathProb p n ω * ∏ i ∈ S, ℓ (ω i) = 1 := by
  have h1 : ∀ ω : Fin n → X, pathProb p n ω * ∏ i ∈ S, ℓ (ω i) =
      ∏ i, (p (ω i) * if i ∈ S then ℓ (ω i) else 1) := by
    intro ω
    unfold pathProb
    rw [prod_mul_distrib, prod_ite_mem, univ_inter]
  calc ∑ ω : Fin n → X, pathProb p n ω * ∏ i ∈ S, ℓ (ω i)
      = ∑ ω : Fin n → X, ∏ i, (p (ω i) * if i ∈ S then ℓ (ω i) else 1) :=
        sum_congr rfl fun ω _ => h1 ω
    _ = ∏ i : Fin n, ∑ x, (p x * if i ∈ S then ℓ x else 1) :=
        (Fintype.prod_sum (fun (i : Fin n) (x : X) => p x * if i ∈ S then ℓ x else 1)).symm
    _ = 1 := prod_eq_one fun i _ => by by_cases hi : i ∈ S <;> simp [hi, hp, hℓ]

/-- E_0[Lambda_n] = 1. -/
theorem expect_lrPath {p ℓ : X → ℝ} (hp : ∑ x, p x = 1) (hℓ : ∑ x, p x * ℓ x = 1) (n : ℕ) :
    ∑ ω : Fin n → X, pathProb p n ω * ∏ i, ℓ (ω i) = 1 :=
  expect_prod_subset hp hℓ univ

omit [Fintype X] in
theorem prod_Ico_pathLR (ℓ : X → ℝ) {n : ℕ} (ω : Fin n → X) (k : ℕ) :
    ∏ j ∈ Ico k n, pathLR ℓ n ω j = ∏ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), ℓ (ω i) := by
  calc ∏ j ∈ Ico k n, pathLR ℓ n ω j = ∏ j ∈ range n, (if k ≤ j then pathLR ℓ n ω j else 1) := by
        rw [← prod_filter]
        congr 1
        ext j
        simp only [mem_Ico, mem_filter, mem_range]
        exact and_comm
    _ = ∏ i : Fin n, (if k ≤ i.val then pathLR ℓ n ω i.val else 1) :=
        (Fin.prod_univ_eq_prod_range (fun j => if k ≤ j then pathLR ℓ n ω j else 1) n).symm
    _ = ∏ i : Fin n, (if k ≤ i.val then ℓ (ω i) else 1) :=
        prod_congr rfl fun i _ => by simp [pathLR, i.isLt]
    _ = _ := (prod_filter _ _).symm

/-- E_0[R_n] = n: the Shiryaev-Roberts statistic grows exactly linearly in mean under H_0. -/
theorem expect_sr {p ℓ : X → ℝ} (hp : ∑ x, p x = 1) (hℓ : ∑ x, p x * ℓ x = 1) (n : ℕ) :
    ∑ ω : Fin n → X, pathProb p n ω * sr (pathLR ℓ n ω) n = n := by
  simp_rw [sr_eq_sum, mul_sum]
  rw [sum_comm]
  simp_rw [prod_Ico_pathLR, expect_prod_subset hp hℓ]
  simp

/-- R_n - n is a mean-zero statistic under H_0. -/
theorem expect_sr_sub {p ℓ : X → ℝ} (hp : ∑ x, p x = 1) (hℓ : ∑ x, p x * ℓ x = 1) (n : ℕ) :
    ∑ ω : Fin n → X, pathProb p n ω * (sr (pathLR ℓ n ω) n - n) = 0 := by
  have h1 : ∑ ω : Fin n → X, pathProb p n ω = 1 := by
    have := expect_prod_subset (ℓ := ℓ) hp hℓ (∅ : Finset (Fin n))
    simpa using this
  simp_rw [mul_sub]
  rw [sum_sub_distrib, expect_sr hp hℓ, ← sum_mul, h1, one_mul, sub_self]

end SRPath

/-! ## Section 8: worked numerical examples -/

section Examples

/-- (alpha, beta) = (0.05, 0.10): A = 18. -/
theorem ex_waldA_05_10 : waldA (1 / 20) (1 / 10) = 18 := by norm_num [waldA]

/-- (alpha, beta) = (0.05, 0.10): B = 2/19. -/
theorem ex_waldB_05_10 : waldB (1 / 20) (1 / 10) = 2 / 19 := by norm_num [waldB]

/-- (alpha, beta) = (0.01, 0.01): A = 99 and B = 1/99. -/
theorem ex_wald_01_01 : waldA (1 / 100) (1 / 100) = 99 ∧ waldB (1 / 100) (1 / 100) = 1 / 99 := by
  constructor <;> norm_num [waldA, waldB]

/-- (alpha, beta) = (0.05, 0.05): A = 19 and B = 1/19. -/
theorem ex_wald_05_05 : waldA (1 / 20) (1 / 20) = 19 ∧ waldB (1 / 20) (1 / 20) = 1 / 19 := by
  constructor <;> norm_num [waldA, waldB]

/-- OC at h = 1 for A = 18, B = 2/19 equals 1 - alpha = 19/20. -/
theorem ex_oc_one : ocL 18 (2 / 19) 1 = 19 / 20 := by
  rw [ocL_one]; norm_num

/-- OC at h = -1 for A = 18, B = 2/19 equals beta = 1/10. -/
theorem ex_oc_neg_one : ocL 18 (2 / 19) (-1) = 1 / 10 := by
  rw [ocL_neg_one (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Bernoulli SPRT (p_0, p_1) = (1/4, 3/4): slope exactly 1/2. -/
theorem ex_bern_quarter_slope : bernSlope (1 / 4) (3 / 4) = 1 / 2 := by
  unfold bernSlope bernG bernD
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show (1 - 1 / 4 : ℝ) / (1 - 3 / 4) = 3 by norm_num,
    show (3 / 4 : ℝ) * (1 - 1 / 4) / (1 / 4 * (1 - 3 / 4)) = 3 ^ 2 by norm_num, Real.log_pow]
  push_cast
  rw [div_eq_iff (mul_ne_zero two_ne_zero h3)]
  ring

/-- Bernoulli SPRT (1/4, 3/4) with alpha = beta = 0.05: intercepts -log 19 / (2 log 3) and
log 19 / (2 log 3). -/
theorem ex_bern_quarter_intercepts :
    bernLo (1 / 4) (3 / 4) (1 / 19) = - Real.log 19 / (2 * Real.log 3) ∧
      bernHi (1 / 4) (3 / 4) 19 = Real.log 19 / (2 * Real.log 3) := by
  unfold bernLo bernHi bernD
  rw [show (3 / 4 : ℝ) * (1 - 1 / 4) / (1 / 4 * (1 - 3 / 4)) = 3 ^ 2 by norm_num, Real.log_pow,
    one_div, Real.log_inv]
  push_cast
  constructor <;> ring

/-- Bernoulli SPRT (p_0, p_1) = (1/3, 2/3): slope exactly 1/2. -/
theorem ex_bern_third_slope : bernSlope (1 / 3) (2 / 3) = 1 / 2 := by
  unfold bernSlope bernG bernD
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show (1 - 1 / 3 : ℝ) / (1 - 2 / 3) = 2 by norm_num,
    show (2 / 3 : ℝ) * (1 - 1 / 3) / (1 / 3 * (1 - 2 / 3)) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  rw [div_eq_iff (mul_ne_zero two_ne_zero h2)]
  ring

/-- Gaussian SPRT mu_0 = 0, mu_1 = 1, sigma = 1: S_n = T - n / 2 (slope 1/2, unit intercept scale). -/
theorem ex_gauss_walk (n T : ℝ) : gaussWalk 0 1 1 n T = T - n * (1 / 2) := by
  unfold gaussWalk; ring

/-- Gaussian KL for mu_0 = 0, mu_1 = 1, sigma = 1 is 1/2. -/
theorem ex_gauss_kl : gaussKL 0 1 1 = 1 / 2 := by norm_num [gaussKL]

/-- Gaussian root h(mu) = 1 - 2 mu for mu_0 = 0, mu_1 = 1. -/
theorem ex_gauss_root (μ : ℝ) : gaussRoot 0 1 μ = 1 - 2 * μ := by
  unfold gaussRoot; ring

/-- Gaussian ASN under H_1 with (alpha, beta) = (0.05, 0.10): (9/5) log 18 + (1/5) log (2/19) > 0. -/
theorem ex_gauss_asn_alt :
    asn 18 (2 / 19) (1 / 10) (1 / 2) = 9 / 5 * Real.log 18 + 1 / 5 * Real.log (2 / 19) ∧
      0 < asn 18 (2 / 19) (1 / 10) (1 / 2) := by
  constructor
  · unfold asn; ring
  · have h := asn_alt_pos (α := 1 / 20) (β := 1 / 10) ⟨by norm_num, by norm_num, by norm_num⟩
      (K1 := 1 / 2) (by norm_num)
    rwa [ex_waldA_05_10, ex_waldB_05_10] at h

/-- Gaussian ASN under H_0 with (alpha, beta) = (0.05, 0.10) is positive. -/
theorem ex_gauss_asn_null : 0 < asn 18 (2 / 19) (1 - 1 / 20) (-(1 / 2)) := by
  have h := asn_null_pos (α := 1 / 20) (β := 1 / 10) ⟨by norm_num, by norm_num, by norm_num⟩
    (K0 := 1 / 2) (by norm_num)
  rwa [ex_waldA_05_10, ex_waldB_05_10] at h

/-- Poisson SPRT lambda_0 = 1, lambda_1 = 4: logarithmic-mean slope 3 / log 4 in (2.16, 2.17). -/
theorem ex_pois_slope_bounds : 2.16 < poisSlope 1 4 ∧ poisSlope 1 4 < 2.17 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hpos : 0 < Real.log 4 := by rw [h4]; linarith
  unfold poisSlope
  rw [show (4 : ℝ) / 1 = 4 by norm_num, show (4 : ℝ) - 1 = 3 by norm_num]
  constructor
  · rw [lt_div_iff₀ hpos, h4]; linarith
  · rw [div_lt_iff₀ hpos, h4]; linarith

/-- Poisson KL for (1, 4): 4 log 4 - 3 in (2.545, 2.546). -/
theorem ex_pois_kl : 2.545 < poisKL 1 4 ∧ poisKL 1 4 < 2.546 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  unfold poisKL
  rw [show (4 : ℝ) / 1 = 4 by norm_num, h4]
  constructor <;> linarith

/-- A five-step increment sequence 1, -2, 3, -1, 2. -/
def zEx : ℕ → ℝ
  | 0 => 1
  | 1 => -2
  | 2 => 3
  | 3 => -1
  | _ => 2

/-- CUSUM trajectory W = 1, 0, 3, 2, 4 (reset at step 2). -/
theorem ex_cusum_traj :
    cusum zEx 1 = 1 ∧ cusum zEx 2 = 0 ∧ cusum zEx 3 = 3 ∧ cusum zEx 4 = 2 ∧ cusum zEx 5 = 4 := by
  have e1 : cusum zEx 1 = 1 := by
    rw [show cusum zEx 1 = max 0 (cusum zEx 0 + zEx 0) from rfl, cusum_zero]; norm_num [zEx]
  have e2 : cusum zEx 2 = 0 := by
    rw [show cusum zEx 2 = max 0 (cusum zEx 1 + zEx 1) from rfl, e1]; norm_num [zEx]
  have e3 : cusum zEx 3 = 3 := by
    rw [show cusum zEx 3 = max 0 (cusum zEx 2 + zEx 2) from rfl, e2]; norm_num [zEx]
  have e4 : cusum zEx 4 = 2 := by
    rw [show cusum zEx 4 = max 0 (cusum zEx 3 + zEx 3) from rfl, e3]; norm_num [zEx]
  have e5 : cusum zEx 5 = 4 := by
    rw [show cusum zEx 5 = max 0 (cusum zEx 4 + zEx 4) from rfl, e4]; norm_num [zEx]
  exact ⟨e1, e2, e3, e4, e5⟩

/-- Likelihood ratios 2, 1/2, 3, 1. -/
def lEx : ℕ → ℝ
  | 0 => 2
  | 1 => 1 / 2
  | 2 => 3
  | _ => 1

/-- Shiryaev-Roberts trajectory R = 2, 3/2, 15/2, 17/2. -/
theorem ex_sr_traj : sr lEx 1 = 2 ∧ sr lEx 2 = 3 / 2 ∧ sr lEx 3 = 15 / 2 ∧ sr lEx 4 = 17 / 2 := by
  have e1 : sr lEx 1 = 2 := by
    rw [sr_succ, sr_zero]; norm_num [lEx]
  have e2 : sr lEx 2 = 3 / 2 := by
    rw [sr_succ, e1]; norm_num [lEx]
  have e3 : sr lEx 3 = 15 / 2 := by
    rw [sr_succ, e2]; norm_num [lEx]
  have e4 : sr lEx 4 = 17 / 2 := by
    rw [sr_succ, e3]; norm_num [lEx]
  exact ⟨e1, e2, e3, e4⟩

/-- The same R_4 from the sum-of-likelihood-ratios formula: 3 + 3/2 + 3 + 1 = 17/2. -/
theorem ex_sr_sum : ∑ k ∈ range 4, ∏ j ∈ Ico k 4, lEx j = 17 / 2 := by
  rw [← sr_eq_sum]; exact ex_sr_traj.2.2.2

/-- Information times 0, 1/4, 1/2, 3/4, 1. -/
def tq (k : ℕ) : ℝ := k / 4

/-- Kim-DeMets (gamma = 2) increments alpha/16, 3 alpha/16, 5 alpha/16, 7 alpha/16. -/
theorem ex_kimDeMets_incs (α : ℝ) :
    spendInc (powerSpend α 2) tq 0 = α / 16 ∧ spendInc (powerSpend α 2) tq 1 = 3 * α / 16 ∧
      spendInc (powerSpend α 2) tq 2 = 5 * α / 16 ∧ spendInc (powerSpend α 2) tq 3 = 7 * α / 16 := by
  simp only [spendInc, powerSpend_kimDeMets, tq]
  push_cast
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Linear (gamma = 1) spending: alpha/4 at every look. -/
theorem ex_linear_incs (α : ℝ) (k : ℕ) : spendInc (powerSpend α 1) tq k = α / 4 := by
  simp only [spendInc, powerSpend_linear, tq]
  push_cast
  ring

/-- Kim-DeMets spends exactly alpha over the four looks. -/
theorem ex_kimDeMets_total {α : ℝ} (hα : 0 ≤ α) : ∑ k ∈ range 4, spendInc (powerSpend α 2) tq k = α :=
  sum_spendInc_eq_alpha (powerSpend_isSpending hα (by norm_num)) (by simp [tq]) (by norm_num [tq])

/-- Pocock-type spending at the first look spends at least the linear alpha/4. -/
theorem ex_pocock_first_look {α : ℝ} (hα : 0 ≤ α) : α / 4 ≤ pocockSpend α (1 / 4) := by
  have := pocock_ge_linear hα (t := 1 / 4) ⟨by norm_num, by norm_num⟩
  linarith

/-- O'Brien-Fleming boundaries at t = 1/4, 1/2, 3/4: 2C, sqrt 2 C, 2C / sqrt 3. -/
theorem ex_obf_bounds (C : ℝ) :
    obfBound C (1 / 4) = 2 * C ∧ obfBound C (1 / 2) = C * Real.sqrt 2 ∧
      obfBound C (3 / 4) = 2 * C / Real.sqrt 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold obfBound
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  · unfold obfBound
    rw [one_div, Real.sqrt_inv, div_inv_eq_mul]
  · unfold obfBound
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      div_div_eq_mul_div]
    ring

/-- OBF ratio to the final look at t = 1/4: exactly 2. -/
theorem ex_obf_ratio {C : ℝ} (hC : C ≠ 0) : obfBound C (1 / 4) / obfBound C 1 = 2 := by
  rw [obf_ratio hC, Real.sqrt_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Normal-mixture radius with sigma = rho = 1 at n = 1: sqrt(2 log(2 / alpha^2)). -/
theorem ex_cs_radius (α : ℝ) : csRadius 1 1 α 1 = Real.sqrt (2 * Real.log (2 / α ^ 2)) := by
  unfold csRadius
  norm_num

/-- An e-value of 20 calibrates to the p-value 1/20. -/
theorem ex_eToP : eToP 20 = 1 / 20 := by norm_num [eToP]

/-- Kelly growth for a coin, P_1 = Ber(3/4) against P_0 = Ber(1/2): positive and equal to the
binary KL (3/4) log(3/2) + (1/4) log(1/2). -/
theorem ex_kelly_coin :
    kl (bernPmf (3 / 4)) (bernPmf (1 / 2)) = 3 / 4 * Real.log (3 / 2) + 1 / 4 * Real.log (1 / 2) ∧
      0 < kl (bernPmf (3 / 4)) (bernPmf (1 / 2)) := by
  rw [kl_bernPmf]
  refine ⟨by unfold bkl; norm_num, bkl_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)⟩

end Examples

end

end StatKit.SequentialAndSPRT
