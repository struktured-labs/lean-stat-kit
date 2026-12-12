import StatKit.ExperimentalDesign
import StatKit.CausalInference

/-!
# StatKit.SurveySampling: design-based survey sampling and finite-population inference

Section 0: finite population y : Fin N → ℝ, total Y, mean mu_U = Y / N, S^2 = (1 / (N - 1))
sum (y_i - mu_U)^2 and sigma^2 = ((N - 1) / N) S^2 with shift / scale behaviour and S^2 = 0 iff
the population is constant.
Section 1: simple random sampling without replacement as the uniform design on
powersetCard n univ: the counting identities N C(N - 1, n - 1) = n C(N, n) and
N (N - 1) C(N - 2, n - 2) = n (n - 1) C(N, n), exact inclusion probabilities pi_i = n / N and
pi_ij = n (n - 1) / (N (N - 1)), the SYG condition pi_ij ≤ pi_i pi_j, exact unbiasedness of the
sample mean, the finite population correction E (ybar - mu)^2 = (1 - f) S^2 / n (zero at census),
SRSWOR ((N - n) / (N - 1)) sigma^2 / n versus SRSWR sigma^2 / n (strict for n ≥ 2, S^2 > 0),
unbiasedness of s^2 and of the variance estimator (1 - f) s^2 / n.
Section 2: general designs p(s) on subsets: first / second design moments, Horvitz-Thompson
unbiasedness and variance sum_ij (pi_ij - pi_i pi_j) (y_i / pi_i) (y_j / pi_j), fixed-size row sums
sum_j pi_ij = n pi_i, the Sen-Yates-Grundy identity and its nonnegativity, the PPS zero-variance
theorem, and the Hajek ratio mean (shift / scale equivariance, exact on constants, weighted-average
bounds), with two-point designs.
Section 3: stratified sampling: unbiasedness and the stratified variance, its
sum W^2 S^2 / n_h - (1 / N) sum W S^2 form, proportional allocation, Neyman allocation via the
Lagrange form of Cauchy-Schwarz (bound, equality case, attainment, Var_Neyman ≤ Var_prop with gap
Var_W(S_h) / n and equality iff all S_h agree), cost-constrained allocation, and the
finite-population ANOVA decomposition with the stratification-gain criterion.
Section 4: Kish design effects: deff = 1 + (m - 1) rho, effective sample size, and the
unequal-weighting deff_w = n sum w^2 / (sum w)^2 = 1 + CV^2 ≥ 1 (equality iff equal weights),
scale invariance and deff_w ≤ n.
Section 5: difference / regression / ratio estimators: optimal slope decomposition, optimal variance
((1 - f) / n) Sy2 (1 - rho^2), dominance over SRSWOR and ratio, the ratio threshold 2 Sxy > R Sx2
(rho > CV_x / (2 CV_y)), and the exact SRSWOR variance of ybar + b (mu_x - xbar).
Section 6: exact numerical examples.
-/

namespace StatKit.SurveySampling

open Finset

noncomputable section

/-! ## 0. Finite population quantities -/

/-- Population total Y = sum_i y_i. -/
def popTotal {N : ℕ} (y : Fin N → ℝ) : ℝ := ∑ i, y i

/-- Population mean mu_U = Y / N. -/
def popMean {N : ℕ} (y : Fin N → ℝ) : ℝ := popTotal y / N

/-- Finite-population variance S^2 = (1 / (N - 1)) sum_i (y_i - mu_U)^2. -/
def popS2 {N : ℕ} (y : Fin N → ℝ) : ℝ := (1 / ((N : ℝ) - 1)) * ∑ i, (y i - popMean y) ^ 2

/-- Population variance sigma^2 = ((N - 1) / N) S^2. -/
def popSigma2 {N : ℕ} (y : Fin N → ℝ) : ℝ := (((N : ℝ) - 1) / N) * popS2 y

theorem natCast_pos_of_ne {N : ℕ} (hN : N ≠ 0) : (0 : ℝ) < N := by
  exact_mod_cast Nat.pos_of_ne_zero hN

theorem natCast_sub_one_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) - 1 := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

theorem popTotal_eq_mul_mean {N : ℕ} (y : Fin N → ℝ) (hN : N ≠ 0) :
    popTotal y = N * popMean y := by
  have := (natCast_pos_of_ne hN).ne'
  unfold popMean; field_simp

/-- Deviations from the population mean sum to zero. -/
theorem sum_dev_popMean {N : ℕ} (y : Fin N → ℝ) (hN : N ≠ 0) : ∑ i, (y i - popMean y) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← popTotal_eq_mul_mean y hN, popTotal, sub_self]

theorem popMean_const {N : ℕ} (c : ℝ) (hN : N ≠ 0) : popMean (fun _ : Fin N => c) = c := by
  have := (natCast_pos_of_ne hN).ne'
  unfold popMean popTotal
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

theorem popMean_add {N : ℕ} (y z : Fin N → ℝ) :
    popMean (fun i => y i + z i) = popMean y + popMean z := by
  unfold popMean popTotal; rw [sum_add_distrib, add_div]

theorem popMean_smul {N : ℕ} (a : ℝ) (y : Fin N → ℝ) :
    popMean (fun i => a * y i) = a * popMean y := by
  unfold popMean popTotal; rw [← mul_sum, mul_div_assoc]

theorem popMean_shift {N : ℕ} (y : Fin N → ℝ) (c : ℝ) (hN : N ≠ 0) :
    popMean (fun i => y i + c) = popMean y + c := by
  rw [popMean_add y (fun _ => c), popMean_const c hN]

/-- Computational form: sum (y_i - mu)^2 = sum y_i^2 - (sum y_i)^2 / N. -/
theorem sum_sq_dev_eq {N : ℕ} (y : Fin N → ℝ) (hN : N ≠ 0) :
    ∑ i, (y i - popMean y) ^ 2 = ∑ i, y i ^ 2 - (∑ i, y i) ^ 2 / N := by
  have hNr := (natCast_pos_of_ne hN).ne'
  have : ∀ i, (y i - popMean y) ^ 2 = y i ^ 2 + (-2 * popMean y) * y i + popMean y ^ 2 := by
    intro i; ring
  simp_rw [this]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  unfold popMean popTotal
  field_simp; ring

theorem sum_sq_dev_eq_mean {N : ℕ} (y : Fin N → ℝ) (hN : N ≠ 0) :
    ∑ i, (y i - popMean y) ^ 2 = ∑ i, y i ^ 2 - N * popMean y ^ 2 := by
  have hNr := (natCast_pos_of_ne hN).ne'
  rw [sum_sq_dev_eq y hN]; unfold popMean popTotal; field_simp

theorem mul_popS2 {N : ℕ} (y : Fin N → ℝ) (hN : 2 ≤ N) :
    ((N : ℝ) - 1) * popS2 y = ∑ i, (y i - popMean y) ^ 2 := by
  have := (natCast_sub_one_pos hN).ne'
  unfold popS2; field_simp

/-- sum y_i^2 = (N - 1) S^2 + N mu^2. -/
theorem sum_sq_eq_popS2 {N : ℕ} (y : Fin N → ℝ) (hN : 2 ≤ N) :
    ∑ i, y i ^ 2 = ((N : ℝ) - 1) * popS2 y + N * popMean y ^ 2 := by
  rw [mul_popS2 y hN, sum_sq_dev_eq_mean y (by omega)]; ring

theorem popS2_nonneg {N : ℕ} (y : Fin N → ℝ) (hN : 2 ≤ N) : 0 ≤ popS2 y := by
  have := natCast_sub_one_pos hN
  unfold popS2; exact mul_nonneg (by positivity) (sum_nonneg fun i _ => sq_nonneg _)

theorem popS2_shift {N : ℕ} (y : Fin N → ℝ) (c : ℝ) (hN : N ≠ 0) :
    popS2 (fun i => y i + c) = popS2 y := by
  unfold popS2; rw [popMean_shift y c hN]
  congr 1; refine sum_congr rfl fun i _ => ?_; ring

theorem popS2_smul {N : ℕ} (a : ℝ) (y : Fin N → ℝ) :
    popS2 (fun i => a * y i) = a ^ 2 * popS2 y := by
  unfold popS2; rw [popMean_smul, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_; ring

theorem popS2_const {N : ℕ} (c : ℝ) (hN : N ≠ 0) : popS2 (fun _ : Fin N => c) = 0 := by
  unfold popS2; rw [popMean_const c hN]; simp

/-- S^2 = 0 iff the population is constant. -/
theorem popS2_eq_zero_iff {N : ℕ} (y : Fin N → ℝ) (hN : 2 ≤ N) :
    popS2 y = 0 ↔ ∀ i, y i = popMean y := by
  have hne : 1 / ((N : ℝ) - 1) ≠ 0 := one_div_ne_zero (natCast_sub_one_pos hN).ne'
  unfold popS2
  rw [mul_eq_zero, sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp only [hne, false_or, mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero]

theorem popS2_pos_iff {N : ℕ} (y : Fin N → ℝ) (hN : 2 ≤ N) :
    0 < popS2 y ↔ ∃ i, y i ≠ popMean y := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, popS2_eq_zero_iff y hN]
  simp [popS2_nonneg y hN]

theorem popSigma2_eq {N : ℕ} (y : Fin N → ℝ) (hN : 2 ≤ N) :
    popSigma2 y = (∑ i, (y i - popMean y) ^ 2) / N := by
  have h1 := (natCast_sub_one_pos hN).ne'
  have h2 := (natCast_pos_of_ne (show N ≠ 0 by omega)).ne'
  unfold popSigma2 popS2; field_simp

theorem popSigma2_nonneg {N : ℕ} (y : Fin N → ℝ) (hN : 2 ≤ N) : 0 ≤ popSigma2 y := by
  rw [popSigma2_eq y hN]
  exact div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem popSigma2_le_popS2 {N : ℕ} (y : Fin N → ℝ) (hN : 2 ≤ N) : popSigma2 y ≤ popS2 y := by
  have h := popS2_nonneg y hN
  have hpos := natCast_pos_of_ne (show N ≠ 0 by omega)
  unfold popSigma2
  have : ((N : ℝ) - 1) / N ≤ 1 := by rw [div_le_one hpos]; linarith
  nlinarith

/-- S^2 = (N / (N - 1)) sigma^2. -/
theorem popS2_eq_sigma {N : ℕ} (y : Fin N → ℝ) (hN : 2 ≤ N) :
    popS2 y = ((N : ℝ) / ((N : ℝ) - 1)) * popSigma2 y := by
  have h1 := (natCast_sub_one_pos hN).ne'
  have h2 := (natCast_pos_of_ne (show N ≠ 0 by omega)).ne'
  unfold popSigma2; field_simp

/-! ## 1. Simple random sampling without replacement -/

/-- All SRSWOR samples of size n: the uniform design on powersetCard n univ. -/
def srsSet (N n : ℕ) : Finset (Finset (Fin N)) := (univ : Finset (Fin N)).powersetCard n

/-- Design expectation under SRSWOR: uniform average over the C(N, n) samples. -/
def srsE (N n : ℕ) (f : Finset (Fin N) → ℝ) : ℝ :=
  (1 / (N.choose n : ℝ)) * ∑ s ∈ srsSet N n, f s

/-- Sample mean of the sample s (of size n). -/
def sampMean {N : ℕ} (n : ℕ) (y : Fin N → ℝ) (s : Finset (Fin N)) : ℝ := (∑ i ∈ s, y i) / n

/-- Sample variance s_s^2 = (1 / (n - 1)) sum_{i in s} (y_i - ybar_s)^2. -/
def sampVar {N : ℕ} (n : ℕ) (y : Fin N → ℝ) (s : Finset (Fin N)) : ℝ :=
  (1 / ((n : ℝ) - 1)) * ∑ i ∈ s, (y i - sampMean n y s) ^ 2

/-- Sampling fraction f = n / N. -/
def samplingFrac (N n : ℕ) : ℝ := (n : ℝ) / N

/-- SRSWOR variance of the sample mean, (1 - f) S^2 / n. -/
def srsVar (N n : ℕ) (S2 : ℝ) : ℝ := (1 - samplingFrac N n) * S2 / n

/-- SRSWR variance of the sample mean, sigma^2 / n. -/
def srswrVar (n : ℕ) (sigma2 : ℝ) : ℝ := sigma2 / n

/-- Number of samples containing unit i. -/
def inclCount (N n : ℕ) (i : Fin N) : ℕ := ((srsSet N n).filter (fun s => i ∈ s)).card

/-- Number of samples containing both i and j. -/
def pairCount (N n : ℕ) (i j : Fin N) : ℕ := ((srsSet N n).filter (fun s => i ∈ s ∧ j ∈ s)).card

theorem srsSet_card (N n : ℕ) : (srsSet N n).card = N.choose n := by
  simp [srsSet, card_powersetCard]

theorem mem_srsSet {N n : ℕ} (s : Finset (Fin N)) : s ∈ srsSet N n ↔ s.card = n := by
  simp [srsSet, mem_powersetCard]

/-- At census n = N the only sample is the whole population. -/
theorem srsSet_self (N : ℕ) : srsSet N N = {univ} := by
  ext s
  rw [mem_srsSet, mem_singleton]
  have h := Finset.card_eq_iff_eq_univ s
  rw [Fintype.card_fin] at h
  exact h

theorem choose_real_pos {N n : ℕ} (hnN : n ≤ N) : (0 : ℝ) < (N.choose n : ℝ) := by
  exact_mod_cast Nat.choose_pos hnN

/-- The counting identity N C(N - 1, n - 1) = n C(N, n). -/
theorem choose_pred_identity {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    (N : ℝ) * ((N - 1).choose (n - 1) : ℝ) = n * (N.choose n : ℝ) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq M k
  simp only [Nat.add_sub_cancel]
  have h2 : ((M + 1 : ℕ) : ℝ) * (M.choose k : ℝ) =
      ((M + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast h
  linear_combination h2

theorem inclCount_eq_choose {N n : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (i : Fin N) :
    inclCount N n i = (N - 1).choose (n - 1) :=
  StatKit.CausalInference.inCnt_eq_choose (by omega) (by omega) i

theorem pairCount_eq_choose {N n : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    pairCount N n i j = (N - 2).choose (n - 2) :=
  StatKit.CausalInference.pairCnt_eq_choose hn hN hij

theorem pairCount_self (N n : ℕ) (i : Fin N) : pairCount N n i i = inclCount N n i := by
  unfold pairCount inclCount; congr 1; exact filter_congr fun s _ => and_self_iff

/-- **First-order inclusion probability** pi_i = C(N - 1, n - 1) / C(N, n) = n / N. -/
theorem srs_incl_prob {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (i : Fin N) :
    (inclCount N n i : ℝ) / (N.choose n : ℝ) = n / N := by
  have hK := (choose_real_pos hnN).ne'
  have hNr := (natCast_pos_of_ne (show N ≠ 0 by omega)).ne'
  rw [inclCount_eq_choose hn (by omega) i, div_eq_div_iff hK hNr]
  linear_combination (choose_pred_identity hn hnN)

/-- The counting identity N (N - 1) C(N - 2, n - 2) = n (n - 1) C(N, n). -/
theorem choose_pred2_identity {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    (N : ℝ) * ((N : ℝ) - 1) * ((N - 2).choose (n - 2) : ℝ) =
      n * ((n : ℝ) - 1) * (N.choose n : ℝ) := by
  have h1 := choose_pred_identity (by omega : 1 ≤ n) hnN
  have h2 := choose_pred_identity (N := N - 1) (n := n - 1) (by omega) (by omega)
  rw [show N - 1 - 1 = N - 2 by omega, show n - 1 - 1 = n - 2 by omega,
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ n)] at h2
  push_cast at h2
  linear_combination (N : ℝ) * h2 + ((n : ℝ) - 1) * h1

/-- **Second-order inclusion probability** pi_ij = n (n - 1) / (N (N - 1)) for i ≠ j. -/
theorem srs_pair_prob {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) {i j : Fin N} (hij : i ≠ j) :
    (pairCount N n i j : ℝ) / (N.choose n : ℝ) = n * ((n : ℝ) - 1) / (N * ((N : ℝ) - 1)) := by
  have hK := (choose_real_pos hnN).ne'
  have hNr := (natCast_pos_of_ne (show N ≠ 0 by omega)).ne'
  have hN1 := (natCast_sub_one_pos (show 2 ≤ N by omega)).ne'
  rw [pairCount_eq_choose hn (by omega) hij, div_eq_div_iff hK (mul_ne_zero hNr hN1)]
  linear_combination (choose_pred2_identity hn hnN)

/-- The SRSWOR inclusion probabilities sum to the sample size. -/
theorem srs_sum_incl_prob {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    ∑ i : Fin N, (inclCount N n i : ℝ) / (N.choose n : ℝ) = n := by
  have hNr := (natCast_pos_of_ne (show N ≠ 0 by omega)).ne'
  simp_rw [srs_incl_prob hn hnN]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- SRSWOR satisfies the Sen-Yates-Grundy condition pi_ij ≤ pi_i pi_j. -/
theorem srs_syg_condition {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    (n : ℝ) * ((n : ℝ) - 1) / (N * ((N : ℝ) - 1)) ≤ ((n : ℝ) / N) * ((n : ℝ) / N) := by
  have hNp := natCast_pos_of_ne (show N ≠ 0 by omega)
  have hN1 := natCast_sub_one_pos (show 2 ≤ N by omega)
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hNp hN1) (mul_pos hNp hNp)]
  have : (0 : ℝ) ≤ n * N * (N - n) := by
    apply mul_nonneg (mul_nonneg hn0 hNp.le); linarith
  nlinarith

theorem srs_syg_condition_strict {N n : ℕ} (hn : 2 ≤ n) (hnN : n < N) :
    (n : ℝ) * ((n : ℝ) - 1) / (N * ((N : ℝ) - 1)) < ((n : ℝ) / N) * ((n : ℝ) / N) := by
  have hNp := natCast_pos_of_ne (show N ≠ 0 by omega)
  have hN1 := natCast_sub_one_pos (show 2 ≤ N by omega)
  have hnr : (n : ℝ) < N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hNp hN1) (mul_pos hNp hNp)]
  have : (0 : ℝ) < n * N * (N - n) := by
    apply mul_pos (mul_pos hn0 hNp); linarith
  nlinarith

/-! ### Design expectation under SRSWOR -/

theorem srsE_eq_creMean (N n : ℕ) (f : Finset (Fin N) → ℝ) :
    srsE N n f = StatKit.CausalInference.creMean N n f := by
  unfold srsE StatKit.CausalInference.creMean
  rw [StatKit.CausalInference.creSet_card]; rfl

theorem srsE_congr {N n : ℕ} {f g : Finset (Fin N) → ℝ} (h : ∀ s ∈ srsSet N n, f s = g s) :
    srsE N n f = srsE N n g := by
  unfold srsE; rw [sum_congr rfl h]

theorem srsE_add (N n : ℕ) (f g : Finset (Fin N) → ℝ) :
    srsE N n (fun s => f s + g s) = srsE N n f + srsE N n g := by
  unfold srsE; rw [sum_add_distrib, mul_add]

theorem srsE_mul_left (N n : ℕ) (a : ℝ) (f : Finset (Fin N) → ℝ) :
    srsE N n (fun s => a * f s) = a * srsE N n f := by
  unfold srsE; rw [← mul_sum]; ring

theorem srsE_const {N n : ℕ} (hnN : n ≤ N) (c : ℝ) : srsE N n (fun _ => c) = c := by
  have hK := (choose_real_pos hnN).ne'
  unfold srsE; rw [sum_const, srsSet_card, nsmul_eq_mul]; field_simp

theorem srsE_nonneg (N n : ℕ) {f : Finset (Fin N) → ℝ} (hf : ∀ s, 0 ≤ f s) : 0 ≤ srsE N n f := by
  unfold srsE; exact mul_nonneg (by positivity) (sum_nonneg fun s _ => hf s)

/-- First design moment of a linear statistic: E sum_{i in s} a_i = (n / N) sum_i a_i. -/
theorem srsE_lin {N n : ℕ} (hN : 1 ≤ N) (hnN : n ≤ N) (a : Fin N → ℝ) :
    srsE N n (fun s => ∑ i ∈ s, a i) = (n / N) * ∑ i, a i := by
  have h := StatKit.CausalInference.srs_mean (N := N) (m := n) (by omega) hnN a 0
  simp only [sub_zero] at h
  rw [srsE_eq_creMean]; exact h

theorem sampMean_eq_sum {N : ℕ} (n : ℕ) (y : Fin N → ℝ) (s : Finset (Fin N)) :
    sampMean n y s = ∑ i ∈ s, y i / n := by
  unfold sampMean; rw [sum_div]

/-- **Unbiasedness of the SRSWOR sample mean**: (1 / C(N, n)) sum_s ybar_s = mu_U. -/
theorem srs_mean_unbiased {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (y : Fin N → ℝ) :
    srsE N n (sampMean n y) = popMean y := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hNr := (natCast_pos_of_ne (show N ≠ 0 by omega)).ne'
  have hf : sampMean n y = fun s => ∑ i ∈ s, y i / n := funext (sampMean_eq_sum n y)
  rw [hf, srsE_lin (by omega) hnN, ← sum_div]
  unfold popMean popTotal; field_simp

/-- The expansion estimator N ybar_s is unbiased for the total. -/
theorem srs_total_unbiased {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (y : Fin N → ℝ) :
    srsE N n (fun s => N * sampMean n y s) = popTotal y := by
  rw [srsE_mul_left, srs_mean_unbiased hn hnN, popTotal_eq_mul_mean y (by omega)]

/-- Under SRSWOR the Horvitz-Thompson total with pi_i = n / N is the expansion estimator. -/
theorem srs_ht_eq_expansion {N : ℕ} (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) (y : Fin N → ℝ)
    (s : Finset (Fin N)) : ∑ i ∈ s, y i / ((n : ℝ) / N) = N * sampMean n y s := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hNr := (natCast_pos_of_ne (show N ≠ 0 by omega)).ne'
  unfold sampMean; rw [← sum_div]; field_simp

theorem sampMean_shift {N n : ℕ} (y : Fin N → ℝ) (c : ℝ) {s : Finset (Fin N)} (hs : s.card = n)
    (hn : n ≠ 0) : sampMean n (fun i => y i + c) s = sampMean n y s + c := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold sampMean; rw [sum_add_distrib, sum_const, hs, nsmul_eq_mul]; field_simp

/-- Census: the design variance of the sample mean is zero at n = N. -/
theorem srs_var_census {N : ℕ} (y : Fin N → ℝ) :
    srsE N N (fun s => (sampMean N y s - popMean y) ^ 2) = 0 := by
  have hc : sampMean N y univ = popMean y := rfl
  unfold srsE; rw [srsSet_self, sum_singleton, hc]; simp

theorem srs_var_lt {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) (y : Fin N → ℝ) :
    srsE N n (fun s => (sampMean n y s - popMean y) ^ 2) = (1 - (n : ℝ) / N) * popS2 y / n := by
  have hN : 2 ≤ N := by omega
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hNr := (natCast_pos_of_ne (show N ≠ 0 by omega)).ne'
  have hN1 := (natCast_sub_one_pos hN).ne'
  set a : Fin N → ℝ := fun i => y i / n with ha
  set c : ℝ := popMean y with hc
  have hm := StatKit.CausalInference.srs_mean (N := N) (m := n) (by omega) hnN.le a c
  have hv := StatKit.CausalInference.srs_var (N := N) (m := n) hN hnN a c
  unfold StatKit.CausalInference.creVar at hv
  have hsa : ∑ i, a i = (∑ i, y i) / n := by rw [ha, ← sum_div]
  have hsa2 : ∑ i, a i ^ 2 = (∑ i, y i ^ 2) / (n : ℝ) ^ 2 := by
    rw [ha]; simp_rw [div_pow]; rw [← sum_div]
  have h0 : (n : ℝ) / N * ∑ i, a i - c = 0 := by
    rw [hsa, hc]; unfold popMean popTotal; field_simp; ring
  rw [hm, h0] at hv
  simp only [sub_zero] at hv
  rw [srsE_eq_creMean]
  have hf : (fun s => (sampMean n y s - popMean y) ^ 2) = fun s => (∑ i ∈ s, a i - c) ^ 2 := by
    funext s; rw [sampMean_eq_sum]
  rw [hf, hv, hsa, hsa2]
  unfold popS2
  rw [sum_sq_dev_eq y (by omega)]
  field_simp

/-- **Finite population correction**: E (ybar_s - mu_U)^2 = (1 - f) S^2 / n for 1 ≤ n ≤ N. -/
theorem srs_var_fpc {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (y : Fin N → ℝ) :
    srsE N n (fun s => (sampMean n y s - popMean y) ^ 2) = srsVar N n (popS2 y) := by
  unfold srsVar samplingFrac
  rcases lt_or_eq_of_le hnN with h | h
  · exact srs_var_lt hn h y
  · subst h
    have hNr := (natCast_pos_of_ne (show n ≠ 0 by omega)).ne'
    rw [srs_var_census, div_self hNr]; ring

theorem srsVar_fpc_form (N n : ℕ) (S2 : ℝ) (hN : N ≠ 0) :
    srsVar N n S2 = (((N : ℝ) - n) / N) * (S2 / n) := by
  have hNr := (natCast_pos_of_ne hN).ne'
  unfold srsVar samplingFrac
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  field_simp

theorem srsVar_sigma_form {N n : ℕ} (hN : 2 ≤ N) (y : Fin N → ℝ) :
    srsVar N n (popS2 y) = (((N : ℝ) - n) / ((N : ℝ) - 1)) * (popSigma2 y / n) := by
  have hNr := (natCast_pos_of_ne (show N ≠ 0 by omega)).ne'
  have hN1 := (natCast_sub_one_pos hN).ne'
  rw [srsVar_fpc_form N n _ (by omega), popSigma2]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  field_simp

/-- Exact SRSWOR design variance in sigma^2 form: ((N - n) / (N - 1)) sigma^2 / n. -/
theorem srs_var_sigma {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (hN : 2 ≤ N) (y : Fin N → ℝ) :
    srsE N n (fun s => (sampMean n y s - popMean y) ^ 2) =
      (((N : ℝ) - n) / ((N : ℝ) - 1)) * (popSigma2 y / n) := by
  rw [srs_var_fpc hn hnN, srsVar_sigma_form hN]

theorem srsVar_nonneg {N n : ℕ} (hnN : n ≤ N) {S2 : ℝ} (hS : 0 ≤ S2) : 0 ≤ srsVar N n S2 := by
  unfold srsVar samplingFrac
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp at hnN; subst hnN; simp
  have hNp : (0 : ℝ) < N := by exact_mod_cast h
  have : (n : ℝ) / N ≤ 1 := by rw [div_le_one hNp]; exact_mod_cast hnN
  exact div_nonneg (mul_nonneg (by linarith) hS) (Nat.cast_nonneg _)

theorem srsVar_census (N : ℕ) (hN : N ≠ 0) (S2 : ℝ) : srsVar N N S2 = 0 := by
  have hNr := (natCast_pos_of_ne hN).ne'
  unfold srsVar samplingFrac; rw [div_self hNr]; ring

/-- **SRSWOR dominates SRSWR**: ((N - n) / (N - 1)) sigma^2 / n ≤ sigma^2 / n. -/
theorem srs_le_srswr {N n : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ N) {sigma2 : ℝ} (hs : 0 ≤ sigma2) :
    (((N : ℝ) - n) / ((N : ℝ) - 1)) * (sigma2 / n) ≤ srswrVar n sigma2 := by
  have hN1 := natCast_sub_one_pos hN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : ((N : ℝ) - n) / ((N : ℝ) - 1) ≤ 1 := by rw [div_le_one hN1]; linarith
  have h0 : 0 ≤ sigma2 / n := div_nonneg hs (Nat.cast_nonneg _)
  unfold srswrVar; nlinarith

theorem srs_lt_srswr {N n : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N) {sigma2 : ℝ} (hs : 0 < sigma2) :
    (((N : ℝ) - n) / ((N : ℝ) - 1)) * (sigma2 / n) < srswrVar n sigma2 := by
  have hN1 := natCast_sub_one_pos hN
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : ((N : ℝ) - n) / ((N : ℝ) - 1) < 1 := by rw [div_lt_one hN1]; linarith
  have h0 : 0 < sigma2 / n := div_pos hs (by linarith)
  unfold srswrVar; nlinarith

/-- The exact SRSWOR / SRSWR design-variance ratio is (N - n) / (N - 1). -/
theorem srs_srswr_ratio {N n : ℕ} (hn : 1 ≤ n) {sigma2 : ℝ} (hs : sigma2 ≠ 0) :
    ((((N : ℝ) - n) / ((N : ℝ) - 1)) * (sigma2 / n)) / srswrVar n sigma2 =
      ((N : ℝ) - n) / ((N : ℝ) - 1) := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold srswrVar
  rw [mul_div_assoc, div_self (div_ne_zero hs hnr), mul_one]

/-- For a single draw (n = 1) both designs coincide. -/
theorem srs_eq_srswr_one {N : ℕ} (hN : 2 ≤ N) (sigma2 : ℝ) :
    (((N : ℝ) - (1 : ℕ)) / ((N : ℝ) - 1)) * (sigma2 / (1 : ℕ)) = srswrVar 1 sigma2 := by
  have hN1 := (natCast_sub_one_pos hN).ne'
  unfold srswrVar; push_cast; rw [div_self hN1]; ring

/-- **Strict SRSWOR dominance on the actual design**: for 2 ≤ n ≤ N and S^2 > 0. -/
theorem srs_design_lt_srswr {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (y : Fin N → ℝ)
    (hS : 0 < popS2 y) :
    srsE N n (fun s => (sampMean n y s - popMean y) ^ 2) < srswrVar n (popSigma2 y) := by
  have hN : 2 ≤ N := by omega
  have hsig : 0 < popSigma2 y := by
    unfold popSigma2
    have := natCast_sub_one_pos hN
    have := natCast_pos_of_ne (show N ≠ 0 by omega)
    positivity
  rw [srs_var_sigma (by omega) hnN hN]; exact srs_lt_srswr hn hN hsig

theorem srs_design_le_srswr {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (y : Fin N → ℝ) :
    srsE N n (fun s => (sampMean n y s - popMean y) ^ 2) ≤ srswrVar n (popSigma2 y) := by
  have hN : 2 ≤ N ∨ N = 1 := by omega
  rcases hN with hN | hN
  · rw [srs_var_sigma hn hnN hN]; exact srs_le_srswr hn hN (popSigma2_nonneg y hN)
  · subst hN
    have : n = 1 := by omega
    subst this
    rw [srs_var_census]; unfold srswrVar popSigma2; simp

/-- Second design moment: E ybar_s^2 = (1 - f) S^2 / n + mu^2. -/
theorem srs_second_moment {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (y : Fin N → ℝ) :
    srsE N n (fun s => sampMean n y s ^ 2) = srsVar N n (popS2 y) + popMean y ^ 2 := by
  have h := srs_var_fpc hn hnN y
  have hexp : (fun s => (sampMean n y s - popMean y) ^ 2) =
      fun s => sampMean n y s ^ 2 + ((-2 * popMean y) * sampMean n y s + popMean y ^ 2) := by
    funext s; ring
  rw [hexp, srsE_add, srsE_add, srsE_mul_left, srsE_const hnN, srs_mean_unbiased hn hnN] at h
  linarith

/-- Sum of squares inside a sample of size n. -/
theorem sum_sq_dev_sample {N n : ℕ} (y : Fin N → ℝ) {s : Finset (Fin N)} (hs : s.card = n)
    (hn : n ≠ 0) :
    ∑ i ∈ s, (y i - sampMean n y s) ^ 2 = ∑ i ∈ s, y i ^ 2 - n * sampMean n y s ^ 2 := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have : ∀ i, (y i - sampMean n y s) ^ 2 =
      y i ^ 2 + (-2 * sampMean n y s) * y i + sampMean n y s ^ 2 := by intro i; ring
  simp_rw [this]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, hs, nsmul_eq_mul]
  unfold sampMean; field_simp; ring

theorem srsE_sum_sq {N n : ℕ} (hnN : n ≤ N) (hN : 1 ≤ N) (y : Fin N → ℝ) :
    srsE N n (fun s => ∑ i ∈ s, y i ^ 2) = (n / N) * ∑ i, y i ^ 2 :=
  srsE_lin hN hnN (fun i => y i ^ 2)

/-- **Unbiasedness of the SRSWOR sample variance**: E s_s^2 = S^2 for 2 ≤ n ≤ N. -/
theorem srs_sampVar_unbiased {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (y : Fin N → ℝ) :
    srsE N n (sampVar n y) = popS2 y := by
  have hN : 2 ≤ N := by omega
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := (natCast_sub_one_pos hn).ne'
  have hNr := (natCast_pos_of_ne (show N ≠ 0 by omega)).ne'
  have hcongr : srsE N n (sampVar n y) = srsE N n (fun s =>
      (1 / ((n : ℝ) - 1)) * ((∑ i ∈ s, y i ^ 2) + (-(n : ℝ)) * sampMean n y s ^ 2)) := by
    apply srsE_congr
    intro s hs
    rw [mem_srsSet] at hs
    unfold sampVar; rw [sum_sq_dev_sample y hs (by omega)]; ring
  rw [hcongr, srsE_mul_left, srsE_add, srsE_mul_left, srsE_sum_sq hnN (by omega),
    srs_second_moment (by omega) hnN, sum_sq_eq_popS2 y hN]
  unfold srsVar samplingFrac
  field_simp; ring

/-- The variance estimator (1 - f) s^2 / n is unbiased for the SRSWOR variance. -/
theorem srs_varEst_unbiased {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (y : Fin N → ℝ) :
    srsE N n (fun s => srsVar N n (sampVar n y s)) = srsVar N n (popS2 y) := by
  have e : (fun s => srsVar N n (sampVar n y s)) =
      fun s => ((1 - samplingFrac N n) / n) * sampVar n y s := by
    funext s; unfold srsVar; ring
  rw [e, srsE_mul_left, srs_sampVar_unbiased hn hnN]; unfold srsVar; ring

/-- The variance estimator is also unbiased for the mean-squared error of ybar_s. -/
theorem srs_varEst_unbiased_mse {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (y : Fin N → ℝ) :
    srsE N n (fun s => srsVar N n (sampVar n y s)) =
      srsE N n (fun s => (sampMean n y s - popMean y) ^ 2) := by
  rw [srs_varEst_unbiased hn hnN, srs_var_fpc (by omega) hnN]

theorem sampVar_shift {N n : ℕ} (y : Fin N → ℝ) (c : ℝ) {s : Finset (Fin N)} (hs : s.card = n)
    (hn : n ≠ 0) : sampVar n (fun i => y i + c) s = sampVar n y s := by
  unfold sampVar; rw [sampMean_shift y c hs hn]
  congr 1; refine sum_congr rfl fun i _ => ?_; ring

theorem sampVar_nonneg {N n : ℕ} (hn : 1 ≤ n) (y : Fin N → ℝ) (s : Finset (Fin N)) :
    0 ≤ sampVar n y s := by
  unfold sampVar
  have : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact mul_nonneg (by positivity) (sum_nonneg fun i _ => sq_nonneg _)

theorem srsVar_antitone {N n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hN : N ≠ 0) {S2 : ℝ}
    (hS : 0 ≤ S2) : srsVar N m S2 ≤ srsVar N n S2 := by
  have hNp := natCast_pos_of_ne hN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  rw [srsVar_fpc_form N m S2 hN, srsVar_fpc_form N n S2 hN]
  rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (mul_pos hNp (by linarith : (0 : ℝ) < m)) (mul_pos hNp (by linarith : (0 : ℝ) < n))]
  have : 0 ≤ S2 * N * (m - n) * N := by
    apply mul_nonneg (mul_nonneg (mul_nonneg hS hNp.le) (by linarith)) hNp.le
  nlinarith


/-! ## 2. General probability designs: Horvitz-Thompson, Sen-Yates-Grundy, Hajek -/

/-- Design expectation sum_s p(s) f(s) over all subsets s of the population. -/
def designE {N : ℕ} (p : Finset (Fin N) → ℝ) (f : Finset (Fin N) → ℝ) : ℝ := ∑ s, p s * f s

/-- First-order inclusion probability pi_i = sum_{s ∋ i} p(s). -/
def incl {N : ℕ} (p : Finset (Fin N) → ℝ) (i : Fin N) : ℝ := ∑ s, if i ∈ s then p s else 0

/-- Second-order inclusion probability pi_ij = sum_{s ∋ i, j} p(s). -/
def incl2 {N : ℕ} (p : Finset (Fin N) → ℝ) (i j : Fin N) : ℝ :=
  ∑ s, if i ∈ s ∧ j ∈ s then p s else 0

/-- Horvitz-Thompson total sum_{i in s} y_i / pi_i. -/
def htTotal {N : ℕ} (pi y : Fin N → ℝ) (s : Finset (Fin N)) : ℝ := ∑ i ∈ s, y i / pi i

/-- Horvitz-Thompson variance sum_i sum_j (pi_ij - pi_i pi_j) (y_i / pi_i) (y_j / pi_j). -/
def htVar {N : ℕ} (p : Finset (Fin N) → ℝ) (y : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, (incl2 p i j - incl p i * incl p j) * (y i / incl p i) * (y j / incl p j)

/-- Sen-Yates-Grundy form (1/2) sum_i sum_j (pi_i pi_j - pi_ij) (y_i / pi_i - y_j / pi_j)^2. -/
def sygVar {N : ℕ} (p : Finset (Fin N) → ℝ) (y : Fin N → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, (incl p i * incl p j - incl2 p i j) * (y i / incl p i - y j / incl p j) ^ 2

/-- Hajek ratio mean (sum_{i in s} y_i / pi_i) / (sum_{i in s} 1 / pi_i). -/
def hajek {N : ℕ} (pi y : Fin N → ℝ) (s : Finset (Fin N)) : ℝ :=
  (∑ i ∈ s, y i / pi i) / (∑ i ∈ s, 1 / pi i)

/-- Fixed-size design: every sample of positive probability has exactly n units. -/
def FixedSize {N : ℕ} (p : Finset (Fin N) → ℝ) (n : ℕ) : Prop := ∀ s, p s ≠ 0 → s.card = n

theorem sum_mem_eq_ite {N : ℕ} (s : Finset (Fin N)) (a : Fin N → ℝ) :
    ∑ i ∈ s, a i = ∑ i, if i ∈ s then a i else 0 := by
  rw [sum_ite_mem, univ_inter]

theorem designE_add {N : ℕ} (p f g : Finset (Fin N) → ℝ) :
    designE p (fun s => f s + g s) = designE p f + designE p g := by
  unfold designE; rw [← sum_add_distrib]; refine sum_congr rfl fun s _ => ?_; ring

theorem designE_mul_left {N : ℕ} (p f : Finset (Fin N) → ℝ) (a : ℝ) :
    designE p (fun s => a * f s) = a * designE p f := by
  unfold designE; rw [mul_sum]; refine sum_congr rfl fun s _ => ?_; ring

theorem designE_const {N : ℕ} (p : Finset (Fin N) → ℝ) (hp1 : ∑ s, p s = 1) (c : ℝ) :
    designE p (fun _ => c) = c := by
  unfold designE; rw [← sum_mul, hp1, one_mul]

theorem designE_nonneg {N : ℕ} {p f : Finset (Fin N) → ℝ} (hp : ∀ s, 0 ≤ p s)
    (hf : ∀ s, 0 ≤ f s) : 0 ≤ designE p f :=
  sum_nonneg fun s _ => mul_nonneg (hp s) (hf s)

theorem incl_nonneg {N : ℕ} {p : Finset (Fin N) → ℝ} (hp : ∀ s, 0 ≤ p s) (i : Fin N) :
    0 ≤ incl p i :=
  sum_nonneg fun s _ => by split_ifs; exacts [hp s, le_rfl]

theorem incl_le_one {N : ℕ} {p : Finset (Fin N) → ℝ} (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (i : Fin N) : incl p i ≤ 1 := by
  rw [← hp1]; unfold incl
  exact sum_le_sum fun s _ => by split_ifs; exacts [le_rfl, hp s]

theorem incl2_self {N : ℕ} (p : Finset (Fin N) → ℝ) (i : Fin N) : incl2 p i i = incl p i := by
  unfold incl2 incl; simp only [and_self]

theorem incl2_comm {N : ℕ} (p : Finset (Fin N) → ℝ) (i j : Fin N) : incl2 p i j = incl2 p j i := by
  unfold incl2; refine sum_congr rfl fun s _ => ?_
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi, hj]

theorem incl2_le_incl {N : ℕ} {p : Finset (Fin N) → ℝ} (hp : ∀ s, 0 ≤ p s) (i j : Fin N) :
    incl2 p i j ≤ incl p i := by
  unfold incl2 incl
  refine sum_le_sum fun s _ => ?_
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s <;> simp [hi, hj, hp s]
  · simp [hi]

/-- First design moment of a linear statistic: E sum_{i in s} a_i = sum_i pi_i a_i. -/
theorem design_lin {N : ℕ} (p : Finset (Fin N) → ℝ) (a : Fin N → ℝ) :
    designE p (fun s => ∑ i ∈ s, a i) = ∑ i, incl p i * a i := by
  unfold designE incl
  simp_rw [sum_mem_eq_ite _ a, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]; refine sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

/-- Second design moment: E (sum_{i in s} a_i)^2 = sum_i sum_j pi_ij a_i a_j. -/
theorem design_sq {N : ℕ} (p : Finset (Fin N) → ℝ) (a : Fin N → ℝ) :
    designE p (fun s => (∑ i ∈ s, a i) ^ 2) = ∑ i, ∑ j, incl2 p i j * (a i * a j) := by
  unfold designE incl2
  have hsq : ∀ s : Finset (Fin N), (∑ i ∈ s, a i) ^ 2 =
      ∑ i, ∑ j, if i ∈ s ∧ j ∈ s then a i * a j else 0 := by
    intro s
    rw [sq, sum_mul_sum, sum_mem_eq_ite s (fun i => ∑ j ∈ s, a i * a j)]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s
    · simp only [hi, true_and, ↓reduceIte]; exact sum_mem_eq_ite s (fun j => a i * a j)
    · simp [hi]
  simp_rw [hsq, mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]; refine sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

/-- Row sums of pi_ij: sum_j pi_ij = sum_{s ∋ i} p(s) |s|. -/
theorem sum_incl2_row {N : ℕ} (p : Finset (Fin N) → ℝ) (i : Fin N) :
    ∑ j, incl2 p i j = ∑ s, if i ∈ s then p s * s.card else 0 := by
  unfold incl2; rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
  by_cases hi : i ∈ s
  · simp only [hi, true_and, ↓reduceIte]
    rw [← sum_mem_eq_ite s (fun _ => p s), sum_const, nsmul_eq_mul]; ring
  · simp [hi]

/-- Fixed-size designs: sum_j pi_ij = n pi_i. -/
theorem sum_incl2_row_fixed {N n : ℕ} {p : Finset (Fin N) → ℝ} (hfix : FixedSize p n)
    (i : Fin N) : ∑ j, incl2 p i j = n * incl p i := by
  rw [sum_incl2_row]; unfold incl; rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
  by_cases hi : i ∈ s
  · simp only [hi, ↓reduceIte]
    by_cases hp : p s = 0
    · simp [hp]
    · rw [hfix s hp]; ring
  · simp [hi]

/-- Fixed-size designs: sum_{j ≠ i} pi_ij = (n - 1) pi_i. -/
theorem sum_incl2_offdiag_fixed {N n : ℕ} {p : Finset (Fin N) → ℝ} (hfix : FixedSize p n)
    (i : Fin N) : ∑ j ∈ univ.erase i, incl2 p i j = ((n : ℝ) - 1) * incl p i := by
  have h := sum_incl2_row_fixed hfix i
  rw [← add_sum_erase _ _ (mem_univ i), incl2_self] at h
  linarith

/-- Fixed-size designs: the inclusion probabilities sum to n. -/
theorem sum_incl_fixed {N n : ℕ} {p : Finset (Fin N) → ℝ} (hfix : FixedSize p n)
    (hp1 : ∑ s, p s = 1) : ∑ i, incl p i = n := by
  have h := design_lin p (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [← h]; unfold designE
  have e : ∀ s, p s * ∑ _i ∈ s, (1 : ℝ) = p s * n := by
    intro s
    by_cases hp : p s = 0
    · simp [hp]
    · rw [sum_const, hfix s hp, nsmul_eq_mul, mul_one]
  simp_rw [e]; rw [← sum_mul, hp1, one_mul]

/-- Fixed-size designs: the rows of Delta_ij = pi_ij - pi_i pi_j sum to zero. -/
theorem sum_delta_row_fixed {N n : ℕ} {p : Finset (Fin N) → ℝ} (hfix : FixedSize p n)
    (hp1 : ∑ s, p s = 1) (i : Fin N) :
    ∑ j, (incl2 p i j - incl p i * incl p j) = 0 := by
  rw [sum_sub_distrib, sum_incl2_row_fixed hfix, ← mul_sum, sum_incl_fixed hfix hp1]; ring

theorem sum_delta_col_fixed {N n : ℕ} {p : Finset (Fin N) → ℝ} (hfix : FixedSize p n)
    (hp1 : ∑ s, p s = 1) (j : Fin N) :
    ∑ i, (incl2 p i j - incl p i * incl p j) = 0 := by
  have h := sum_delta_row_fixed hfix hp1 j
  rw [← h]; refine sum_congr rfl fun i _ => ?_; rw [incl2_comm]; ring

/-- **Horvitz-Thompson unbiasedness**: sum_s p(s) sum_{i in s} y_i / pi_i = sum_i y_i. -/
theorem ht_unbiased {N : ℕ} (p : Finset (Fin N) → ℝ) (hpi : ∀ i, incl p i ≠ 0) (y : Fin N → ℝ) :
    designE p (htTotal (incl p) y) = popTotal y := by
  have h := design_lin p (fun i => y i / incl p i)
  unfold htTotal; rw [h]; unfold popTotal
  refine sum_congr rfl fun i _ => ?_
  have := hpi i; field_simp

theorem ht_unbiased_mean {N : ℕ} (p : Finset (Fin N) → ℝ) (hpi : ∀ i, incl p i ≠ 0)
    (y : Fin N → ℝ) : designE p (fun s => htTotal (incl p) y s / N) = popMean y := by
  have e : (fun s => htTotal (incl p) y s / N) = fun s => (1 / (N : ℝ)) * htTotal (incl p) y s := by
    funext s; ring
  rw [e, designE_mul_left, ht_unbiased p hpi]; unfold popMean; ring

/-- **Horvitz-Thompson variance formula**. -/
theorem ht_var_formula {N : ℕ} (p : Finset (Fin N) → ℝ) (hp1 : ∑ s, p s = 1)
    (hpi : ∀ i, incl p i ≠ 0) (y : Fin N → ℝ) :
    designE p (fun s => (htTotal (incl p) y s - popTotal y) ^ 2) = htVar p y := by
  have hT2 := design_sq p (fun i => y i / incl p i)
  have hT1 := ht_unbiased p hpi y
  unfold htTotal at hT1
  have hexp : (fun s => (htTotal (incl p) y s - popTotal y) ^ 2) = fun s =>
      (∑ i ∈ s, y i / incl p i) ^ 2 +
        ((-2 * popTotal y) * (∑ i ∈ s, y i / incl p i) + popTotal y ^ 2) := by
    funext s; unfold htTotal; ring
  have hY : htVar p y = ∑ i, ∑ j, incl2 p i j * (y i / incl p i * (y j / incl p j)) -
      popTotal y ^ 2 := by
    unfold htVar
    rw [popTotal, sq, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := hpi i; have := hpi j
    field_simp
  rw [hexp, designE_add, designE_add, designE_mul_left, designE_const p hp1, hT2, hT1, hY]
  ring

theorem htVar_nonneg {N : ℕ} {p : Finset (Fin N) → ℝ} (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (hpi : ∀ i, incl p i ≠ 0) (y : Fin N → ℝ) : 0 ≤ htVar p y := by
  rw [← ht_var_formula p hp1 hpi]; exact designE_nonneg hp fun s => sq_nonneg _

/-- Algebraic core of the SYG identity: zero row and column sums turn a quadratic form into
minus one half of a sum of squared differences. -/
theorem syg_algebra {N : ℕ} (D : Fin N → Fin N → ℝ) (hrow : ∀ i, ∑ j, D i j = 0)
    (hcol : ∀ j, ∑ i, D i j = 0) (a : Fin N → ℝ) :
    ∑ i, ∑ j, D i j * a i * a j = -(1 / 2) * ∑ i, ∑ j, D i j * (a i - a j) ^ 2 := by
  have h1 : ∑ i, ∑ j, D i j * a i ^ 2 = 0 := by
    refine sum_eq_zero fun i _ => ?_; rw [← sum_mul, hrow i, zero_mul]
  have h2 : ∑ i, ∑ j, D i j * a j ^ 2 = 0 := by
    rw [sum_comm]; refine sum_eq_zero fun j _ => ?_; rw [← sum_mul, hcol j, zero_mul]
  have h3 : ∑ i, ∑ j, D i j * (a i - a j) ^ 2 = ∑ i, ∑ j, D i j * a i ^ 2 -
      2 * ∑ i, ∑ j, D i j * a i * a j + ∑ i, ∑ j, D i j * a j ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
    ring
  rw [h3, h1, h2]; ring

/-- **Sen-Yates-Grundy variance identity** for fixed-size designs. -/
theorem syg_identity {N n : ℕ} {p : Finset (Fin N) → ℝ} (hfix : FixedSize p n)
    (hp1 : ∑ s, p s = 1) (y : Fin N → ℝ) : htVar p y = sygVar p y := by
  have h := syg_algebra (fun i j => incl2 p i j - incl p i * incl p j)
    (sum_delta_row_fixed hfix hp1) (sum_delta_col_fixed hfix hp1) (fun i => y i / incl p i)
  have e : ∑ i, ∑ j, (incl p i * incl p j - incl2 p i j) * (y i / incl p i - y j / incl p j) ^ 2 =
      -∑ i, ∑ j, (incl2 p i j - incl p i * incl p j) * (y i / incl p i - y j / incl p j) ^ 2 := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]; refine sum_congr rfl fun j _ => ?_; ring
  unfold htVar sygVar; rw [e, h]; ring

/-- HT design variance in SYG form. -/
theorem ht_var_syg {N n : ℕ} {p : Finset (Fin N) → ℝ} (hfix : FixedSize p n)
    (hp1 : ∑ s, p s = 1) (hpi : ∀ i, incl p i ≠ 0) (y : Fin N → ℝ) :
    designE p (fun s => (htTotal (incl p) y s - popTotal y) ^ 2) = sygVar p y := by
  rw [ht_var_formula p hp1 hpi, syg_identity hfix hp1]

/-- Under the SYG condition pi_ij ≤ pi_i pi_j (i ≠ j) the SYG form is nonnegative termwise. -/
theorem sygVar_nonneg {N : ℕ} {p : Finset (Fin N) → ℝ}
    (hcond : ∀ i j, i ≠ j → incl2 p i j ≤ incl p i * incl p j) (y : Fin N → ℝ) :
    0 ≤ sygVar p y := by
  unfold sygVar
  refine mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
  by_cases hij : i = j
  · subst hij; simp
  · exact mul_nonneg (by linarith [hcond i j hij]) (sq_nonneg _)

/-- In a fixed-size design with y_i = c pi_i, every sample of positive probability gives
T_HT(s) = c n. -/
theorem ht_proportional_sample {N n : ℕ} {p : Finset (Fin N) → ℝ} (hfix : FixedSize p n)
    (hpi : ∀ i, incl p i ≠ 0) (c : ℝ) {s : Finset (Fin N)} (hs : p s ≠ 0) :
    htTotal (incl p) (fun i => c * incl p i) s = c * n := by
  unfold htTotal
  have e : ∀ i ∈ s, c * incl p i / incl p i = c := fun i _ => by
    have := hpi i; field_simp
  rw [sum_congr rfl e, sum_const, hfix s hs, nsmul_eq_mul]; ring

/-- ... and c n is exactly the population total. -/
theorem ht_proportional_total {N n : ℕ} {p : Finset (Fin N) → ℝ} (hfix : FixedSize p n)
    (hp1 : ∑ s, p s = 1) (c : ℝ) : popTotal (fun i => c * incl p i) = c * n := by
  unfold popTotal; rw [← mul_sum, sum_incl_fixed hfix hp1]

/-- **Zero-variance theorem**: exact PPS proportionality makes the HT estimator exact. -/
theorem ht_proportional_exact {N n : ℕ} {p : Finset (Fin N) → ℝ} (hfix : FixedSize p n)
    (hp1 : ∑ s, p s = 1) (hpi : ∀ i, incl p i ≠ 0) (c : ℝ) {s : Finset (Fin N)} (hs : p s ≠ 0) :
    htTotal (incl p) (fun i => c * incl p i) s = popTotal (fun i => c * incl p i) := by
  rw [ht_proportional_sample hfix hpi c hs, ht_proportional_total hfix hp1]

theorem syg_proportional_zero {N : ℕ} (p : Finset (Fin N) → ℝ) (hpi : ∀ i, incl p i ≠ 0)
    (c : ℝ) : sygVar p (fun i => c * incl p i) = 0 := by
  unfold sygVar
  have e : ∀ i j, (incl p i * incl p j - incl2 p i j) *
      (c * incl p i / incl p i - c * incl p j / incl p j) ^ 2 = 0 := by
    intro i j
    have := hpi i; have := hpi j
    rw [mul_div_assoc, mul_div_assoc, div_self (hpi i), div_self (hpi j)]; ring
  simp only [e, sum_const_zero, mul_zero]

theorem ht_var_proportional_zero {N n : ℕ} {p : Finset (Fin N) → ℝ} (hfix : FixedSize p n)
    (hp1 : ∑ s, p s = 1) (hpi : ∀ i, incl p i ≠ 0) (c : ℝ) :
    htVar p (fun i => c * incl p i) = 0 := by
  rw [syg_identity hfix hp1, syg_proportional_zero p hpi]

theorem ht_design_var_proportional_zero {N n : ℕ} {p : Finset (Fin N) → ℝ} (hfix : FixedSize p n)
    (hp1 : ∑ s, p s = 1) (hpi : ∀ i, incl p i ≠ 0) (c : ℝ) :
    designE p (fun s => (htTotal (incl p) (fun i => c * incl p i) s -
      popTotal (fun i => c * incl p i)) ^ 2) = 0 := by
  rw [ht_var_formula p hp1 hpi, ht_var_proportional_zero hfix hp1 hpi]

theorem htTotal_add {N : ℕ} (pi y z : Fin N → ℝ) (s : Finset (Fin N)) :
    htTotal pi (fun i => y i + z i) s = htTotal pi y s + htTotal pi z s := by
  unfold htTotal; rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_; ring

theorem htTotal_smul {N : ℕ} (pi y : Fin N → ℝ) (a : ℝ) (s : Finset (Fin N)) :
    htTotal pi (fun i => a * y i) s = a * htTotal pi y s := by
  unfold htTotal; rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; ring

/-! ### Hajek estimator -/

theorem hajek_den_pos {N : ℕ} {pi : Fin N → ℝ} (hpi : ∀ i, 0 < pi i) {s : Finset (Fin N)}
    (hs : s.Nonempty) : 0 < ∑ i ∈ s, 1 / pi i :=
  sum_pos (fun i _ => one_div_pos.mpr (hpi i)) hs

/-- Hajek shift equivariance: ybar_H(y + c) = ybar_H(y) + c. -/
theorem hajek_shift {N : ℕ} (pi y : Fin N → ℝ) (c : ℝ) {s : Finset (Fin N)}
    (hden : ∑ i ∈ s, 1 / pi i ≠ 0) : hajek pi (fun i => y i + c) s = hajek pi y s + c := by
  unfold hajek
  have e : ∑ i ∈ s, (y i + c) / pi i = ∑ i ∈ s, y i / pi i + c * ∑ i ∈ s, 1 / pi i := by
    rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_; ring
  rw [e]; field_simp

/-- Hajek scale equivariance: ybar_H(a y) = a ybar_H(y). -/
theorem hajek_smul {N : ℕ} (pi y : Fin N → ℝ) (a : ℝ) (s : Finset (Fin N)) :
    hajek pi (fun i => a * y i) s = a * hajek pi y s := by
  unfold hajek
  have e : ∑ i ∈ s, a * y i / pi i = a * ∑ i ∈ s, y i / pi i := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; ring
  rw [e, mul_div_assoc]

/-- Hajek exactness on constant populations. -/
theorem hajek_const {N : ℕ} (pi : Fin N → ℝ) (c : ℝ) {s : Finset (Fin N)}
    (hden : ∑ i ∈ s, 1 / pi i ≠ 0) : hajek pi (fun _ => c) s = c := by
  have h := hajek_shift pi (fun _ => 0) c hden
  have h0 : hajek pi (fun _ => (0 : ℝ)) s = 0 := by unfold hajek; simp
  simp only [zero_add] at h; rw [h, h0, zero_add]

theorem hajek_affine {N : ℕ} (pi y : Fin N → ℝ) (a c : ℝ) {s : Finset (Fin N)}
    (hden : ∑ i ∈ s, 1 / pi i ≠ 0) :
    hajek pi (fun i => a * y i + c) s = a * hajek pi y s + c := by
  rw [hajek_shift pi (fun i => a * y i) c hden, hajek_smul]

/-- The Hajek estimator is a weighted average: bounded above by any upper bound on the sample. -/
theorem hajek_le_of_le {N : ℕ} {pi : Fin N → ℝ} (hpi : ∀ i, 0 < pi i) (y : Fin N → ℝ) {M : ℝ}
    {s : Finset (Fin N)} (hs : s.Nonempty) (hM : ∀ i ∈ s, y i ≤ M) : hajek pi y s ≤ M := by
  have hd := hajek_den_pos hpi hs
  unfold hajek; rw [div_le_iff₀ hd, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have := hpi i; rw [div_eq_mul_one_div (y i)]
  exact mul_le_mul_of_nonneg_right (hM i hi) (one_div_pos.mpr this).le

theorem le_hajek_of_le {N : ℕ} {pi : Fin N → ℝ} (hpi : ∀ i, 0 < pi i) (y : Fin N → ℝ) {m : ℝ}
    {s : Finset (Fin N)} (hs : s.Nonempty) (hm : ∀ i ∈ s, m ≤ y i) : m ≤ hajek pi y s := by
  have hd := hajek_den_pos hpi hs
  unfold hajek; rw [le_div_iff₀ hd, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have := hpi i; rw [div_eq_mul_one_div (y i)]
  exact mul_le_mul_of_nonneg_right (hm i hi) (one_div_pos.mpr this).le

/-- HT on a constant population: T_HT / N = c * (sum_{i in s} 1 / pi_i) / N. -/
theorem ht_const {N : ℕ} (pi : Fin N → ℝ) (c : ℝ) (s : Finset (Fin N)) :
    htTotal pi (fun _ => c) s = c * ∑ i ∈ s, 1 / pi i := by
  unfold htTotal; rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; ring

/-- On a constant population the HT mean is exact iff sum_{i in s} 1 / pi_i = N (c ≠ 0). -/
theorem ht_const_exact_iff {N : ℕ} (hN : N ≠ 0) (pi : Fin N → ℝ) {c : ℝ} (hc : c ≠ 0)
    (s : Finset (Fin N)) : htTotal pi (fun _ => c) s / N = c ↔ ∑ i ∈ s, 1 / pi i = N := by
  have hNr := (natCast_pos_of_ne hN).ne'
  rw [ht_const, div_eq_iff hNr]
  constructor
  · intro h; have := mul_left_cancel₀ hc (h.trans (by ring : c * N = c * N)); exact this
  · intro h; rw [h]

/-! ### Two-point designs -/

/-- The design putting mass alpha on A and beta on B. -/
def twoPoint {N : ℕ} (A B : Finset (Fin N)) (alpha beta : ℝ) (s : Finset (Fin N)) : ℝ :=
  (if s = A then alpha else 0) + (if s = B then beta else 0)

theorem twoPoint_sum {N : ℕ} (A B : Finset (Fin N)) (alpha beta : ℝ) :
    ∑ s, twoPoint A B alpha beta s = alpha + beta := by
  unfold twoPoint; rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']; simp

theorem incl_twoPoint {N : ℕ} {A B : Finset (Fin N)} (hAB : A ≠ B) (alpha beta : ℝ) (i : Fin N) :
    incl (twoPoint A B alpha beta) i = (if i ∈ A then alpha else 0) + (if i ∈ B then beta else 0) := by
  unfold incl twoPoint
  have e : ∀ s : Finset (Fin N), (if i ∈ s then (if s = A then alpha else 0) +
      (if s = B then beta else 0) else 0) =
      (if s = A then (if i ∈ s then alpha else 0) else 0) +
        (if s = B then (if i ∈ s then beta else 0) else 0) := by
    intro s
    by_cases hi : i ∈ s <;> by_cases hA : s = A <;> by_cases hB : s = B <;> simp_all
  rw [sum_congr rfl fun s _ => e s, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp

theorem twoPoint_fixed {N n : ℕ} {A B : Finset (Fin N)} (hA : A.card = n) (hB : B.card = n)
    (alpha beta : ℝ) : FixedSize (twoPoint A B alpha beta) n := by
  intro s hs
  unfold twoPoint at hs
  by_cases h1 : s = A
  · rw [h1, hA]
  · by_cases h2 : s = B
    · rw [h2, hB]
    · simp [h1, h2] at hs

/-! ## 3. Stratified random sampling and optimal allocation -/

/-- Stratified mean sum_h W_h ybar_h. -/
def stratMean {H : ℕ} (W ybar : Fin H → ℝ) : ℝ := ∑ h, W h * ybar h

/-- Stratified SRSWOR variance sum_h W_h^2 (1 - n_h / N_h) S_h^2 / n_h. -/
def stratVar {H : ℕ} (W Nh S2 nh : Fin H → ℝ) : ℝ := ∑ h, W h ^ 2 * (1 - nh h / Nh h) * S2 h / nh h

/-- Allocation-dependent part sum_h W_h^2 S_h^2 / n_h (S_h the stratum standard deviation). -/
def allocSum {H : ℕ} (W S nh : Fin H → ℝ) : ℝ := ∑ h, W h ^ 2 * S h ^ 2 / nh h

/-- Proportional allocation n_h = n W_h. -/
def propAlloc {H : ℕ} (n : ℝ) (W : Fin H → ℝ) (h : Fin H) : ℝ := n * W h

/-- Neyman allocation n_h = n W_h S_h / sum_k W_k S_k. -/
def neymanAlloc {H : ℕ} (n : ℝ) (W S : Fin H → ℝ) (h : Fin H) : ℝ :=
  n * (W h * S h) / ∑ k, W k * S k

/-- Cost-optimal allocation n_h = C (W_h S_h / sqrt c_h) / sum_k W_k S_k sqrt c_k. -/
def costAlloc {H : ℕ} (C : ℝ) (W S c : Fin H → ℝ) (h : Fin H) : ℝ :=
  C * (W h * S h / Real.sqrt (c h)) / ∑ k, W k * S k * Real.sqrt (c k)

/-- Stratum-wise SRSWOR expectation of the stratified mean is the stratified population mean. -/
theorem strat_mean_unbiased {H : ℕ} (Nst nst : Fin H → ℕ) (y : (h : Fin H) → Fin (Nst h) → ℝ)
    (W : Fin H → ℝ) (hn : ∀ h, 1 ≤ nst h) (hnN : ∀ h, nst h ≤ Nst h) :
    ∑ h, W h * srsE (Nst h) (nst h) (sampMean (nst h) (y h)) =
      stratMean W (fun h => popMean (y h)) := by
  unfold stratMean
  exact sum_congr rfl fun h _ => by rw [srs_mean_unbiased (hn h) (hnN h)]

/-- With independent SRSWOR in each stratum, sum_h W_h^2 Var_h(ybar_h) is the stratified
variance formula. -/
theorem strat_var_exact {H : ℕ} (Nst nst : Fin H → ℕ) (y : (h : Fin H) → Fin (Nst h) → ℝ)
    (W : Fin H → ℝ) (hn : ∀ h, 1 ≤ nst h) (hnN : ∀ h, nst h ≤ Nst h) :
    ∑ h, W h ^ 2 * srsE (Nst h) (nst h) (fun s => (sampMean (nst h) (y h) s - popMean (y h)) ^ 2) =
      stratVar W (fun h => (Nst h : ℝ)) (fun h => popS2 (y h)) (fun h => (nst h : ℝ)) := by
  unfold stratVar
  refine sum_congr rfl fun h _ => ?_
  rw [srs_var_fpc (hn h) (hnN h)]; unfold srsVar samplingFrac; ring

/-- Stratified variance = sum W_h^2 S_h^2 / n_h - (1 / N) sum W_h S_h^2 when N_h = W_h N. -/
theorem stratVar_decomp {H : ℕ} (W Nh S2 nh : Fin H → ℝ) (N : ℝ) (hN : N ≠ 0)
    (hW : ∀ h, W h ≠ 0) (hNh : ∀ h, Nh h = W h * N) (hn : ∀ h, nh h ≠ 0) :
    stratVar W Nh S2 nh = ∑ h, W h ^ 2 * S2 h / nh h - (1 / N) * ∑ h, W h * S2 h := by
  unfold stratVar
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [hNh h]; have := hW h; have := hn h
  field_simp

theorem stratVar_decomp_sd {H : ℕ} (W Nh S nh : Fin H → ℝ) (N : ℝ) (hN : N ≠ 0)
    (hW : ∀ h, W h ≠ 0) (hNh : ∀ h, Nh h = W h * N) (hn : ∀ h, nh h ≠ 0) :
    stratVar W Nh (fun h => S h ^ 2) nh = allocSum W S nh - (1 / N) * ∑ h, W h * S h ^ 2 := by
  rw [stratVar_decomp W Nh _ nh N hN hW hNh hn]; rfl

/-- **Proportional allocation**: Var_prop = ((1 - f) / n) sum W_h S_h^2. -/
theorem stratVar_prop {H : ℕ} (W Nh S2 : Fin H → ℝ) (n N : ℝ) (hn : n ≠ 0) (hN : N ≠ 0)
    (hW : ∀ h, W h ≠ 0) (hNh : ∀ h, Nh h = W h * N) :
    stratVar W Nh S2 (propAlloc n W) = ((1 - n / N) / n) * ∑ h, W h * S2 h := by
  unfold stratVar propAlloc
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [hNh h]; have := hW h
  field_simp

theorem allocSum_prop {H : ℕ} (W S : Fin H → ℝ) (n : ℝ) (hn : n ≠ 0) (hW : ∀ h, W h ≠ 0) :
    allocSum W S (propAlloc n W) = (1 / n) * ∑ h, W h * S h ^ 2 := by
  unfold allocSum propAlloc
  rw [mul_sum]; refine sum_congr rfl fun h _ => ?_
  have := hW h; field_simp

theorem stratVar_nonneg {H : ℕ} (W Nh S2 nh : Fin H → ℝ) (hS : ∀ h, 0 ≤ S2 h)
    (hn : ∀ h, 0 < nh h) (hnN : ∀ h, nh h ≤ Nh h) : 0 ≤ stratVar W Nh S2 nh := by
  unfold stratVar
  refine sum_nonneg fun h _ => ?_
  have hNh : 0 < Nh h := lt_of_lt_of_le (hn h) (hnN h)
  have : nh h / Nh h ≤ 1 := by rw [div_le_one hNh]; exact hnN h
  have := hS h; have := hn h
  apply div_nonneg _ this.le
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (hS h)

/-- Lagrange form of the Cauchy-Schwarz (Sedrakyan) gap:
sum a_h^2 / m_h - (sum a_h)^2 / sum m_h = sum m_h (a_h / m_h - A / T)^2. -/
theorem titu_gap {H : ℕ} (a m : Fin H → ℝ) (hm : ∀ h, 0 < m h) (hT : 0 < ∑ h, m h) :
    ∑ h, a h ^ 2 / m h - (∑ h, a h) ^ 2 / ∑ h, m h =
      ∑ h, m h * (a h / m h - (∑ k, a k) / ∑ k, m k) ^ 2 := by
  set A := ∑ k, a k with hA
  set T := ∑ k, m k with hTdef
  have e : ∀ h, m h * (a h / m h - A / T) ^ 2 =
      a h ^ 2 / m h + (-2 * (A / T)) * a h + (A / T) ^ 2 * m h := by
    intro h; have := (hm h).ne'; field_simp; ring
  rw [sum_congr rfl fun h _ => e h, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← hA, ← hTdef]
  have := hT.ne'
  field_simp; ring

/-- **Cauchy-Schwarz (Sedrakyan) inequality** (sum a)^2 / sum m ≤ sum a^2 / m. -/
theorem titu_le {H : ℕ} (a m : Fin H → ℝ) (hm : ∀ h, 0 < m h) (hT : 0 < ∑ h, m h) :
    (∑ h, a h) ^ 2 / ∑ h, m h ≤ ∑ h, a h ^ 2 / m h := by
  have g := titu_gap a m hm hT
  have : 0 ≤ ∑ h, m h * (a h / m h - (∑ k, a k) / ∑ k, m k) ^ 2 :=
    sum_nonneg fun h _ => mul_nonneg (hm h).le (sq_nonneg _)
  linarith

theorem titu_eq_iff {H : ℕ} (a m : Fin H → ℝ) (hm : ∀ h, 0 < m h) (hT : 0 < ∑ h, m h) :
    (∑ h, a h) ^ 2 / ∑ h, m h = ∑ h, a h ^ 2 / m h ↔
      ∀ h, a h / m h = (∑ k, a k) / ∑ k, m k := by
  have g := titu_gap a m hm hT
  have hnn : ∀ h ∈ (univ : Finset (Fin H)), 0 ≤ m h * (a h / m h - (∑ k, a k) / ∑ k, m k) ^ 2 :=
    fun h _ => mul_nonneg (hm h).le (sq_nonneg _)
  constructor
  · intro hEq
    have h0 : ∑ h, m h * (a h / m h - (∑ k, a k) / ∑ k, m k) ^ 2 = 0 := by linarith
    rw [sum_eq_zero_iff_of_nonneg hnn] at h0
    intro h
    have := h0 h (mem_univ h)
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (hm h).ne'
    · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
  · intro hall
    have h0 : ∑ h, m h * (a h / m h - (∑ k, a k) / ∑ k, m k) ^ 2 = 0 :=
      sum_eq_zero fun h _ => by rw [hall h]; ring
    linarith

theorem allocSum_eq_titu {H : ℕ} (W S nh : Fin H → ℝ) :
    allocSum W S nh = ∑ h, (W h * S h) ^ 2 / nh h := by
  unfold allocSum; refine sum_congr rfl fun h _ => ?_; ring

/-- **Neyman lower bound**: every positive allocation with sum n_h = n has
sum W_h^2 S_h^2 / n_h ≥ (sum W_h S_h)^2 / n. -/
theorem neyman_lower_bound {H : ℕ} (W S nh : Fin H → ℝ) (n : ℝ) (hpos : ∀ h, 0 < nh h)
    (hsum : ∑ h, nh h = n) (hn : 0 < n) : (∑ h, W h * S h) ^ 2 / n ≤ allocSum W S nh := by
  rw [allocSum_eq_titu, ← hsum]; exact titu_le _ nh hpos (hsum ▸ hn)

/-- Equality in the Neyman bound iff n_h = n W_h S_h / sum_k W_k S_k. -/
theorem neyman_eq_iff {H : ℕ} (W S nh : Fin H → ℝ) (n : ℝ) (hpos : ∀ h, 0 < nh h)
    (hsum : ∑ h, nh h = n) (hn : 0 < n) (hA : 0 < ∑ k, W k * S k) :
    allocSum W S nh = (∑ h, W h * S h) ^ 2 / n ↔ ∀ h, nh h = neymanAlloc n W S h := by
  rw [allocSum_eq_titu, eq_comm, ← hsum, titu_eq_iff _ nh hpos (hsum ▸ hn), hsum]
  refine forall_congr' fun h => ?_
  unfold neymanAlloc
  have := (hpos h).ne'; have := hA.ne'; have := hn.ne'
  constructor
  · intro e; field_simp at e ⊢; linarith
  · intro e
    have hws : W h * S h ≠ 0 := fun h0 => by
      rw [h0, mul_zero, zero_div] at e; exact (hpos h).ne' e
    rw [e]; field_simp; exact div_self hws

theorem neymanAlloc_sum {H : ℕ} (n : ℝ) (W S : Fin H → ℝ) (hA : ∑ k, W k * S k ≠ 0) :
    ∑ h, neymanAlloc n W S h = n := by
  unfold neymanAlloc; rw [← sum_div, ← mul_sum]; field_simp

theorem neymanAlloc_pos {H : ℕ} (n : ℝ) (W S : Fin H → ℝ) (hn : 0 < n) (hW : ∀ h, 0 < W h)
    (hS : ∀ h, 0 < S h) (h : Fin H) : 0 < neymanAlloc n W S h := by
  unfold neymanAlloc
  have : 0 < ∑ k, W k * S k := sum_pos (fun k _ => mul_pos (hW k) (hS k)) ⟨h, mem_univ h⟩
  have := hW h; have := hS h
  positivity

/-- The Neyman allocation attains the bound: allocSum = (sum W_h S_h)^2 / n. -/
theorem neyman_attains {H : ℕ} (W S : Fin H → ℝ) (n : ℝ) (hn : 0 < n) (hW : ∀ h, 0 < W h)
    (hS : ∀ h, 0 < S h) : allocSum W S (neymanAlloc n W S) = (∑ h, W h * S h) ^ 2 / n := by
  rcases isEmpty_or_nonempty (Fin H) with hH | ⟨⟨h0⟩⟩
  · simp [allocSum]
  have hA : 0 < ∑ k, W k * S k := sum_pos (fun k _ => mul_pos (hW k) (hS k)) ⟨h0, mem_univ h0⟩
  unfold allocSum neymanAlloc
  have e : ∀ h, W h ^ 2 * S h ^ 2 / (n * (W h * S h) / ∑ k, W k * S k) =
      (W h * S h) * (∑ k, W k * S k) / n := by
    intro h; have := (hW h).ne'; have := (hS h).ne'; have := hA.ne'; have := hn.ne'
    field_simp
  rw [sum_congr rfl fun h _ => e h, ← sum_div, ← sum_mul]; ring

/-- **Neyman optimality**: the Neyman allocation minimizes sum W_h^2 S_h^2 / n_h. -/
theorem neyman_optimal {H : ℕ} (W S nh : Fin H → ℝ) (n : ℝ) (hn : 0 < n) (hW : ∀ h, 0 < W h)
    (hS : ∀ h, 0 < S h) (hpos : ∀ h, 0 < nh h) (hsum : ∑ h, nh h = n) :
    allocSum W S (neymanAlloc n W S) ≤ allocSum W S nh := by
  rw [neyman_attains W S n hn hW hS]; exact neyman_lower_bound W S nh n hpos hsum hn

/-- Weighted variance identity sum W_h (S_h - Sbar)^2 = sum W_h S_h^2 - Sbar^2 (sum W = 1). -/
theorem weighted_var_identity {H : ℕ} (W S : Fin H → ℝ) (hW1 : ∑ h, W h = 1) :
    ∑ h, W h * (S h - ∑ k, W k * S k) ^ 2 = ∑ h, W h * S h ^ 2 - (∑ k, W k * S k) ^ 2 := by
  set Sb := ∑ k, W k * S k with hSb
  have e : ∀ h, W h * (S h - Sb) ^ 2 = W h * S h ^ 2 + (-2 * Sb) * (W h * S h) + Sb ^ 2 * W h := by
    intro h; ring
  rw [sum_congr rfl fun h _ => e h, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hW1,
    ← hSb]
  ring

/-- **Neyman vs proportional gap**: (1 / n) (sum W S^2 - (sum W S)^2) = (1 / n) Var_W(S). -/
theorem prop_minus_neyman {H : ℕ} (W S : Fin H → ℝ) (n : ℝ) (hn : n ≠ 0) (hW : ∀ h, W h ≠ 0)
    (hW1 : ∑ h, W h = 1) :
    allocSum W S (propAlloc n W) - (∑ h, W h * S h) ^ 2 / n =
      (1 / n) * ∑ h, W h * (S h - ∑ k, W k * S k) ^ 2 := by
  rw [allocSum_prop W S n hn hW, weighted_var_identity W S hW1]; field_simp

theorem neyman_le_prop {H : ℕ} (W S : Fin H → ℝ) (n : ℝ) (hn : 0 < n) (hW : ∀ h, 0 < W h)
    (hW1 : ∑ h, W h = 1) : (∑ h, W h * S h) ^ 2 / n ≤ allocSum W S (propAlloc n W) := by
  have g := prop_minus_neyman W S n hn.ne' (fun h => (hW h).ne') hW1
  have : 0 ≤ (1 / n) * ∑ h, W h * (S h - ∑ k, W k * S k) ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun h _ => mul_nonneg (hW h).le (sq_nonneg _))
  linarith

theorem all_eq_wmean_iff {H : ℕ} (W S : Fin H → ℝ) (hW1 : ∑ h, W h = 1) :
    (∀ h, S h = ∑ k, W k * S k) ↔ ∀ h k, S h = S k := by
  constructor
  · intro hall h k; rw [hall h, hall k]
  · intro hall h
    have : ∑ k, W k * S k = ∑ k, W k * S h := sum_congr rfl fun k _ => by rw [hall k h]
    rw [this, ← sum_mul, hW1, one_mul]

/-- Neyman equals proportional iff all stratum standard deviations are equal. -/
theorem neyman_eq_prop_iff {H : ℕ} (W S : Fin H → ℝ) (n : ℝ) (hn : 0 < n) (hW : ∀ h, 0 < W h)
    (hW1 : ∑ h, W h = 1) :
    (∑ h, W h * S h) ^ 2 / n = allocSum W S (propAlloc n W) ↔ ∀ h k, S h = S k := by
  have g := prop_minus_neyman W S n hn.ne' (fun h => (hW h).ne') hW1
  rw [← all_eq_wmean_iff W S hW1]
  have hnn : ∀ h ∈ (univ : Finset (Fin H)), 0 ≤ W h * (S h - ∑ k, W k * S k) ^ 2 :=
    fun h _ => mul_nonneg (hW h).le (sq_nonneg _)
  have hn1 : 1 / n ≠ 0 := one_div_ne_zero hn.ne'
  constructor
  · intro hEq h
    have h0 : (1 / n) * ∑ h, W h * (S h - ∑ k, W k * S k) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hn1
    rw [sum_eq_zero_iff_of_nonneg hnn] at h1
    rcases mul_eq_zero.mp (h1 h (mem_univ h)) with h2 | h2
    · exact absurd h2 (hW h).ne'
    · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  · intro hall
    have h0 : ∑ h, W h * (S h - ∑ k, W k * S k) ^ 2 = 0 :=
      sum_eq_zero fun h _ => by rw [← hall h]; ring
    rw [h0, mul_zero] at g; linarith

/-- Full stratified variances: Var_Neyman ≤ Var_prop (same finite-population correction term). -/
theorem stratVar_neyman_le_prop {H : ℕ} (W Nh S : Fin H → ℝ) (n N : ℝ) (hn : 0 < n)
    (hN : N ≠ 0) (hW : ∀ h, 0 < W h) (hS : ∀ h, 0 < S h) (hW1 : ∑ h, W h = 1)
    (hNh : ∀ h, Nh h = W h * N) :
    stratVar W Nh (fun h => S h ^ 2) (neymanAlloc n W S) ≤
      stratVar W Nh (fun h => S h ^ 2) (propAlloc n W) := by
  rw [stratVar_decomp_sd W Nh S _ N hN (fun h => (hW h).ne') hNh
      (fun h => (neymanAlloc_pos n W S hn hW hS h).ne'),
    stratVar_decomp_sd W Nh S (propAlloc n W) N hN (fun h => (hW h).ne') hNh
      (fun h => (mul_pos hn (hW h)).ne'),
    neyman_attains W S n hn hW hS]
  linarith [neyman_le_prop W S n hn hW hW1]

/-- The minimal (Neyman) stratified variance (sum W_h S_h)^2 / n - (1 / N) sum W_h S_h^2. -/
theorem stratVar_neyman {H : ℕ} (W Nh S : Fin H → ℝ) (n N : ℝ) (hn : 0 < n) (hN : N ≠ 0)
    (hW : ∀ h, 0 < W h) (hS : ∀ h, 0 < S h) (hNh : ∀ h, Nh h = W h * N) :
    stratVar W Nh (fun h => S h ^ 2) (neymanAlloc n W S) =
      (∑ h, W h * S h) ^ 2 / n - (1 / N) * ∑ h, W h * S h ^ 2 := by
  rw [stratVar_decomp_sd W Nh S _ N hN (fun h => (hW h).ne') hNh
      (fun h => (neymanAlloc_pos n W S hn hW hS h).ne'), neyman_attains W S n hn hW hS]

/-! ### Cost-constrained allocation -/

/-- **Cost lower bound**: any positive allocation with budget sum c_h n_h = C has
sum W_h^2 S_h^2 / n_h ≥ (sum W_h S_h sqrt c_h)^2 / C. -/
theorem cost_lower_bound {H : ℕ} (W S c nh : Fin H → ℝ) (C : ℝ) (hc : ∀ h, 0 < c h)
    (hpos : ∀ h, 0 < nh h) (hbud : ∑ h, c h * nh h = C) (hC : 0 < C) :
    (∑ h, W h * S h * Real.sqrt (c h)) ^ 2 / C ≤ allocSum W S nh := by
  have key := titu_le (fun h => W h * S h * Real.sqrt (c h)) (fun h => c h * nh h)
    (fun h => mul_pos (hc h) (hpos h)) (hbud ▸ hC)
  rw [hbud] at key
  refine key.trans (le_of_eq ?_)
  unfold allocSum
  refine sum_congr rfl fun h _ => ?_
  have hs := Real.sq_sqrt (hc h).le
  have := (hc h).ne'; have := (hpos h).ne'
  rw [mul_pow, hs]; field_simp

theorem costAlloc_budget {H : ℕ} (C : ℝ) (W S c : Fin H → ℝ) (hc : ∀ h, 0 < c h)
    (hB : ∑ k, W k * S k * Real.sqrt (c k) ≠ 0) : ∑ h, c h * costAlloc C W S c h = C := by
  unfold costAlloc
  have e : ∀ h, c h * (C * (W h * S h / Real.sqrt (c h)) / ∑ k, W k * S k * Real.sqrt (c k)) =
      C * (W h * S h * Real.sqrt (c h)) / ∑ k, W k * S k * Real.sqrt (c k) := by
    intro h
    have hs := Real.sq_sqrt (hc h).le
    have hq : Real.sqrt (c h) ≠ 0 := (Real.sqrt_pos.mpr (hc h)).ne'
    field_simp; simp only [hs]; try ring
  rw [sum_congr rfl fun h _ => e h, ← sum_div, ← mul_sum]; field_simp

theorem costAlloc_pos {H : ℕ} (C : ℝ) (W S c : Fin H → ℝ) (hC : 0 < C) (hW : ∀ h, 0 < W h)
    (hS : ∀ h, 0 < S h) (hc : ∀ h, 0 < c h) (h : Fin H) : 0 < costAlloc C W S c h := by
  unfold costAlloc
  have : 0 < ∑ k, W k * S k * Real.sqrt (c k) :=
    sum_pos (fun k _ => mul_pos (mul_pos (hW k) (hS k)) (Real.sqrt_pos.mpr (hc k)))
      ⟨h, mem_univ h⟩
  have := hW h; have := hS h; have := Real.sqrt_pos.mpr (hc h)
  positivity

/-- The cost-optimal allocation attains (sum W_h S_h sqrt c_h)^2 / C. -/
theorem cost_attains {H : ℕ} (C : ℝ) (W S c : Fin H → ℝ) (hC : 0 < C) (hW : ∀ h, 0 < W h)
    (hS : ∀ h, 0 < S h) (hc : ∀ h, 0 < c h) :
    allocSum W S (costAlloc C W S c) = (∑ h, W h * S h * Real.sqrt (c h)) ^ 2 / C := by
  rcases isEmpty_or_nonempty (Fin H) with hH | ⟨⟨h0⟩⟩
  · simp [allocSum]
  have hB : 0 < ∑ k, W k * S k * Real.sqrt (c k) :=
    sum_pos (fun k _ => mul_pos (mul_pos (hW k) (hS k)) (Real.sqrt_pos.mpr (hc k)))
      ⟨h0, mem_univ h0⟩
  unfold allocSum costAlloc
  have e : ∀ h, W h ^ 2 * S h ^ 2 /
      (C * (W h * S h / Real.sqrt (c h)) / ∑ k, W k * S k * Real.sqrt (c k)) =
      (W h * S h * Real.sqrt (c h)) * (∑ k, W k * S k * Real.sqrt (c k)) / C := by
    intro h
    have := (hW h).ne'; have := (hS h).ne'; have := hB.ne'; have := hC.ne'
    have hq : Real.sqrt (c h) ≠ 0 := (Real.sqrt_pos.mpr (hc h)).ne'
    field_simp
  rw [sum_congr rfl fun h _ => e h, ← sum_div, ← sum_mul]; ring

/-- **Cost-constrained optimality**. -/
theorem cost_optimal {H : ℕ} (C : ℝ) (W S c nh : Fin H → ℝ) (hC : 0 < C) (hW : ∀ h, 0 < W h)
    (hS : ∀ h, 0 < S h) (hc : ∀ h, 0 < c h) (hpos : ∀ h, 0 < nh h)
    (hbud : ∑ h, c h * nh h = C) :
    allocSum W S (costAlloc C W S c) ≤ allocSum W S nh := by
  rw [cost_attains C W S c hC hW hS hc]; exact cost_lower_bound W S c nh C hc hpos hbud hC

/-- The minimum variance under the budget: (sum W_h S_h sqrt c_h)^2 / C - (1 / N) sum W_h S_h^2. -/
theorem stratVar_cost {H : ℕ} (C : ℝ) (W Nh S c : Fin H → ℝ) (N : ℝ) (hC : 0 < C) (hN : N ≠ 0)
    (hW : ∀ h, 0 < W h) (hS : ∀ h, 0 < S h) (hc : ∀ h, 0 < c h) (hNh : ∀ h, Nh h = W h * N) :
    stratVar W Nh (fun h => S h ^ 2) (costAlloc C W S c) =
      (∑ h, W h * S h * Real.sqrt (c h)) ^ 2 / C - (1 / N) * ∑ h, W h * S h ^ 2 := by
  rw [stratVar_decomp_sd W Nh S _ N hN (fun h => (hW h).ne') hNh
      (fun h => (costAlloc_pos C W S c hC hW hS hc h).ne'), cost_attains C W S c hC hW hS hc]

/-- With equal unit costs c_0 the cost-optimal allocation is the Neyman allocation for n = C / c_0. -/
theorem costAlloc_equal_cost {H : ℕ} (C c0 : ℝ) (W S : Fin H → ℝ) (hc0 : 0 < c0) :
    costAlloc C W S (fun _ => c0) = neymanAlloc (C / c0) W S := by
  funext h
  unfold costAlloc neymanAlloc
  have hs := Real.sq_sqrt hc0.le
  have hq : Real.sqrt c0 ≠ 0 := (Real.sqrt_pos.mpr hc0).ne'
  rw [← sum_mul]
  rcases eq_or_ne (∑ k, W k * S k) 0 with h0 | h0
  · rw [h0]; simp
  field_simp; simp only [hs]

/-! ### Stratification gain: the finite-population ANOVA decomposition -/

/-- Stratum of size #(g = h). -/
def stratSize {N H : ℕ} (g : Fin N → Fin H) (h : Fin H) : ℕ := (univ.filter (fun i => g i = h)).card

/-- Stratum population mean. -/
def stratPopMean {N H : ℕ} (y : Fin N → ℝ) (g : Fin N → Fin H) (h : Fin H) : ℝ :=
  (∑ i ∈ univ.filter (fun i => g i = h), y i) / stratSize g h

/-- Within-stratum sum of squares (N_h - 1) S_h^2. -/
def withinSS {N H : ℕ} (y : Fin N → ℝ) (g : Fin N → Fin H) (h : Fin H) : ℝ :=
  ∑ i ∈ univ.filter (fun i => g i = h), (y i - stratPopMean y g h) ^ 2

/-- Splitting a sum of squares about c at the subset mean. -/
theorem subset_ss_split {N : ℕ} (y : Fin N → ℝ) (F : Finset (Fin N)) (c : ℝ) :
    ∑ i ∈ F, (y i - c) ^ 2 =
      ∑ i ∈ F, (y i - (∑ j ∈ F, y j) / F.card) ^ 2 +
        F.card * ((∑ j ∈ F, y j) / F.card - c) ^ 2 := by
  rcases eq_or_ne F.card 0 with h0 | h0
  · rw [card_eq_zero.mp h0]; simp
  set m := (∑ j ∈ F, y j) / F.card with hm
  have hF : (F.card : ℝ) ≠ 0 := by exact_mod_cast h0
  have hdev : ∑ i ∈ F, (y i - m) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hm]; field_simp; ring
  have e : ∀ i, (y i - c) ^ 2 = (y i - m) ^ 2 + (2 * (m - c)) * (y i - m) + (m - c) ^ 2 := by
    intro i; ring
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_add_distrib, ← mul_sum, hdev, sum_const,
    nsmul_eq_mul]
  ring

/-- **Finite-population ANOVA**: sum (y_i - mu)^2 = sum_h N_h (mu_h - mu)^2 + sum_h (N_h - 1) S_h^2. -/
theorem strat_anova {N H : ℕ} (y : Fin N → ℝ) (g : Fin N → Fin H) :
    ∑ i, (y i - popMean y) ^ 2 =
      ∑ h, (stratSize g h : ℝ) * (stratPopMean y g h - popMean y) ^ 2 + ∑ h, withinSS y g h := by
  rw [← sum_fiberwise univ g (fun i => (y i - popMean y) ^ 2), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [subset_ss_split y _ (popMean y)]
  unfold withinSS stratPopMean stratSize
  ring

theorem strat_anova_S2 {N H : ℕ} (hN : 2 ≤ N) (y : Fin N → ℝ) (g : Fin N → Fin H) :
    ((N : ℝ) - 1) * popS2 y =
      ∑ h, (stratSize g h : ℝ) * (stratPopMean y g h - popMean y) ^ 2 + ∑ h, withinSS y g h := by
  rw [mul_popS2 y hN, strat_anova]

theorem stratSize_sum {N H : ℕ} (g : Fin N → Fin H) : ∑ h, (stratSize g h : ℝ) = N := by
  unfold stratSize
  have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (t := (univ : Finset (Fin H)))
    (f := g) (fun i _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at this
  exact_mod_cast this.symm

theorem withinSS_nonneg {N H : ℕ} (y : Fin N → ℝ) (g : Fin N → Fin H) (h : Fin H) :
    0 ≤ withinSS y g h := sum_nonneg fun _ _ => sq_nonneg _

/-- Stratification cannot increase the within part: total SS ≥ pooled within-stratum SS. -/
theorem strat_within_le_total {N H : ℕ} (y : Fin N → ℝ) (g : Fin N → Fin H) :
    ∑ h, withinSS y g h ≤ ∑ i, (y i - popMean y) ^ 2 := by
  rw [strat_anova y g]
  have : 0 ≤ ∑ h, (stratSize g h : ℝ) * (stratPopMean y g h - popMean y) ^ 2 :=
    sum_nonneg fun h _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

/-- SRSWOR minus proportional stratified variance, from the ANOVA decomposition
(N - 1) S^2 = B + sum_h (N_h - 1) S_h^2 with W_h = N_h / N:
((1 - f) / n) (S^2 - sum W_h S_h^2) = ((1 - f) / (n N)) (B + S^2 - sum_h S_h^2). -/
theorem strat_gain_formula {H : ℕ} (Nh S2h : Fin H → ℝ) (N S2 B f n : ℝ) (hN : N ≠ 0)
    (hdec : (N - 1) * S2 = B + ∑ h, (Nh h - 1) * S2h h) :
    ((1 - f) / n) * S2 - ((1 - f) / n) * ∑ h, (Nh h / N) * S2h h =
      ((1 - f) / (n * N)) * (B + S2 - ∑ h, S2h h) := by
  have e1 : ∑ h, (Nh h - 1) * S2h h = ∑ h, Nh h * S2h h - ∑ h, S2h h := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun h _ => ?_; ring
  have e2 : ∑ h, (Nh h / N) * S2h h = (1 / N) * ∑ h, Nh h * S2h h := by
    rw [mul_sum]; refine sum_congr rfl fun h _ => ?_; field_simp
  rw [e1] at hdec
  have hX : ∑ h, Nh h * S2h h = N * S2 - S2 - B + ∑ h, S2h h := by linarith
  rw [e2, hX]
  field_simp
  ring

/-- **Proportional stratification strictly beats SRSWOR** iff B + S^2 > sum_h S_h^2. -/
theorem strat_prop_lt_srs_iff {H : ℕ} (Nh S2h : Fin H → ℝ) (N S2 B f n : ℝ) (hN : 0 < N)
    (hn : 0 < n) (hf : f < 1)
    (hdec : (N - 1) * S2 = B + ∑ h, (Nh h - 1) * S2h h) :
    ((1 - f) / n) * ∑ h, (Nh h / N) * S2h h < ((1 - f) / n) * S2 ↔ ∑ h, S2h h < B + S2 := by
  have g := strat_gain_formula Nh S2h N S2 B f n hN.ne' hdec
  have hk : 0 < (1 - f) / (n * N) := div_pos (by linarith) (mul_pos hn hN)
  constructor
  · intro hlt
    have : 0 < ((1 - f) / (n * N)) * (B + S2 - ∑ h, S2h h) := by linarith
    have := (pos_iff_pos_of_mul_pos this).mp hk
    linarith
  · intro hlt
    have : 0 < ((1 - f) / (n * N)) * (B + S2 - ∑ h, S2h h) := mul_pos hk (by linarith)
    linarith

/-- Large between-stratum heterogeneity (B > sum_h S_h^2) forces a strict gain. -/
theorem strat_prop_lt_srs_of_between {H : ℕ} (Nh S2h : Fin H → ℝ) (N S2 B f n : ℝ) (hN : 0 < N)
    (hn : 0 < n) (hf : f < 1) (hS2 : 0 ≤ S2)
    (hdec : (N - 1) * S2 = B + ∑ h, (Nh h - 1) * S2h h) (hB : ∑ h, S2h h < B) :
    ((1 - f) / n) * ∑ h, (Nh h / N) * S2h h < ((1 - f) / n) * S2 :=
  (strat_prop_lt_srs_iff Nh S2h N S2 B f n hN hn hf hdec).mpr (by linarith)

/-! ## 4. Cluster sampling and Kish design effects -/

/-- Kish intraclass design effect for clusters of size m: deff = 1 + (m - 1) rho. -/
def kishDeff (m rho : ℝ) : ℝ := 1 + (m - 1) * rho

/-- Effective sample size n / deff. -/
def nEff (n m rho : ℝ) : ℝ := n / kishDeff m rho

/-- Kish unequal-weighting design effect n sum w_i^2 / (sum w_i)^2. -/
def kishWeightDeff {n : ℕ} (w : Fin n → ℝ) : ℝ := n * (∑ i, w i ^ 2) / (∑ i, w i) ^ 2

/-- Squared coefficient of variation of the weights ((1/n) sum (w_i - wbar)^2) / wbar^2. -/
def weightCV2 {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  ((1 / (n : ℝ)) * ∑ i, (w i - popMean w) ^ 2) / popMean w ^ 2

/-- Kish effective sample size for weights (sum w_i)^2 / sum w_i^2. -/
def kishEffN {n : ℕ} (w : Fin n → ℝ) : ℝ := (∑ i, w i) ^ 2 / ∑ i, w i ^ 2

theorem kishDeff_size_one (rho : ℝ) : kishDeff 1 rho = 1 := by unfold kishDeff; ring

theorem kishDeff_rho_zero (m : ℝ) : kishDeff m 0 = 1 := by unfold kishDeff; ring

theorem kishDeff_rho_one (m : ℝ) : kishDeff m 1 = m := by unfold kishDeff; ring

/-- deff ≥ 1 iff rho ≥ 0 (clusters of size m > 1). -/
theorem kishDeff_ge_one_iff {m : ℝ} (hm : 1 < m) (rho : ℝ) : 1 ≤ kishDeff m rho ↔ 0 ≤ rho := by
  unfold kishDeff
  constructor
  · intro h; by_contra hr; simp only [not_le] at hr; nlinarith
  · intro h; nlinarith

theorem kishDeff_gt_one_iff {m : ℝ} (hm : 1 < m) (rho : ℝ) : 1 < kishDeff m rho ↔ 0 < rho := by
  unfold kishDeff
  constructor
  · intro h; by_contra hr; simp only [not_lt] at hr; nlinarith
  · intro h; nlinarith

theorem kishDeff_lt_one_iff {m : ℝ} (hm : 1 < m) (rho : ℝ) : kishDeff m rho < 1 ↔ rho < 0 := by
  rw [← not_le, kishDeff_ge_one_iff hm, not_le]

/-- deff ≥ 0 iff rho ≥ -1 / (m - 1). -/
theorem kishDeff_nonneg_iff {m : ℝ} (hm : 1 < m) (rho : ℝ) :
    0 ≤ kishDeff m rho ↔ -1 / (m - 1) ≤ rho := by
  have hm1 : 0 < m - 1 := by linarith
  unfold kishDeff
  rw [div_le_iff₀ hm1]
  constructor <;> intro h <;> linarith

theorem kishDeff_pos_iff {m : ℝ} (hm : 1 < m) (rho : ℝ) :
    0 < kishDeff m rho ↔ -1 / (m - 1) < rho := by
  have hm1 : 0 < m - 1 := by linarith
  unfold kishDeff
  rw [div_lt_iff₀ hm1]
  constructor <;> intro h <;> linarith

theorem kishDeff_at_lower {m : ℝ} (hm : 1 < m) : kishDeff m (-1 / (m - 1)) = 0 := by
  have hm1 : m - 1 ≠ 0 := by linarith
  unfold kishDeff; field_simp; ring

theorem kishDeff_mono_size {m m2 rho : ℝ} (hrho : 0 ≤ rho) (hmm : m ≤ m2) :
    kishDeff m rho ≤ kishDeff m2 rho := by
  unfold kishDeff; nlinarith

theorem kishDeff_mono_rho {m rho rho2 : ℝ} (hm : 1 ≤ m) (hr : rho ≤ rho2) :
    kishDeff m rho ≤ kishDeff m rho2 := by
  unfold kishDeff; nlinarith

theorem kishDeff_strictMono_rho {m rho rho2 : ℝ} (hm : 1 < m) (hr : rho < rho2) :
    kishDeff m rho < kishDeff m rho2 := by
  unfold kishDeff; nlinarith

theorem kishDeff_le_size {m rho : ℝ} (hm : 1 ≤ m) (hr : rho ≤ 1) : kishDeff m rho ≤ m := by
  unfold kishDeff; nlinarith

/-- Positive intraclass correlation shrinks the effective sample size. -/
theorem nEff_le {n m rho : ℝ} (hn : 0 ≤ n) (hm : 1 ≤ m) (hr : 0 ≤ rho) : nEff n m rho ≤ n := by
  have hd : 1 ≤ kishDeff m rho := by unfold kishDeff; nlinarith
  unfold nEff
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- Negative intraclass correlation (above -1/(m-1)) inflates it. -/
theorem le_nEff {n m rho : ℝ} (hn : 0 ≤ n) (hm : 1 < m) (hlo : -1 / (m - 1) < rho)
    (hr : rho ≤ 0) : n ≤ nEff n m rho := by
  have hpos := (kishDeff_pos_iff hm rho).mpr hlo
  have hle : kishDeff m rho ≤ 1 := by unfold kishDeff; nlinarith
  unfold nEff
  rw [le_div_iff₀ hpos]; nlinarith

theorem nEff_rho_zero (n m : ℝ) : nEff n m 0 = n := by
  unfold nEff; rw [kishDeff_rho_zero, div_one]

theorem nEff_rho_one (n m : ℝ) : nEff n m 1 = n / m := by
  unfold nEff; rw [kishDeff_rho_one]

theorem nEff_mul_deff {n m rho : ℝ} (hd : kishDeff m rho ≠ 0) : nEff n m rho * kishDeff m rho = n := by
  unfold nEff; field_simp

theorem weightCV2_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ weightCV2 w := by
  unfold weightCV2
  exact div_nonneg (mul_nonneg (by positivity) (sum_nonneg fun i _ => sq_nonneg _)) (sq_nonneg _)

/-- **Kish's identity** deff_w = 1 + CV(w)^2. -/
theorem kishWeightDeff_eq_one_add_cv2 {n : ℕ} (w : Fin n → ℝ) (hn : n ≠ 0)
    (hs : ∑ i, w i ≠ 0) : kishWeightDeff w = 1 + weightCV2 w := by
  have hnr := (natCast_pos_of_ne hn).ne'
  unfold kishWeightDeff weightCV2
  rw [sum_sq_dev_eq w hn]
  unfold popMean popTotal
  field_simp; ring

/-- **deff_w ≥ 1** (Cauchy-Schwarz). -/
theorem kishWeightDeff_ge_one {n : ℕ} (w : Fin n → ℝ) (hn : n ≠ 0) (hs : ∑ i, w i ≠ 0) :
    1 ≤ kishWeightDeff w := by
  rw [kishWeightDeff_eq_one_add_cv2 w hn hs]; linarith [weightCV2_nonneg w]

/-- Cauchy-Schwarz form (sum w)^2 ≤ n sum w^2. -/
theorem sum_sq_le_card_mul {n : ℕ} (w : Fin n → ℝ) : (∑ i, w i) ^ 2 ≤ n * ∑ i, w i ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  by_cases hs : ∑ i, w i = 0
  · rw [hs]; have : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  have h1 := kishWeightDeff_ge_one w h.ne' hs
  have hT : 0 < (∑ i, w i) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
  unfold kishWeightDeff at h1
  rwa [le_div_iff₀ hT, one_mul] at h1

theorem all_eq_popMean_iff {n : ℕ} (w : Fin n → ℝ) (hn : n ≠ 0) :
    (∀ i, w i = popMean w) ↔ ∀ i j, w i = w j := by
  constructor
  · intro h i j; rw [h i, h j]
  · intro h i
    have : popMean w = popMean (fun _ : Fin n => w i) := by
      unfold popMean popTotal; congr 1; exact sum_congr rfl fun j _ => h j i
    rw [this, popMean_const _ hn]

/-- **Equality case**: deff_w = 1 iff all weights are equal. -/
theorem kishWeightDeff_eq_one_iff {n : ℕ} (w : Fin n → ℝ) (hn : n ≠ 0) (hs : ∑ i, w i ≠ 0) :
    kishWeightDeff w = 1 ↔ ∀ i j, w i = w j := by
  have hnr := (natCast_pos_of_ne hn)
  have hmu : popMean w ≠ 0 := by
    unfold popMean popTotal; exact div_ne_zero hs hnr.ne'
  rw [kishWeightDeff_eq_one_add_cv2 w hn hs, ← all_eq_popMean_iff w hn]
  have hnn : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ (w i - popMean w) ^ 2 := fun i _ => sq_nonneg _
  unfold weightCV2
  constructor
  · intro h i
    have h0 : (1 / (n : ℝ)) * ∑ i, (w i - popMean w) ^ 2 = 0 := by
      have : ((1 / (n : ℝ)) * ∑ i, (w i - popMean w) ^ 2) / popMean w ^ 2 = 0 := by linarith
      rcases div_eq_zero_iff.mp this with h1 | h1
      · exact h1
      · exact absurd h1 (pow_ne_zero 2 hmu)
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 (one_div_ne_zero hnr.ne')
    rw [sum_eq_zero_iff_of_nonneg hnn] at h1
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (h1 i (mem_univ i)))
  · intro h
    have : ∑ i, (w i - popMean w) ^ 2 = 0 := sum_eq_zero fun i _ => by rw [← h i]; ring
    rw [this]; simp

theorem kishWeightDeff_const {n : ℕ} (c : ℝ) (hc : c ≠ 0) (hn : n ≠ 0) :
    kishWeightDeff (fun _ : Fin n => c) = 1 := by
  have hnr := (natCast_pos_of_ne hn).ne'
  unfold kishWeightDeff
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Scale invariance** deff_w(c w) = deff_w(w). -/
theorem kishWeightDeff_smul {n : ℕ} (w : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    kishWeightDeff (fun i => c * w i) = kishWeightDeff w := by
  unfold kishWeightDeff
  have e1 : ∑ i, (c * w i) ^ 2 = c ^ 2 * ∑ i, w i ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; ring
  have e2 : ∑ i, c * w i = c * ∑ i, w i := by rw [mul_sum]
  rw [e1, e2, mul_pow, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Upper bound deff_w ≤ n for nonnegative weights. -/
theorem kishWeightDeff_le_card {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≠ 0) :
    kishWeightDeff w ≤ n := by
  have hQ : ∑ i, w i ^ 2 ≤ (∑ i, w i) ^ 2 := by
    rw [sq, sum_mul]
    exact sum_le_sum fun i _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hw j) (mem_univ i)) (hw i)
  have hT : 0 < (∑ i, w i) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  unfold kishWeightDeff
  rw [div_le_iff₀ hT]; nlinarith

theorem sum_sq_pos_of_sum_ne {n : ℕ} (w : Fin n → ℝ) (hs : ∑ i, w i ≠ 0) : 0 < ∑ i, w i ^ 2 := by
  rcases lt_or_eq_of_le (sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (w i)) with h | h
  · exact h
  · exfalso; apply hs
    have h0 := (sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ univ) => sq_nonneg (w i)).mp h.symm
    exact sum_eq_zero fun i hi => pow_eq_zero_iff two_ne_zero |>.mp (h0 i hi)

/-- Kish effective sample size n / deff_w. -/
theorem kishEffN_eq {n : ℕ} (w : Fin n → ℝ) (hn : n ≠ 0) (hs : ∑ i, w i ≠ 0) :
    kishEffN w = n / kishWeightDeff w := by
  have hnr := (natCast_pos_of_ne hn).ne'
  have hQ := (sum_sq_pos_of_sum_ne w hs).ne'
  unfold kishEffN kishWeightDeff; field_simp

theorem kishEffN_le_card {n : ℕ} (w : Fin n → ℝ) (hs : ∑ i, w i ≠ 0) : kishEffN w ≤ n := by
  have hQ := sum_sq_pos_of_sum_ne w hs
  unfold kishEffN; rw [div_le_iff₀ hQ]; exact sum_sq_le_card_mul w

theorem one_le_kishEffN {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≠ 0) :
    1 ≤ kishEffN w := by
  have hQ := sum_sq_pos_of_sum_ne w hs
  have hle : ∑ i, w i ^ 2 ≤ (∑ i, w i) ^ 2 := by
    rw [sq, sum_mul]
    exact sum_le_sum fun i _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hw j) (mem_univ i)) (hw i)
  unfold kishEffN; rw [le_div_iff₀ hQ, one_mul]; exact hle

/-! ## 5. Auxiliary information: difference, regression (GREG) and ratio estimators -/

/-- SRSWOR variance of the difference estimator ybar + b (mu_X - xbar). -/
def regVar (f n Sy2 Sxy Sx2 b : ℝ) : ℝ := ((1 - f) / n) * (Sy2 - 2 * b * Sxy + b ^ 2 * Sx2)

/-- Optimal slope b* = Sxy / Sx2. -/
def bOpt (Sxy Sx2 : ℝ) : ℝ := Sxy / Sx2

/-- Squared finite-population correlation rho^2 = Sxy^2 / (Sy2 Sx2). -/
def corr2 (Sy2 Sxy Sx2 : ℝ) : ℝ := Sxy ^ 2 / (Sy2 * Sx2)

/-- Finite-population covariance Sxy = (1 / (N - 1)) sum (x_i - mu_x) (y_i - mu_y). -/
def popCov {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  (1 / ((N : ℝ) - 1)) * ∑ i, (x i - popMean x) * (y i - popMean y)

/-- Difference / regression estimator ybar_s + b (mu_X - xbar_s). -/
def regEst {N : ℕ} (n : ℕ) (x y : Fin N → ℝ) (b : ℝ) (s : Finset (Fin N)) : ℝ :=
  sampMean n y s + b * (popMean x - sampMean n x s)

/-- **Exact optimality decomposition** regVar(b) = regVar(b*) + ((1 - f) / n) Sx2 (b - b*)^2. -/
theorem regVar_decomp (f n Sy2 Sxy Sx2 b : ℝ) (hx : Sx2 ≠ 0) :
    regVar f n Sy2 Sxy Sx2 b =
      regVar f n Sy2 Sxy Sx2 (bOpt Sxy Sx2) + ((1 - f) / n) * Sx2 * (b - bOpt Sxy Sx2) ^ 2 := by
  unfold regVar bOpt; field_simp; ring

theorem regVar_opt_le {f n Sy2 Sxy Sx2 : ℝ} (hk : 0 ≤ (1 - f) / n) (hx : 0 < Sx2) (b : ℝ) :
    regVar f n Sy2 Sxy Sx2 (bOpt Sxy Sx2) ≤ regVar f n Sy2 Sxy Sx2 b := by
  rw [regVar_decomp f n Sy2 Sxy Sx2 b hx.ne']
  have : 0 ≤ ((1 - f) / n) * Sx2 * (b - bOpt Sxy Sx2) ^ 2 :=
    mul_nonneg (mul_nonneg hk hx.le) (sq_nonneg _)
  linarith

theorem regVar_opt_unique {f n Sy2 Sxy Sx2 : ℝ} (hk : 0 < (1 - f) / n) (hx : 0 < Sx2) (b : ℝ) :
    regVar f n Sy2 Sxy Sx2 b = regVar f n Sy2 Sxy Sx2 (bOpt Sxy Sx2) ↔ b = bOpt Sxy Sx2 := by
  rw [regVar_decomp f n Sy2 Sxy Sx2 b hx.ne']
  constructor
  · intro h
    have h0 : ((1 - f) / n) * Sx2 * (b - bOpt Sxy Sx2) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 (mul_pos hk hx).ne'
    · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
  · intro h; rw [h]; ring

/-- Optimal variance ((1 - f) / n) Sy2 (1 - rho^2). -/
theorem regVar_opt_value (f n Sy2 Sxy Sx2 : ℝ) (hy : Sy2 ≠ 0) (hx : Sx2 ≠ 0) :
    regVar f n Sy2 Sxy Sx2 (bOpt Sxy Sx2) = ((1 - f) / n) * Sy2 * (1 - corr2 Sy2 Sxy Sx2) := by
  unfold regVar bOpt corr2; field_simp; ring

/-- b = 0 is plain SRSWOR. -/
theorem regVar_zero (f n Sy2 Sxy Sx2 : ℝ) : regVar f n Sy2 Sxy Sx2 0 = ((1 - f) / n) * Sy2 := by
  unfold regVar; ring

theorem corr2_nonneg {Sy2 Sx2 : ℝ} (hy : 0 < Sy2) (hx : 0 < Sx2) (Sxy : ℝ) :
    0 ≤ corr2 Sy2 Sxy Sx2 := by
  unfold corr2; positivity

theorem corr2_le_one {Sy2 Sxy Sx2 : ℝ} (hy : 0 < Sy2) (hx : 0 < Sx2)
    (hcs : Sxy ^ 2 ≤ Sy2 * Sx2) : corr2 Sy2 Sxy Sx2 ≤ 1 := by
  unfold corr2; rw [div_le_one (mul_pos hy hx)]; exact hcs

/-- **Regression dominates SRSWOR**. -/
theorem reg_opt_le_srs {f n Sy2 Sxy Sx2 : ℝ} (hk : 0 ≤ (1 - f) / n) (hx : 0 < Sx2) :
    regVar f n Sy2 Sxy Sx2 (bOpt Sxy Sx2) ≤ ((1 - f) / n) * Sy2 := by
  rw [← regVar_zero f n Sy2 Sxy Sx2]; exact regVar_opt_le hk hx 0

theorem reg_opt_lt_srs_iff {f n Sy2 Sxy Sx2 : ℝ} (hk : 0 < (1 - f) / n) (hx : 0 < Sx2) :
    regVar f n Sy2 Sxy Sx2 (bOpt Sxy Sx2) < ((1 - f) / n) * Sy2 ↔ Sxy ≠ 0 := by
  rw [← regVar_zero f n Sy2 Sxy Sx2]
  have hd := regVar_decomp f n Sy2 Sxy Sx2 0 hx.ne'
  have hb : bOpt Sxy Sx2 = 0 ↔ Sxy = 0 := by unfold bOpt; rw [div_eq_zero_iff]; simp [hx.ne']
  constructor
  · intro h hS
    have : bOpt Sxy Sx2 = 0 := hb.mpr hS
    rw [this] at h; exact lt_irrefl _ h
  · intro hS
    have hb0 : bOpt Sxy Sx2 ≠ 0 := fun h => hS (hb.mp h)
    have : 0 < ((1 - f) / n) * Sx2 * (0 - bOpt Sxy Sx2) ^ 2 :=
      mul_pos (mul_pos hk hx) (by positivity)
    linarith

/-- **Regression dominates the (linearized) ratio estimator** (b = R). -/
theorem reg_opt_le_ratio {f n Sy2 Sxy Sx2 : ℝ} (hk : 0 ≤ (1 - f) / n) (hx : 0 < Sx2) (R : ℝ) :
    regVar f n Sy2 Sxy Sx2 (bOpt Sxy Sx2) ≤ regVar f n Sy2 Sxy Sx2 R :=
  regVar_opt_le hk hx R

/-- **Ratio vs SRSWOR threshold**: Var_ratio < Var_SRS iff 2 Sxy > R Sx2. -/
theorem ratio_lt_srs_iff {f n Sy2 Sxy Sx2 R : ℝ} (hk : 0 < (1 - f) / n) (hR : 0 < R) :
    regVar f n Sy2 Sxy Sx2 R < ((1 - f) / n) * Sy2 ↔ R * Sx2 < 2 * Sxy := by
  unfold regVar
  constructor
  · intro h
    have h1 : ((1 - f) / n) * (R * (R * Sx2 - 2 * Sxy)) < 0 := by nlinarith
    have h2 : R * (R * Sx2 - 2 * Sxy) < 0 := by
      by_contra hc; simp only [not_lt] at hc; nlinarith
    by_contra hc; simp only [not_lt] at hc; nlinarith
  · intro h
    have : 0 < R * (2 * Sxy - R * Sx2) := mul_pos hR (by linarith)
    nlinarith

theorem ratio_gt_srs_iff {f n Sy2 Sxy Sx2 R : ℝ} (hk : 0 < (1 - f) / n) (hR : 0 < R) :
    ((1 - f) / n) * Sy2 < regVar f n Sy2 Sxy Sx2 R ↔ 2 * Sxy < R * Sx2 := by
  unfold regVar
  constructor
  · intro h
    by_contra hc; simp only [not_lt] at hc
    have : 0 ≤ R * (2 * Sxy - R * Sx2) := mul_nonneg hR.le (by linarith)
    nlinarith
  · intro h
    have : 0 < R * (R * Sx2 - 2 * Sxy) := mul_pos hR (by linarith)
    nlinarith

/-- The threshold in correlation form: 2 Sxy > R Sx^2 iff rho > (1/2) (CV_x / CV_y), with
R = mu_y / mu_x, CV_x = Sx / mu_x, CV_y = Sy / mu_y. -/
theorem ratio_threshold_corr {Sx Sy mux muy : ℝ} (hSx : 0 < Sx) (hSy : 0 < Sy) (hmx : 0 < mux)
    (Sxy : ℝ) :
    (muy / mux) * Sx ^ 2 < 2 * Sxy ↔ (1 / 2) * ((Sx / mux) / (Sy / muy)) < Sxy / (Sx * Sy) := by
  have hd : 0 < 2 * (Sx * Sy) := by positivity
  have e : Sxy / (Sx * Sy) - (1 / 2) * ((Sx / mux) / (Sy / muy)) =
      (2 * Sxy - (muy / mux) * Sx ^ 2) / (2 * (Sx * Sy)) := by
    field_simp
  constructor
  · intro h
    have := div_pos (by linarith : 0 < 2 * Sxy - (muy / mux) * Sx ^ 2) hd
    linarith
  · intro h
    have h' : 0 < (2 * Sxy - (muy / mux) * Sx ^ 2) / (2 * (Sx * Sy)) := by linarith
    have := mul_pos h' hd
    rw [div_mul_cancel₀ _ hd.ne'] at this
    linarith

/-! ### Regression estimators on the actual SRSWOR design -/

theorem popCov_comm {N : ℕ} (x y : Fin N → ℝ) : popCov x y = popCov y x := by
  unfold popCov; congr 1; exact sum_congr rfl fun i _ => by ring

theorem popCov_self {N : ℕ} (x : Fin N → ℝ) : popCov x x = popS2 x := by
  unfold popCov popS2; congr 1; exact sum_congr rfl fun i _ => by ring

/-- Finite-population Cauchy-Schwarz Sxy^2 ≤ Sx2 Sy2. -/
theorem popCov_sq_le {N : ℕ} (x y : Fin N → ℝ) : popCov x y ^ 2 ≤ popS2 x * popS2 y := by
  unfold popCov popS2
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => x i - popMean x) (fun i => y i - popMean y)
  have hc : 0 ≤ (1 / ((N : ℝ) - 1)) ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_left h hc
  nlinarith

theorem corr2_pop_le_one {N : ℕ} (x y : Fin N → ℝ) (hy : 0 < popS2 y) (hx : 0 < popS2 x) :
    corr2 (popS2 y) (popCov x y) (popS2 x) ≤ 1 :=
  corr2_le_one hy hx (by rw [mul_comm]; exact popCov_sq_le x y)

/-- S^2 of the residual y - b x: Sy2 - 2 b Sxy + b^2 Sx2. -/
theorem popS2_sub_smul {N : ℕ} (x y : Fin N → ℝ) (b : ℝ) :
    popS2 (fun i => y i - b * x i) = popS2 y - 2 * b * popCov x y + b ^ 2 * popS2 x := by
  have hm : popMean (fun i => y i - b * x i) = popMean y - b * popMean x := by
    unfold popMean popTotal; rw [sum_sub_distrib, ← mul_sum]; ring
  unfold popS2 popCov; rw [hm]
  have e : ∑ i, (y i - b * x i - (popMean y - b * popMean x)) ^ 2 =
      ∑ i, (y i - popMean y) ^ 2 - 2 * b * ∑ i, (x i - popMean x) * (y i - popMean y) +
        b ^ 2 * ∑ i, (x i - popMean x) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_; ring
  rw [e]; ring

/-- The difference estimator is design-unbiased under SRSWOR. -/
theorem reg_srs_unbiased {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (x y : Fin N → ℝ) (b : ℝ) :
    srsE N n (regEst n x y b) = popMean y := by
  have e : regEst n x y b = fun s =>
      sampMean n y s + ((b * popMean x) + (-b) * sampMean n x s) := by
    funext s; unfold regEst; ring
  rw [e, srsE_add, srsE_add, srsE_const hnN, srsE_mul_left, srs_mean_unbiased hn hnN,
    srs_mean_unbiased hn hnN]
  ring

/-- **Exact SRSWOR variance of the difference / regression estimator**:
E (ybar_reg(b) - mu_y)^2 = ((1 - f) / n) (Sy2 - 2 b Sxy + b^2 Sx2). -/
theorem reg_srs_var {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (x y : Fin N → ℝ) (b : ℝ) :
    srsE N n (fun s => (regEst n x y b s - popMean y) ^ 2) =
      regVar (samplingFrac N n) n (popS2 y) (popCov x y) (popS2 x) b := by
  have hfun : (fun s => (regEst n x y b s - popMean y) ^ 2) = fun s =>
      (sampMean n (fun i => y i - b * x i) s - popMean (fun i => y i - b * x i)) ^ 2 := by
    funext s
    unfold regEst sampMean popMean popTotal
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]; ring
  rw [hfun, srs_var_fpc hn hnN, popS2_sub_smul]; unfold srsVar regVar; ring

/-- The optimal slope b* = Sxy / Sx2 minimizes the exact design variance. -/
theorem reg_srs_opt {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (x y : Fin N → ℝ) (hx : 0 < popS2 x)
    (b : ℝ) :
    srsE N n (fun s => (regEst n x y (bOpt (popCov x y) (popS2 x)) s - popMean y) ^ 2) ≤
      srsE N n (fun s => (regEst n x y b s - popMean y) ^ 2) := by
  rw [reg_srs_var hn hnN, reg_srs_var hn hnN]
  have hNp := natCast_pos_of_ne (show N ≠ 0 by omega)
  have hf : samplingFrac N n ≤ 1 := by
    unfold samplingFrac; rw [div_le_one hNp]; exact_mod_cast hnN
  have hk : 0 ≤ (1 - samplingFrac N n) / n := div_nonneg (by linarith) (Nat.cast_nonneg _)
  exact regVar_opt_le hk hx b

/-- The linearized ratio estimator ybar + R (mu_x - xbar), R = mu_y / mu_x, is the b = R case. -/
theorem ratio_srs_var {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (x y : Fin N → ℝ) :
    srsE N n (fun s => (regEst n x y (popMean y / popMean x) s - popMean y) ^ 2) =
      regVar (samplingFrac N n) n (popS2 y) (popCov x y) (popS2 x) (popMean y / popMean x) :=
  reg_srs_var hn hnN x y _

/-- With b = 0 the difference estimator is the plain sample mean. -/
theorem regEst_zero {N : ℕ} (n : ℕ) (x y : Fin N → ℝ) (s : Finset (Fin N)) :
    regEst n x y 0 s = sampMean n y s := by
  unfold regEst; ring

/-- The regression estimator is exact when y is an exact linear function of x with slope b. -/
theorem regEst_exact_linear {N n : ℕ} (x : Fin N → ℝ) (a b : ℝ) {s : Finset (Fin N)}
    (hs : s.card = n) (hn : n ≠ 0) (hN : N ≠ 0) :
    regEst n x (fun i => a + b * x i) b s = popMean (fun i => a + b * x i) := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hNr := (natCast_pos_of_ne hN).ne'
  unfold regEst sampMean popMean popTotal
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, hs, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, ← mul_sum, ← mul_sum]
  field_simp; ring

/-! ## 6. Exact numerical examples -/

/-- SRSWOR at N = 5, n = 2 has C(5, 2) = 10 samples. -/
theorem ex_srs_card : (srsSet 5 2).card = 10 := by rw [srsSet_card]; rfl

theorem ex_srs_fpc : 1 - samplingFrac 5 2 = 3 / 5 := by norm_num [samplingFrac]

theorem ex_srs_inclCount (i : Fin 5) : inclCount 5 2 i = 4 := by
  rw [inclCount_eq_choose (by norm_num) (by norm_num)]; rfl

theorem ex_srs_incl (i : Fin 5) : (inclCount 5 2 i : ℝ) / (Nat.choose 5 2 : ℝ) = 2 / 5 := by
  rw [srs_incl_prob (by norm_num) (by norm_num) i]; norm_num

theorem ex_srs_pair {i j : Fin 5} (hij : i ≠ j) :
    (pairCount 5 2 i j : ℝ) / (Nat.choose 5 2 : ℝ) = 1 / 10 := by
  rw [srs_pair_prob (by norm_num) (by norm_num) hij]; norm_num

/-- SRSWOR / SRSWR design-variance ratio (N - n) / (N - 1) = 3/4 at N = 5, n = 2. -/
theorem ex_srs_ratio (y : Fin 5 → ℝ) (hs : popSigma2 y ≠ 0) :
    srsE 5 2 (fun s => (sampMean 2 y s - popMean y) ^ 2) / srswrVar 2 (popSigma2 y) = 3 / 4 := by
  rw [srs_var_sigma (by norm_num) (by norm_num) (by norm_num), srs_srswr_ratio (by norm_num) hs]
  norm_num

/-- The population (1, 2, 3, 4, 5). -/
def exPop : Fin 5 → ℝ := ![1, 2, 3, 4, 5]

theorem ex_pop_mean : popMean exPop = 3 := by
  norm_num [popMean, popTotal, exPop, Fin.sum_univ_five]

theorem ex_pop_S2 : popS2 exPop = 5 / 2 := by
  rw [popS2, ex_pop_mean]; norm_num [exPop, Fin.sum_univ_five]

/-- Var(ybar) = (3/5) (5/2) / 2 = 3/4 for N = 5, n = 2. -/
theorem ex_pop_var : srsE 5 2 (fun s => (sampMean 2 exPop s - popMean exPop) ^ 2) = 3 / 4 := by
  rw [srs_var_fpc (by norm_num) (by norm_num), ex_pop_S2]; norm_num [srsVar, samplingFrac]

theorem ex_pop_sampVar : srsE 5 2 (sampVar 2 exPop) = 5 / 2 := by
  rw [srs_sampVar_unbiased (by norm_num) (by norm_num)]; exact ex_pop_S2

theorem ex_pop_srswr : srswrVar 2 (popSigma2 exPop) = 1 := by
  rw [srswrVar, popSigma2, ex_pop_S2]; norm_num

/-- PPS design on 3 units: mass 1/2 on {0, 2} and on {1, 2}; pi = (1/2, 1/2, 1). -/
def exPPS : Finset (Fin 3) → ℝ := twoPoint {0, 2} {1, 2} (1 / 2) (1 / 2)

theorem ex_pps_ne : ({0, 2} : Finset (Fin 3)) ≠ {1, 2} := by decide

theorem ex_pps_sum : ∑ s, exPPS s = 1 := by
  unfold exPPS; rw [twoPoint_sum]; norm_num

theorem ex_pps_fixed : FixedSize exPPS 2 := twoPoint_fixed (by decide) (by decide) _ _

theorem ex_pps_incl : incl exPPS 0 = 1 / 2 ∧ incl exPPS 1 = 1 / 2 ∧ incl exPPS 2 = 1 := by
  unfold exPPS
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [incl_twoPoint ex_pps_ne]

theorem ex_pps_incl_ne (i : Fin 3) : incl exPPS i ≠ 0 := by
  unfold exPPS; rw [incl_twoPoint ex_pps_ne]
  by_cases h1 : i ∈ ({0, 2} : Finset (Fin 3))
  · by_cases h2 : i ∈ ({1, 2} : Finset (Fin 3)) <;> simp only [h1, h2, ↓reduceIte] <;> norm_num
  · have h2 : i ∈ ({1, 2} : Finset (Fin 3)) := by revert h1; revert i; decide
    simp only [h1, h2, ↓reduceIte]; norm_num

/-- y = 4 pi = (2, 2, 4): every sample gives T_HT = 8 = Y. -/
theorem ex_pps_ht_exact {s : Finset (Fin 3)} (hs : exPPS s ≠ 0) :
    htTotal (incl exPPS) (fun i => 4 * incl exPPS i) s = 8 := by
  rw [ht_proportional_sample ex_pps_fixed ex_pps_incl_ne 4 hs]; norm_num

theorem ex_pps_total : popTotal (fun i => 4 * incl exPPS i) = 8 := by
  rw [ht_proportional_total ex_pps_fixed ex_pps_sum]; norm_num

theorem ex_pps_var_zero : htVar exPPS (fun i => 4 * incl exPPS i) = 0 :=
  ht_var_proportional_zero ex_pps_fixed ex_pps_sum ex_pps_incl_ne 4

theorem ex_pps_syg_zero : sygVar exPPS (fun i => 4 * incl exPPS i) = 0 :=
  syg_proportional_zero exPPS ex_pps_incl_ne 4

theorem ex_pps_explicit :
    htTotal (![1 / 2, 1 / 2, 1] : Fin 3 → ℝ) ![2, 2, 4] {0, 2} = 8 ∧
      htTotal (![1 / 2, 1 / 2, 1] : Fin 3 → ℝ) ![2, 2, 4] {1, 2} = 8 := by
  constructor <;> norm_num [htTotal, sum_pair]

/-- Hajek versus HT on a constant population: pi = (1, 1/2), sample {0}, y = 1. -/
def exHajekPi : Fin 2 → ℝ := ![1, 1 / 2]

theorem ex_ht_const_inexact : htTotal exHajekPi (fun _ => 1) {0} / 2 = 1 / 2 := by
  norm_num [htTotal, exHajekPi]

theorem ex_ht_const_ne : htTotal exHajekPi (fun _ => 1) {0} / 2 ≠ 1 := by
  rw [ex_ht_const_inexact]; norm_num

theorem ex_hajek_exact : hajek exHajekPi (fun _ => 1) {0} = 1 :=
  hajek_const _ 1 (by norm_num [exHajekPi])

/-- A design realising pi = (1, 1/2): mass 1/2 on {0} and on the whole population. -/
def exHajekDesign : Finset (Fin 2) → ℝ := twoPoint {0} univ (1 / 2) (1 / 2)

theorem ex_hajek_ne : ({0} : Finset (Fin 2)) ≠ univ := by decide

theorem ex_hajek_design_incl : incl exHajekDesign 0 = 1 ∧ incl exHajekDesign 1 = 1 / 2 := by
  unfold exHajekDesign
  constructor <;> norm_num [incl_twoPoint ex_hajek_ne]

theorem ex_hajek_design_incl_ne (i : Fin 2) : incl exHajekDesign i ≠ 0 := by
  unfold exHajekDesign; rw [incl_twoPoint ex_hajek_ne]
  simp only [mem_univ, ↓reduceIte]
  split_ifs <;> norm_num

/-- HT stays unbiased (E T_HT = 2) even though it is not exact on the constant population. -/
theorem ex_hajek_design_ht_unbiased :
    designE exHajekDesign (htTotal (incl exHajekDesign) (fun _ => 1)) = 2 := by
  rw [ht_unbiased exHajekDesign ex_hajek_design_incl_ne]; norm_num [popTotal]

/-- Two strata W = (1/2, 1/2), S = (1, 3), n = 8. -/
def exW : Fin 2 → ℝ := ![1 / 2, 1 / 2]

def exS : Fin 2 → ℝ := ![1, 3]

theorem ex_neyman_alloc : neymanAlloc 8 exW exS 0 = 2 ∧ neymanAlloc 8 exW exS 1 = 6 := by
  constructor <;> norm_num [neymanAlloc, exW, exS, Fin.sum_univ_two]

theorem ex_neyman_sum : allocSum exW exS (neymanAlloc 8 exW exS) = 1 / 2 := by
  norm_num [allocSum, neymanAlloc, exW, exS, Fin.sum_univ_two]

theorem ex_prop_sum : allocSum exW exS (propAlloc 8 exW) = 5 / 8 := by
  norm_num [allocSum, propAlloc, exW, exS, Fin.sum_univ_two]

theorem ex_neyman_bound : (∑ h, exW h * exS h) ^ 2 / 8 = 1 / 2 := by
  norm_num [exW, exS, Fin.sum_univ_two]

theorem ex_neyman_gain :
    allocSum exW exS (propAlloc 8 exW) - allocSum exW exS (neymanAlloc 8 exW exS) = 1 / 8 := by
  rw [ex_prop_sum, ex_neyman_sum]; norm_num

/-- Kish: m = 10, rho = 1/9 gives deff = 2 and n_eff = n / 2. -/
theorem ex_kish_deff : kishDeff 10 (1 / 9) = 2 := by norm_num [kishDeff]

theorem ex_kish_neff : nEff 100 10 (1 / 9) = 50 := by rw [nEff, ex_kish_deff]; norm_num

/-- Unequal weights (1, 3): deff_w = 2 (1 + 9) / 16 = 5/4. -/
theorem ex_kish_weight : kishWeightDeff (![1, 3] : Fin 2 → ℝ) = 5 / 4 := by
  norm_num [kishWeightDeff, Fin.sum_univ_two]

theorem ex_kish_cv2 : weightCV2 (![1, 3] : Fin 2 → ℝ) = 1 / 4 := by
  have h := kishWeightDeff_eq_one_add_cv2 (![1, 3] : Fin 2 → ℝ) (by norm_num)
    (by norm_num [Fin.sum_univ_two])
  rw [ex_kish_weight] at h; linarith

theorem ex_kish_effN : kishEffN (![1, 3] : Fin 2 → ℝ) = 8 / 5 := by
  norm_num [kishEffN, Fin.sum_univ_two]

/-- Regression with Sy2 = 25, Sxy = 3, Sx2 = 1: rho = 3/5, b* = 3, variance factor 16/25. -/
theorem ex_reg_corr : corr2 25 3 1 = (3 / 5) ^ 2 := by norm_num [corr2]

theorem ex_reg_bopt : bOpt 3 1 = 3 := by norm_num [bOpt]

theorem ex_reg_one_minus : 1 - corr2 25 3 1 = 16 / 25 := by norm_num [corr2]

theorem ex_reg_reduction (f n : ℝ) :
    regVar f n 25 3 1 (bOpt 3 1) = (16 / 25) * regVar f n 25 3 1 0 := by
  unfold regVar bOpt; ring

/-- Ratio with R = 2 beats SRSWOR here (R Sx2 = 2 < 6 = 2 Sxy): 17 < 25. -/
theorem ex_ratio_beats_srs : regVar 0 1 25 3 1 2 = 17 ∧ regVar 0 1 25 3 1 2 < 25 := by
  constructor <;> norm_num [regVar]

end

end StatKit.SurveySampling
