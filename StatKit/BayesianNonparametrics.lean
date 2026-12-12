import StatKit.PointProcesses

/-!
# StatKit.BayesianNonparametrics: Dirichlet process, CRP, Ewens, stick-breaking, Pitman-Yor, IBP

Exact finite-dimensional facts about Bayesian nonparametric priors. The Dirichlet process
DP(alpha, G0) has Beta(alpha p, alpha (1 - p)) marginals on a set of base mass p and Dirichlet
marginals on finite partitions (aggregation / lumping); its posterior after n observations is
DP(alpha + n, G_n) with G_n the convex combination of G0 and the empirical measure. The
Blackwell-MacQueen urn / Chinese restaurant process gives the predictive rules, the mean and
variance of the number of clusters K_n (a sum of independent Bernoulli(alpha / (alpha + i))
indicators) with logarithmic bounds, and the Ewens sampling formula (EPPF), whose ratios are the
predictive rules and which satisfies the addition (consistency) rule and exchangeability. The
Sethuraman stick-breaking construction is treated pathwise (telescoping, bounds, summability) and
in expectation under GEM(alpha) (independent Beta(1, alpha) fractions, so expectations of products
are products of expectations). The Pitman-Yor process PY(d, theta) gets its generalized CRP rules,
stick-breaking means, tie probability, expected cluster count and EPPF; the Indian buffet process
gets its feature counts. Every statement is exact.
-/

namespace StatKit.BayesianNonparametrics

open Finset Filter Topology

noncomputable section

/-! ## 1. Beta and Dirichlet moments -/

/-- Mean of Beta(a, b). -/
def betaMean (a b : ℝ) : ℝ := a / (a + b)

/-- Second raw moment of Beta(a, b). -/
def betaM2 (a b : ℝ) : ℝ := a * (a + 1) / ((a + b) * (a + b + 1))

/-- Variance of Beta(a, b). -/
def betaVar (a b : ℝ) : ℝ := a * b / ((a + b) ^ 2 * (a + b + 1))

/-- Covariance of two distinct cells (parameters ai, aj) of a Dirichlet vector with total
concentration a0. -/
def dirCov (ai aj a0 : ℝ) : ℝ := -(ai * aj) / (a0 ^ 2 * (a0 + 1))

section Beta

variable {a b : ℝ}

theorem betaMean_pos (ha : 0 < a) (hb : 0 < b) : 0 < betaMean a b := by
  unfold betaMean; positivity

theorem betaMean_lt_one (ha : 0 < a) (hb : 0 < b) : betaMean a b < 1 := by
  unfold betaMean; rw [div_lt_one (by linarith)]; linarith

theorem betaMean_add_swap (ha : 0 < a) (hb : 0 < b) : betaMean a b + betaMean b a = 1 := by
  unfold betaMean
  have h : a + b ≠ 0 := by positivity
  rw [add_comm b a, ← add_div, div_self h]

theorem one_sub_betaMean (ha : 0 < a) (hb : 0 < b) : 1 - betaMean a b = betaMean b a := by
  linarith [betaMean_add_swap ha hb]

theorem betaVar_eq_m2_sub (ha : 0 < a) (hb : 0 < b) :
    betaVar a b = betaM2 a b - betaMean a b ^ 2 := by
  unfold betaVar betaM2 betaMean
  have h1 : a + b ≠ 0 := by positivity
  have h2 : a + b + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem betaVar_eq_mean (ha : 0 < a) (hb : 0 < b) :
    betaVar a b = betaMean a b * (1 - betaMean a b) / (a + b + 1) := by
  unfold betaVar betaMean
  have h1 : a + b ≠ 0 := by positivity
  have h2 : a + b + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem betaVar_pos (ha : 0 < a) (hb : 0 < b) : 0 < betaVar a b := by
  unfold betaVar; positivity

theorem betaVar_symm (a b : ℝ) : betaVar a b = betaVar b a := by
  unfold betaVar; rw [add_comm a b, mul_comm a b]

theorem betaM2_pos (ha : 0 < a) (hb : 0 < b) : 0 < betaM2 a b := by
  unfold betaM2; positivity

/-- The second moment exceeds the squared mean (strict Jensen for Beta laws). -/
theorem betaMean_sq_lt_m2 (ha : 0 < a) (hb : 0 < b) : betaMean a b ^ 2 < betaM2 a b := by
  have := betaVar_pos ha hb; rw [betaVar_eq_m2_sub ha hb] at this; linarith

end Beta

section Dirichlet

variable {ai aj a0 : ℝ}

/-- The marginal of a Dirichlet cell with parameter ai in a vector of total a0 is
Beta(ai, a0 - ai); its variance. -/
theorem betaVar_marg (ai a0 : ℝ) :
    betaVar ai (a0 - ai) = ai * (a0 - ai) / (a0 ^ 2 * (a0 + 1)) := by
  unfold betaVar; rw [show ai + (a0 - ai) = a0 by ring]

theorem betaMean_marg (ai a0 : ℝ) : betaMean ai (a0 - ai) = ai / a0 := by
  unfold betaMean; rw [show ai + (a0 - ai) = a0 by ring]

theorem dirCov_symm (ai aj a0 : ℝ) : dirCov ai aj a0 = dirCov aj ai a0 := by
  unfold dirCov; rw [mul_comm ai aj]

theorem dirCov_neg (hi : 0 < ai) (hj : 0 < aj) (h0 : 0 < a0) : dirCov ai aj a0 < 0 := by
  unfold dirCov
  have : 0 < ai * aj / (a0 ^ 2 * (a0 + 1)) := by positivity
  rw [neg_div]; linarith

/-- Aggregation (lumping) of means: merging two Dirichlet cells adds their parameters. -/
theorem dir_lump_mean :
    betaMean ai (a0 - ai) + betaMean aj (a0 - aj) = betaMean (ai + aj) (a0 - (ai + aj)) := by
  rw [betaMean_marg, betaMean_marg, betaMean_marg, ← add_div]

/-- Aggregation (lumping) of variances: Var(G_i + G_j) = Var G_i + Var G_j + 2 Cov(G_i, G_j)
is the variance of the merged Beta(ai + aj, a0 - ai - aj) cell. -/
theorem dir_lump_var (h0 : 0 < a0) :
    betaVar ai (a0 - ai) + betaVar aj (a0 - aj) + 2 * dirCov ai aj a0
      = betaVar (ai + aj) (a0 - (ai + aj)) := by
  rw [betaVar_marg, betaVar_marg, betaVar_marg]
  unfold dirCov
  have h1 : a0 ^ 2 * (a0 + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Lumping a cell with the complement: a Dirichlet cell is Beta-distributed. -/
theorem dir_lump_total (h0 : 0 < a0) :
    betaVar ai (a0 - ai) + betaVar (a0 - ai) (a0 - (a0 - ai)) + 2 * dirCov ai (a0 - ai) a0 = 0 := by
  rw [dir_lump_var h0, show ai + (a0 - ai) = a0 by ring, sub_self]
  unfold betaVar; simp

end Dirichlet

/-! ## 2. Dirichlet process marginals -/

/-- Mean of G(A) under DP(alpha, G0) with G0(A) = p, i.e. of Beta(alpha p, alpha (1 - p)). -/
def dpMean (α p : ℝ) : ℝ := betaMean (α * p) (α * (1 - p))

/-- Variance of G(A) under DP(alpha, G0) with G0(A) = p. -/
def dpVar (α p : ℝ) : ℝ := betaVar (α * p) (α * (1 - p))

/-- Covariance of G(A), G(B) for disjoint A, B (Dirichlet cells alpha pA, alpha pB of total alpha). -/
def dpCov (α pA pB : ℝ) : ℝ := dirCov (α * pA) (α * pB) α

/-- Correlation of G(A), G(B) for disjoint A, B. -/
def dpCorr (α pA pB : ℝ) : ℝ := dpCov α pA pB / Real.sqrt (dpVar α pA * dpVar α pB)

section DP

variable {α p pA pB : ℝ}

theorem dpMean_eq (hα : 0 < α) (p : ℝ) : dpMean α p = p := by
  unfold dpMean betaMean
  rw [show α * p + α * (1 - p) = α by ring]
  field_simp

theorem dpVar_eq (hα : 0 < α) (p : ℝ) : dpVar α p = p * (1 - p) / (α + 1) := by
  unfold dpVar betaVar
  rw [show α * p + α * (1 - p) = α by ring]
  have h1 : α + 1 ≠ 0 := by positivity
  have h2 : α ≠ 0 := hα.ne'
  field_simp

theorem dpMean_add (hα : 0 < α) (pA pB : ℝ) : dpMean α (pA + pB) = dpMean α pA + dpMean α pB := by
  simp [dpMean_eq hα]

theorem dpVar_pos (hα : 0 < α) (h0 : 0 < p) (h1 : p < 1) : 0 < dpVar α p := by
  rw [dpVar_eq hα]
  have : 0 < 1 - p := by linarith
  positivity

theorem dpVar_nonneg (hα : 0 < α) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ dpVar α p := by
  rw [dpVar_eq hα]
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem dpVar_le (hα : 0 < α) (p : ℝ) : dpVar α p ≤ 1 / (4 * (α + 1)) := by
  rw [dpVar_eq hα, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (2 * p - 1)]

theorem dpVar_zero_base (hα : 0 < α) : dpVar α 0 = 0 := by simp [dpVar_eq hα]

theorem dpVar_one_base (hα : 0 < α) : dpVar α 1 = 0 := by simp [dpVar_eq hα]

theorem dpVar_compl (hα : 0 < α) (p : ℝ) : dpVar α (1 - p) = dpVar α p := by
  rw [dpVar_eq hα, dpVar_eq hα]; ring

/-- The DP prior variance is strictly decreasing in the concentration. -/
theorem dpVar_strictAntiOn (h0 : 0 < p) (h1 : p < 1) :
    StrictAntiOn (fun α => dpVar α p) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  simp only [dpVar_eq hx, dpVar_eq hy]
  have : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  exact div_lt_div_of_pos_left this (by linarith) (by linarith)

/-- As alpha -> 0+, Var G(A) -> p (1 - p) (the prior concentrates on point masses). -/
theorem dpVar_tendsto_zero (p : ℝ) :
    Tendsto (fun α => dpVar α p) (𝓝[>] 0) (𝓝 (p * (1 - p))) := by
  have h : Tendsto (fun α : ℝ => p * (1 - p) / (α + 1)) (𝓝 0) (𝓝 (p * (1 - p) / (0 + 1))) :=
    tendsto_const_nhds.div (tendsto_id.add tendsto_const_nhds) (by norm_num)
  rw [zero_add, div_one] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  exact eventually_nhdsWithin_of_forall fun x hx => (dpVar_eq hx p).symm

/-- As alpha -> infinity, Var G(A) -> 0 (the prior concentrates on G0). -/
theorem dpVar_tendsto_atTop (p : ℝ) : Tendsto (fun α => dpVar α p) atTop (𝓝 0) := by
  have h : Tendsto (fun α : ℝ => p * (1 - p) / (α + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_id)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx using (dpVar_eq hx p).symm

theorem dpCov_eq (hα : 0 < α) (pA pB : ℝ) : dpCov α pA pB = -(pA * pB) / (α + 1) := by
  unfold dpCov dirCov
  have h1 : α + 1 ≠ 0 := by positivity
  have h2 : α ≠ 0 := hα.ne'
  field_simp

theorem dpCov_nonpos (hα : 0 < α) (hA : 0 ≤ pA) (hB : 0 ≤ pB) : dpCov α pA pB ≤ 0 := by
  rw [dpCov_eq hα, neg_div]
  have : 0 ≤ pA * pB / (α + 1) := by positivity
  linarith

theorem dpCov_neg (hα : 0 < α) (hA : 0 < pA) (hB : 0 < pB) : dpCov α pA pB < 0 := by
  rw [dpCov_eq hα, neg_div]
  have : 0 < pA * pB / (α + 1) := by positivity
  linarith

/-- Lumping for the DP: G(A ∪ B) = G(A) + G(B) has the DP variance at base mass pA + pB. -/
theorem dpVar_union (hα : 0 < α) (pA pB : ℝ) :
    dpVar α (pA + pB) = dpVar α pA + dpVar α pB + 2 * dpCov α pA pB := by
  rw [dpVar_eq hα, dpVar_eq hα, dpVar_eq hα, dpCov_eq hα]
  have h1 : α + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem dpCorr_sq (hα : 0 < α) (hA0 : 0 < pA) (hA1 : pA < 1) (hB0 : 0 < pB) (hB1 : pB < 1) :
    dpCorr α pA pB ^ 2 = pA * pB / ((1 - pA) * (1 - pB)) := by
  have vA := dpVar_pos hα hA0 hA1
  have vB := dpVar_pos hα hB0 hB1
  unfold dpCorr
  rw [div_pow, Real.sq_sqrt (by positivity), dpCov_eq hα, dpVar_eq hα, dpVar_eq hα]
  have h1 : α + 1 ≠ 0 := by positivity
  have h2 : 1 - pA ≠ 0 := by linarith
  have h3 : 1 - pB ≠ 0 := by linarith
  have h4 : pA ≠ 0 := hA0.ne'
  have h5 : pB ≠ 0 := hB0.ne'
  field_simp

theorem dpCorr_neg (hα : 0 < α) (hA0 : 0 < pA) (hA1 : pA < 1) (hB0 : 0 < pB) (hB1 : pB < 1) :
    dpCorr α pA pB < 0 := by
  have vA := dpVar_pos hα hA0 hA1
  have vB := dpVar_pos hα hB0 hB1
  exact div_neg_of_neg_of_pos (dpCov_neg hα hA0 hB0) (Real.sqrt_pos.2 (mul_pos vA vB))

/-- Exact correlation of disjoint DP cells: -sqrt(pA pB / ((1 - pA)(1 - pB))), free of alpha. -/
theorem dpCorr_eq (hα : 0 < α) (hA0 : 0 < pA) (hA1 : pA < 1) (hB0 : 0 < pB) (hB1 : pB < 1) :
    dpCorr α pA pB = -Real.sqrt (pA * pB / ((1 - pA) * (1 - pB))) := by
  rw [← dpCorr_sq hα hA0 hA1 hB0 hB1, Real.sqrt_sq_eq_abs,
    abs_of_neg (dpCorr_neg hα hA0 hA1 hB0 hB1), neg_neg]

/-- Disjointness (pA + pB ≤ 1) keeps the correlation in [-1, 0). -/
theorem dpCorr_ge_neg_one (hα : 0 < α) (hA0 : 0 < pA) (hA1 : pA < 1) (hB0 : 0 < pB)
    (hB1 : pB < 1) (hAB : pA + pB ≤ 1) : -1 ≤ dpCorr α pA pB := by
  have hsq := dpCorr_sq hα hA0 hA1 hB0 hB1
  have hle : dpCorr α pA pB ^ 2 ≤ 1 := by
    rw [hsq, div_le_one (mul_pos (by linarith) (by linarith))]
    nlinarith
  nlinarith [dpCorr_neg hα hA0 hA1 hB0 hB1]

/-- Correlation -1 exactly for complementary sets. -/
theorem dpCorr_compl (hα : 0 < α) (hA0 : 0 < pA) (hA1 : pA < 1) :
    dpCorr α pA (1 - pA) = -1 := by
  rw [dpCorr_eq hα hA0 hA1 (by linarith) (by linarith)]
  have h2 : 1 - pA ≠ 0 := by linarith
  have h4 : pA ≠ 0 := hA0.ne'
  rw [show 1 - (1 - pA) = pA by ring, show pA * (1 - pA) / ((1 - pA) * pA) = 1 by field_simp, Real.sqrt_one]

end DP

/-! ## 3. Posterior updating -/

/-- Posterior base mass G_n(A) after n observations with k of them in A. -/
def postBase (α n p0 k : ℝ) : ℝ := (α * p0 + k) / (α + n)

/-- Prior weight of the posterior base measure. -/
def shrinkW (α n : ℝ) : ℝ := α / (α + n)

/-- Posterior variance of G(A): G(A) | data ~ Beta(alpha p0 + k, alpha (1 - p0) + n - k). -/
def postVar (α n p0 k : ℝ) : ℝ := betaVar (α * p0 + k) (α * (1 - p0) + (n - k))

/-- DP posterior update of (concentration, base mass of A) by n observations, k of them in A. -/
def dpUpdate (s : ℝ × ℝ) (n k : ℝ) : ℝ × ℝ := (s.1 + n, postBase s.1 n s.2 k)

section Posterior

variable {α n p0 k : ℝ}

/-- The posterior base mass is the Beta posterior mean. -/
theorem postBase_eq_betaMean (α n p0 k : ℝ) :
    postBase α n p0 k = betaMean (α * p0 + k) (α * (1 - p0) + (n - k)) := by
  unfold postBase betaMean; congr 1; ring

theorem postVar_eq (h : 0 < α + n) :
    postVar α n p0 k = postBase α n p0 k * (1 - postBase α n p0 k) / (α + n + 1) := by
  unfold postVar betaVar postBase
  rw [show α * p0 + k + (α * (1 - p0) + (n - k)) = α + n by ring]
  have h1 : α + n ≠ 0 := h.ne'
  have h2 : α + n + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Posterior base = shrinkage combination of prior base and empirical frequency. -/
theorem postBase_eq_convex (hα : 0 < α) (hn : 0 < n) :
    postBase α n p0 k = shrinkW α n * p0 + (1 - shrinkW α n) * (k / n) := by
  unfold postBase shrinkW
  have h1 : α + n ≠ 0 := by positivity
  have h2 : n ≠ 0 := hn.ne'
  field_simp
  ring

theorem postBase_prior (hα : 0 < α) (p0 : ℝ) : postBase α 0 p0 0 = p0 := by
  unfold postBase; rw [add_zero, add_zero]; field_simp

theorem postBase_nonneg (hα : 0 < α) (hn : 0 ≤ n) (hp : 0 ≤ p0) (hk : 0 ≤ k) :
    0 ≤ postBase α n p0 k := by unfold postBase; positivity

theorem postBase_le_one (hα : 0 < α) (hn : 0 ≤ n) (hp : p0 ≤ 1) (hk : k ≤ n) :
    postBase α n p0 k ≤ 1 := by
  unfold postBase; rw [div_le_one (by linarith)]; nlinarith

theorem one_sub_shrinkW (hα : 0 < α) (hn : 0 ≤ n) : 1 - shrinkW α n = n / (α + n) := by
  unfold shrinkW
  have h1 : α + n ≠ 0 := by positivity
  field_simp
  ring

theorem shrinkW_pos (hα : 0 < α) (hn : 0 ≤ n) : 0 < shrinkW α n := by unfold shrinkW; positivity

theorem shrinkW_lt_one (hα : 0 < α) (hn : 0 < n) : shrinkW α n < 1 := by
  unfold shrinkW; rw [div_lt_one (by linarith)]; linarith

theorem shrinkW_zero (hα : 0 < α) : shrinkW α 0 = 1 := by unfold shrinkW; rw [add_zero, div_self hα.ne']

theorem shrinkW_strictAntiOn (hα : 0 < α) : StrictAntiOn (shrinkW α) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  unfold shrinkW
  exact div_lt_div_of_pos_left hα (by linarith) (by linarith)

theorem shrinkW_strictMonoOn (hn : 0 < n) : StrictMonoOn (fun α => shrinkW α n) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  unfold shrinkW
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem shrinkW_tendsto (α : ℝ) : Tendsto (fun m : ℕ => shrinkW α m) atTop (𝓝 0) := by
  unfold shrinkW
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left _ α tendsto_natCast_atTop_atTop)

/-- Posterior base minus empirical frequency = prior weight times (prior base minus frequency). -/
theorem postBase_sub_freq (hα : 0 < α) (hn : 0 < n) :
    postBase α n p0 k - k / n = shrinkW α n * (p0 - k / n) := by
  rw [postBase_eq_convex hα hn]; ring

/-- Posterior consistency bound |G_n(A) - k/n| ≤ alpha / (alpha + n). -/
theorem abs_postBase_sub_freq_le (hα : 0 < α) (hn : 0 < n) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (hk0 : 0 ≤ k) (hkn : k ≤ n) : |postBase α n p0 k - k / n| ≤ shrinkW α n := by
  rw [postBase_sub_freq hα hn, abs_mul, abs_of_pos (shrinkW_pos hα hn.le)]
  have hf0 : 0 ≤ k / n := div_nonneg hk0 hn.le
  have hf1 : k / n ≤ 1 := by rw [div_le_one hn]; exact hkn
  have : |p0 - k / n| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hw := shrinkW_pos hα hn.le
  nlinarith

/-- Posterior consistency: for any counts k_m ≤ m the posterior base tracks the empirical
frequency, G_m(A) - k_m / m -> 0. -/
theorem postBase_sub_freq_tendsto (hα : 0 < α) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (kk : ℕ → ℕ)
    (hkk : ∀ m, kk m ≤ m) :
    Tendsto (fun m : ℕ => postBase α m p0 (kk m) - (kk m : ℝ) / m) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (shrinkW_tendsto α)
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Real.norm_eq_abs]
  exact abs_postBase_sub_freq_le hα (by exact_mod_cast hm) hp0 hp1 (by positivity)
    (by exact_mod_cast hkk m)

theorem postVar_le (h : 0 < α + n) : postVar α n p0 k ≤ 1 / (4 * (α + n + 1)) := by
  rw [postVar_eq h, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [sq_nonneg (2 * postBase α n p0 k - 1)]

theorem postVar_nonneg (hα : 0 < α) (hn : 0 ≤ n) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (hk0 : 0 ≤ k)
    (hkn : k ≤ n) : 0 ≤ postVar α n p0 k := by
  rw [postVar_eq (by linarith)]
  have := postBase_nonneg hα hn hp0 hk0
  have : 0 ≤ 1 - postBase α n p0 k := by linarith [postBase_le_one hα hn hp1 hkn]
  have : 0 < α + n + 1 := by linarith
  positivity

/-- Posterior variance contracts to zero. -/
theorem postVar_tendsto (hα : 0 < α) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (kk : ℕ → ℕ)
    (hkk : ∀ m, kk m ≤ m) : Tendsto (fun m : ℕ => postVar α m p0 (kk m)) atTop (𝓝 0) := by
  have hg : Tendsto (fun m : ℕ => 1 / (4 * (α + m + 1))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    apply Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
    exact tendsto_atTop_add_const_right _ 1
      (tendsto_atTop_add_const_left _ α tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun m => ?_) (fun m => postVar_le (by positivity)) hg
  exact postVar_nonneg hα (by positivity) hp0 hp1 (by positivity) (by exact_mod_cast hkk m)

/-- Sequential updating by n1 then n2 observations equals batch updating by n1 + n2. -/
theorem dpUpdate_seq (s : ℝ × ℝ) (n₁ k₁ n₂ k₂ : ℝ) (h : s.1 + n₁ ≠ 0) :
    dpUpdate (dpUpdate s n₁ k₁) n₂ k₂ = dpUpdate s (n₁ + n₂) (k₁ + k₂) := by
  unfold dpUpdate postBase
  ext
  · simp only; ring
  · simp only
    rw [show s.1 + n₁ + n₂ = s.1 + (n₁ + n₂) by ring]
    congr 1
    field_simp
    ring

/-- Order of the two data batches does not matter. -/
theorem dpUpdate_comm (s : ℝ × ℝ) (n₁ k₁ n₂ k₂ : ℝ) (h₁ : s.1 + n₁ ≠ 0) (h₂ : s.1 + n₂ ≠ 0) :
    dpUpdate (dpUpdate s n₁ k₁) n₂ k₂ = dpUpdate (dpUpdate s n₂ k₂) n₁ k₁ := by
  rw [dpUpdate_seq s n₁ k₁ n₂ k₂ h₁, dpUpdate_seq s n₂ k₂ n₁ k₁ h₂, add_comm n₁, add_comm k₁]

theorem dpUpdate_none (s : ℝ × ℝ) (h : s.1 ≠ 0) : dpUpdate s 0 0 = s := by
  unfold dpUpdate postBase
  ext
  · simp
  · simp only [add_zero]; field_simp

/-- One observation at a time: n single updates compose to the batch posterior. -/
theorem dpUpdate_iterate (α p0 : ℝ) (hα : 0 < α) (x : ℕ → ℝ) (m : ℕ) :
    (List.range m).foldl (fun s i => dpUpdate s 1 (x i)) (α, p0)
      = dpUpdate (α, p0) m (∑ i ∈ range m, x i) := by
  induction m with
  | zero => simp [dpUpdate_none (α, p0) hα.ne']
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      dpUpdate_seq _ _ _ _ _ (by simp; positivity), sum_range_succ]
    push_cast; rfl

end Posterior

/-! ## 4. Blackwell-MacQueen urn and the Chinese restaurant process -/

/-- Probability that observation n + 1 opens a new table (draws a fresh atom from G0). -/
def predNew (α n : ℝ) : ℝ := α / (α + n)

/-- Probability that observation n + 1 joins an existing table of size m. -/
def predOld (α n m : ℝ) : ℝ := m / (α + n)

/-- Tie probability P(X1 = X2) for a diffuse base measure. -/
def tieProb (α : ℝ) : ℝ := predOld α 1 1

/-- E[K_n]: K_n is a sum of independent Bernoulli(alpha / (alpha + i)) new-table indicators. -/
def crpMean (α : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, α / (α + i)

/-- Var(K_n): sum of the Bernoulli variances of the new-table indicators. -/
def crpVar (α : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, predNew α i * (1 - predNew α i)

section CRP

variable {α : ℝ}

theorem predNew_eq_shrinkW (α n : ℝ) : predNew α n = shrinkW α n := rfl

theorem predNew_zero (hα : 0 < α) : predNew α 0 = 1 := by
  unfold predNew; rw [add_zero, div_self hα.ne']

theorem predNew_pos (hα : 0 < α) {n : ℝ} (hn : 0 ≤ n) : 0 < predNew α n := by
  unfold predNew; positivity

theorem predOld_pos (hα : 0 < α) {n m : ℝ} (hn : 0 ≤ n) (hm : 0 < m) : 0 < predOld α n m := by
  unfold predOld; positivity

/-- Predictive probabilities of the Polya urn sum to one. -/
theorem crp_normalize (hα : 0 < α) {K n : ℕ} (c : Fin K → ℕ) (hc : ∑ i, c i = n) :
    predNew α n + ∑ i, predOld α n (c i) = 1 := by
  unfold predNew predOld
  have hs : ∑ i, (c i : ℝ) = n := by exact_mod_cast hc
  have h : α + n ≠ 0 := by positivity
  rw [← sum_div, hs, ← add_div, div_self h]

/-- With all n previous observations at one table. -/
theorem crp_normalize_one (hα : 0 < α) (n : ℝ) (hn : 0 ≤ n) : predNew α n + predOld α n n = 1 := by
  unfold predNew predOld
  have h : α + n ≠ 0 := by positivity
  rw [← add_div, div_self h]

theorem tieProb_eq (α : ℝ) : tieProb α = 1 / (α + 1) := rfl

theorem tieProb_add_predNew (hα : 0 < α) : tieProb α + predNew α 1 = 1 := by
  rw [add_comm]; exact crp_normalize_one hα 1 zero_le_one

theorem tieProb_pos (hα : 0 < α) : 0 < tieProb α := by rw [tieProb_eq]; positivity

theorem tieProb_lt_one (hα : 0 < α) : tieProb α < 1 := by
  rw [tieProb_eq, div_lt_one (by linarith)]; linarith

theorem tieProb_strictAntiOn : StrictAntiOn tieProb (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  rw [tieProb_eq, tieProb_eq]
  exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)

/-- Pairwise co-clustering: the chance customers i and j share a table is the tie probability,
which equals 1 - E[K_2] + 1. -/
theorem tieProb_eq_two_sub_crpMean (hα : 0 < α) : tieProb α = 2 - crpMean α 2 := by
  unfold crpMean
  simp only [sum_range_succ, range_zero, sum_empty, Nat.cast_zero, Nat.cast_one, add_zero]
  rw [tieProb_eq, div_self hα.ne']
  have h : α + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem crpMean_zero (α : ℝ) : crpMean α 0 = 0 := by simp [crpMean]

theorem crpMean_succ (α : ℝ) (n : ℕ) : crpMean α (n + 1) = crpMean α n + α / (α + n) := by
  simp [crpMean, sum_range_succ]

theorem crpMean_one (hα : 0 < α) : crpMean α 1 = 1 := by
  simp [crpMean, hα.ne']

theorem crpMean_two (hα : 0 < α) : crpMean α 2 = 1 + α / (α + 1) := by
  rw [crpMean_succ, crpMean_one hα]; norm_num

theorem crpMean_term_pos (hα : 0 < α) (i : ℕ) : 0 < α / (α + i) := by positivity

theorem crpMean_term_le_one (hα : 0 < α) (i : ℕ) : α / (α + i) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

theorem crpMean_nonneg (hα : 0 < α) (n : ℕ) : 0 ≤ crpMean α n :=
  sum_nonneg fun i _ => (crpMean_term_pos hα i).le

theorem crpMean_strictMono (hα : 0 < α) : StrictMono (crpMean α) :=
  strictMono_nat_of_lt_succ fun n => by rw [crpMean_succ]; linarith [crpMean_term_pos hα n]

theorem crpMean_ge_one (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ crpMean α n := by
  rw [← crpMean_one hα]; exact (crpMean_strictMono hα).monotone hn

theorem crpMean_le (hα : 0 < α) (n : ℕ) : crpMean α n ≤ n := by
  unfold crpMean
  calc ∑ i ∈ range n, α / (α + i) ≤ ∑ _i ∈ range n, (1 : ℝ) :=
        sum_le_sum fun i _ => crpMean_term_le_one hα i
    _ = n := by simp

/-- For n ≥ 2, strictly fewer than n clusters are expected. -/
theorem crpMean_lt (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) : crpMean α n < n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [crpMean_succ]
  have h1 := crpMean_le hα (m + 1)
  have h2 : α / (α + ((m + 1 : ℕ) : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  push_cast at *
  linarith

/-- E[K_n] is strictly increasing in alpha once n ≥ 2. -/
theorem crpMean_strictMonoOn_conc {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (fun α => crpMean α n) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  unfold crpMean
  apply sum_lt_sum
  · intro i _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  · refine ⟨1, by simp; omega, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith

/-- Telescoping lower bound: E[K_n] ≥ alpha log(1 + n / alpha). -/
theorem crpMean_ge_log (hα : 0 < α) (n : ℕ) : α * Real.log (1 + n / α) ≤ crpMean α n := by
  have key : ∀ i : ℕ, α * (Real.log (α + (i + 1 : ℕ)) - Real.log (α + i)) ≤ α / (α + i) := by
    intro i
    have hp : 0 < α + i := by positivity
    have hq : 0 < α + (i + 1 : ℕ) := by positivity
    rw [← Real.log_div hq.ne' hp.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [show (α + ((i + 1 : ℕ) : ℝ)) / (α + i) - 1 = 1 / (α + i) by push_cast; field_simp; ring]
      at this
    calc α * Real.log ((α + ((i + 1 : ℕ) : ℝ)) / (α + i)) ≤ α * (1 / (α + i)) :=
          mul_le_mul_of_nonneg_left this hα.le
      _ = α / (α + i) := by ring
  have tel := sum_range_sub (fun i : ℕ => Real.log (α + i)) n
  simp only [Nat.cast_zero, add_zero] at tel
  have hl : Real.log (1 + n / α) = Real.log (α + n) - Real.log α := by
    rw [← Real.log_div (by positivity) hα.ne']; congr 1; field_simp
  rw [hl, ← tel, mul_sum]
  exact sum_le_sum fun i _ => key i

/-- Telescoping upper bound: E[K_{m+1}] ≤ 1 + alpha log(1 + m / alpha). -/
theorem crpMean_le_log (hα : 0 < α) (m : ℕ) :
    crpMean α (m + 1) ≤ 1 + α * Real.log (1 + m / α) := by
  have key : ∀ i : ℕ, α / (α + (i + 1 : ℕ)) ≤ α * (Real.log (α + (i + 1 : ℕ)) - Real.log (α + i)) := by
    intro i
    have hp : 0 < α + i := by positivity
    have hq : 0 < α + (i + 1 : ℕ) := by positivity
    rw [← Real.log_div hq.ne' hp.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at h
    rw [Real.log_div hq.ne' hp.ne']
    rw [show (α + (i : ℝ)) / (α + ((i + 1 : ℕ) : ℝ)) - 1 = -(1 / (α + ((i + 1 : ℕ) : ℝ))) by
      push_cast; field_simp; ring] at h
    have : 1 / (α + ((i + 1 : ℕ) : ℝ)) ≤ Real.log (α + ((i + 1 : ℕ) : ℝ)) - Real.log (α + i) := by
      linarith
    calc α / (α + ((i + 1 : ℕ) : ℝ)) = α * (1 / (α + ((i + 1 : ℕ) : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hα.le
  unfold crpMean
  rw [sum_range_succ', Nat.cast_zero, add_zero, div_self hα.ne', add_comm _ (1 : ℝ)]
  have tel := sum_range_sub (fun i : ℕ => Real.log (α + i)) m
  simp only [Nat.cast_zero, add_zero] at tel
  have hl : Real.log (1 + m / α) = Real.log (α + m) - Real.log α := by
    rw [← Real.log_div (by positivity) hα.ne']; congr 1; field_simp
  rw [hl, ← tel, mul_sum]
  gcongr with i _
  have := key i
  push_cast at this ⊢
  exact this

/-- K_n grows without bound (logarithmically). -/
theorem crpMean_tendsto (hα : 0 < α) : Tendsto (crpMean α) atTop atTop := by
  refine tendsto_atTop_mono (crpMean_ge_log hα) ?_
  apply Tendsto.const_mul_atTop hα
  apply Real.tendsto_log_atTop.comp
  apply tendsto_atTop_add_const_left
  exact tendsto_natCast_atTop_atTop.atTop_div_const hα

theorem crpVar_eq_sum (hα : 0 < α) (n : ℕ) :
    crpVar α n = ∑ i ∈ range n, α * i / (α + i) ^ 2 := by
  unfold crpVar predNew
  refine sum_congr rfl fun i _ => ?_
  have h : α + i ≠ 0 := by positivity
  field_simp
  ring

/-- Var(K_n) = E[K_n] - sum of squared new-table probabilities. -/
theorem crpVar_eq_mean_sub (α : ℝ) (n : ℕ) :
    crpVar α n = crpMean α n - ∑ i ∈ range n, (α / (α + i)) ^ 2 := by
  unfold crpVar crpMean predNew
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem crpVar_nonneg (hα : 0 < α) (n : ℕ) : 0 ≤ crpVar α n := by
  rw [crpVar_eq_sum hα]
  exact sum_nonneg fun i _ => by positivity

theorem crpVar_one (hα : 0 < α) : crpVar α 1 = 0 := by
  simp [crpVar_eq_sum hα]

theorem crpVar_succ (hα : 0 < α) (n : ℕ) :
    crpVar α (n + 1) = crpVar α n + α * n / (α + n) ^ 2 := by
  rw [crpVar_eq_sum hα, crpVar_eq_sum hα, sum_range_succ]

theorem crpVar_pos (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) : 0 < crpVar α n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [crpVar_succ hα]
  have := crpVar_nonneg hα (m + 1)
  have : 0 < α * ((m + 1 : ℕ) : ℝ) / (α + ((m + 1 : ℕ) : ℝ)) ^ 2 := by positivity
  linarith

/-- Underdispersion: Var(K_n) < E[K_n] for n ≥ 1. -/
theorem crpVar_lt_mean (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) : crpVar α n < crpMean α n := by
  rw [crpVar_eq_mean_sub]
  have : 0 < ∑ i ∈ range n, (α / (α + i)) ^ 2 :=
    sum_pos (fun i _ => by positivity) ⟨0, by simp; omega⟩
  linarith

/-- Fano factor of the cluster count is below one (sub-Poisson). -/
theorem crpFano_lt_one (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) : crpVar α n / crpMean α n < 1 := by
  have h := crpMean_ge_one hα hn
  rw [div_lt_one (by linarith)]
  exact crpVar_lt_mean hα hn

theorem crpVar_le_mean (hα : 0 < α) (n : ℕ) : crpVar α n ≤ crpMean α n := by
  rw [crpVar_eq_mean_sub]
  have : 0 ≤ ∑ i ∈ range n, (α / (α + i)) ^ 2 := sum_nonneg fun i _ => by positivity
  linarith

end CRP

/-! ## 5. Rising factorials and exchangeable partition probability functions -/

/-- Rising factorial (Pochhammer symbol) a (a + 1) ... (a + n - 1). -/
def risingFac (a : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (a + i)

/-- Pitman-Yor EPPF for table sizes c (each ≥ 1) of n = sum c customers. -/
def eppfPY (d θ : ℝ) {K : ℕ} (c : Fin K → ℕ) : ℝ :=
  (∏ j ∈ range K, (θ + j * d)) * (∏ i, risingFac (1 - d) (c i - 1)) / risingFac θ (∑ i, c i)

/-- Ewens sampling formula (EPPF of DP(alpha)) for table sizes c. -/
def eppfDP (α : ℝ) {K : ℕ} (c : Fin K → ℕ) : ℝ :=
  α ^ K * (∏ i, ((c i - 1).factorial : ℝ)) / risingFac α (∑ i, c i)

/-- Table sizes after customer n + 1 joins table j. -/
def incr {K : ℕ} (c : Fin K → ℕ) (j : Fin K) : Fin K → ℕ := fun i => c i + if i = j then 1 else 0

section Rising

variable {a : ℝ}

theorem risingFac_zero (a : ℝ) : risingFac a 0 = 1 := by simp [risingFac]

theorem risingFac_succ (a : ℝ) (n : ℕ) : risingFac a (n + 1) = risingFac a n * (a + n) := by
  simp [risingFac, prod_range_succ]

theorem risingFac_succ_left (a : ℝ) (n : ℕ) : risingFac a (n + 1) = a * risingFac (a + 1) n := by
  unfold risingFac
  rw [prod_range_succ']
  simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => by ring

theorem risingFac_one_eq (a : ℝ) : risingFac a 1 = a := by simp [risingFac]

theorem risingFac_pos (ha : 0 < a) (n : ℕ) : 0 < risingFac a n :=
  prod_pos fun i _ => by positivity

theorem risingFac_ne_zero (ha : 0 < a) (n : ℕ) : risingFac a n ≠ 0 := (risingFac_pos ha n).ne'

theorem risingFac_one (n : ℕ) : risingFac 1 n = n.factorial := by
  induction n with
  | zero => simp [risingFac]
  | succ n ih => rw [risingFac_succ, ih, Nat.factorial_succ]; push_cast; ring

theorem risingFac_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    risingFac x n ≤ risingFac y n :=
  by
  induction n with
  | zero => simp [risingFac_zero]
  | succ m ih =>
    rw [risingFac_succ, risingFac_succ]
    have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact mul_le_mul ih (by linarith) (by positivity) (risingFac_pos (by linarith) m).le

theorem risingFac_strictMonoOn (n : ℕ) (hn : 1 ≤ n) :
    StrictMonoOn (fun a => risingFac a n) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [risingFac_succ]
  have h1 := risingFac_mono hx hxy.le m
  have h2 := risingFac_pos hx m
  have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

theorem sum_incr {K : ℕ} (c : Fin K → ℕ) (j : Fin K) : ∑ i, incr c j i = ∑ i, c i + 1 := by
  simp [incr, sum_add_distrib]

theorem incr_self {K : ℕ} (c : Fin K → ℕ) (j : Fin K) : incr c j j = c j + 1 := by simp [incr]

theorem incr_ne {K : ℕ} (c : Fin K → ℕ) {i j : Fin K} (h : i ≠ j) : incr c j i = c i := by
  simp [incr, h]

theorem prod_incr (d : ℝ) {K : ℕ} (c : Fin K → ℕ) (j : Fin K) (hj : 1 ≤ c j) :
    ∏ i, risingFac (1 - d) (incr c j i - 1) = (c j - d) * ∏ i, risingFac (1 - d) (c i - 1) := by
  rw [← mul_prod_erase univ _ (mem_univ j),
    ← mul_prod_erase univ (fun i => risingFac (1 - d) (c i - 1)) (mem_univ j)]
  have hrest : ∏ i ∈ univ.erase j, risingFac (1 - d) (incr c j i - 1)
      = ∏ i ∈ univ.erase j, risingFac (1 - d) (c i - 1) :=
    prod_congr rfl fun i hi => by rw [incr_ne c (ne_of_mem_erase hi)]
  rw [hrest, ← mul_assoc]
  congr 1
  obtain ⟨m, hm⟩ : ∃ m, c j = m + 1 := ⟨c j - 1, by omega⟩
  rw [incr_self, hm, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
    risingFac_succ]
  push_cast
  ring

end Rising

section EPPF

variable {d θ α : ℝ} {K : ℕ}

/-- At d = 0 the Pitman-Yor EPPF is the Ewens sampling formula. -/
theorem eppfPY_zero (α : ℝ) (c : Fin K → ℕ) : eppfPY 0 α c = eppfDP α c := by
  unfold eppfPY eppfDP
  simp only [mul_zero, add_zero, prod_const, card_range, sub_zero, risingFac_one]

/-- Exchangeability: the EPPF is a symmetric function of the table sizes. -/
theorem eppfPY_perm (d θ : ℝ) (c : Fin K → ℕ) (σ : Equiv.Perm (Fin K)) :
    eppfPY d θ (c ∘ σ) = eppfPY d θ c := by
  have h1 : ∏ i, risingFac (1 - d) (c (σ i) - 1) = ∏ i, risingFac (1 - d) (c i - 1) :=
    Equiv.prod_comp σ (fun i => risingFac (1 - d) (c i - 1))
  have h2 : ∑ i, c (σ i) = ∑ i, c i := Equiv.sum_comp σ c
  simp only [eppfPY, Function.comp_apply, h1, h2]

theorem eppfDP_perm (α : ℝ) (c : Fin K → ℕ) (σ : Equiv.Perm (Fin K)) :
    eppfDP α (c ∘ σ) = eppfDP α c := by
  rw [← eppfPY_zero, ← eppfPY_zero, eppfPY_perm]

/-- EPPF ratio for joining table j is the generalized CRP rule (c_j - d) / (theta + n). -/
theorem eppfPY_incr (hθ : 0 < θ) (c : Fin K → ℕ) (j : Fin K) (hj : 1 ≤ c j) :
    eppfPY d θ (incr c j) = eppfPY d θ c * ((c j - d) / (θ + ∑ i, (c i : ℝ))) := by
  unfold eppfPY
  rw [sum_incr, prod_incr d c j hj, risingFac_succ]
  have h1 := risingFac_ne_zero hθ (∑ i, c i)
  have h2 : θ + ((∑ i, c i : ℕ) : ℝ) ≠ 0 := by positivity
  have hp : ∀ L : ℕ, ∏ x ∈ range L, (θ + (x : ℝ) * d) = ∏ x ∈ range L, (θ + d * x) :=
    fun L => prod_congr rfl fun _ _ => by ring
  simp only [hp]
  push_cast at h2 ⊢
  field_simp

/-- EPPF ratio for opening a new table is (theta + K d) / (theta + n). -/
theorem eppfPY_new (hθ : 0 < θ) (c : Fin K → ℕ) :
    eppfPY d θ (Fin.cons 1 c : Fin (K + 1) → ℕ)
      = eppfPY d θ c * ((θ + K * d) / (θ + ∑ i, (c i : ℝ))) := by
  unfold eppfPY
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Nat.sub_self, risingFac_zero, one_mul]
  rw [prod_range_succ, add_comm 1, risingFac_succ]
  have h1 := risingFac_ne_zero hθ (∑ i, c i)
  have h2 : θ + ((∑ i, c i : ℕ) : ℝ) ≠ 0 := by positivity
  have hp : ∀ L : ℕ, ∏ x ∈ range L, (θ + (x : ℝ) * d) = ∏ x ∈ range L, (θ + d * x) :=
    fun L => prod_congr rfl fun _ _ => by ring
  simp only [hp]
  push_cast at h2 ⊢
  field_simp

/-- Addition rule (Kolmogorov consistency) of the Pitman-Yor EPPF: summing over the K + 1 ways
customer n + 1 can be seated recovers the EPPF at size n. -/
theorem eppfPY_addition (hθ : 0 < θ) (c : Fin K → ℕ) (hc : ∀ j, 1 ≤ c j) :
    ∑ j, eppfPY d θ (incr c j) + eppfPY d θ (Fin.cons 1 c : Fin (K + 1) → ℕ) = eppfPY d θ c := by
  simp only [eppfPY_incr hθ c _ (hc _), eppfPY_new hθ c, ← mul_sum, ← mul_add]
  have hs : 0 ≤ ∑ i, (c i : ℝ) := by positivity
  have h2 : θ + ∑ i, (c i : ℝ) ≠ 0 := by positivity
  have : ∑ j, ((c j : ℝ) - d) / (θ + ∑ i, (c i : ℝ)) + (θ + K * d) / (θ + ∑ i, (c i : ℝ)) = 1 := by
    rw [← sum_div, ← add_div, div_eq_one_iff_eq h2, sum_sub_distrib]
    simp
    ring
  rw [this, mul_one]

theorem eppfDP_incr (hα : 0 < α) (c : Fin K → ℕ) (j : Fin K) (hj : 1 ≤ c j) :
    eppfDP α (incr c j) = eppfDP α c * predOld α (∑ i, (c i : ℝ)) (c j) := by
  rw [← eppfPY_zero, ← eppfPY_zero, eppfPY_incr hα c j hj, sub_zero]; rfl

theorem eppfDP_new (hα : 0 < α) (c : Fin K → ℕ) :
    eppfDP α (Fin.cons 1 c : Fin (K + 1) → ℕ) = eppfDP α c * predNew α (∑ i, (c i : ℝ)) := by
  rw [← eppfPY_zero, ← eppfPY_zero, eppfPY_new hα c, mul_zero, add_zero]; rfl

/-- Addition rule for the Ewens sampling formula. -/
theorem eppfDP_addition (hα : 0 < α) (c : Fin K → ℕ) (hc : ∀ j, 1 ≤ c j) :
    ∑ j, eppfDP α (incr c j) + eppfDP α (Fin.cons 1 c : Fin (K + 1) → ℕ) = eppfDP α c := by
  simp only [← eppfPY_zero]
  exact eppfPY_addition hα c hc

theorem eppfDP_pos (hα : 0 < α) (c : Fin K → ℕ) : 0 < eppfDP α c := by
  unfold eppfDP
  have := risingFac_pos hα (∑ i, c i)
  positivity

theorem eppfPY_pos (hd0 : 0 ≤ d) (hd1 : d < 1) (hθ : 0 < θ) (c : Fin K → ℕ) :
    0 < eppfPY d θ c := by
  unfold eppfPY
  have h1 := risingFac_pos hθ (∑ i, c i)
  have h2 : 0 < ∏ j ∈ range K, (θ + j * d) := prod_pos fun j _ => by positivity
  have h3 : 0 < ∏ i, risingFac (1 - d) (c i - 1) :=
    prod_pos fun i _ => risingFac_pos (by linarith) _
  positivity

/-- One table holding all n customers: alpha (n - 1)! / alpha^(n). -/
theorem eppfDP_single (α : ℝ) (n : ℕ) :
    eppfDP α ![n] = α * ((n - 1).factorial : ℝ) / risingFac α n := by
  simp [eppfDP]

/-- n singletons: alpha^n / alpha^(n). -/
theorem eppfDP_singletons (α : ℝ) (n : ℕ) :
    eppfDP α (fun _ : Fin n => 1) = α ^ n / risingFac α n := by
  simp [eppfDP]

theorem eppfDP_n1 (hα : 0 < α) : eppfDP α ![1] = 1 := by
  simp [eppfDP, risingFac, hα.ne']

/-- Partition-law normalization at n = 2: P({2}) + P({1,1}) = 1. -/
theorem eppfDP_norm2 (hα : 0 < α) : eppfDP α ![2] + eppfDP α ![1, 1] = 1 := by
  simp [eppfDP, risingFac, prod_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
  have h1 : α + 1 ≠ 0 := by positivity
  have h2 : α ≠ 0 := hα.ne'
  field_simp
  ring

/-- Partition-law normalization at n = 3: P({3}) + 3 P({2,1}) + P({1,1,1}) = 1. -/
theorem eppfDP_norm3 (hα : 0 < α) :
    eppfDP α ![3] + 3 * eppfDP α ![2, 1] + eppfDP α ![1, 1, 1] = 1 := by
  simp [eppfDP, risingFac, prod_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
  have h1 : α + 1 ≠ 0 := by positivity
  have h2 : α ≠ 0 := hα.ne'
  have h3 : α + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Partition-law normalization at n = 4 (Bell number 15 = 1 + 4 + 3 + 6 + 1 set partitions). -/
theorem eppfDP_norm4 (hα : 0 < α) :
    eppfDP α ![4] + 4 * eppfDP α ![3, 1] + 3 * eppfDP α ![2, 2] + 6 * eppfDP α ![2, 1, 1]
      + eppfDP α ![1, 1, 1, 1] = 1 := by
  simp [eppfDP, risingFac, prod_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
  have h1 : α + 1 ≠ 0 := by positivity
  have h2 : α ≠ 0 := hα.ne'
  have h3 : α + 2 ≠ 0 := by positivity
  have h4 : α + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- E[K_2] from the EPPF agrees with the CRP sum. -/
theorem crpMean_two_eppf (hα : 0 < α) : 1 * eppfDP α ![2] + 2 * eppfDP α ![1, 1] = crpMean α 2 := by
  rw [crpMean_two hα]
  simp [eppfDP, risingFac, prod_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
  have h1 : α + 1 ≠ 0 := by positivity
  have h2 : α ≠ 0 := hα.ne'
  field_simp
  ring

/-- E[K_3] from the Ewens formula agrees with the CRP sum. -/
theorem crpMean_three_eppf (hα : 0 < α) :
    1 * eppfDP α ![3] + 2 * (3 * eppfDP α ![2, 1]) + 3 * eppfDP α ![1, 1, 1] = crpMean α 3 := by
  simp [crpMean, eppfDP, risingFac, prod_range_succ, sum_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
  have h1 : α + 1 ≠ 0 := by positivity
  have h2 : α ≠ 0 := hα.ne'
  have h3 : α + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Var(K_3) from the Ewens formula agrees with the Bernoulli-sum variance. -/
theorem crpVar_three_eppf (hα : 0 < α) :
    1 * eppfDP α ![3] + 4 * (3 * eppfDP α ![2, 1]) + 9 * eppfDP α ![1, 1, 1] - crpMean α 3 ^ 2
      = crpVar α 3 := by
  rw [crpVar_eq_sum hα]
  simp [crpMean, eppfDP, risingFac, prod_range_succ, sum_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
  have h1 : α + 1 ≠ 0 := by positivity
  have h2 : α ≠ 0 := hα.ne'
  have h3 : α + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Pitman-Yor partition-law normalization at n = 2. -/
theorem eppfPY_norm2 (hθ : 0 < θ) : eppfPY d θ ![2] + eppfPY d θ ![1, 1] = 1 := by
  simp [eppfPY, risingFac, prod_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
  have h1 : θ + 1 ≠ 0 := by positivity
  have h2 : θ ≠ 0 := hθ.ne'
  field_simp
  ring

/-- Pitman-Yor partition-law normalization at n = 3. -/
theorem eppfPY_norm3 (hθ : 0 < θ) :
    eppfPY d θ ![3] + 3 * eppfPY d θ ![2, 1] + eppfPY d θ ![1, 1, 1] = 1 := by
  simp [eppfPY, risingFac, prod_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
  have h1 : θ + 1 ≠ 0 := by positivity
  have h2 : θ ≠ 0 := hθ.ne'
  have h3 : θ + 2 ≠ 0 := by positivity
  field_simp
  ring

end EPPF

/-! ## 6. Stick-breaking (Sethuraman) and GEM(alpha) -/

/-- Remaining stick after m breaks: R_m = prod_{j < m} (1 - v_j). -/
def remStick (v : ℕ → ℝ) (m : ℕ) : ℝ := ∏ j ∈ range m, (1 - v j)

/-- Stick-breaking weight w_k = v_k prod_{j < k} (1 - v_j). -/
def stickW (v : ℕ → ℝ) (k : ℕ) : ℝ := v k * remStick v k

/-- E[w_k] under GEM(alpha): independent V_j ~ Beta(1, alpha), so the expectation of the product is
the product of the expectations E[V] = betaMean 1 alpha. -/
def gemMeanW (α : ℝ) (k : ℕ) : ℝ := stickW (fun _ => betaMean 1 α) k

/-- E[R_m] under GEM(alpha) (expected truncation remainder). -/
def gemMeanR (α : ℝ) (m : ℕ) : ℝ := remStick (fun _ => betaMean 1 α) m

/-- E[w_k^2] under GEM(alpha): E[V^2] prod_{j<k} E[(1 - V_j)^2], with 1 - V ~ Beta(alpha, 1). -/
def gemMeanW2 (α : ℝ) (k : ℕ) : ℝ := betaM2 1 α * betaM2 α 1 ^ k

section Stick

variable {v : ℕ → ℝ}

theorem remStick_zero (v : ℕ → ℝ) : remStick v 0 = 1 := by simp [remStick]

theorem remStick_succ (v : ℕ → ℝ) (m : ℕ) : remStick v (m + 1) = remStick v m * (1 - v m) := by
  simp [remStick, prod_range_succ]

theorem remStick_succ_eq_sub (v : ℕ → ℝ) (m : ℕ) :
    remStick v (m + 1) = remStick v m - stickW v m := by
  rw [remStick_succ]; unfold stickW; ring

theorem stickW_zero (v : ℕ → ℝ) : stickW v 0 = v 0 := by simp [stickW, remStick_zero]

/-- Exact telescoping: sum_{k < m} w_k + R_m = 1 for every m. -/
theorem stick_telescope (v : ℕ → ℝ) (m : ℕ) : ∑ k ∈ range m, stickW v k + remStick v m = 1 := by
  induction m with
  | zero => simp [remStick_zero]
  | succ m ih => rw [sum_range_succ, remStick_succ_eq_sub]; linarith

theorem stick_partial_sum (v : ℕ → ℝ) (m : ℕ) : ∑ k ∈ range m, stickW v k = 1 - remStick v m := by
  linarith [stick_telescope v m]

theorem remStick_nonneg (hv1 : ∀ k, v k ≤ 1) (m : ℕ) : 0 ≤ remStick v m :=
  prod_nonneg fun j _ => by linarith [hv1 j]

theorem remStick_le_one (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) (m : ℕ) : remStick v m ≤ 1 :=
  prod_le_one₀ (fun j _ => by linarith [hv1 j]) (fun j _ => by linarith [hv0 j])

theorem remStick_antitone (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) : Antitone (remStick v) :=
  antitone_nat_of_succ_le fun m => by
    rw [remStick_succ]; have := remStick_nonneg hv1 m; nlinarith [hv0 m]

theorem stickW_nonneg (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) (k : ℕ) : 0 ≤ stickW v k :=
  mul_nonneg (hv0 k) (remStick_nonneg hv1 k)

theorem stickW_le_rem (hv1 : ∀ k, v k ≤ 1) (k : ℕ) : stickW v k ≤ remStick v k := by
  unfold stickW; have := remStick_nonneg hv1 k; nlinarith [hv1 k]

theorem stickW_le_one (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) (k : ℕ) : stickW v k ≤ 1 :=
  (stickW_le_rem hv1 k).trans (remStick_le_one hv0 hv1 k)

theorem stick_partial_le_one (hv1 : ∀ k, v k ≤ 1) (m : ℕ) : ∑ k ∈ range m, stickW v k ≤ 1 := by
  rw [stick_partial_sum]; linarith [remStick_nonneg hv1 m]

theorem stick_partial_mono (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) :
    Monotone fun m => ∑ k ∈ range m, stickW v k :=
  monotone_nat_of_le_succ fun m => by
    simp only [sum_range_succ]; linarith [stickW_nonneg hv0 hv1 m]

/-- The weights form a probability vector iff the remaining stick vanishes. -/
theorem stick_hasSum_iff (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) :
    HasSum (stickW v) 1 ↔ Tendsto (remStick v) atTop (𝓝 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (stickW_nonneg hv0 hv1) 1]
  simp only [stick_partial_sum]
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  constructor
  · intro h; simpa using hc.sub h
  · intro h; simpa using hc.sub h

theorem remStick_le_geom {ε : ℝ} (hε : ∀ k, ε ≤ v k) (hv1 : ∀ k, v k ≤ 1) (m : ℕ) :
    remStick v m ≤ (1 - ε) ^ m := by
  induction m with
  | zero => simp [remStick_zero]
  | succ m ih =>
    rw [remStick_succ, pow_succ]
    have h1 : 0 ≤ 1 - ε := by linarith [hε 0, hv1 0]
    exact mul_le_mul ih (by linarith [hε m]) (by linarith [hv1 m]) (pow_nonneg h1 m)

/-- Fractions bounded below by ε > 0 break the whole stick. -/
theorem stick_hasSum_of_ge {ε : ℝ} (hε0 : 0 < ε) (hε : ∀ k, ε ≤ v k) (hv1 : ∀ k, v k ≤ 1) :
    HasSum (stickW v) 1 := by
  have hv0 : ∀ k, 0 ≤ v k := fun k => by linarith [hε k]
  refine (stick_hasSum_iff hv0 hv1).2 (squeeze_zero (remStick_nonneg hv1)
    (remStick_le_geom hε hv1) (tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_))
  · linarith [hε 0, hv1 0]
  · linarith

end Stick

section GEM

variable {α : ℝ}

theorem gem_one_sub (hα : 0 < α) : 1 - betaMean 1 α = α / (1 + α) := by
  rw [one_sub_betaMean one_pos hα]; unfold betaMean; rw [add_comm]

theorem gem_frac_mem (hα : 0 < α) : 0 ≤ betaMean 1 α ∧ betaMean 1 α ≤ 1 :=
  ⟨(betaMean_pos one_pos hα).le, (betaMean_lt_one one_pos hα).le⟩

theorem gem_ratio_lt_one (hα : 0 < α) : α / (1 + α) < 1 := by
  rw [div_lt_one (by positivity)]; linarith

theorem gemMeanR_eq (hα : 0 < α) (m : ℕ) : gemMeanR α m = (α / (1 + α)) ^ m := by
  show ∏ j ∈ range m, (1 - betaMean 1 α) = _
  rw [gem_one_sub hα, prod_const, card_range]

/-- Geometric decay of the expected GEM weights. -/
theorem gemMeanW_eq (hα : 0 < α) (k : ℕ) : gemMeanW α k = 1 / (1 + α) * (α / (1 + α)) ^ k := by
  show betaMean 1 α * gemMeanR α k = _
  rw [gemMeanR_eq hα]; rfl

theorem gem_telescope (α : ℝ) (m : ℕ) : ∑ k ∈ range m, gemMeanW α k + gemMeanR α m = 1 :=
  stick_telescope _ m

theorem gemMeanR_tendsto (hα : 0 < α) : Tendsto (gemMeanR α) atTop (𝓝 0) := by
  rw [show gemMeanR α = fun m => (α / (1 + α)) ^ m from funext (gemMeanR_eq hα)]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (gem_ratio_lt_one hα)

/-- The expected GEM weights sum to one. -/
theorem gemMeanW_hasSum (hα : 0 < α) : HasSum (gemMeanW α) 1 :=
  (stick_hasSum_iff (fun _ => (gem_frac_mem hα).1) (fun _ => (gem_frac_mem hα).2)).2
    (gemMeanR_tendsto hα)

theorem gemMeanW_tsum (hα : 0 < α) : ∑' k, gemMeanW α k = 1 := (gemMeanW_hasSum hα).tsum_eq

theorem gemMeanW_strictAnti (hα : 0 < α) : StrictAnti (gemMeanW α) :=
  strictAnti_nat_of_succ_lt fun k => by
    rw [gemMeanW_eq hα, gemMeanW_eq hα, pow_succ, ← mul_assoc]
    exact mul_lt_of_lt_one_right (by positivity) (gem_ratio_lt_one hα)

theorem gemMeanR_strictAnti (hα : 0 < α) : StrictAnti (gemMeanR α) :=
  strictAnti_nat_of_succ_lt fun k => by
    rw [gemMeanR_eq hα, gemMeanR_eq hα, pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (gem_ratio_lt_one hα)

/-- Ishwaran-James style truncation bound E[R_m] ≤ exp(-m / (1 + alpha)). -/
theorem gemMeanR_exp_bound (hα : 0 < α) (m : ℕ) :
    gemMeanR α m ≤ Real.exp (-((m : ℝ) / (1 + α))) := by
  rw [gemMeanR_eq hα]
  have e : α / (1 + α) = 1 - 1 / (1 + α) := by
    have h : 1 + α ≠ 0 := by positivity
    field_simp
    ring
  calc (α / (1 + α)) ^ m ≤ Real.exp (-(1 / (1 + α))) ^ m :=
        pow_le_pow_left₀ (by positivity) (by rw [e]; exact Real.one_sub_le_exp_neg _) m
    _ = Real.exp (-((m : ℝ) / (1 + α))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- A truncation level m ≥ (1 + alpha) log(1/ε) leaves expected remainder at most ε. -/
theorem gem_truncation_level (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : (1 + α) * Real.log (1 / ε) ≤ m) : gemMeanR α m ≤ ε := by
  refine (gemMeanR_exp_bound hα m).trans ?_
  have hl : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  have h2 : Real.log (1 / ε) ≤ (m : ℝ) / (1 + α) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc Real.exp (-((m : ℝ) / (1 + α))) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 (by linarith)
    _ = ε := Real.exp_log hε

theorem betaM2_one_left (α : ℝ) : betaM2 1 α = 2 / ((1 + α) * (2 + α)) := by
  unfold betaM2; rw [show (1 : ℝ) + α + 1 = 2 + α by ring]; norm_num

theorem betaM2_one_right (hα : 0 < α) : betaM2 α 1 = α / (2 + α) := by
  unfold betaM2
  rw [show α + 1 + 1 = 2 + α by ring, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem gemMeanW2_eq (hα : 0 < α) (k : ℕ) :
    gemMeanW2 α k = 2 / ((1 + α) * (2 + α)) * (α / (2 + α)) ^ k := by
  unfold gemMeanW2; rw [betaM2_one_left α, betaM2_one_right hα]

/-- Expected Simpson / Herfindahl index of GEM(alpha): sum_k E[w_k^2] = 1 / (1 + alpha). -/
theorem gemMeanW2_hasSum (hα : 0 < α) : HasSum (gemMeanW2 α) (1 / (1 + α)) := by
  rw [show gemMeanW2 α = fun k => 2 / ((1 + α) * (2 + α)) * (α / (2 + α)) ^ k from
    funext (gemMeanW2_eq hα)]
  have hr : α / (2 + α) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left (2 / ((1 + α) * (2 + α)))
  convert h using 1
  have e : 1 - α / (2 + α) = 2 / (2 + α) := by
    rw [eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]; ring
  rw [e, inv_div]
  have h1 : 1 + α ≠ 0 := by positivity
  have h2 : 2 + α ≠ 0 := by positivity
  field_simp

theorem gemMeanW2_tsum (hα : 0 < α) : ∑' k, gemMeanW2 α k = 1 / (1 + α) :=
  (gemMeanW2_hasSum hα).tsum_eq

/-- The GEM coincidence index equals the CRP tie probability P(X1 = X2). -/
theorem gem_herfindahl_eq_tie (hα : 0 < α) : ∑' k, gemMeanW2 α k = tieProb α := by
  rw [gemMeanW2_tsum hα, tieProb_eq, add_comm]

/-- Effective number of clusters 1 / sum E[w_k^2] = 1 + alpha. -/
theorem gem_effective_clusters (hα : 0 < α) : 1 / ∑' k, gemMeanW2 α k = 1 + α := by
  rw [gemMeanW2_tsum hα, one_div_one_div]

/-- Pathwise w_k^2 ≤ w_k, visible in expectation. -/
theorem gemMeanW2_le_W (hα : 0 < α) (k : ℕ) : gemMeanW2 α k ≤ gemMeanW α k := by
  rw [gemMeanW2_eq hα, gemMeanW_eq hα]
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hα.le (by positivity) (by linarith)) k) (by positivity)
    (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Var(w_0) = Var(V_0) = Var Beta(1, alpha). -/
theorem gem_w0_var (hα : 0 < α) : gemMeanW2 α 0 - gemMeanW α 0 ^ 2 = betaVar 1 α := by
  rw [betaVar_eq_m2_sub one_pos hα]
  simp [gemMeanW2, gemMeanW, stickW, remStick_zero]

end GEM

/-! ## 7. The Pitman-Yor process PY(d, theta) -/

/-- Generalized CRP: probability that customer n + 1 opens a new table when K tables exist. -/
def pyNew (d θ K n : ℝ) : ℝ := (θ + K * d) / (θ + n)

/-- Generalized CRP: probability that customer n + 1 joins a table of size m. -/
def pyOld (d θ n m : ℝ) : ℝ := (m - d) / (θ + n)

/-- Tie probability P(X1 = X2) under PY(d, theta). -/
def pyTie (d θ : ℝ) : ℝ := pyOld d θ 1 1

/-- E[V_k] for the Pitman-Yor stick fractions V_k ~ Beta(1 - d, theta + (k + 1) d). -/
def pyStickMean (d θ : ℝ) (k : ℕ) : ℝ := betaMean (1 - d) (θ + (k + 1) * d)

/-- Expected Pitman-Yor stick-breaking weights (independent fractions). -/
def pyMeanW (d θ : ℝ) (k : ℕ) : ℝ := stickW (pyStickMean d θ) k

/-- Expected Pitman-Yor remaining stick. -/
def pyMeanR (d θ : ℝ) (m : ℕ) : ℝ := remStick (pyStickMean d θ) m

/-- E[K_n] under PY(d, theta): E[K_{n+1}] = E[K_n] + E[(theta + d K_n) / (theta + n)]. -/
def pyMeanK (d θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => pyMeanK d θ n + (θ + d * pyMeanK d θ n) / (θ + n)

section PY

variable {d θ : ℝ}

/-- Generalized CRP predictive probabilities sum to one. -/
theorem py_normalize {K n : ℕ} (hθn : θ + n ≠ 0) (c : Fin K → ℕ) (hc : ∑ i, c i = n) :
    pyNew d θ K n + ∑ i, pyOld d θ n (c i) = 1 := by
  unfold pyNew pyOld
  have hs : ∑ i, (c i : ℝ) = n := by exact_mod_cast hc
  rw [← sum_div, ← add_div, div_eq_one_iff_eq hθn, sum_sub_distrib, hs]
  simp

theorem pyNew_pos (hd0 : 0 ≤ d) (hd1 : d < 1) (hθ : -d < θ) {K n : ℝ} (hK : 1 ≤ K) (hn : 1 ≤ n) :
    0 < pyNew d θ K n := by
  unfold pyNew
  apply div_pos <;> nlinarith

theorem pyOld_pos (hd1 : d < 1) (hθ : -d < θ) {n m : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    0 < pyOld d θ n m := by
  unfold pyOld
  apply div_pos <;> linarith

theorem pyNew_zero_disc (θ K n : ℝ) : pyNew 0 θ K n = predNew θ n := by simp [pyNew, predNew]

theorem pyOld_zero_disc (θ n m : ℝ) : pyOld 0 θ n m = predOld θ n m := by simp [pyOld, predOld]

theorem pyNew_first (hθ : θ ≠ 0) : pyNew d θ 0 0 = 1 := by simp [pyNew, hθ]

/-- With positive discount, more occupied tables make a new table more likely. -/
theorem pyNew_strictMono_tables (hd : 0 < d) {n : ℝ} (hθn : 0 < θ + n) :
    StrictMono fun K : ℕ => pyNew d θ K n := by
  intro a b h
  have hab : (a : ℝ) < b := by exact_mod_cast h
  simp only [pyNew]
  rw [div_lt_div_iff₀ hθn hθn]
  nlinarith [mul_pos (mul_pos (sub_pos.2 hab) hd) hθn]

theorem pyTie_eq (d θ : ℝ) : pyTie d θ = (1 - d) / (θ + 1) := rfl

theorem pyTie_zero_disc (θ : ℝ) : pyTie 0 θ = tieProb θ := by
  simp [pyTie, tieProb, pyOld, predOld]

theorem pyTie_pos (hd1 : d < 1) (hθ : 0 < θ + 1) : 0 < pyTie d θ := by
  rw [pyTie_eq]; apply div_pos <;> linarith

/-- Larger discount, fewer ties (heavier-tailed cluster sizes). -/
theorem pyTie_strictAnti (hθ : 0 < θ + 1) : StrictAnti fun d => pyTie d θ := by
  intro a b h
  simp only [pyTie_eq]
  rw [div_lt_div_iff₀ hθ hθ]
  nlinarith

theorem pyTie_lt_tieProb (hd : 0 < d) (hθ : 0 < θ + 1) : pyTie d θ < tieProb θ := by
  rw [← pyTie_zero_disc]; exact pyTie_strictAnti hθ hd

theorem pyStickMean_eq (d θ : ℝ) (k : ℕ) : pyStickMean d θ k = (1 - d) / (θ + 1 + k * d) := by
  unfold pyStickMean betaMean; congr 1; ring

theorem py_one_sub_stickMean (d θ : ℝ) (k : ℕ) (hpos : 0 < θ + 1 + k * d) :
    1 - pyStickMean d θ k = (θ + (k + 1) * d) / (θ + 1 + k * d) := by
  rw [pyStickMean_eq, eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne']
  ring

theorem pyStickMean_mem (hd0 : 0 ≤ d) (hd1 : d < 1) (hθ : -d < θ) (k : ℕ) :
    0 < pyStickMean d θ k ∧ pyStickMean d θ k < 1 := by
  have ha : 0 < 1 - d := by linarith
  have hb : 0 < θ + (k + 1) * d := by
    have : (0 : ℝ) ≤ k * d := mul_nonneg (Nat.cast_nonneg k) hd0
    nlinarith
  exact ⟨betaMean_pos ha hb, betaMean_lt_one ha hb⟩

theorem py_telescope (d θ : ℝ) (m : ℕ) : ∑ k ∈ range m, pyMeanW d θ k + pyMeanR d θ m = 1 :=
  stick_telescope _ m

theorem pyMeanW_nonneg (hd0 : 0 ≤ d) (hd1 : d < 1) (hθ : -d < θ) (k : ℕ) : 0 ≤ pyMeanW d θ k :=
  stickW_nonneg (fun j => (pyStickMean_mem hd0 hd1 hθ j).1.le)
    (fun j => (pyStickMean_mem hd0 hd1 hθ j).2.le) k

theorem pyMeanR_antitone (hd0 : 0 ≤ d) (hd1 : d < 1) (hθ : -d < θ) : Antitone (pyMeanR d θ) :=
  remStick_antitone (fun j => (pyStickMean_mem hd0 hd1 hθ j).1.le)
    (fun j => (pyStickMean_mem hd0 hd1 hθ j).2.le)

theorem pyStickMean_zero_disc (θ : ℝ) (k : ℕ) : pyStickMean 0 θ k = betaMean 1 θ := by
  simp [pyStickMean]

/-- At d = 0 the Pitman-Yor stick-breaking means are the GEM(theta) means. -/
theorem pyMeanW_zero_disc (θ : ℝ) (k : ℕ) : pyMeanW 0 θ k = gemMeanW θ k := by
  unfold pyMeanW gemMeanW
  rw [show pyStickMean 0 θ = fun _ => betaMean 1 θ from funext (pyStickMean_zero_disc θ)]

/-- The first expected Pitman-Yor weight equals the tie probability (1 - d) / (theta + 1). -/
theorem pyMeanW_zero (d θ : ℝ) : pyMeanW d θ 0 = pyTie d θ := by
  rw [pyMeanW, stickW_zero, pyStickMean_eq, pyTie_eq]; simp

theorem pyMeanK_zero (d θ : ℝ) : pyMeanK d θ 0 = 0 := rfl

theorem pyMeanK_succ (d θ : ℝ) (n : ℕ) :
    pyMeanK d θ (n + 1) = pyMeanK d θ n + (θ + d * pyMeanK d θ n) / (θ + n) := rfl

theorem pyMeanK_one (hθ : θ ≠ 0) : pyMeanK d θ 1 = 1 := by
  simp [pyMeanK_succ, pyMeanK_zero, hθ]

/-- At d = 0 the Pitman-Yor cluster count mean is the CRP sum. -/
theorem pyMeanK_zero_disc (θ : ℝ) (n : ℕ) : pyMeanK 0 θ n = crpMean θ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pyMeanK_succ, ih, crpMean_succ, zero_mul, add_zero]

/-- Closed form E[K_n] = (theta / d) (theta + d)^(n) / theta^(n) - theta / d for d > 0. -/
theorem pyMeanK_closed (hd : 0 < d) (hθ : 0 < θ) (n : ℕ) :
    pyMeanK d θ n = θ / d * (risingFac (θ + d) n / risingFac θ n - 1) := by
  induction n with
  | zero => simp [pyMeanK_zero, risingFac_zero]
  | succ n ih =>
    rw [pyMeanK_succ, ih, risingFac_succ, risingFac_succ]
    have h1 := risingFac_ne_zero hθ n
    have h2 : θ + (n : ℝ) ≠ 0 := by positivity
    have h3 : d ≠ 0 := hd.ne'
    field_simp
    ring

/-- A positive discount never decreases the expected number of clusters. -/
theorem crpMean_le_pyMeanK (hd : 0 ≤ d) (hθ : 0 < θ) (n : ℕ) : crpMean θ n ≤ pyMeanK d θ n := by
  induction n with
  | zero => simp [pyMeanK_zero, crpMean_zero]
  | succ n ih =>
    rw [pyMeanK_succ, crpMean_succ, add_div]
    have h0 := crpMean_nonneg hθ n
    have hX : 0 ≤ pyMeanK d θ n := le_trans h0 ih
    have : 0 ≤ d * pyMeanK d θ n / (θ + n) := by positivity
    linarith

theorem eppfPY_ratio_new (hθ : 0 < θ) {K : ℕ} (c : Fin K → ℕ) :
    eppfPY d θ (Fin.cons 1 c : Fin (K + 1) → ℕ) = eppfPY d θ c * pyNew d θ K (∑ i, (c i : ℝ)) :=
  eppfPY_new hθ c

theorem eppfPY_ratio_old (hθ : 0 < θ) {K : ℕ} (c : Fin K → ℕ) (j : Fin K) (hj : 1 ≤ c j) :
    eppfPY d θ (incr c j) = eppfPY d θ c * pyOld d θ (∑ i, (c i : ℝ)) (c j) :=
  eppfPY_incr hθ c j hj

end PY

/-! ## 8. Indian buffet process -/

/-- Expected number of distinct dishes after n customers: alpha H_n. -/
def ibpMean (α : ℝ) (n : ℕ) : ℝ := α * ∑ i ∈ range n, 1 / ((i : ℝ) + 1)

/-- Customer n + 1 samples Poisson(alpha / (n + 1)) new dishes; its mean. -/
def ibpNewMean (α : ℝ) (n : ℕ) : ℝ := α / (n + 1)

/-- Probability that customer n + 1 takes a dish already chosen by m of the first n customers. -/
def ibpShare (n m : ℝ) : ℝ := m / (n + 1)

/-- Expected total number of (customer, dish) assignments after n customers. -/
def ibpTotal (α : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ibpTotal α n + (ibpTotal α n / (n + 1) + α / (n + 1))

section IBP

variable {α : ℝ}

theorem ibpMean_eq_crp (α : ℝ) (n : ℕ) : ibpMean α n = α * crpMean 1 n := by
  unfold ibpMean crpMean
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem ibpMean_succ (α : ℝ) (n : ℕ) : ibpMean α (n + 1) = ibpMean α n + ibpNewMean α n := by
  unfold ibpMean ibpNewMean; rw [sum_range_succ]; ring

theorem ibpMean_one (α : ℝ) : ibpMean α 1 = α := by simp [ibpMean]

theorem ibpMean_strictMono (hα : 0 < α) : StrictMono (ibpMean α) := by
  intro a b h
  simp only [ibpMean_eq_crp]
  exact mul_lt_mul_of_pos_left (crpMean_strictMono one_pos h) hα

theorem ibpMean_ge_log (hα : 0 < α) (n : ℕ) : α * Real.log (1 + n) ≤ ibpMean α n := by
  rw [ibpMean_eq_crp]
  have := crpMean_ge_log one_pos n
  rw [one_mul, div_one] at this
  exact mul_le_mul_of_nonneg_left this hα.le

theorem ibpMean_le_log (hα : 0 < α) (m : ℕ) :
    ibpMean α (m + 1) ≤ α * (1 + Real.log (1 + m)) := by
  rw [ibpMean_eq_crp]
  have := crpMean_le_log one_pos m
  rw [one_mul, div_one] at this
  exact mul_le_mul_of_nonneg_left this hα.le

theorem ibpMean_tendsto (hα : 0 < α) : Tendsto (ibpMean α) atTop atTop := by
  rw [show ibpMean α = fun n => α * crpMean 1 n from funext (ibpMean_eq_crp α)]
  exact (crpMean_tendsto one_pos).const_mul_atTop hα

/-- Each customer takes alpha dishes on average: the total after n customers is n alpha. -/
theorem ibpTotal_eq (α : ℝ) (n : ℕ) : ibpTotal α n = n * α := by
  induction n with
  | zero => simp [ibpTotal]
  | succ n ih =>
    simp only [ibpTotal, ih]
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

theorem ibp_customer_mean (α : ℝ) (n : ℕ) : ibpTotal α n / (n + 1) + α / (n + 1) = α := by
  rw [ibpTotal_eq]
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Conditional expected dishes of customer n + 1 given the dish popularity counts m_k. -/
theorem ibp_customer_dishes {K : ℕ} (α : ℝ) (n : ℕ) (m : Fin K → ℕ) :
    ∑ k, ibpShare n (m k) + ibpNewMean α n = (∑ k, (m k : ℝ) + α) / (n + 1) := by
  unfold ibpShare ibpNewMean; rw [← sum_div, ← add_div]

theorem ibpShare_nonneg (n : ℕ) (m : ℕ) : 0 ≤ ibpShare n m := by unfold ibpShare; positivity

theorem ibpShare_lt_one {n m : ℕ} (h : m ≤ n) : ibpShare n m < 1 := by
  unfold ibpShare
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  rw [div_lt_one (by positivity)]; linarith

/-- Probability that customer n + 1 tries no new dish: exp(-alpha / (n + 1)). -/
theorem ibp_no_new_prob (α : ℝ) (n : ℕ) :
    StatKit.PointProcesses.pmf (ibpNewMean α n) 0 = Real.exp (-(α / (n + 1))) :=
  StatKit.PointProcesses.pmf_zero _

end IBP

/-! ## 9. Concrete verified examples -/

theorem ex_dpVar_one : dpVar 1 (1 / 2) = 1 / 8 := by rw [dpVar_eq one_pos]; norm_num

theorem ex_dpVar_two : dpVar 2 (1 / 2) = 1 / 12 := by rw [dpVar_eq (by norm_num)]; norm_num

theorem ex_dpCov_one : dpCov 1 (1 / 2) (1 / 4) = -1 / 16 := by rw [dpCov_eq one_pos]; norm_num

theorem ex_postBase_one : postBase 1 4 (1 / 2) 3 = 7 / 10 := by unfold postBase; norm_num

theorem ex_shrinkW_one : shrinkW 1 4 = 1 / 5 := by unfold shrinkW; norm_num

theorem ex_postVar_one : postVar 1 4 (1 / 2) 3 = 7 / 200 := by
  rw [postVar_eq (by norm_num)]; unfold postBase; norm_num

theorem ex_postBase_two : postBase 2 4 (1 / 2) 3 = 2 / 3 := by unfold postBase; norm_num

theorem ex_shrinkW_two : shrinkW 2 4 = 1 / 3 := by unfold shrinkW; norm_num

theorem ex_postVar_two : postVar 2 4 (1 / 2) 3 = 2 / 63 := by
  rw [postVar_eq (by norm_num)]; unfold postBase; norm_num

theorem ex_crpMean_one : crpMean 1 3 = 11 / 6 := by simp [crpMean, sum_range_succ]; norm_num

theorem ex_crpVar_one : crpVar 1 3 = 17 / 36 := by
  rw [crpVar_eq_sum one_pos]; simp [sum_range_succ]; norm_num

theorem ex_crpMean_two : crpMean 2 3 = 13 / 6 := by simp [crpMean, sum_range_succ]; norm_num

theorem ex_crpVar_two : crpVar 2 3 = 17 / 36 := by
  rw [crpVar_eq_sum (by norm_num)]; simp [sum_range_succ]; norm_num

theorem ex_tie_one : tieProb 1 = 1 / 2 := by rw [tieProb_eq]; norm_num

theorem ex_tie_two : tieProb 2 = 1 / 3 := by rw [tieProb_eq]; norm_num

theorem ex_eppf_one_3 : eppfDP 1 ![3] = 1 / 3 := by
  simp [eppfDP, risingFac, prod_range_succ]; norm_num

theorem ex_eppf_one_21 : eppfDP 1 ![2, 1] = 1 / 6 := by
  simp [eppfDP, risingFac, prod_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]; norm_num

theorem ex_eppf_one_111 : eppfDP 1 ![1, 1, 1] = 1 / 6 := by
  simp [eppfDP, risingFac, prod_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]; norm_num

theorem ex_eppf_two_3 : eppfDP 2 ![3] = 1 / 6 := by
  simp [eppfDP, risingFac, prod_range_succ]; norm_num

theorem ex_eppf_two_21 : eppfDP 2 ![2, 1] = 1 / 6 := by
  simp [eppfDP, risingFac, prod_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]; norm_num

theorem ex_eppf_two_111 : eppfDP 2 ![1, 1, 1] = 1 / 3 := by
  simp [eppfDP, risingFac, prod_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]; norm_num

theorem ex_gemW_one_0 : gemMeanW 1 0 = 1 / 2 := by rw [gemMeanW_eq one_pos]; norm_num

theorem ex_gemW_one_2 : gemMeanW 1 2 = 1 / 8 := by rw [gemMeanW_eq one_pos]; norm_num

theorem ex_gemR_one_3 : gemMeanR 1 3 = 1 / 8 := by rw [gemMeanR_eq one_pos]; norm_num

theorem ex_gemW_two_1 : gemMeanW 2 1 = 2 / 9 := by rw [gemMeanW_eq (by norm_num)]; norm_num

theorem ex_gemR_two_3 : gemMeanR 2 3 = 8 / 27 := by rw [gemMeanR_eq (by norm_num)]; norm_num

theorem ex_herfindahl_one : ∑' k, gemMeanW2 1 k = 1 / 2 := by
  rw [gemMeanW2_tsum one_pos]; norm_num

theorem ex_herfindahl_two : ∑' k, gemMeanW2 2 k = 1 / 3 := by
  rw [gemMeanW2_tsum (by norm_num)]; norm_num

theorem ex_effective_two : 1 / ∑' k, gemMeanW2 2 k = 3 := by
  rw [gem_effective_clusters (by norm_num)]; norm_num

theorem ex_pyNew : pyNew (1 / 2) 1 2 3 = 1 / 2 := by unfold pyNew; norm_num

theorem ex_pyOld_big : pyOld (1 / 2) 1 3 2 = 3 / 8 := by unfold pyOld; norm_num

theorem ex_pyOld_small : pyOld (1 / 2) 1 3 1 = 1 / 8 := by unfold pyOld; norm_num

theorem ex_py_normalize : pyNew (1 / 2) 1 2 3 + pyOld (1 / 2) 1 3 2 + pyOld (1 / 2) 1 3 1 = 1 := by
  rw [ex_pyNew, ex_pyOld_big, ex_pyOld_small]; norm_num

theorem ex_pyTie : pyTie (1 / 2) 1 = 1 / 4 := by rw [pyTie_eq]; norm_num

theorem ex_pyTie_lt_dp : pyTie (1 / 2) 1 < tieProb 1 := by rw [ex_pyTie, ex_tie_one]; norm_num

theorem ex_pyMeanK : pyMeanK (1 / 2) 1 3 = 19 / 8 := by
  simp only [pyMeanK_succ, pyMeanK_zero]; norm_num

theorem ex_eppfPY_2 : eppfPY (1 / 2) 1 ![2] = 1 / 4 := by
  simp [eppfPY, risingFac, prod_range_succ]; norm_num

theorem ex_eppfPY_11 : eppfPY (1 / 2) 1 ![1, 1] = 3 / 4 := by
  simp [eppfPY, risingFac, prod_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]; norm_num

theorem ex_ibp_one : ibpMean 1 3 = 11 / 6 := by simp [ibpMean, sum_range_succ]; norm_num

theorem ex_ibp_two : ibpMean 2 3 = 11 / 3 := by simp [ibpMean, sum_range_succ]; norm_num

end

end StatKit.BayesianNonparametrics
