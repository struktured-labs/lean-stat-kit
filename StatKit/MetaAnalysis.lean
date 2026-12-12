import StatKit.SequentialAndSPRT

/-!
# StatKit.MetaAnalysis: fixed-effect, random-effects and network meta-analysis

Section 1: weighted means and fixed-effect inverse-variance pooling theta_FE = sum w y / sum w with
w = 1 / v and Var_FE = 1 / sum w: convexity (min y <= theta_FE <= max y, strict versions), shift /
scale / affine equivariance, invariance under rescaling of weights or variances, exact variance
reduction Var_FE < v_i for k >= 2, the parallel-axis decomposition and the variational
characterisation of the weighted mean, Gauss-Markov optimality (exact excess-variance identity
sum a^2 v - Var_FE = sum v (a - w / W)^2, equality iff a = w / W), and the Kalman-like sequential
update theta_new = theta + Var_FE / (Var_FE + v_new) (y_new - theta).
Cochran's Q: nonnegativity, Q = 0 iff all estimates agree, shift invariance, Q(a y) = a^2 Q(y),
computational form, pairwise-difference form, and the exact subgroup decomposition
Q_total = Q_within + Q_between for an arbitrary partition.
Section 2: the DerSimonian-Laird constant c = sum w - sum w^2 / sum w: c > 0 for k >= 2 (strict
Cauchy-Schwarz), c = (k - 1) w for equal weights, c <= ((k - 1) / k) sum w with equality iff all
weights are equal (Lagrange identity).
Section 3: moments under the random-effects model, with uncorrelated errors on an arbitrary measure
space: second moments of linear combinations, probabilistic Gauss-Markov, E[Q] = (k - 1) + c tau^2,
and unbiasedness of the untruncated DL moment estimator.
Section 4: tau^2_DL = max(0, (Q - (k - 1)) / c): nonnegativity, zero iff Q <= k - 1, strict
monotonicity above the threshold, shift invariance.
Section 5: random-effects weights 1 / (v + tau^2), theta_RE, Var_RE and the generalised Q-profile
Q(tau^2), which is non-increasing in tau^2 (strictly for heterogeneous data) via its variational
characterisation Q(tau^2) = min_theta sum (y - theta)^2 / (v + tau^2) (Paule-Mandel).
Section 6: Higgins' I^2 and H^2: 0 <= I^2 < 1, H^2 >= 1, the bijections I^2 = (H^2 - 1) / H^2 and
H^2 = 1 / (1 - I^2), strict monotonicity, I^2 = 0 iff Q <= k - 1 iff tau^2_DL = 0, I^2 -> 1.
Section 7: Var_FE <= Var_RE (strict for tau^2 > 0), strict monotonicity, the sandwich
Var_FE + tau^2 / k <= Var_RE <= Var_FE + tau^2 (superadditivity of the harmonic mean: the naive bound
Var_RE <= Var_FE + tau^2 / k is false), (min v + tau^2) / k <= Var_RE <= (max v + tau^2) / k, weight
equalisation (weight ratios strictly decrease to 1, relative weights tend to 1 / k), HKSJ variance
scaling, and prediction-interval variances.
Section 8: Mantel-Haenszel odds ratio (positivity, reciprocal symmetry, common odds ratio, weighted
mean of stratum odds ratios) and Peto one-step log odds ratio (O - E = (ad - bc) / N, hypergeometric
variance, sign, inverse-variance representation).
Section 9: weighted Stouffer Z (scale invariance, Cauchy-Schwarz bound, unit second moment) and
Rosenthal's fail-safe N.
Section 10: network meta-analysis: consistency, Bucher indirect comparison and its variance,
direct + indirect pooling, node splitting, and the identity inconsistency chi-square = Cochran's Q
of the two-source pool.
Section 11: worked examples (3- and 4-study analyses, subgroups, Simpson's paradox for
Mantel-Haenszel, Peto, Stouffer, fail-safe N, network triangle).
-/

namespace StatKit.MetaAnalysis

open Finset Filter Topology MeasureTheory

noncomputable section

variable {ι : Type*}

/-! ## Section 1: weighted means and fixed-effect inverse-variance pooling -/

/-- Weighted mean of the values y with weights w over the study set s. -/
def wmean (s : Finset ι) (w y : ι → ℝ) : ℝ := (∑ i ∈ s, w i * y i) / ∑ i ∈ s, w i

/-- Inverse-variance weights w_i = 1 / v_i. -/
def ivw (v : ι → ℝ) (i : ι) : ℝ := 1 / v i

/-- Fixed-effect pooled estimate. -/
def thetaFE (s : Finset ι) (y v : ι → ℝ) : ℝ := wmean s (ivw v) y

/-- Fixed-effect variance 1 / sum of precisions. -/
def varFE (s : Finset ι) (v : ι → ℝ) : ℝ := 1 / ∑ i ∈ s, 1 / v i

/-- Weighted Cochran heterogeneity statistic. -/
def cochranQw (s : Finset ι) (w y : ι → ℝ) : ℝ := ∑ i ∈ s, w i * (y i - wmean s w y) ^ 2

/-- Cochran's Q with inverse-variance weights. -/
def cochranQ (s : Finset ι) (y v : ι → ℝ) : ℝ := cochranQw s (ivw v) y

theorem sumW_pos {s : Finset ι} {w : ι → ℝ} (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) :
    0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs

theorem sumW_ne {s : Finset ι} {w : ι → ℝ} (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) :
    ∑ i ∈ s, w i ≠ 0 := (sumW_pos hs hw).ne'

theorem wmean_mul_sumW {s : Finset ι} {w : ι → ℝ} (y : ι → ℝ) (hW : ∑ i ∈ s, w i ≠ 0) :
    wmean s w y * ∑ i ∈ s, w i = ∑ i ∈ s, w i * y i := by
  unfold wmean; field_simp

theorem wmean_const {s : Finset ι} {w : ι → ℝ} (hW : ∑ i ∈ s, w i ≠ 0) (c : ℝ) :
    wmean s w (fun _ => c) = c := by
  unfold wmean; rw [← Finset.sum_mul]; field_simp

theorem wmean_add_const {s : Finset ι} {w : ι → ℝ} (y : ι → ℝ) (hW : ∑ i ∈ s, w i ≠ 0) (c : ℝ) :
    wmean s w (fun i => y i + c) = wmean s w y + c := by
  unfold wmean
  rw [show (∑ i ∈ s, w i * (y i + c)) = (∑ i ∈ s, w i * y i) + (∑ i ∈ s, w i) * c by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring]
  field_simp

theorem wmean_smul (s : Finset ι) (w y : ι → ℝ) (a : ℝ) :
    wmean s w (fun i => a * y i) = a * wmean s w y := by
  unfold wmean
  rw [show (∑ i ∈ s, w i * (a * y i)) = a * ∑ i ∈ s, w i * y i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, mul_div_assoc]

theorem wmean_affine {s : Finset ι} {w : ι → ℝ} (y : ι → ℝ) (hW : ∑ i ∈ s, w i ≠ 0) (a b : ℝ) :
    wmean s w (fun i => a * y i + b) = a * wmean s w y + b := by
  rw [wmean_add_const (fun i => a * y i) hW, wmean_smul]

theorem wmean_scale_weights (s : Finset ι) (w y : ι → ℝ) {lam : ℝ} (hl : lam ≠ 0) :
    wmean s (fun i => lam * w i) y = wmean s w y := by
  unfold wmean
  rw [show (∑ i ∈ s, lam * w i * y i) = lam * ∑ i ∈ s, w i * y i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, ← Finset.mul_sum,
    mul_div_mul_left _ _ hl]

theorem wmean_le_of_le {s : Finset ι} {w y : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ s, w i) {M : ℝ} (h : ∀ i ∈ s, y i ≤ M) : wmean s w y ≤ M := by
  rw [wmean, div_le_iff₀ hW]
  calc ∑ i ∈ s, w i * y i ≤ ∑ i ∈ s, w i * M :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
    _ = M * ∑ i ∈ s, w i := by rw [← Finset.sum_mul, mul_comm]

theorem le_wmean_of_le {s : Finset ι} {w y : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ s, w i) {m : ℝ} (h : ∀ i ∈ s, m ≤ y i) : m ≤ wmean s w y := by
  rw [wmean, le_div_iff₀ hW]
  calc m * ∑ i ∈ s, w i = ∑ i ∈ s, w i * m := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ ∑ i ∈ s, w i * y i :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

theorem wmean_lt_of_lt {s : Finset ι} {w y : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hs : s.Nonempty) {M : ℝ} (h : ∀ i ∈ s, y i ≤ M) {j : ι} (hj : j ∈ s) (hlt : y j < M) :
    wmean s w y < M := by
  rw [wmean, div_lt_iff₀ (sumW_pos hs hw)]
  calc ∑ i ∈ s, w i * y i < ∑ i ∈ s, w i * M :=
        Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi).le)
          ⟨j, hj, mul_lt_mul_of_pos_left hlt (hw j hj)⟩
    _ = M * ∑ i ∈ s, w i := by rw [← Finset.sum_mul, mul_comm]

theorem lt_wmean_of_lt {s : Finset ι} {w y : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hs : s.Nonempty) {m : ℝ} (h : ∀ i ∈ s, m ≤ y i) {j : ι} (hj : j ∈ s) (hlt : m < y j) :
    m < wmean s w y := by
  rw [wmean, lt_div_iff₀ (sumW_pos hs hw)]
  calc m * ∑ i ∈ s, w i = ∑ i ∈ s, w i * m := by rw [← Finset.sum_mul, mul_comm]
    _ < ∑ i ∈ s, w i * y i :=
        Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi).le)
          ⟨j, hj, mul_lt_mul_of_pos_left hlt (hw j hj)⟩

/-- Convexity: the weighted mean lies between the smallest and largest study estimate. -/
theorem wmean_mem_range {s : Finset ι} {w : ι → ℝ} (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i)
    (y : ι → ℝ) : s.inf' hs y ≤ wmean s w y ∧ wmean s w y ≤ s.sup' hs y :=
  ⟨le_wmean_of_le (fun i hi => (hw i hi).le) (sumW_pos hs hw) fun _ hi => Finset.inf'_le y hi,
   wmean_le_of_le (fun i hi => (hw i hi).le) (sumW_pos hs hw) fun _ hi => Finset.le_sup' y hi⟩

/-- Weighted deviations from the weighted mean sum to zero. -/
theorem sum_w_dev_zero {s : Finset ι} {w : ι → ℝ} (y : ι → ℝ) (hW : ∑ i ∈ s, w i ≠ 0) :
    ∑ i ∈ s, w i * (y i - wmean s w y) = 0 := by
  rw [show (∑ i ∈ s, w i * (y i - wmean s w y)) =
      (∑ i ∈ s, w i * y i) - wmean s w y * ∑ i ∈ s, w i by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring,
    wmean_mul_sumW y hW, sub_self]

/-- Expansion of a weighted sum of squared deviations about an arbitrary centre t. -/
theorem sum_w_sq_dev (s : Finset ι) (w y : ι → ℝ) (t : ℝ) :
    ∑ i ∈ s, w i * (y i - t) ^ 2 =
      (∑ i ∈ s, w i * y i ^ 2) - 2 * t * (∑ i ∈ s, w i * y i) + t ^ 2 * ∑ i ∈ s, w i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Parallel-axis (Steiner / Koenig) decomposition about an arbitrary centre. -/
theorem sum_w_sq_dev_eq {s : Finset ι} {w : ι → ℝ} (y : ι → ℝ) (hW : ∑ i ∈ s, w i ≠ 0) (t : ℝ) :
    ∑ i ∈ s, w i * (y i - t) ^ 2 =
      cochranQw s w y + (∑ i ∈ s, w i) * (wmean s w y - t) ^ 2 := by
  unfold cochranQw
  rw [sum_w_sq_dev s w y t, sum_w_sq_dev s w y (wmean s w y)]
  have h := wmean_mul_sumW y hW
  rw [← h]; ring

/-- Computational form Q = sum w y^2 - (sum w y)^2 / sum w. -/
theorem cochranQw_comp {s : Finset ι} {w : ι → ℝ} (y : ι → ℝ) (hW : ∑ i ∈ s, w i ≠ 0) :
    cochranQw s w y = (∑ i ∈ s, w i * y i ^ 2) - (∑ i ∈ s, w i * y i) ^ 2 / ∑ i ∈ s, w i := by
  unfold cochranQw
  rw [sum_w_sq_dev]
  unfold wmean
  field_simp
  ring

theorem cochranQw_nonneg {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (y : ι → ℝ) :
    0 ≤ cochranQw s w y :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

/-- Variational characterisation: the weighted mean minimises the weighted sum of squares. -/
theorem cochranQw_le {s : Finset ι} {w : ι → ℝ} (y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : ∑ i ∈ s, w i ≠ 0) (t : ℝ) :
    cochranQw s w y ≤ ∑ i ∈ s, w i * (y i - t) ^ 2 := by
  rw [sum_w_sq_dev_eq y hW t]
  have : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  nlinarith [sq_nonneg (wmean s w y - t)]

/-- The minimiser is unique: equality at centre t forces t to be the weighted mean. -/
theorem cochranQw_eq_iff {s : Finset ι} {w : ι → ℝ} (y : ι → ℝ) (hs : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i) (t : ℝ) :
    ∑ i ∈ s, w i * (y i - t) ^ 2 = cochranQw s w y ↔ t = wmean s w y := by
  rw [sum_w_sq_dev_eq y (sumW_ne hs hw) t]
  have hW := sumW_pos hs hw
  constructor
  · intro h
    have h2 : (∑ i ∈ s, w i) * (wmean s w y - t) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hW.ne'
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
      linarith
  · intro h; subst h; simp

theorem cochranQw_eq_zero_iff {s : Finset ι} {w : ι → ℝ} (y : ι → ℝ) (hs : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i) :
    cochranQw s w y = 0 ↔ ∀ i ∈ s, ∀ j ∈ s, y i = y j := by
  constructor
  · intro h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi => mul_nonneg (hw i hi).le (sq_nonneg (y i - wmean s w y)))).1 h
    have hm : ∀ i ∈ s, y i = wmean s w y := by
      intro i hi
      rcases mul_eq_zero.1 (h0 i hi) with h1 | h1
      · exact absurd h1 (hw i hi).ne'
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
        linarith
    intro i hi j hj; rw [hm i hi, hm j hj]
  · intro h
    obtain ⟨i0, hi0⟩ := hs
    have hle := cochranQw_le y (fun i hi => (hw i hi).le) (sumW_ne ⟨i0, hi0⟩ hw) (y i0)
    have h0 : ∑ i ∈ s, w i * (y i - y i0) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [h i hi i0 hi0]; ring
    exact le_antisymm (h0 ▸ hle) (cochranQw_nonneg (fun i hi => (hw i hi).le) y)

theorem cochranQw_pos_iff {s : Finset ι} {w : ι → ℝ} (y : ι → ℝ) (hs : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i) :
    0 < cochranQw s w y ↔ ∃ i ∈ s, ∃ j ∈ s, y i ≠ y j := by
  rw [lt_iff_le_and_ne, Ne, eq_comm, cochranQw_eq_zero_iff y hs hw]
  simp only [cochranQw_nonneg (fun i hi => (hw i hi).le) y, true_and, not_forall, exists_prop]

/-- Shift invariance of Q. -/
theorem cochranQw_add_const {s : Finset ι} {w : ι → ℝ} (y : ι → ℝ) (hW : ∑ i ∈ s, w i ≠ 0)
    (c : ℝ) : cochranQw s w (fun i => y i + c) = cochranQw s w y := by
  unfold cochranQw
  rw [wmean_add_const y hW c]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Quadratic scaling Q(a y) = a^2 Q(y). -/
theorem cochranQw_smul (s : Finset ι) (w y : ι → ℝ) (a : ℝ) :
    cochranQw s w (fun i => a * y i) = a ^ 2 * cochranQw s w y := by
  unfold cochranQw
  rw [wmean_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Rescaling all weights by lam rescales Q by lam. -/
theorem cochranQw_scale_weights (s : Finset ι) (w y : ι → ℝ) {lam : ℝ} (hl : lam ≠ 0) :
    cochranQw s (fun i => lam * w i) y = lam * cochranQw s w y := by
  unfold cochranQw
  rw [wmean_scale_weights s w y hl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Double-sum identity behind the pairwise-difference form of Q. -/
theorem pairwise_sum_eq (s : Finset ι) (w y : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * (y i - y j) ^ 2 =
      2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * y i ^ 2) - (∑ i ∈ s, w i * y i) ^ 2) := by
  have h : ∀ i j, w i * w j * (y i - y j) ^ 2 =
      (w i * y i ^ 2) * w j + w i * (w j * y j ^ 2) - 2 * ((w i * y i) * (w j * y j)) := by
    intro i j; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- Pairwise-difference form Q = (1 / (2 W)) sum_{i,j} w_i w_j (y_i - y_j)^2. -/
theorem cochranQw_pairwise {s : Finset ι} {w : ι → ℝ} (y : ι → ℝ) (hW : ∑ i ∈ s, w i ≠ 0) :
    cochranQw s w y = (∑ i ∈ s, ∑ j ∈ s, w i * w j * (y i - y j) ^ 2) / (2 * ∑ i ∈ s, w i) := by
  rw [pairwise_sum_eq, cochranQw_comp y hW]
  field_simp

/-! ### Subgroup decomposition Q_total = Q_within + Q_between -/

section Subgroup
variable {κ : Type*} [DecidableEq κ]

/-- Within-subgroup heterogeneity: sum of the subgroup Q statistics. -/
def qWithin (s : Finset ι) (g : ι → κ) (w y : ι → ℝ) : ℝ :=
  ∑ j ∈ s.image g, cochranQw (s.filter (fun i => g i = j)) w y

/-- Between-subgroup heterogeneity: weighted dispersion of subgroup means about the pooled mean. -/
def qBetween (s : Finset ι) (g : ι → κ) (w y : ι → ℝ) : ℝ :=
  ∑ j ∈ s.image g, (∑ i ∈ s.filter (fun i => g i = j), w i) *
    (wmean (s.filter (fun i => g i = j)) w y - wmean s w y) ^ 2

theorem subgroup_weight_pos {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (g : ι → κ)
    {j : κ} (hj : j ∈ s.image g) : 0 < ∑ i ∈ s.filter (fun i => g i = j), w i := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
  exact Finset.sum_pos (fun k hk => hw k (Finset.mem_filter.1 hk).1)
    ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩

/-- Exact ANOVA-style heterogeneity decomposition for any partition of the studies. -/
theorem cochranQw_subgroup {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (g : ι → κ)
    (y : ι → ℝ) : cochranQw s w y = qWithin s g w y + qBetween s g w y := by
  have hmap : ∀ i ∈ s, g i ∈ s.image g := fun i hi => Finset.mem_image_of_mem g hi
  unfold qWithin qBetween
  rw [← Finset.sum_add_distrib]
  calc cochranQw s w y = ∑ i ∈ s, w i * (y i - wmean s w y) ^ 2 := rfl
    _ = ∑ j ∈ s.image g, ∑ i ∈ s.filter (fun i => g i = j), w i * (y i - wmean s w y) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ = _ := Finset.sum_congr rfl fun j hj =>
        sum_w_sq_dev_eq y (subgroup_weight_pos hw g hj).ne' _

theorem qWithin_nonneg {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (g : ι → κ)
    (y : ι → ℝ) : 0 ≤ qWithin s g w y :=
  Finset.sum_nonneg fun _ _ => cochranQw_nonneg
    (fun k hk => (hw k (Finset.mem_filter.1 hk).1).le) y

theorem qBetween_nonneg {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (g : ι → κ)
    (y : ι → ℝ) : 0 ≤ qBetween s g w y :=
  Finset.sum_nonneg fun _ hj => mul_nonneg (subgroup_weight_pos hw g hj).le (sq_nonneg _)

theorem qWithin_le_total {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (g : ι → κ)
    (y : ι → ℝ) : qWithin s g w y ≤ cochranQw s w y := by
  rw [cochranQw_subgroup hw g y]; linarith [qBetween_nonneg hw g y]

theorem qBetween_le_total {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (g : ι → κ)
    (y : ι → ℝ) : qBetween s g w y ≤ cochranQw s w y := by
  rw [cochranQw_subgroup hw g y]; linarith [qWithin_nonneg hw g y]

end Subgroup

/-! ### Fixed-effect specifics: inverse-variance weights -/

theorem ivw_pos {v : ι → ℝ} {i : ι} (h : 0 < v i) : 0 < ivw v i := by unfold ivw; positivity

theorem ivw_pos_on {s : Finset ι} {v : ι → ℝ} (hv : ∀ i ∈ s, 0 < v i) : ∀ i ∈ s, 0 < ivw v i :=
  fun _ hi => ivw_pos (hv _ hi)

theorem sum_ivw_pos {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) :
    0 < ∑ i ∈ s, 1 / v i := Finset.sum_pos (fun i hi => one_div_pos.2 (hv i hi)) hs

theorem thetaFE_eq (s : Finset ι) (y v : ι → ℝ) :
    thetaFE s y v = (∑ i ∈ s, y i / v i) / ∑ i ∈ s, 1 / v i := by
  unfold thetaFE wmean ivw
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem varFE_pos {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) :
    0 < varFE s v := one_div_pos.2 (sum_ivw_pos hs hv)

/-- Precision of the pooled estimate is the sum of the study precisions. -/
theorem varFE_precision (s : Finset ι) (v : ι → ℝ) : 1 / varFE s v = ∑ i ∈ s, 1 / v i := by
  unfold varFE; rw [one_div_one_div]

theorem varFE_le {s : Finset ι} {v : ι → ℝ} (hv : ∀ i ∈ s, 0 < v i) {j : ι} (hj : j ∈ s) :
    varFE s v ≤ v j := by
  unfold varFE
  have h1 : 1 / v j ≤ ∑ i ∈ s, 1 / v i :=
    Finset.single_le_sum (f := fun i => 1 / v i) (fun i hi => (one_div_pos.2 (hv i hi)).le) hj
  calc 1 / ∑ i ∈ s, 1 / v i ≤ 1 / (1 / v j) :=
        one_div_le_one_div_of_le (one_div_pos.2 (hv j hj)) h1
    _ = v j := one_div_one_div _

/-- Exact variance reduction: pooling two or more studies beats every single study. -/
theorem varFE_lt [DecidableEq ι] {s : Finset ι} {v : ι → ℝ} (hv : ∀ i ∈ s, 0 < v i) {i j : ι} (hi : i ∈ s)
    (hj : j ∈ s) (hij : i ≠ j) : varFE s v < v i := by
  unfold varFE
  have h1 : 1 / v i < ∑ k ∈ s, 1 / v k := by
    have h := Finset.add_sum_erase s (fun k => 1 / v k) hi
    have h2 : 0 < ∑ k ∈ s.erase i, 1 / v k :=
      Finset.sum_pos (fun k hk => one_div_pos.2 (hv k (Finset.mem_of_mem_erase hk)))
        ⟨j, Finset.mem_erase.2 ⟨hij.symm, hj⟩⟩
    linarith
  calc 1 / ∑ k ∈ s, 1 / v k < 1 / (1 / v i) :=
        one_div_lt_one_div_of_lt (one_div_pos.2 (hv i hi)) h1
    _ = v i := one_div_one_div _

theorem varFE_lt_all [DecidableEq ι] {s : Finset ι} {v : ι → ℝ} (hv : ∀ i ∈ s, 0 < v i) (h2 : 1 < s.card) :
    ∀ i ∈ s, varFE s v < v i := by
  intro i hi
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne h2 i
  exact varFE_lt hv hi hj hji.symm

theorem varFE_equal {s : Finset ι} (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) :
    varFE s (fun _ => σ) = σ / s.card := by
  unfold varFE
  have : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem varFE_scale (s : Finset ι) (v : ι → ℝ) {lam : ℝ} (hl : lam ≠ 0) :
    varFE s (fun i => lam * v i) = lam * varFE s v := by
  unfold varFE
  rw [show (∑ i ∈ s, 1 / (lam * v i)) = (1 / lam) * ∑ i ∈ s, 1 / v i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [one_div_mul_one_div]]
  by_cases h : ∑ i ∈ s, 1 / v i = 0
  · simp only [h, mul_zero, div_zero]
  · field_simp

theorem thetaFE_mem_range {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) : s.inf' hs y ≤ thetaFE s y v ∧ thetaFE s y v ≤ s.sup' hs y :=
  wmean_mem_range hs (ivw_pos_on hv) y

theorem thetaFE_add_const {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) (c : ℝ) : thetaFE s (fun i => y i + c) v = thetaFE s y v + c :=
  wmean_add_const y (sumW_ne hs (ivw_pos_on hv)) c

theorem thetaFE_smul (s : Finset ι) (y v : ι → ℝ) (a : ℝ) :
    thetaFE s (fun i => a * y i) v = a * thetaFE s y v := wmean_smul s _ y a

theorem thetaFE_const {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (c : ℝ) : thetaFE s (fun _ => c) v = c := wmean_const (sumW_ne hs (ivw_pos_on hv)) c

/-- Invariance under a common positive rescaling of all study variances. -/
theorem thetaFE_scale_var (s : Finset ι) (y v : ι → ℝ) {lam : ℝ} (hl : lam ≠ 0) :
    thetaFE s y (fun i => lam * v i) = thetaFE s y v := by
  unfold thetaFE
  rw [show ivw (fun i => lam * v i) = fun i => (1 / lam) * ivw v i from
    funext fun i => by unfold ivw; rw [one_div_mul_one_div]]
  exact wmean_scale_weights s _ y (one_div_ne_zero hl)

theorem cochranQ_nonneg {s : Finset ι} {v : ι → ℝ} (hv : ∀ i ∈ s, 0 < v i) (y : ι → ℝ) :
    0 ≤ cochranQ s y v := cochranQw_nonneg (fun i hi => (ivw_pos (hv i hi)).le) y

theorem cochranQ_eq_zero_iff {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty)
    (hv : ∀ i ∈ s, 0 < v i) (y : ι → ℝ) :
    cochranQ s y v = 0 ↔ ∀ i ∈ s, ∀ j ∈ s, y i = y j := cochranQw_eq_zero_iff y hs (ivw_pos_on hv)

theorem cochranQ_add_const {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) (c : ℝ) : cochranQ s (fun i => y i + c) v = cochranQ s y v :=
  cochranQw_add_const y (sumW_ne hs (ivw_pos_on hv)) c

theorem cochranQ_smul (s : Finset ι) (y v : ι → ℝ) (a : ℝ) :
    cochranQ s (fun i => a * y i) v = a ^ 2 * cochranQ s y v := cochranQw_smul s _ y a

theorem cochranQ_comp {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) : cochranQ s y v =
      (∑ i ∈ s, y i ^ 2 / v i) - (∑ i ∈ s, y i / v i) ^ 2 / ∑ i ∈ s, 1 / v i := by
  unfold cochranQ
  rw [cochranQw_comp y (sumW_ne hs (ivw_pos_on hv))]
  unfold ivw
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · congr 2; exact Finset.sum_congr rfl fun i _ => by ring

theorem cochranQ_pairwise {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) : cochranQ s y v = (∑ i ∈ s, ∑ j ∈ s, (y i - y j) ^ 2 / (v i * v j)) /
      (2 * ∑ i ∈ s, 1 / v i) := by
  unfold cochranQ
  rw [cochranQw_pairwise y (sumW_ne hs (ivw_pos_on hv))]
  unfold ivw
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [one_div_mul_one_div, mul_comm, ← div_eq_mul_one_div]

/-! ### Gauss-Markov optimality of inverse-variance weighting -/

/-- Exact excess-variance identity for an arbitrary unbiased linear combination. -/
theorem gaussMarkov_identity {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty)
    (hv : ∀ i ∈ s, 0 < v i) (a : ι → ℝ) (ha : ∑ i ∈ s, a i = 1) :
    ∑ i ∈ s, a i ^ 2 * v i - varFE s v =
      ∑ i ∈ s, v i * (a i - (1 / v i) / ∑ j ∈ s, 1 / v j) ^ 2 := by
  have hW := sum_ivw_pos hs hv
  have hterm : ∀ i ∈ s, v i * (a i - (1 / v i) / ∑ j ∈ s, 1 / v j) ^ 2 =
      a i ^ 2 * v i - 2 / (∑ j ∈ s, 1 / v j) * a i +
        1 / (∑ j ∈ s, 1 / v j) ^ 2 * (1 / v i) := by
    intro i hi
    have := (hv i hi).ne'
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ha]
  unfold varFE
  field_simp
  ring

/-- Gauss-Markov / Cauchy-Schwarz: no unbiased linear combination beats inverse-variance pooling. -/
theorem gaussMarkov {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (a : ι → ℝ) (ha : ∑ i ∈ s, a i = 1) : varFE s v ≤ ∑ i ∈ s, a i ^ 2 * v i := by
  have h := gaussMarkov_identity hs hv a ha
  have h0 : 0 ≤ ∑ i ∈ s, v i * (a i - (1 / v i) / ∑ j ∈ s, 1 / v j) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hv i hi).le (sq_nonneg _)
  linarith

/-- Equality in Gauss-Markov holds exactly for the normalised inverse-variance weights. -/
theorem gaussMarkov_eq_iff {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (a : ι → ℝ) (ha : ∑ i ∈ s, a i = 1) :
    ∑ i ∈ s, a i ^ 2 * v i = varFE s v ↔ ∀ i ∈ s, a i = (1 / v i) / ∑ j ∈ s, 1 / v j := by
  rw [← sub_eq_zero, gaussMarkov_identity hs hv a ha,
    Finset.sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (hv i hi).le (sq_nonneg _)]
  refine forall₂_congr fun i hi => ?_
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 (hv i hi).ne'
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
      linarith
  · intro h; rw [h]; ring

theorem optimal_weights_sum {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) :
    ∑ i ∈ s, (1 / v i) / ∑ j ∈ s, 1 / v j = 1 := by
  rw [← Finset.sum_div, div_self (sum_ivw_pos hs hv).ne']

theorem optimal_weights_attain {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty)
    (hv : ∀ i ∈ s, 0 < v i) :
    ∑ i ∈ s, ((1 / v i) / ∑ j ∈ s, 1 / v j) ^ 2 * v i = varFE s v :=
  (gaussMarkov_eq_iff hs hv _ (optimal_weights_sum hs hv)).2 fun _ _ => rfl

theorem gaussMarkov_strict {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (a : ι → ℝ) (ha : ∑ i ∈ s, a i = 1) {j : ι} (hj : j ∈ s)
    (hne : a j ≠ (1 / v j) / ∑ k ∈ s, 1 / v k) : varFE s v < ∑ i ∈ s, a i ^ 2 * v i :=
  lt_of_le_of_ne (gaussMarkov hs hv a ha) fun h =>
    hne ((gaussMarkov_eq_iff hs hv a ha).1 h.symm j hj)

/-- The fixed-effect estimate is the optimal linear combination of the study estimates. -/
theorem thetaFE_linear (s : Finset ι) (y v : ι → ℝ) :
    thetaFE s y v = ∑ i ∈ s, ((1 / v i) / ∑ j ∈ s, 1 / v j) * y i := by
  unfold thetaFE wmean ivw
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem equal_weights_variance {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty)
    (hv : ∀ i ∈ s, 0 < v i) :
    varFE s v ≤ (∑ i ∈ s, v i) / (s.card : ℝ) ^ 2 := by
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h := gaussMarkov hs hv (fun _ => 1 / (s.card : ℝ)) (by
    rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
  calc varFE s v ≤ ∑ i ∈ s, (1 / (s.card : ℝ)) ^ 2 * v i := h
    _ = (∑ i ∈ s, v i) / (s.card : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]; field_simp

/-! ### Sequential (cumulative) meta-analysis: adding one study -/

theorem varFE_insert_precision {s : Finset ι} [DecidableEq ι] {j : ι} (hj : j ∉ s) (v : ι → ℝ) :
    1 / varFE (insert j s) v = 1 / varFE s v + 1 / v j := by
  rw [varFE_precision, varFE_precision, Finset.sum_insert hj, add_comm]

theorem varFE_insert {s : Finset ι} [DecidableEq ι] {j : ι} (hj : j ∉ s) {v : ι → ℝ}
    (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) (hvj : 0 < v j) :
    varFE (insert j s) v = varFE s v * v j / (varFE s v + v j) := by
  have hW := sum_ivw_pos hs hv
  unfold varFE
  rw [Finset.sum_insert hj]
  field_simp

/-- Kalman-like precision-weighted update of the pooled estimate. -/
theorem thetaFE_insert {s : Finset ι} [DecidableEq ι] {j : ι} (hj : j ∉ s) {v : ι → ℝ}
    (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) (hvj : 0 < v j) (y : ι → ℝ) :
    thetaFE (insert j s) y v =
      thetaFE s y v + varFE s v / (varFE s v + v j) * (y j - thetaFE s y v) := by
  have hW := sum_ivw_pos hs hv
  unfold thetaFE wmean varFE ivw
  rw [Finset.sum_insert hj, Finset.sum_insert hj]
  have h1 : 0 < 1 / ∑ i ∈ s, 1 / v i + v j := by positivity
  have h2 : 0 < 1 / v j + ∑ i ∈ s, 1 / v i := by positivity
  field_simp
  ring

theorem kalman_gain_mem {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    {vj : ℝ} (hvj : 0 < vj) :
    0 < varFE s v / (varFE s v + vj) ∧ varFE s v / (varFE s v + vj) < 1 := by
  have h := varFE_pos hs hv
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem varFE_insert_lt {s : Finset ι} [DecidableEq ι] {j : ι} (hj : j ∉ s) {v : ι → ℝ}
    (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) (hvj : 0 < v j) :
    varFE (insert j s) v < varFE s v := by
  rw [varFE_insert hj hs hv hvj]
  have h := varFE_pos hs hv
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem thetaFE_insert_between {s : Finset ι} [DecidableEq ι] {j : ι} (hj : j ∉ s) {v : ι → ℝ}
    (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) (hvj : 0 < v j) (y : ι → ℝ) :
    min (thetaFE s y v) (y j) ≤ thetaFE (insert j s) y v ∧
      thetaFE (insert j s) y v ≤ max (thetaFE s y v) (y j) := by
  rw [thetaFE_insert hj hs hv hvj]
  obtain ⟨hK0, hK1⟩ := kalman_gain_mem hs hv hvj
  set K := varFE s v / (varFE s v + v j)
  constructor
  · rcases le_total (thetaFE s y v) (y j) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · rcases le_total (thetaFE s y v) (y j) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

/-! ## Section 2: the DerSimonian-Laird scaling constant c -/

/-- c = sum w - (sum w^2) / sum w. -/
def cConst (s : Finset ι) (w : ι → ℝ) : ℝ := (∑ i ∈ s, w i) - (∑ i ∈ s, w i ^ 2) / ∑ i ∈ s, w i

theorem cConst_eq {s : Finset ι} {w : ι → ℝ} (hW : ∑ i ∈ s, w i ≠ 0) :
    cConst s w = ((∑ i ∈ s, w i) ^ 2 - ∑ i ∈ s, w i ^ 2) / ∑ i ∈ s, w i := by
  unfold cConst; field_simp

theorem sq_sum_sub_sum_sq [DecidableEq ι] (s : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ s, w i) ^ 2 - ∑ i ∈ s, w i ^ 2 = ∑ i ∈ s, w i * ∑ j ∈ s.erase i, w j := by
  rw [sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.add_sum_erase s w hi]
  ring

/-- Strict Cauchy-Schwarz for two or more positive weights: sum w^2 < (sum w)^2. -/
theorem sum_sq_lt_sq_sum [DecidableEq ι] {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ∑ k ∈ s, w k ^ 2 < (∑ k ∈ s, w k) ^ 2 := by
  have h := sq_sum_sub_sum_sq s w
  have hpos : 0 < ∑ k ∈ s, w k * ∑ l ∈ s.erase k, w l := by
    refine Finset.sum_pos' (fun k hk => mul_nonneg (hw k hk).le
      (Finset.sum_nonneg fun l hl => (hw l (Finset.mem_of_mem_erase hl)).le)) ⟨i, hi, ?_⟩
    exact mul_pos (hw i hi) (Finset.sum_pos (fun l hl => hw l (Finset.mem_of_mem_erase hl))
      ⟨j, Finset.mem_erase.2 ⟨hij.symm, hj⟩⟩)
  linarith

theorem cConst_pos [DecidableEq ι] {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : 0 < cConst s w := by
  rw [cConst_eq (sumW_ne ⟨i, hi⟩ hw)]
  exact div_pos (sub_pos.2 (sum_sq_lt_sq_sum hw hi hj hij)) (sumW_pos ⟨i, hi⟩ hw)

theorem cConst_pos_of_card [DecidableEq ι] {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (h2 : 1 < s.card) : 0 < cConst s w := by
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne h2 i
  exact cConst_pos hw hi hj hji.symm

theorem cConst_lt_sumW {s : Finset ι} {w : ι → ℝ} (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) :
    cConst s w < ∑ i ∈ s, w i := by
  unfold cConst
  have h1 : 0 < ∑ i ∈ s, w i ^ 2 := Finset.sum_pos (fun i hi => pow_pos (hw i hi) 2) hs
  have h2 := sumW_pos hs hw
  have : 0 < (∑ i ∈ s, w i ^ 2) / ∑ i ∈ s, w i := div_pos h1 h2
  linarith

/-- Equal weights: c = (k - 1) w. -/
theorem cConst_equal {s : Finset ι} (hs : s.Nonempty) {ω : ℝ} (hω : 0 < ω) :
    cConst s (fun _ => ω) = ((s.card : ℝ) - 1) * ω := by
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  unfold cConst
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- Lagrange identity: k sum w^2 - (sum w)^2 = (1/2) sum_{i,j} (w_i - w_j)^2. -/
theorem card_sum_sq_sub (s : Finset ι) (w : ι → ℝ) :
    (s.card : ℝ) * ∑ i ∈ s, w i ^ 2 - (∑ i ∈ s, w i) ^ 2 =
      (∑ i ∈ s, ∑ j ∈ s, (w i - w j) ^ 2) / 2 := by
  have h := pairwise_sum_eq s (fun _ => (1 : ℝ)) w
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]; ring

theorem dsum_sq_eq_zero_iff (s : Finset ι) (w : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (w i - w j) ^ 2 = 0 ↔ ∀ i ∈ s, ∀ j ∈ s, w i = w j := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
  refine forall₂_congr fun i _ => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)]
  refine forall₂_congr fun j _ => ?_
  rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero]

/-- Upper bound c <= ((k - 1) / k) sum w. -/
theorem cConst_le {s : Finset ι} {w : ι → ℝ} (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) :
    cConst s w ≤ ((s.card : ℝ) - 1) / s.card * ∑ i ∈ s, w i := by
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hW := sumW_pos hs hw
  have hL := card_sum_sq_sub s w
  have hD : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (w i - w j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have key : cConst s w - ((s.card : ℝ) - 1) / s.card * ∑ i ∈ s, w i =
      -(((s.card : ℝ) * ∑ i ∈ s, w i ^ 2 - (∑ i ∈ s, w i) ^ 2) / (s.card * ∑ i ∈ s, w i)) := by
    unfold cConst; field_simp; ring
  have : 0 ≤ ((s.card : ℝ) * ∑ i ∈ s, w i ^ 2 - (∑ i ∈ s, w i) ^ 2) / (s.card * ∑ i ∈ s, w i) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- Equality in the upper bound holds iff all weights are equal. -/
theorem cConst_eq_bound_iff {s : Finset ι} {w : ι → ℝ} (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) :
    cConst s w = ((s.card : ℝ) - 1) / s.card * ∑ i ∈ s, w i ↔ ∀ i ∈ s, ∀ j ∈ s, w i = w j := by
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hW := sumW_pos hs hw
  have key : cConst s w - ((s.card : ℝ) - 1) / s.card * ∑ i ∈ s, w i =
      -(((s.card : ℝ) * ∑ i ∈ s, w i ^ 2 - (∑ i ∈ s, w i) ^ 2) / (s.card * ∑ i ∈ s, w i)) := by
    unfold cConst; field_simp; ring
  rw [← sub_eq_zero, key, neg_eq_zero, div_eq_zero_iff, card_sum_sq_sub, ← dsum_sq_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (by positivity)
  · intro h; left; rw [h]; norm_num

/-! ## Section 3: moments under the random-effects model -/

section Moments
variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
theorem sum_mul_sum_expand (s : Finset ι) (e : ι → Ω → ℝ) (a b : ι → ℝ) (ω : Ω) :
    (∑ i ∈ s, a i * e i ω) * (∑ j ∈ s, b j * e j ω) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * b j) * (e i ω * e j ω) := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem integrable_sum_mul_sum (μ : Measure Ω) (s : Finset ι) (e : ι → Ω → ℝ)
    (hint : ∀ i j, Integrable (fun ω => e i ω * e j ω) μ) (a b : ι → ℝ) :
    Integrable (fun ω => (∑ i ∈ s, a i * e i ω) * (∑ j ∈ s, b j * e j ω)) μ := by
  simp_rw [sum_mul_sum_expand s e a b]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).const_mul _

/-- Second moment of linear combinations of uncorrelated errors. -/
theorem integral_sum_mul_sum (μ : Measure Ω) (s : Finset ι) (e : ι → Ω → ℝ) (σ2 : ι → ℝ)
    (hint : ∀ i j, Integrable (fun ω => e i ω * e j ω) μ)
    (hcov : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂μ = 0)
    (hvar : ∀ i, ∫ ω, e i ω * e i ω ∂μ = σ2 i) (a b : ι → ℝ) :
    ∫ ω, (∑ i ∈ s, a i * e i ω) * (∑ j ∈ s, b j * e j ω) ∂μ = ∑ i ∈ s, a i * b i * σ2 i := by
  simp_rw [sum_mul_sum_expand s e a b]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hji => by rw [hcov i j (Ne.symm hji), mul_zero],
    hvar]

/-- Variance of an unbiased linear combination sum a_i y_i with sum a_i = 1. -/
theorem integral_linear_sq (μ : Measure Ω) (s : Finset ι) (e : ι → Ω → ℝ) (σ2 : ι → ℝ)
    (hint : ∀ i j, Integrable (fun ω => e i ω * e j ω) μ)
    (hcov : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂μ = 0)
    (hvar : ∀ i, ∫ ω, e i ω * e i ω ∂μ = σ2 i) (a : ι → ℝ) (ha : ∑ i ∈ s, a i = 1) (θ : ℝ) :
    ∫ ω, (∑ i ∈ s, a i * (θ + e i ω) - θ) ^ 2 ∂μ = ∑ i ∈ s, a i ^ 2 * σ2 i := by
  have h1 : ∀ ω, (∑ i ∈ s, a i * (θ + e i ω) - θ) ^ 2 =
      (∑ i ∈ s, a i * e i ω) * (∑ j ∈ s, a j * e j ω) := by
    intro ω
    have : ∑ i ∈ s, a i * (θ + e i ω) = θ + ∑ i ∈ s, a i * e i ω := by
      rw [show (∑ i ∈ s, a i * (θ + e i ω)) = (∑ i ∈ s, a i) * θ + ∑ i ∈ s, a i * e i ω by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring, ha, one_mul]
    rw [this]; ring
  simp_rw [h1]
  rw [integral_sum_mul_sum μ s e σ2 hint hcov hvar]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Probabilistic Gauss-Markov: every unbiased linear estimator has mean-squared error at least
Var_FE when the study variances are v. -/
theorem gaussMarkov_prob (μ : Measure Ω) {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty)
    (hv : ∀ i ∈ s, 0 < v i) (e : ι → Ω → ℝ)
    (hint : ∀ i j, Integrable (fun ω => e i ω * e j ω) μ)
    (hcov : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂μ = 0)
    (hvar : ∀ i, ∫ ω, e i ω * e i ω ∂μ = v i) (a : ι → ℝ) (ha : ∑ i ∈ s, a i = 1) (θ : ℝ) :
    varFE s v ≤ ∫ ω, (∑ i ∈ s, a i * (θ + e i ω) - θ) ^ 2 ∂μ := by
  rw [integral_linear_sq μ s e v hint hcov hvar a ha θ]
  exact gaussMarkov hs hv a ha

/-- The fixed-effect estimator attains Var_FE exactly. -/
theorem integral_thetaFE_sq (μ : Measure Ω) {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty)
    (hv : ∀ i ∈ s, 0 < v i) (e : ι → Ω → ℝ)
    (hint : ∀ i j, Integrable (fun ω => e i ω * e j ω) μ)
    (hcov : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂μ = 0)
    (hvar : ∀ i, ∫ ω, e i ω * e i ω ∂μ = v i) (θ : ℝ) :
    ∫ ω, (thetaFE s (fun i => θ + e i ω) v - θ) ^ 2 ∂μ = varFE s v := by
  simp_rw [thetaFE_linear]
  rw [integral_linear_sq μ s e v hint hcov hvar _ (optimal_weights_sum hs hv) θ]
  exact optimal_weights_attain hs hv

/-- Exact expectation of Cochran's Q for uncorrelated errors with arbitrary variances. -/
theorem integral_cochranQw (μ : Measure Ω) {s : Finset ι} {w : ι → ℝ}
    (hW : ∑ i ∈ s, w i ≠ 0) (θ : ℝ) (e : ι → Ω → ℝ) (σ2 : ι → ℝ)
    (hint : ∀ i j, Integrable (fun ω => e i ω * e j ω) μ)
    (hcov : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂μ = 0)
    (hvar : ∀ i, ∫ ω, e i ω * e i ω ∂μ = σ2 i) :
    ∫ ω, cochranQw s w (fun i => θ + e i ω) ∂μ =
      ∑ i ∈ s, w i * σ2 i - (∑ i ∈ s, w i ^ 2 * σ2 i) / ∑ i ∈ s, w i := by
  have h1 : ∀ ω, cochranQw s w (fun i => θ + e i ω) =
      ∑ i ∈ s, w i * (e i ω * e i ω) -
        (∑ i ∈ s, w i * e i ω) * (∑ j ∈ s, w j * e j ω) / ∑ i ∈ s, w i := by
    intro ω
    rw [show (fun i => θ + e i ω) = (fun i => e i ω + θ) from funext fun i => add_comm _ _,
      cochranQw_add_const (fun i => e i ω) hW, cochranQw_comp _ hW]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  simp_rw [h1]
  have hI1 : Integrable (fun ω => ∑ i ∈ s, w i * (e i ω * e i ω)) μ :=
    integrable_finsetSum _ fun i _ => (hint i i).const_mul _
  have hI2 := (integrable_sum_mul_sum μ s e hint w w).div_const (∑ i ∈ s, w i)
  rw [integral_sub hI1 hI2, integral_finsetSum _ fun i _ => (hint i i).const_mul _,
    integral_div, integral_sum_mul_sum μ s e σ2 hint hcov hvar]
  simp_rw [integral_const_mul, hvar]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

/-- E[Q] = (k - 1) + c tau^2 under the random-effects model Var(y_i) = v_i + tau^2. -/
theorem expected_cochranQ_RE (μ : Measure Ω) {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty)
    (hv : ∀ i ∈ s, 0 < v i) (τ θ : ℝ) (e : ι → Ω → ℝ)
    (hint : ∀ i j, Integrable (fun ω => e i ω * e j ω) μ)
    (hcov : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂μ = 0)
    (hvar : ∀ i, ∫ ω, e i ω * e i ω ∂μ = v i + τ) :
    ∫ ω, cochranQ s (fun i => θ + e i ω) v ∂μ = ((s.card : ℝ) - 1) + cConst s (ivw v) * τ := by
  have hW := sum_ivw_pos hs hv
  unfold cochranQ
  rw [integral_cochranQw μ (sumW_ne hs (ivw_pos_on hv)) θ e (fun i => v i + τ) hint hcov hvar]
  unfold cConst ivw
  have h1 : ∑ i ∈ s, 1 / v i * (v i + τ) = s.card + τ * ∑ i ∈ s, 1 / v i := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by have := (hv i hi).ne'; field_simp; simp
  have h2 : ∑ i ∈ s, (1 / v i) ^ 2 * (v i + τ) =
      ∑ i ∈ s, 1 / v i + τ * ∑ i ∈ s, (1 / v i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by have := (hv i hi).ne'; field_simp
  rw [h1, h2]
  field_simp
  ring

/-- Under homogeneity (tau^2 = 0) Q has expectation k - 1. -/
theorem expected_cochranQ_FE (μ : Measure Ω) {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty)
    (hv : ∀ i ∈ s, 0 < v i) (θ : ℝ) (e : ι → Ω → ℝ)
    (hint : ∀ i j, Integrable (fun ω => e i ω * e j ω) μ)
    (hcov : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂μ = 0)
    (hvar : ∀ i, ∫ ω, e i ω * e i ω ∂μ = v i) :
    ∫ ω, cochranQ s (fun i => θ + e i ω) v ∂μ = (s.card : ℝ) - 1 := by
  rw [expected_cochranQ_RE μ hs hv 0 θ e hint hcov (fun i => by rw [hvar, add_zero])]
  ring

/-- Method of moments: (E[Q] - (k - 1)) / c recovers tau^2 exactly (the untruncated DL estimator
is unbiased). -/
theorem dl_moment_unbiased (μ : Measure Ω) [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}
    (h2 : 1 < s.card) (hv : ∀ i ∈ s, 0 < v i) (τ θ : ℝ) (e : ι → Ω → ℝ)
    (hint : ∀ i j, Integrable (fun ω => e i ω * e j ω) μ)
    (hcov : ∀ i j, i ≠ j → ∫ ω, e i ω * e j ω ∂μ = 0)
    (hvar : ∀ i, ∫ ω, e i ω * e i ω ∂μ = v i + τ) :
    ((∫ ω, cochranQ s (fun i => θ + e i ω) v ∂μ) - ((s.card : ℝ) - 1)) / cConst s (ivw v) = τ := by
  have hs : s.Nonempty := Finset.card_pos.1 (by omega)
  have hc := cConst_pos_of_card (ivw_pos_on hv) h2
  rw [expected_cochranQ_RE μ hs hv τ θ e hint hcov hvar]
  field_simp
  ring

end Moments

/-! ## Section 4: DerSimonian-Laird estimator -/

/-- tau^2_DL = max(0, (Q - df) / c). -/
def tauDL (Q df c : ℝ) : ℝ := max 0 ((Q - df) / c)

/-- DerSimonian-Laird estimate computed from a dataset. -/
def tauDLdata (s : Finset ι) (y v : ι → ℝ) : ℝ :=
  tauDL (cochranQ s y v) ((s.card : ℝ) - 1) (cConst s (ivw v))

theorem tauDL_nonneg (Q df c : ℝ) : 0 ≤ tauDL Q df c := le_max_left _ _

theorem tauDL_eq_zero_iff {Q df c : ℝ} (hc : 0 < c) : tauDL Q df c = 0 ↔ Q ≤ df := by
  unfold tauDL
  rw [max_eq_left_iff, div_le_iff₀ hc, zero_mul, sub_nonpos]

theorem tauDL_of_ge {Q df c : ℝ} (hc : 0 < c) (h : df ≤ Q) : tauDL Q df c = (Q - df) / c :=
  max_eq_right (div_nonneg (sub_nonneg.2 h) hc.le)

theorem tauDL_pos_iff {Q df c : ℝ} (hc : 0 < c) : 0 < tauDL Q df c ↔ df < Q := by
  rw [lt_iff_le_and_ne, Ne, eq_comm, tauDL_eq_zero_iff hc]
  simp [tauDL_nonneg]

theorem tauDL_strictMonoOn {df c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun Q => tauDL Q df c) (Set.Ioi df) := by
  intro a ha b hb hab
  simp only
  rw [tauDL_of_ge hc (Set.mem_Ioi.1 ha).le, tauDL_of_ge hc (Set.mem_Ioi.1 hb).le]
  exact (div_lt_div_iff_of_pos_right hc).2 (by linarith)

theorem tauDL_monotone {df c : ℝ} (hc : 0 < c) : Monotone (fun Q => tauDL Q df c) := by
  intro a b hab
  exact max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) hc.le)

theorem tauDL_le {Q df c : ℝ} (hc : 0 < c) (hdf : 0 ≤ df) (hQ : 0 ≤ Q) : tauDL Q df c ≤ Q / c :=
  max_le (div_nonneg hQ hc.le) (div_le_div_of_nonneg_right (by linarith) hc.le)

theorem tauDL_anti_c {Q df c1 c2 : ℝ} (hc1 : 0 < c1) (hc : c1 ≤ c2) (h : df ≤ Q) :
    tauDL Q df c2 ≤ tauDL Q df c1 := by
  rw [tauDL_of_ge hc1 h, tauDL_of_ge (lt_of_lt_of_le hc1 hc) h]
  exact div_le_div_of_nonneg_left (sub_nonneg.2 h) hc1 hc

/-- At Q = df + c tau^2 (the expected value) the estimator returns tau^2 exactly. -/
theorem tauDL_at_expectation {df c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) :
    tauDL (df + c * τ) df c = τ := by
  rw [tauDL_of_ge hc (by nlinarith)]
  field_simp
  ring

theorem tauDLdata_nonneg (s : Finset ι) (y v : ι → ℝ) : 0 ≤ tauDLdata s y v := tauDL_nonneg _ _ _

theorem tauDLdata_add_const {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) (c : ℝ) : tauDLdata s (fun i => y i + c) v = tauDLdata s y v := by
  unfold tauDLdata; rw [cochranQ_add_const hs hv y c]

theorem tauDLdata_eq_zero_iff [DecidableEq ι] {s : Finset ι} {v : ι → ℝ} (h2 : 1 < s.card)
    (hv : ∀ i ∈ s, 0 < v i) (y : ι → ℝ) :
    tauDLdata s y v = 0 ↔ cochranQ s y v ≤ (s.card : ℝ) - 1 :=
  tauDL_eq_zero_iff (cConst_pos_of_card (ivw_pos_on hv) h2)

theorem tauDLdata_homogeneous [DecidableEq ι] {s : Finset ι} {v : ι → ℝ} (h2 : 1 < s.card)
    (hv : ∀ i ∈ s, 0 < v i) (y : ι → ℝ) (hy : ∀ i ∈ s, ∀ j ∈ s, y i = y j) :
    tauDLdata s y v = 0 := by
  have hs : s.Nonempty := Finset.card_pos.1 (by omega)
  rw [tauDLdata_eq_zero_iff h2 hv, (cochranQ_eq_zero_iff hs hv y).2 hy]
  have : (1 : ℝ) < s.card := by exact_mod_cast h2
  linarith

/-! ## Section 5: random-effects weights, the Q-profile and Paule-Mandel monotonicity -/

/-- Random-effects weights w*_i = 1 / (v_i + tau^2). -/
def wRE (v : ι → ℝ) (τ : ℝ) (i : ι) : ℝ := 1 / (v i + τ)

/-- Random-effects pooled estimate. -/
def thetaRE (s : Finset ι) (y v : ι → ℝ) (τ : ℝ) : ℝ := wmean s (wRE v τ) y

/-- Random-effects variance 1 / sum w*. -/
def varRE (s : Finset ι) (v : ι → ℝ) (τ : ℝ) : ℝ := 1 / ∑ i ∈ s, wRE v τ i

/-- Generalised Q-profile Q(tau^2) = sum (y_i - theta(tau^2))^2 / (v_i + tau^2). -/
def qProfile (s : Finset ι) (y v : ι → ℝ) (τ : ℝ) : ℝ := cochranQw s (wRE v τ) y

theorem wRE_pos {v : ι → ℝ} {i : ι} (hv : 0 < v i) {τ : ℝ} (hτ : 0 ≤ τ) : 0 < wRE v τ i := by
  unfold wRE; have : 0 < v i + τ := by linarith
  positivity

theorem wRE_pos_on {s : Finset ι} {v : ι → ℝ} (hv : ∀ i ∈ s, 0 < v i) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ i ∈ s, 0 < wRE v τ i := fun _ hi => wRE_pos (hv _ hi) hτ

theorem wRE_zero (v : ι → ℝ) : wRE v 0 = ivw v := funext fun i => by simp [wRE, ivw]

theorem wRE_eq_ivw_shift (v : ι → ℝ) (τ : ℝ) : wRE v τ = ivw (fun i => v i + τ) := rfl

theorem wRE_anti {v : ι → ℝ} {i : ι} (hv : 0 < v i) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    wRE v b i ≤ wRE v a i :=
  one_div_le_one_div_of_le (by linarith) (by linarith)

theorem wRE_strictAnti {v : ι → ℝ} {i : ι} (hv : 0 < v i) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    wRE v b i < wRE v a i :=
  one_div_lt_one_div_of_lt (by linarith) (by linarith)

theorem wRE_lt_ivw {v : ι → ℝ} {i : ι} (hv : 0 < v i) {τ : ℝ} (hτ : 0 < τ) :
    wRE v τ i < ivw v i := by
  have := wRE_strictAnti hv le_rfl hτ
  rwa [wRE_zero] at this

theorem thetaRE_zero (s : Finset ι) (y v : ι → ℝ) : thetaRE s y v 0 = thetaFE s y v := by
  unfold thetaRE thetaFE; rw [wRE_zero]

theorem varRE_zero (s : Finset ι) (v : ι → ℝ) : varRE s v 0 = varFE s v := by
  unfold varRE varFE; rw [wRE_zero]; rfl

theorem qProfile_zero (s : Finset ι) (y v : ι → ℝ) : qProfile s y v 0 = cochranQ s y v := by
  unfold qProfile cochranQ; rw [wRE_zero]

theorem varRE_eq_varFE_shift (s : Finset ι) (v : ι → ℝ) (τ : ℝ) :
    varRE s v τ = varFE s (fun i => v i + τ) := rfl

theorem qProfile_nonneg {s : Finset ι} {v : ι → ℝ} (hv : ∀ i ∈ s, 0 < v i) (y : ι → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) : 0 ≤ qProfile s y v τ := cochranQw_nonneg (fun i hi => (wRE_pos (hv i hi) hτ).le) y

/-- Variational characterisation Q(tau^2) = min_theta sum (y_i - theta)^2 / (v_i + tau^2). -/
theorem qProfile_le {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    qProfile s y v τ ≤ ∑ i ∈ s, (y i - t) ^ 2 / (v i + τ) := by
  have h := cochranQw_le y (fun i hi => (wRE_pos (hv i hi) hτ).le)
    (sumW_ne hs (wRE_pos_on hv hτ)) t
  unfold qProfile
  calc cochranQw s (wRE v τ) y ≤ ∑ i ∈ s, wRE v τ i * (y i - t) ^ 2 := h
    _ = ∑ i ∈ s, (y i - t) ^ 2 / (v i + τ) :=
        Finset.sum_congr rfl fun i _ => by unfold wRE; ring

theorem qProfile_eq_min {s : Finset ι} {v : ι → ℝ} (y : ι → ℝ) {τ : ℝ} :
    qProfile s y v τ = ∑ i ∈ s, (y i - thetaRE s y v τ) ^ 2 / (v i + τ) :=
  Finset.sum_congr rfl fun i _ => by
    show wRE v τ i * (y i - thetaRE s y v τ) ^ 2 = _
    unfold wRE; ring

/-- Paule-Mandel monotonicity: the Q-profile is non-increasing in tau^2 >= 0. -/
theorem qProfile_antitoneOn {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) : AntitoneOn (qProfile s y v) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  have hb' : (0 : ℝ) ≤ b := hb
  calc qProfile s y v b ≤ ∑ i ∈ s, wRE v b i * (y i - thetaRE s y v a) ^ 2 :=
        cochranQw_le y (fun i hi => (wRE_pos (hv i hi) hb').le)
          (sumW_ne hs (wRE_pos_on hv hb')) _
    _ ≤ ∑ i ∈ s, wRE v a i * (y i - thetaRE s y v a) ^ 2 :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (wRE_anti (hv i hi) ha' hab) (sq_nonneg _)
    _ = qProfile s y v a := rfl

/-- Strict decrease of the Q-profile for heterogeneous data. -/
theorem qProfile_strictAntiOn {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty)
    (hv : ∀ i ∈ s, 0 < v i) (y : ι → ℝ) (hhet : ∃ i ∈ s, ∃ j ∈ s, y i ≠ y j) :
    StrictAntiOn (qProfile s y v) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  have hb' : (0 : ℝ) ≤ b := le_trans ha' hab.le
  obtain ⟨k, hk, hne⟩ : ∃ k ∈ s, y k ≠ thetaRE s y v a := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    obtain ⟨i, hi, j, hj, hij⟩ := hhet
    exact hij (by rw [hcon i hi, hcon j hj])
  calc qProfile s y v b ≤ ∑ i ∈ s, wRE v b i * (y i - thetaRE s y v a) ^ 2 :=
        cochranQw_le y (fun i hi => (wRE_pos (hv i hi) hb').le)
          (sumW_ne hs (wRE_pos_on hv hb')) _
    _ < ∑ i ∈ s, wRE v a i * (y i - thetaRE s y v a) ^ 2 := by
        refine Finset.sum_lt_sum (fun i hi =>
          mul_le_mul_of_nonneg_right (wRE_anti (hv i hi) ha' hab.le) (sq_nonneg _)) ⟨k, hk, ?_⟩
        exact mul_lt_mul_of_pos_right (wRE_strictAnti (hv k hk) ha' hab)
          (pow_pos (abs_pos.2 (sub_ne_zero.2 hne)) 2 |>.trans_eq (sq_abs _))
    _ = qProfile s y v a := rfl

theorem qProfile_le_cochranQ {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : qProfile s y v τ ≤ cochranQ s y v := by
  rw [← qProfile_zero]
  exact qProfile_antitoneOn hs hv y (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hτ) hτ

theorem qProfile_add_const {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) :
    qProfile s (fun i => y i + c) v τ = qProfile s y v τ :=
  cochranQw_add_const y (sumW_ne hs (wRE_pos_on hv hτ)) c

theorem qProfile_eq_zero_iff {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty)
    (hv : ∀ i ∈ s, 0 < v i) (y : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    qProfile s y v τ = 0 ↔ ∀ i ∈ s, ∀ j ∈ s, y i = y j :=
  cochranQw_eq_zero_iff y hs (wRE_pos_on hv hτ)

theorem thetaRE_mem_range {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    s.inf' hs y ≤ thetaRE s y v τ ∧ thetaRE s y v τ ≤ s.sup' hs y :=
  wmean_mem_range hs (wRE_pos_on hv hτ) y

theorem thetaRE_add_const {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) :
    thetaRE s (fun i => y i + c) v τ = thetaRE s y v τ + c :=
  wmean_add_const y (sumW_ne hs (wRE_pos_on hv hτ)) c

theorem thetaRE_smul (s : Finset ι) (y v : ι → ℝ) (τ a : ℝ) :
    thetaRE s (fun i => a * y i) v τ = a * thetaRE s y v τ := wmean_smul s _ y a

/-- With equal within-study variances the random-effects and fixed-effect estimates coincide. -/
theorem thetaRE_equal_var {s : Finset ι} (y : ι → ℝ) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 ≤ τ) :
    thetaRE s y (fun _ => σ) τ = thetaFE s y (fun _ => σ) := by
  unfold thetaRE thetaFE
  rw [show wRE (fun _ => σ) τ = fun i => (σ / (σ + τ)) * ivw (fun _ => σ) i from
    funext fun i => by unfold wRE ivw; have : 0 < σ + τ := by linarith
                       field_simp]
  exact wmean_scale_weights s _ y (by positivity)

/-! ## Section 6: Higgins' I^2 and H^2 -/

/-- Raw H^2 = Q / df. -/
def H2raw (Q df : ℝ) : ℝ := Q / df

/-- Truncated H^2 = max(1, Q / df). -/
def H2 (Q df : ℝ) : ℝ := max 1 (Q / df)

/-- I^2 = max(0, (Q - df) / Q), with I^2 = 0 when Q = 0. -/
def I2 (Q df : ℝ) : ℝ := if Q = 0 then 0 else max 0 ((Q - df) / Q)

theorem I2_nonneg (Q df : ℝ) : 0 ≤ I2 Q df := by
  unfold I2; split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem I2_lt_one {Q df : ℝ} (hdf : 0 < df) (hQ : 0 ≤ Q) : I2 Q df < 1 := by
  unfold I2; split_ifs with h
  · exact one_pos
  · have hQ' : 0 < Q := lt_of_le_of_ne hQ (Ne.symm h)
    exact max_lt one_pos ((div_lt_one hQ').2 (by linarith))

theorem H2_ge_one (Q df : ℝ) : 1 ≤ H2 Q df := le_max_left _ _

theorem I2_of_ge {Q df : ℝ} (hdf : 0 < df) (h : df ≤ Q) : I2 Q df = (Q - df) / Q := by
  unfold I2
  simp only [(lt_of_lt_of_le hdf h).ne', ↓reduceIte]
  exact max_eq_right (div_nonneg (by linarith) (by linarith))

theorem I2_eq_one_sub {Q df : ℝ} (hdf : 0 < df) (h : df ≤ Q) : I2 Q df = 1 - df / Q := by
  rw [I2_of_ge hdf h]
  have : 0 < Q := lt_of_lt_of_le hdf h
  field_simp

theorem H2_of_ge {Q df : ℝ} (hdf : 0 < df) (h : df ≤ Q) : H2 Q df = Q / df :=
  max_eq_right ((one_le_div hdf).2 h)

theorem H2_of_ge_raw {Q df : ℝ} (hdf : 0 < df) (h : df ≤ Q) : H2 Q df = H2raw Q df :=
  H2_of_ge hdf h

/-- Bijection I^2 = (H^2 - 1) / H^2. -/
theorem I2_eq_H2 {Q df : ℝ} (hdf : 0 < df) (h : df ≤ Q) : I2 Q df = (H2 Q df - 1) / H2 Q df := by
  rw [I2_of_ge hdf h, H2_of_ge hdf h]
  have : 0 < Q := lt_of_lt_of_le hdf h
  field_simp

/-- Inverse bijection H^2 = 1 / (1 - I^2). -/
theorem H2_eq_I2 {Q df : ℝ} (hdf : 0 < df) (h : df ≤ Q) : H2 Q df = 1 / (1 - I2 Q df) := by
  rw [I2_eq_one_sub hdf h, H2_of_ge hdf h, sub_sub_cancel, one_div_div]

theorem I2_strictMonoOn {df : ℝ} (hdf : 0 < df) : StrictMonoOn (fun Q => I2 Q df) (Set.Ioi df) := by
  intro a ha b hb hab
  have ha' : df < a := ha
  have hb' : df < b := hb
  simp only
  rw [I2_eq_one_sub hdf ha'.le, I2_eq_one_sub hdf hb'.le]
  have := div_lt_div_of_pos_left hdf (by linarith) hab
  linarith

theorem I2_eq_zero_iff {Q df : ℝ} (hdf : 0 < df) (hQ : 0 ≤ Q) : I2 Q df = 0 ↔ Q ≤ df := by
  unfold I2; split_ifs with h
  · simp [h, hdf.le]
  · have hQ' : 0 < Q := lt_of_le_of_ne hQ (Ne.symm h)
    rw [max_eq_left_iff, div_le_iff₀ hQ', zero_mul, sub_nonpos]

theorem H2_eq_one_iff {Q df : ℝ} (hdf : 0 < df) : H2 Q df = 1 ↔ Q ≤ df := by
  unfold H2; rw [max_eq_left_iff, div_le_one hdf]

theorem I2_pos_iff {Q df : ℝ} (hdf : 0 < df) (hQ : 0 ≤ Q) : 0 < I2 Q df ↔ df < Q := by
  rw [lt_iff_le_and_ne, Ne, eq_comm, I2_eq_zero_iff hdf hQ]
  simp [I2_nonneg]

/-- I^2 = 0 iff Q <= k - 1 iff tau^2_DL = 0. -/
theorem I2_zero_iff_tauDL_zero {Q df c : ℝ} (hdf : 0 < df) (hc : 0 < c) (hQ : 0 ≤ Q) :
    I2 Q df = 0 ↔ tauDL Q df c = 0 := by
  rw [I2_eq_zero_iff hdf hQ, tauDL_eq_zero_iff hc]

/-- I^2 = c tau^2_DL / Q above the threshold. -/
theorem I2_eq_c_tauDL {Q df c : ℝ} (hdf : 0 < df) (hc : 0 < c) (h : df ≤ Q) :
    I2 Q df = c * tauDL Q df c / Q := by
  rw [I2_of_ge hdf h, tauDL_of_ge hc h]
  field_simp

theorem I2_tendsto_one {df : ℝ} (hdf : 0 < df) : Tendsto (fun Q => I2 Q df) atTop (𝓝 1) := by
  have h : Tendsto (fun Q : ℝ => 1 - df / Q) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop df] with Q hQ
  exact (I2_eq_one_sub hdf hQ).symm

theorem H2raw_mul (Q : ℝ) {df : ℝ} (hdf : df ≠ 0) : df * H2raw Q df = Q := by
  unfold H2raw; field_simp

theorem I2_eq_one_sub_inv_H2 {Q df : ℝ} (hdf : 0 < df) (h : df ≤ Q) :
    I2 Q df = 1 - 1 / H2raw Q df := by
  rw [I2_eq_one_sub hdf h]; unfold H2raw; rw [one_div_div]

/-- Data-level I^2. -/
def I2data (s : Finset ι) (y v : ι → ℝ) : ℝ := I2 (cochranQ s y v) ((s.card : ℝ) - 1)

theorem I2data_zero_iff_tauDLdata_zero [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}
    (h2 : 1 < s.card) (hv : ∀ i ∈ s, 0 < v i) (y : ι → ℝ) :
    I2data s y v = 0 ↔ tauDLdata s y v = 0 := by
  have hk : (1 : ℝ) < s.card := by exact_mod_cast h2
  exact I2_zero_iff_tauDL_zero (by linarith) (cConst_pos_of_card (ivw_pos_on hv) h2)
    (cochranQ_nonneg hv y)

theorem I2data_lt_one {s : Finset ι} {v : ι → ℝ} (h2 : 1 < s.card) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) : I2data s y v < 1 := by
  have hk : (1 : ℝ) < s.card := by exact_mod_cast h2
  exact I2_lt_one (by linarith) (cochranQ_nonneg hv y)

/-! ## Section 7: random-effects variance, weight equalisation, HKSJ and prediction intervals -/

theorem varFE_ge_of_le {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) {a : ℝ} (ha : 0 < a)
    (h : ∀ i ∈ s, a ≤ v i) : a / s.card ≤ varFE s v := by
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hpos : 0 < ∑ i ∈ s, 1 / v i :=
    Finset.sum_pos (fun i hi => one_div_pos.2 (lt_of_lt_of_le ha (h i hi))) hs
  have hsum : ∑ i ∈ s, 1 / v i ≤ s.card / a := by
    calc ∑ i ∈ s, 1 / v i ≤ ∑ _i ∈ s, 1 / a :=
          Finset.sum_le_sum fun i hi => one_div_le_one_div_of_le ha (h i hi)
      _ = s.card / a := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  unfold varFE
  calc a / s.card = 1 / (s.card / a) := by field_simp
    _ ≤ 1 / ∑ i ∈ s, 1 / v i := one_div_le_one_div_of_le hpos hsum

theorem varFE_le_of_le {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    {b : ℝ} (h : ∀ i ∈ s, v i ≤ b) : varFE s v ≤ b / s.card := by
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  obtain ⟨i0, hi0⟩ := hs
  have hb : 0 < b := lt_of_lt_of_le (hv i0 hi0) (h i0 hi0)
  have hsum : (s.card : ℝ) / b ≤ ∑ i ∈ s, 1 / v i := by
    calc (s.card : ℝ) / b = ∑ _i ∈ s, 1 / b := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ s, 1 / v i := Finset.sum_le_sum fun i hi => one_div_le_one_div_of_le (hv i hi) (h i hi)
  unfold varFE
  calc 1 / ∑ i ∈ s, 1 / v i ≤ 1 / (s.card / b) := one_div_le_one_div_of_le (by positivity) hsum
    _ = b / s.card := by rw [one_div_div]

theorem varRE_pos {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) {τ : ℝ}
    (hτ : 0 ≤ τ) : 0 < varRE s v τ := one_div_pos.2 (sumW_pos hs (wRE_pos_on hv hτ))

/-- (min_i v_i + tau^2) / k <= Var_RE <= (max_i v_i + tau^2) / k. -/
theorem varRE_bounds {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) {τ : ℝ}
    (hτ : 0 ≤ τ) {a b : ℝ} (ha : 0 < a) (hlo : ∀ i ∈ s, a ≤ v i) (hhi : ∀ i ∈ s, v i ≤ b) :
    (a + τ) / s.card ≤ varRE s v τ ∧ varRE s v τ ≤ (b + τ) / s.card := by
  rw [varRE_eq_varFE_shift]
  exact ⟨varFE_ge_of_le hs (by linarith) fun i hi => by linarith [hlo i hi],
    varFE_le_of_le hs (fun i hi => by linarith [hv i hi]) fun i hi => by linarith [hhi i hi]⟩

theorem sum_wRE_le {s : Finset ι} {v : ι → ℝ} (hv : ∀ i ∈ s, 0 < v i) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ i ∈ s, wRE v τ i ≤ ∑ i ∈ s, 1 / v i := by
  exact Finset.sum_le_sum fun i hi => by
    have := wRE_anti (v := v) (hv i hi) le_rfl hτ
    rw [wRE_zero] at this
    exact this

theorem varRE_ge_varFE {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    {τ : ℝ} (hτ : 0 ≤ τ) : varFE s v ≤ varRE s v τ :=
  one_div_le_one_div_of_le (sumW_pos hs (wRE_pos_on hv hτ)) (sum_wRE_le hv hτ)

theorem varRE_strictMonoOn {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) :
    StrictMonoOn (varRE s v) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  have hb' : (0 : ℝ) ≤ b := hb
  exact one_div_lt_one_div_of_lt (sumW_pos hs (wRE_pos_on hv hb'))
    (Finset.sum_lt_sum_of_nonempty hs fun i hi => wRE_strictAnti (hv i hi) ha' hab)

theorem varRE_gt_varFE {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    {τ : ℝ} (hτ : 0 < τ) : varFE s v < varRE s v τ := by
  rw [← varRE_zero]
  exact varRE_strictMonoOn hs hv (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hτ.le) hτ

/-- Superadditivity of the harmonic mean: Var_RE(tau^2) >= Var_FE + tau^2 / k (equality for equal
variances). In particular the naive bound Var_RE <= Var_FE + tau^2 / k is false in general. -/
theorem varRE_ge_add {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    {τ : ℝ} (hτ : 0 ≤ τ) : varFE s v + τ / s.card ≤ varRE s v τ := by
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hA := sum_ivw_pos hs hv
  obtain ⟨A, hAdef⟩ : ∃ A, A = ∑ i ∈ s, 1 / v i := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = A / s.card := ⟨_, rfl⟩
  rw [← hAdef] at hA
  have hx0pos : 0 < x0 := by rw [hx0]; positivity
  have hp : 0 < 1 + τ * x0 := by positivity
  have hpt : ∀ i ∈ s, wRE v τ i ≤ x0 / (1 + τ * x0) + (1 / v i - x0) / (1 + τ * x0) ^ 2 := by
    intro i hi
    have hvi := hv i hi
    have h3 : 0 < 1 + τ * (1 / v i) := by positivity
    have h4 : 0 < v i + τ := by linarith
    have key : x0 / (1 + τ * x0) + (1 / v i - x0) / (1 + τ * x0) ^ 2 - wRE v τ i =
        τ * (1 / v i - x0) ^ 2 / ((1 + τ * x0) ^ 2 * (1 + τ * (1 / v i))) := by
      unfold wRE; field_simp; ring
    have : 0 ≤ τ * (1 / v i - x0) ^ 2 / ((1 + τ * x0) ^ 2 * (1 + τ * (1 / v i))) := by
      positivity
    linarith
  have hsum : ∑ i ∈ s, wRE v τ i ≤ s.card * (x0 / (1 + τ * x0)) := by
    calc ∑ i ∈ s, wRE v τ i ≤ ∑ i ∈ s, (x0 / (1 + τ * x0) + (1 / v i - x0) / (1 + τ * x0) ^ 2) :=
          Finset.sum_le_sum hpt
      _ = s.card * (x0 / (1 + τ * x0)) + (A - s.card * x0) / (1 + τ * x0) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
            Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hAdef]
      _ = s.card * (x0 / (1 + τ * x0)) := by
          rw [show A - s.card * x0 = 0 by rw [hx0]; field_simp; ring]; simp
  have hW := sumW_pos hs (wRE_pos_on hv hτ)
  calc varFE s v + τ / s.card = 1 / (s.card * (x0 / (1 + τ * x0))) := by
        unfold varFE; rw [← hAdef, hx0]; field_simp
    _ ≤ varRE s v τ := one_div_le_one_div_of_le hW hsum

/-- Companion upper bound Var_RE(tau^2) <= Var_FE + tau^2. -/
theorem varRE_le_add {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    {τ : ℝ} (hτ : 0 ≤ τ) : varRE s v τ ≤ varFE s v + τ := by
  have hA := sum_ivw_pos hs hv
  have hp : 0 < 1 + τ * ∑ j ∈ s, 1 / v j := by positivity
  have hpt : ∀ i ∈ s, (1 / v i) / (1 + τ * ∑ j ∈ s, 1 / v j) ≤ wRE v τ i := by
    intro i hi
    have hvi := hv i hi
    have hle : 1 / v i ≤ ∑ j ∈ s, 1 / v j :=
      Finset.single_le_sum (f := fun j => 1 / v j) (fun j hj => (one_div_pos.2 (hv j hj)).le) hi
    have h3 : 0 < 1 + τ * (1 / v i) := by positivity
    rw [show wRE v τ i = (1 / v i) / (1 + τ * (1 / v i)) by
      unfold wRE; have : 0 < v i + τ := by linarith
      field_simp]
    exact div_le_div_of_nonneg_left (by positivity) h3 (by nlinarith)
  have hsum : (∑ j ∈ s, 1 / v j) / (1 + τ * ∑ j ∈ s, 1 / v j) ≤ ∑ i ∈ s, wRE v τ i := by
    rw [Finset.sum_div]; exact Finset.sum_le_sum hpt
  calc varRE s v τ ≤ 1 / ((∑ j ∈ s, 1 / v j) / (1 + τ * ∑ j ∈ s, 1 / v j)) :=
        one_div_le_one_div_of_le (by positivity) hsum
    _ = varFE s v + τ := by unfold varFE; field_simp

/-- Equal variances: Var_RE = (sigma + tau^2) / k, attaining the superadditivity bound. -/
theorem varRE_equal {s : Finset ι} (hs : s.Nonempty) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 ≤ τ) :
    varRE s (fun _ => σ) τ = (σ + τ) / s.card := by
  rw [varRE_eq_varFE_shift]
  exact varFE_equal hs (by linarith)

/-- Random-effects weight ratio (v_j + tau^2) / (v_i + tau^2). -/
theorem wRE_ratio {v : ι → ℝ} {i j : ι} (hvi : 0 < v i) (hvj : 0 < v j) {τ : ℝ} (hτ : 0 ≤ τ) :
    wRE v τ i / wRE v τ j = (v j + τ) / (v i + τ) := by
  unfold wRE
  have : 0 < v i + τ := by linarith
  have : 0 < v j + τ := by linarith
  field_simp

theorem wRE_ratio_gt_one {v : ι → ℝ} {i j : ι} (hvi : 0 < v i) (hvj : 0 < v j) (hlt : v i < v j)
    {τ : ℝ} (hτ : 0 ≤ τ) : 1 < wRE v τ i / wRE v τ j := by
  rw [wRE_ratio hvi hvj hτ, one_lt_div (by linarith)]
  linarith

/-- Weight equalisation: the ratio strictly decreases in tau^2. -/
theorem wRE_ratio_strictAntiOn {v : ι → ℝ} {i j : ι} (hvi : 0 < v i) (hvj : 0 < v j)
    (hlt : v i < v j) : StrictAntiOn (fun τ => wRE v τ i / wRE v τ j) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  have hb' : (0 : ℝ) ≤ b := hb
  simp only
  rw [wRE_ratio hvi hvj ha', wRE_ratio hvi hvj hb', div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem wRE_ratio_lt_FE {v : ι → ℝ} {i j : ι} (hvi : 0 < v i) (hvj : 0 < v j) (hlt : v i < v j)
    {τ : ℝ} (hτ : 0 < τ) : wRE v τ i / wRE v τ j < v j / v i := by
  have h := wRE_ratio_strictAntiOn hvi hvj hlt (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hτ.le) hτ
  simp only at h
  rwa [wRE_ratio hvi hvj le_rfl, add_zero, add_zero] at h

theorem wRE_ratio_tendsto {v : ι → ℝ} {i j : ι} (hvi : 0 < v i) (hvj : 0 < v j) :
    Tendsto (fun τ => wRE v τ i / wRE v τ j) atTop (𝓝 1) := by
  have h1 : Tendsto (fun τ : ℝ => v i + τ) atTop atTop :=
    tendsto_atTop_mono (fun τ => by show τ ≤ v i + τ; linarith) tendsto_id
  have h2 : Tendsto (fun τ : ℝ => 1 + (v j - v i) / (v i + τ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1)
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with τ hτ
  rw [wRE_ratio hvi hvj hτ]
  have : 0 < v i + τ := by linarith
  field_simp
  ring

/-- Relative random-effects weights. -/
def pRE (s : Finset ι) (v : ι → ℝ) (τ : ℝ) (i : ι) : ℝ := wRE v τ i / ∑ j ∈ s, wRE v τ j

theorem pRE_sum {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) {τ : ℝ}
    (hτ : 0 ≤ τ) : ∑ i ∈ s, pRE s v τ i = 1 := by
  unfold pRE; rw [← Finset.sum_div, div_self (sumW_ne hs (wRE_pos_on hv hτ))]

/-- As tau^2 grows every relative weight tends to 1 / k (complete weight equalisation). -/
theorem pRE_tendsto {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) {i : ι}
    (hi : i ∈ s) : Tendsto (fun τ => pRE s v τ i) atTop (𝓝 (1 / s.card)) := by
  have hk : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hsum : Tendsto (fun τ => ∑ j ∈ s, wRE v τ j / wRE v τ i) atTop (𝓝 (∑ _j ∈ s, (1 : ℝ))) :=
    tendsto_finsetSum s fun j hj => wRE_ratio_tendsto (hv j hj) (hv i hi)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  refine (tendsto_const_nhds.div hsum hk).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with τ hτ
  show 1 / (∑ j ∈ s, wRE v τ j / wRE v τ i) = pRE s v τ i
  unfold pRE
  rw [← Finset.sum_div, one_div_div]

/-- HKSJ scale factor q = Q(tau^2) / (k - 1). -/
def qHKSJ (s : Finset ι) (y v : ι → ℝ) (τ : ℝ) : ℝ := qProfile s y v τ / ((s.card : ℝ) - 1)

/-- HKSJ variance q Var_RE. -/
def varHKSJ (s : Finset ι) (y v : ι → ℝ) (τ : ℝ) : ℝ := qHKSJ s y v τ * varRE s v τ

/-- Truncated (modified) HKSJ variance max(1, q) Var_RE. -/
def varHKSJtrunc (s : Finset ι) (y v : ι → ℝ) (τ : ℝ) : ℝ := max 1 (qHKSJ s y v τ) * varRE s v τ

theorem qHKSJ_nonneg {s : Finset ι} {v : ι → ℝ} (h2 : 1 < s.card) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ qHKSJ s y v τ := by
  have hk : (1 : ℝ) < s.card := by exact_mod_cast h2
  exact div_nonneg (qProfile_nonneg hv y hτ) (by linarith)

theorem qHKSJ_mul {s : Finset ι} {v : ι → ℝ} (h2 : 1 < s.card) (y : ι → ℝ) (τ : ℝ) :
    qHKSJ s y v τ * ((s.card : ℝ) - 1) = qProfile s y v τ := by
  have hk : (1 : ℝ) < s.card := by exact_mod_cast h2
  unfold qHKSJ; field_simp

theorem qHKSJ_zero (s : Finset ι) (y v : ι → ℝ) :
    qHKSJ s y v 0 = H2raw (cochranQ s y v) ((s.card : ℝ) - 1) := by
  unfold qHKSJ H2raw; rw [qProfile_zero]

theorem varHKSJ_nonneg {s : Finset ι} {v : ι → ℝ} (h2 : 1 < s.card) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ varHKSJ s y v τ := by
  have hs : s.Nonempty := Finset.card_pos.1 (by omega)
  exact mul_nonneg (qHKSJ_nonneg h2 hv y hτ) (varRE_pos hs hv hτ).le

/-- Closed form of the HKSJ variance. -/
theorem varHKSJ_eq (s : Finset ι) (y v : ι → ℝ) (τ : ℝ) :
    varHKSJ s y v τ = (∑ i ∈ s, wRE v τ i * (y i - thetaRE s y v τ) ^ 2) /
      (((s.card : ℝ) - 1) * ∑ i ∈ s, wRE v τ i) := by
  unfold varHKSJ qHKSJ varRE qProfile cochranQw thetaRE
  rw [div_mul_div_comm, mul_one]

theorem varHKSJtrunc_ge_varRE {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty)
    (hv : ∀ i ∈ s, 0 < v i) (y : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    varRE s v τ ≤ varHKSJtrunc s y v τ := by
  unfold varHKSJtrunc
  have := varRE_pos hs hv hτ
  nlinarith [le_max_left 1 (qHKSJ s y v τ)]

theorem varHKSJtrunc_ge_varHKSJ {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty)
    (hv : ∀ i ∈ s, 0 < v i) (y : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    varHKSJ s y v τ ≤ varHKSJtrunc s y v τ := by
  unfold varHKSJtrunc varHKSJ
  have := varRE_pos hs hv hτ
  nlinarith [le_max_right 1 (qHKSJ s y v τ)]

/-- HKSJ and the plain random-effects variance agree exactly at a Paule-Mandel fixed point. -/
theorem varHKSJ_eq_varRE_iff {s : Finset ι} {v : ι → ℝ} (h2 : 1 < s.card) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    varHKSJ s y v τ = varRE s v τ ↔ qProfile s y v τ = (s.card : ℝ) - 1 := by
  have hs : s.Nonempty := Finset.card_pos.1 (by omega)
  have hk : (1 : ℝ) < s.card := by exact_mod_cast h2
  have hR := varRE_pos hs hv hτ
  unfold varHKSJ qHKSJ
  constructor
  · intro h
    have h1 : qProfile s y v τ / ((s.card : ℝ) - 1) = 1 := by
      have := mul_right_cancel₀ hR.ne' (h.trans (one_mul _).symm)
      exact this
    rw [div_eq_one_iff_eq (by linarith)] at h1
    exact h1
  · intro h; rw [h, div_self (by linarith), one_mul]

theorem qHKSJ_antitoneOn {s : Finset ι} {v : ι → ℝ} (h2 : 1 < s.card) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) : AntitoneOn (qHKSJ s y v) (Set.Ici 0) := by
  have hs : s.Nonempty := Finset.card_pos.1 (by omega)
  have hk : (1 : ℝ) < s.card := by exact_mod_cast h2
  intro a ha b hb hab
  exact div_le_div_of_nonneg_right (qProfile_antitoneOn hs hv y ha hb hab) (by linarith)

theorem varHKSJ_add_const {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    (y : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) :
    varHKSJ s (fun i => y i + c) v τ = varHKSJ s y v τ := by
  unfold varHKSJ qHKSJ; rw [qProfile_add_const hs hv y hτ c]

/-- Prediction-interval variance Var_RE + tau^2. -/
def varPred (s : Finset ι) (v : ι → ℝ) (τ : ℝ) : ℝ := varRE s v τ + τ

theorem varPred_gt_varRE (s : Finset ι) (v : ι → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    varRE s v τ < varPred s v τ := by unfold varPred; linarith

theorem varPred_gt_tau {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i)
    {τ : ℝ} (hτ : 0 ≤ τ) : τ < varPred s v τ := by
  unfold varPred; linarith [varRE_pos hs hv hτ]

theorem varPred_zero (s : Finset ι) (v : ι → ℝ) : varPred s v 0 = varFE s v := by
  unfold varPred; rw [varRE_zero, add_zero]

theorem varPred_ge {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) {τ : ℝ}
    (hτ : 0 ≤ τ) : varFE s v + τ * (1 + 1 / s.card) ≤ varPred s v τ := by
  unfold varPred
  have := varRE_ge_add hs hv hτ
  have e : τ * (1 + 1 / (s.card : ℝ)) = τ / s.card + τ := by ring
  linarith

theorem varPred_le {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) {τ : ℝ}
    (hτ : 0 ≤ τ) : varPred s v τ ≤ varFE s v + 2 * τ := by
  unfold varPred; linarith [varRE_le_add hs hv hτ]

theorem varPred_strictMonoOn {s : Finset ι} {v : ι → ℝ} (hs : s.Nonempty) (hv : ∀ i ∈ s, 0 < v i) :
    StrictMonoOn (varPred s v) (Set.Ici 0) := by
  intro a ha b hb hab
  unfold varPred
  linarith [varRE_strictMonoOn hs hv ha hb hab]

/-! ## Section 8: binary outcomes: Mantel-Haenszel and Peto -/

/-- Mantel-Haenszel pooled odds ratio for strata (a, b; c, d) with totals n. -/
def orMH (s : Finset ι) (a b c d n : ι → ℝ) : ℝ :=
  (∑ i ∈ s, a i * d i / n i) / ∑ i ∈ s, b i * c i / n i

/-- Crude odds ratio of the collapsed table. -/
def orCrude (s : Finset ι) (a b c d : ι → ℝ) : ℝ :=
  (∑ i ∈ s, a i) * (∑ i ∈ s, d i) / ((∑ i ∈ s, b i) * ∑ i ∈ s, c i)

theorem orMH_pos {s : Finset ι} {a b c d n : ι → ℝ} (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i)
    (hb : ∀ i ∈ s, 0 < b i) (hc : ∀ i ∈ s, 0 < c i) (hd : ∀ i ∈ s, 0 < d i)
    (hn : ∀ i ∈ s, 0 < n i) : 0 < orMH s a b c d n := by
  unfold orMH
  exact div_pos (Finset.sum_pos (fun i hi => by have := ha i hi; have := hd i hi; have := hn i hi
                                                positivity) hs)
    (Finset.sum_pos (fun i hi => by have := hb i hi; have := hc i hi; have := hn i hi
                                    positivity) hs)

/-- Swapping treatment and control inverts the Mantel-Haenszel odds ratio. -/
theorem orMH_swap_rows (s : Finset ι) (a b c d n : ι → ℝ) :
    orMH s c d a b n = 1 / orMH s a b c d n := by
  unfold orMH
  rw [one_div_div]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-- Swapping event and non-event columns also inverts it. -/
theorem orMH_swap_cols (s : Finset ι) (a b c d n : ι → ℝ) :
    orMH s b a d c n = 1 / orMH s a b c d n := by
  unfold orMH
  rw [one_div_div]

/-- Under a common odds ratio psi in every stratum, Mantel-Haenszel returns psi exactly. -/
theorem orMH_common {s : Finset ι} {a b c d n : ι → ℝ} {ψ : ℝ}
    (h : ∀ i ∈ s, a i * d i = ψ * (b i * c i)) (hden : ∑ i ∈ s, b i * c i / n i ≠ 0) :
    orMH s a b c d n = ψ := by
  unfold orMH
  rw [show (∑ i ∈ s, a i * d i / n i) = ψ * ∑ i ∈ s, b i * c i / n i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => by rw [h i hi]; ring]
  field_simp

/-- MH is a weighted mean of the stratum odds ratios with weights b c / n. -/
theorem orMH_wmean {s : Finset ι} {a b c d n : ι → ℝ} (hb : ∀ i ∈ s, 0 < b i)
    (hc : ∀ i ∈ s, 0 < c i) :
    orMH s a b c d n = wmean s (fun i => b i * c i / n i) (fun i => a i * d i / (b i * c i)) := by
  unfold orMH wmean
  congr 1
  exact Finset.sum_congr rfl fun i hi => by
    have := (hb i hi).ne'; have := (hc i hi).ne'
    field_simp

theorem orMH_mem_range {s : Finset ι} {a b c d n : ι → ℝ} (hs : s.Nonempty)
    (hb : ∀ i ∈ s, 0 < b i) (hc : ∀ i ∈ s, 0 < c i) (hn : ∀ i ∈ s, 0 < n i) :
    s.inf' hs (fun i => a i * d i / (b i * c i)) ≤ orMH s a b c d n ∧
      orMH s a b c d n ≤ s.sup' hs (fun i => a i * d i / (b i * c i)) := by
  rw [orMH_wmean hb hc]
  exact wmean_mem_range hs (fun i hi => by
    have := hb i hi; have := hc i hi; have := hn i hi; positivity) _

theorem orMH_single (a b c d n : ι → ℝ) (i : ι) (hn : n i ≠ 0) :
    orMH {i} a b c d n = a i * d i / (b i * c i) := by
  unfold orMH; simp only [Finset.sum_singleton]; field_simp

theorem orMH_gt_one_iff {s : Finset ι} {a b c d n : ι → ℝ} (hs : s.Nonempty)
    (hb : ∀ i ∈ s, 0 < b i) (hc : ∀ i ∈ s, 0 < c i) (hn : ∀ i ∈ s, 0 < n i) :
    1 < orMH s a b c d n ↔ ∑ i ∈ s, b i * c i / n i < ∑ i ∈ s, a i * d i / n i := by
  unfold orMH
  exact one_lt_div (Finset.sum_pos (fun i hi => by
    have := hb i hi; have := hc i hi; have := hn i hi; positivity) hs)

/-- Peto observed minus expected count for a 2 x 2 table. -/
def petoOE (a b c d : ℝ) : ℝ := a - (a + b) * (a + c) / (a + b + c + d)

/-- Peto hypergeometric variance. -/
def petoV (a b c d : ℝ) : ℝ :=
  (a + b) * (c + d) * (a + c) * (b + d) / ((a + b + c + d) ^ 2 * (a + b + c + d - 1))

/-- Peto one-step log odds ratio. -/
def thetaPeto (s : Finset ι) (OE V : ι → ℝ) : ℝ := (∑ i ∈ s, OE i) / ∑ i ∈ s, V i

/-- Peto variance. -/
def varPeto (s : Finset ι) (V : ι → ℝ) : ℝ := 1 / ∑ i ∈ s, V i

theorem petoOE_eq {a b c d : ℝ} (hN : a + b + c + d ≠ 0) :
    petoOE a b c d = (a * d - b * c) / (a + b + c + d) := by
  unfold petoOE; field_simp; ring

theorem petoOE_swap_rows {a b c d : ℝ} (hN : a + b + c + d ≠ 0) :
    petoOE c d a b = -petoOE a b c d := by
  have hN' : c + d + a + b ≠ 0 := by rw [show c + d + a + b = a + b + c + d by ring]; exact hN
  rw [petoOE_eq hN, petoOE_eq hN', show c + d + a + b = a + b + c + d by ring]
  ring

theorem petoOE_pos_iff {a b c d : ℝ} (hN : 0 < a + b + c + d) :
    0 < petoOE a b c d ↔ b * c < a * d := by
  rw [petoOE_eq hN.ne', div_pos_iff_of_pos_right hN, sub_pos]

theorem petoV_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hN : 1 < a + b + c + d) : 0 < petoV a b c d := by
  unfold petoV
  have : 0 < a + b + c + d - 1 := by linarith
  positivity

theorem petoV_swap_rows (a b c d : ℝ) : petoV c d a b = petoV a b c d := by
  unfold petoV; ring

theorem thetaPeto_mul {s : Finset ι} {V : ι → ℝ} (OE : ι → ℝ) (hV : ∑ i ∈ s, V i ≠ 0) :
    thetaPeto s OE V * ∑ i ∈ s, V i = ∑ i ∈ s, OE i := by
  unfold thetaPeto; field_simp

theorem thetaPeto_pos_iff {s : Finset ι} {V : ι → ℝ} (OE : ι → ℝ) (hs : s.Nonempty)
    (hV : ∀ i ∈ s, 0 < V i) : 0 < thetaPeto s OE V ↔ 0 < ∑ i ∈ s, OE i := by
  unfold thetaPeto; exact div_pos_iff_of_pos_right (sumW_pos hs hV)

theorem thetaPeto_neg_iff {s : Finset ι} {V : ι → ℝ} (OE : ι → ℝ) (hs : s.Nonempty)
    (hV : ∀ i ∈ s, 0 < V i) : thetaPeto s OE V < 0 ↔ ∑ i ∈ s, OE i < 0 := by
  unfold thetaPeto; rw [div_lt_iff₀ (sumW_pos hs hV), zero_mul]

theorem thetaPeto_eq_zero_iff {s : Finset ι} {V : ι → ℝ} (OE : ι → ℝ) (hs : s.Nonempty)
    (hV : ∀ i ∈ s, 0 < V i) : thetaPeto s OE V = 0 ↔ ∑ i ∈ s, OE i = 0 := by
  unfold thetaPeto; rw [div_eq_zero_iff]; simp [(sumW_pos hs hV).ne']

/-- Peto pooling is inverse-variance pooling of the stratum estimates (O - E) / V. -/
theorem thetaPeto_wmean {s : Finset ι} {V : ι → ℝ} (OE : ι → ℝ) (hV : ∀ i ∈ s, 0 < V i) :
    thetaPeto s OE V = wmean s V (fun i => OE i / V i) := by
  unfold thetaPeto wmean
  congr 1
  exact Finset.sum_congr rfl fun i hi => by have := (hV i hi).ne'; field_simp

theorem thetaPeto_neg (s : Finset ι) (OE V : ι → ℝ) :
    thetaPeto s (fun i => -OE i) V = -thetaPeto s OE V := by
  unfold thetaPeto; rw [Finset.sum_neg_distrib, neg_div]

theorem thetaPeto_union [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t) (OE V : ι → ℝ) :
    thetaPeto (s ∪ t) OE V = ((∑ i ∈ s, OE i) + ∑ i ∈ t, OE i) / ((∑ i ∈ s, V i) + ∑ i ∈ t, V i) := by
  unfold thetaPeto; rw [Finset.sum_union hst, Finset.sum_union hst]

theorem varPeto_pos {s : Finset ι} {V : ι → ℝ} (hs : s.Nonempty) (hV : ∀ i ∈ s, 0 < V i) :
    0 < varPeto s V := one_div_pos.2 (sumW_pos hs hV)

theorem varPeto_mul {s : Finset ι} {V : ι → ℝ} (hV : ∑ i ∈ s, V i ≠ 0) :
    varPeto s V * ∑ i ∈ s, V i = 1 := by
  unfold varPeto; field_simp

/-- If every stratum favours treatment (a d > b c) the Peto estimate is positive. -/
theorem thetaPeto_tables_pos {s : Finset ι} (hs : s.Nonempty) {a b c d : ι → ℝ}
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) (hc : ∀ i ∈ s, 0 < c i)
    (hd : ∀ i ∈ s, 0 < d i) (hN : ∀ i ∈ s, 1 < a i + b i + c i + d i)
    (hfav : ∀ i ∈ s, b i * c i < a i * d i) :
    0 < thetaPeto s (fun i => petoOE (a i) (b i) (c i) (d i))
      (fun i => petoV (a i) (b i) (c i) (d i)) := by
  rw [thetaPeto_pos_iff _ hs fun i hi => petoV_pos (ha i hi) (hb i hi) (hc i hi) (hd i hi) (hN i hi)]
  exact Finset.sum_pos (fun i hi => (petoOE_pos_iff (by linarith [hN i hi])).2 (hfav i hi)) hs

/-! ## Section 9: combining z-scores: Stouffer and Rosenthal's fail-safe N -/

/-- Weighted Stouffer statistic. -/
def stouffer (s : Finset ι) (ω Z : ι → ℝ) : ℝ := (∑ i ∈ s, ω i * Z i) / √(∑ i ∈ s, ω i ^ 2)

/-- Rosenthal's fail-safe N for total z-sum S, critical value z and k studies. -/
def failSafeN (S z k : ℝ) : ℝ := S ^ 2 / z ^ 2 - k

theorem stouffer_scale (s : Finset ι) (ω Z : ι → ℝ) {lam : ℝ} (hl : 0 < lam) :
    stouffer s (fun i => lam * ω i) Z = stouffer s ω Z := by
  unfold stouffer
  rw [show (∑ i ∈ s, (lam * ω i) ^ 2) = lam ^ 2 * ∑ i ∈ s, ω i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl.le,
    show (∑ i ∈ s, lam * ω i * Z i) = lam * ∑ i ∈ s, ω i * Z i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
    mul_div_mul_left _ _ hl.ne']

theorem stouffer_neg (s : Finset ι) (ω Z : ι → ℝ) :
    stouffer s ω (fun i => -Z i) = -stouffer s ω Z := by
  unfold stouffer
  rw [show (∑ i ∈ s, ω i * -Z i) = -∑ i ∈ s, ω i * Z i by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring, neg_div]

/-- Cauchy-Schwarz bound |Z_S| <= sqrt(sum Z_i^2). -/
theorem stouffer_abs_le {s : Finset ι} {ω : ι → ℝ} (hω : 0 < ∑ i ∈ s, ω i ^ 2) (Z : ι → ℝ) :
    |stouffer s ω Z| ≤ √(∑ i ∈ s, Z i ^ 2) := by
  unfold stouffer
  have hsq := Real.sqrt_pos.2 hω
  have hCS : (∑ i ∈ s, ω i * Z i) ^ 2 ≤ (∑ i ∈ s, ω i ^ 2) * ∑ i ∈ s, Z i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s ω Z
  have h1 : |∑ i ∈ s, ω i * Z i| ≤ √(∑ i ∈ s, ω i ^ 2) * √(∑ i ∈ s, Z i ^ 2) := by
    rw [← Real.sqrt_mul hω.le]; exact Real.abs_le_sqrt hCS
  rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
  linarith

/-- The bound is attained when the weights are proportional to the z-scores. -/
theorem stouffer_self {s : Finset ι} (ω : ι → ℝ) :
    stouffer s ω ω = √(∑ i ∈ s, ω i ^ 2) := by
  unfold stouffer
  rw [show (∑ i ∈ s, ω i * ω i) = ∑ i ∈ s, ω i ^ 2 from
    Finset.sum_congr rfl fun i _ => by ring, Real.div_sqrt]

theorem stouffer_equal (s : Finset ι) (Z : ι → ℝ) :
    stouffer s (fun _ => 1) Z = (∑ i ∈ s, Z i) / √(s.card : ℝ) := by
  unfold stouffer; simp

theorem failSafe_total (S k : ℝ) {z : ℝ} : k + failSafeN S z k = S ^ 2 / z ^ 2 := by
  unfold failSafeN; ring

/-- Adding N_fs null studies brings the unweighted Stouffer statistic exactly to z_alpha. -/
theorem failSafe_stouffer {S z : ℝ} (hS : 0 < S) (hz : 0 < z) (k : ℝ) :
    S / √(k + failSafeN S z k) = z := by
  rw [failSafe_total, show S ^ 2 / z ^ 2 = (S / z) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  field_simp

theorem failSafe_nonneg_iff {S z k : ℝ} (hS : 0 < S) (hz : 0 < z) (hk : 0 < k) :
    0 ≤ failSafeN S z k ↔ z ≤ S / √k := by
  unfold failSafeN
  have hsk := Real.sqrt_pos.2 hk
  rw [le_div_iff₀ hsk, sub_nonneg, le_div_iff₀ (by positivity)]
  constructor
  · intro h
    have h2 : (z * √k) ^ 2 ≤ S ^ 2 := by rw [mul_pow, Real.sq_sqrt hk.le]; linarith
    nlinarith [h2, mul_pos hz hsk, hS]
  · intro h
    have h2 : (z * √k) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, Real.sq_sqrt hk.le] at h2
    linarith

theorem failSafe_mono {S1 S2 : ℝ} (z k : ℝ) (h0 : 0 ≤ S1) (h : S1 ≤ S2) :
    failSafeN S1 z k ≤ failSafeN S2 z k := by
  unfold failSafeN
  have : S1 ^ 2 ≤ S2 ^ 2 := pow_le_pow_left₀ h0 h 2
  have := div_le_div_of_nonneg_right this (sq_nonneg z)
  linarith

/-! ## Section 10: network meta-analysis: Bucher indirect comparisons and inconsistency -/

/-- Relative effect of Y versus X from treatment-level means. -/
def dRel {τ : Type*} (μ : τ → ℝ) (X Y : τ) : ℝ := μ Y - μ X

theorem dRel_consistency {τ : Type*} (μ : τ → ℝ) (A B C : τ) :
    dRel μ B C = dRel μ A C - dRel μ A B := by unfold dRel; ring

/-- Bucher indirect estimate. -/
def bucherInd (dAC dAB : ℝ) : ℝ := dAC - dAB

/-- Bucher indirect variance. -/
def bucherVar (vAB vAC : ℝ) : ℝ := vAB + vAC

/-- Combined direct + indirect variance. -/
def netVar (vdir vind : ℝ) : ℝ := 1 / (1 / vdir + 1 / vind)

/-- Combined direct + indirect estimate. -/
def netEst (ddir vdir dind vind : ℝ) : ℝ := (ddir / vdir + dind / vind) / (1 / vdir + 1 / vind)

/-- Node-splitting inconsistency chi-square. -/
def inconsZ2 (ddir vdir dind vind : ℝ) : ℝ := (ddir - dind) ^ 2 / (vdir + vind)

theorem bucherInd_consistent {τ : Type*} (μ : τ → ℝ) (A B C : τ) :
    bucherInd (dRel μ A C) (dRel μ A B) = dRel μ B C := by
  unfold bucherInd; rw [dRel_consistency μ A B C]

theorem bucherVar_gt_max {vAB vAC : ℝ} (h1 : 0 < vAB) (h2 : 0 < vAC) :
    max vAB vAC < bucherVar vAB vAC := by
  unfold bucherVar; exact max_lt (by linarith) (by linarith)

theorem netVar_eq {vdir vind : ℝ} (h1 : 0 < vdir) (h2 : 0 < vind) :
    netVar vdir vind = vdir * vind / (vdir + vind) := by
  unfold netVar; field_simp; ring

theorem netVar_lt_min {vdir vind : ℝ} (h1 : 0 < vdir) (h2 : 0 < vind) :
    netVar vdir vind < min vdir vind := by
  rw [netVar_eq h1 h2]
  refine lt_min ?_ ?_ <;> rw [div_lt_iff₀ (by linarith)] <;> nlinarith

theorem netVar_eq_varFE (vdir vind : ℝ) : netVar vdir vind = varFE Finset.univ ![vdir, vind] := by
  unfold netVar varFE; simp [Fin.sum_univ_two]

theorem netEst_eq_thetaFE (ddir vdir dind vind : ℝ) :
    netEst ddir vdir dind vind = thetaFE Finset.univ ![ddir, dind] ![vdir, vind] := by
  unfold netEst; rw [thetaFE_eq]; simp [Fin.sum_univ_two]

theorem netEst_nodesplit {ddir vdir dind vind : ℝ} (h1 : 0 < vdir) (h2 : 0 < vind) :
    netEst ddir vdir dind vind = ddir - vdir / (vdir + vind) * (ddir - dind) := by
  unfold netEst; field_simp; ring

theorem netEst_between {ddir vdir dind vind : ℝ} (h1 : 0 < vdir) (h2 : 0 < vind) :
    min ddir dind ≤ netEst ddir vdir dind vind ∧ netEst ddir vdir dind vind ≤ max ddir dind := by
  rw [netEst_nodesplit h1 h2]
  have hK0 : 0 < vdir / (vdir + vind) := by positivity
  have hK1 : vdir / (vdir + vind) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  constructor
  · rcases le_total ddir dind with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · rcases le_total ddir dind with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

/-- Cochran's Q for two studies: (y_1 - y_2)^2 / (v_1 + v_2). -/
theorem cochranQ_two {y1 y2 v1 v2 : ℝ} (h1 : 0 < v1) (h2 : 0 < v2) :
    cochranQ Finset.univ ![y1, y2] ![v1, v2] = (y1 - y2) ^ 2 / (v1 + v2) := by
  rw [cochranQ_comp Finset.univ_nonempty (fun i _ => by fin_cases i <;> simp [h1, h2])]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The Bucher inconsistency chi-square equals Cochran's Q of the direct / indirect pool. -/
theorem inconsZ2_eq_cochranQ {ddir vdir dind vind : ℝ} (h1 : 0 < vdir) (h2 : 0 < vind) :
    inconsZ2 ddir vdir dind vind = cochranQ Finset.univ ![ddir, dind] ![vdir, vind] := by
  rw [cochranQ_two h1 h2]; rfl

theorem inconsZ2_bucher (dBC vBC dAC dAB vAB vAC : ℝ) :
    inconsZ2 dBC vBC (bucherInd dAC dAB) (bucherVar vAB vAC) =
      (dBC - dAC + dAB) ^ 2 / (vBC + vAB + vAC) := by
  unfold inconsZ2 bucherInd bucherVar; ring_nf

theorem inconsZ2_nonneg {vdir vind : ℝ} (h1 : 0 < vdir) (h2 : 0 < vind) (ddir dind : ℝ) :
    0 ≤ inconsZ2 ddir vdir dind vind := by unfold inconsZ2; positivity

theorem inconsZ2_eq_zero_iff {vdir vind : ℝ} (h1 : 0 < vdir) (h2 : 0 < vind) (ddir dind : ℝ) :
    inconsZ2 ddir vdir dind vind = 0 ↔ ddir = dind := by
  unfold inconsZ2
  rw [div_eq_zero_iff, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · linarith
  · exact Or.inl

section Moments2
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The weighted Stouffer statistic of uncorrelated unit-variance z-scores has second moment 1. -/
theorem integral_stouffer_sq (μ : Measure Ω) {s : Finset ι} {ω : ι → ℝ}
    (hω : 0 < ∑ i ∈ s, ω i ^ 2) (Z : ι → Ω → ℝ)
    (hint : ∀ i j, Integrable (fun x => Z i x * Z j x) μ)
    (hcov : ∀ i j, i ≠ j → ∫ x, Z i x * Z j x ∂μ = 0)
    (hvar : ∀ i, ∫ x, Z i x * Z i x ∂μ = 1) :
    ∫ x, (stouffer s ω (fun i => Z i x)) ^ 2 ∂μ = 1 := by
  have h1 : ∀ x, (stouffer s ω (fun i => Z i x)) ^ 2 =
      (∑ i ∈ s, ω i * Z i x) * (∑ j ∈ s, ω j * Z j x) / ∑ i ∈ s, ω i ^ 2 := by
    intro x; unfold stouffer; rw [div_pow, Real.sq_sqrt hω.le, sq]
  simp_rw [h1]
  rw [integral_div, integral_sum_mul_sum μ s Z (fun _ => 1) hint hcov hvar]
  rw [show (∑ i ∈ s, ω i * ω i * 1) = ∑ i ∈ s, ω i ^ 2 from
    Finset.sum_congr rfl fun i _ => by ring, div_self hω.ne']

/-- Bucher: the indirect estimate from independent A-B and A-C trials has variance v_AB + v_AC. -/
theorem integral_bucher_sq (μ : Measure Ω) (dAB dAC : ℝ) (e : Fin 2 → Ω → ℝ) (vAB vAC : ℝ)
    (hint : ∀ i j, Integrable (fun x => e i x * e j x) μ)
    (hcov : ∀ i j, i ≠ j → ∫ x, e i x * e j x ∂μ = 0)
    (hvar : ∀ i, ∫ x, e i x * e i x ∂μ = ![vAB, vAC] i) :
    ∫ x, (bucherInd (dAC + e 1 x) (dAB + e 0 x) - bucherInd dAC dAB) ^ 2 ∂μ =
      bucherVar vAB vAC := by
  have h1 : ∀ x, (bucherInd (dAC + e 1 x) (dAB + e 0 x) - bucherInd dAC dAB) ^ 2 =
      (∑ i, ![-1, 1] i * e i x) * (∑ j, ![-1, 1] j * e j x) := by
    intro x; unfold bucherInd; simp [Fin.sum_univ_two]; ring
  simp_rw [h1]
  rw [integral_sum_mul_sum μ Finset.univ e _ hint hcov hvar]
  unfold bucherVar; simp [Fin.sum_univ_two]

/-- Node splitting: the inconsistency estimate has variance v_BC + v_AB + v_AC. -/
theorem integral_incons_sq (μ : Measure Ω) (dBC dAC dAB : ℝ) (e : Fin 3 → Ω → ℝ)
    (vBC vAC vAB : ℝ) (hint : ∀ i j, Integrable (fun x => e i x * e j x) μ)
    (hcov : ∀ i j, i ≠ j → ∫ x, e i x * e j x ∂μ = 0)
    (hvar : ∀ i, ∫ x, e i x * e i x ∂μ = ![vBC, vAC, vAB] i) :
    ∫ x, (((dBC + e 0 x) - bucherInd (dAC + e 1 x) (dAB + e 2 x)) -
      (dBC - bucherInd dAC dAB)) ^ 2 ∂μ = vBC + vAB + vAC := by
  have h1 : ∀ x, (((dBC + e 0 x) - bucherInd (dAC + e 1 x) (dAB + e 2 x)) -
      (dBC - bucherInd dAC dAB)) ^ 2 =
      (∑ i, ![1, -1, 1] i * e i x) * (∑ j, ![1, -1, 1] j * e j x) := by
    intro x; unfold bucherInd; simp [Fin.sum_univ_three]; ring
  simp_rw [h1]
  rw [integral_sum_mul_sum μ Finset.univ e _ hint hcov hvar]
  simp [Fin.sum_univ_three]; ring

end Moments2

/-! ## Section 11: worked numerical examples -/

/-- Three-study example: estimates 1, 2, 4 with variances 1, 1/2, 1/4 (weights 1, 2, 4). -/
def ex3y : Fin 3 → ℝ := ![1, 2, 4]
/-- Variances of the three-study example. -/
def ex3v : Fin 3 → ℝ := ![1, 1 / 2, 1 / 4]
/-- Four-study example: estimates 0, 2, 1, 3 with variances 1, 1, 1/2, 1/4 (weights 1, 1, 2, 4). -/
def ex4y : Fin 4 → ℝ := ![0, 2, 1, 3]
/-- Variances of the four-study example. -/
def ex4v : Fin 4 → ℝ := ![1, 1, 1 / 2, 1 / 4]

theorem ex3v_pos : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 < ex3v i := by
  intro i _; fin_cases i <;> norm_num [ex3v]

theorem ex4v_pos : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 < ex4v i := by
  intro i _; fin_cases i <;> norm_num [ex4v]

theorem ex3_thetaFE : thetaFE Finset.univ ex3y ex3v = 3 := by
  rw [thetaFE_eq]; norm_num [ex3y, ex3v, Fin.sum_univ_three]

theorem ex3_varFE : varFE Finset.univ ex3v = 1 / 7 := by
  unfold varFE; norm_num [ex3v, Fin.sum_univ_three]

theorem ex3_Q : cochranQ Finset.univ ex3y ex3v = 10 := by
  rw [cochranQ_comp Finset.univ_nonempty ex3v_pos]; norm_num [ex3y, ex3v, Fin.sum_univ_three]

theorem ex3_c : cConst Finset.univ (ivw ex3v) = 4 := by
  unfold cConst ivw; norm_num [ex3v, Fin.sum_univ_three]

theorem ex3_tauDL : tauDLdata Finset.univ ex3y ex3v = 2 := by
  unfold tauDLdata; rw [ex3_Q, ex3_c]; norm_num [tauDL]

theorem ex3_I2 : I2data Finset.univ ex3y ex3v = 4 / 5 := by
  unfold I2data; rw [ex3_Q, I2_of_ge (by norm_num) (by norm_num)]; norm_num

theorem ex3_H2 : H2 (cochranQ Finset.univ ex3y ex3v) ((Finset.univ : Finset (Fin 3)).card - 1) = 5 := by
  rw [ex3_Q, H2_of_ge (by norm_num) (by norm_num)]; norm_num

theorem ex3_thetaRE : thetaRE Finset.univ ex3y ex3v 2 = 131 / 53 := by
  unfold thetaRE wmean wRE; norm_num [ex3y, ex3v, Fin.sum_univ_three]

theorem ex3_varRE : varRE Finset.univ ex3v 2 = 45 / 53 := by
  unfold varRE wRE; norm_num [ex3v, Fin.sum_univ_three]

theorem ex3_varPred : varPred Finset.univ ex3v 2 = 151 / 53 := by
  unfold varPred; rw [ex3_varRE]; norm_num

theorem ex3_qProfile : qProfile Finset.univ ex3y ex3v 2 = 98 / 53 := by
  unfold qProfile
  rw [cochranQw_comp _ (sumW_ne Finset.univ_nonempty (wRE_pos_on ex3v_pos (by norm_num)))]
  unfold wRE; norm_num [ex3y, ex3v, Fin.sum_univ_three]

theorem ex3_varHKSJ : varHKSJ Finset.univ ex3y ex3v 2 = 2205 / 2809 := by
  unfold varHKSJ qHKSJ; rw [ex3_qProfile, ex3_varRE]; norm_num

/-- Equal weighting (1/3 each) is strictly worse than inverse-variance pooling: 7/36 > 1/7. -/
theorem ex3_equal_weights :
    ∑ i : Fin 3, (1 / 3 : ℝ) ^ 2 * ex3v i = 7 / 36 ∧ varFE Finset.univ ex3v < 7 / 36 := by
  refine ⟨by norm_num [ex3v, Fin.sum_univ_three], by rw [ex3_varFE]; norm_num⟩

/-- Sequential update: pooling studies 1, 2 gives 5/3 with variance 1/3; adding study 3 with gain
4/7 moves the estimate to 3. -/
theorem ex3_sequential :
    thetaFE Finset.univ ![(1 : ℝ), 2] ![1, 1 / 2] = 5 / 3 ∧
      varFE Finset.univ ![(1 : ℝ), 1 / 2] = 1 / 3 ∧
      (5 / 3 : ℝ) + (1 / 3) / (1 / 3 + 1 / 4) * (4 - 5 / 3) = 3 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [thetaFE_eq]; norm_num [Fin.sum_univ_two]
  · unfold varFE; norm_num [Fin.sum_univ_two]

/-- Weight equalisation at tau^2 = 2: the weight ratio of the most / least precise studies drops
from 4 (fixed effect) to 4/3. -/
theorem ex3_weight_ratio : wRE ex3v 2 2 / wRE ex3v 2 0 = 4 / 3 ∧ ivw ex3v 2 / ivw ex3v 0 = 4 := by
  refine ⟨?_, ?_⟩ <;> norm_num [wRE, ivw, ex3v]

theorem ex4_thetaFE : thetaFE Finset.univ ex4y ex4v = 2 := by
  rw [thetaFE_eq]; norm_num [ex4y, ex4v, Fin.sum_univ_four]

theorem ex4_varFE : varFE Finset.univ ex4v = 1 / 8 := by
  unfold varFE; norm_num [ex4v, Fin.sum_univ_four]

theorem ex4_Q : cochranQ Finset.univ ex4y ex4v = 10 := by
  rw [cochranQ_comp Finset.univ_nonempty ex4v_pos]; norm_num [ex4y, ex4v, Fin.sum_univ_four]

theorem ex4_c : cConst Finset.univ (ivw ex4v) = 21 / 4 := by
  unfold cConst ivw; norm_num [ex4v, Fin.sum_univ_four]

theorem ex4_tauDL : tauDLdata Finset.univ ex4y ex4v = 4 / 3 := by
  unfold tauDLdata; rw [ex4_Q, ex4_c]; norm_num [tauDL]

theorem ex4_I2_H2 : I2data Finset.univ ex4y ex4v = 7 / 10 ∧
    H2 (cochranQ Finset.univ ex4y ex4v) ((Finset.univ : Finset (Fin 4)).card - 1) = 10 / 3 := by
  unfold I2data
  rw [ex4_Q, I2_of_ge (by norm_num) (by norm_num), H2_of_ge (by norm_num) (by norm_num)]
  norm_num

theorem ex4_RE : thetaRE Finset.univ ex4y ex4v (4 / 3) = 201 / 124 ∧
    varRE Finset.univ ex4v (4 / 3) = 1463 / 2976 ∧
    varPred Finset.univ ex4v (4 / 3) = 5431 / 2976 := by
  have hv : varRE Finset.univ ex4v (4 / 3) = 1463 / 2976 := by
    unfold varRE wRE; norm_num [ex4v, Fin.sum_univ_four]
  refine ⟨?_, hv, ?_⟩
  · unfold thetaRE wmean wRE; norm_num [ex4y, ex4v, Fin.sum_univ_four]
  · unfold varPred; rw [hv]; norm_num

/-- Subgroup decomposition for the four-study example split as {1, 2} | {3, 4}:
Q_total 10 = Q_within (2 + 16/3) + Q_between 8/3. -/
theorem ex4_subgroup :
    cochranQ Finset.univ ![(0 : ℝ), 2] ![1, 1] = 2 ∧
      cochranQ Finset.univ ![(1 : ℝ), 3] ![1 / 2, 1 / 4] = 16 / 3 ∧
      thetaFE Finset.univ ![(1 : ℝ), 3] ![1 / 2, 1 / 4] = 7 / 3 ∧
      (2 : ℝ) * (1 - 2) ^ 2 + 6 * (7 / 3 - 2) ^ 2 = 8 / 3 ∧
      cochranQ Finset.univ ex4y ex4v = 2 + 16 / 3 + 8 / 3 := by
  refine ⟨?_, ?_, ?_, by norm_num, by rw [ex4_Q]; norm_num⟩
  · rw [cochranQ_two (by norm_num) (by norm_num)]; norm_num
  · rw [cochranQ_two (by norm_num) (by norm_num)]; norm_num
  · rw [thetaFE_eq]; norm_num [Fin.sum_univ_two]

/-- Homogeneous data: Q = 0, tau^2_DL = 0, I^2 = 0. -/
theorem ex_homogeneous :
    cochranQ Finset.univ (fun _ : Fin 3 => (5 : ℝ)) ex3v = 0 ∧
      tauDLdata Finset.univ (fun _ : Fin 3 => (5 : ℝ)) ex3v = 0 ∧
      I2data Finset.univ (fun _ : Fin 3 => (5 : ℝ)) ex3v = 0 := by
  have hQ : cochranQ Finset.univ (fun _ : Fin 3 => (5 : ℝ)) ex3v = 0 :=
    (cochranQ_eq_zero_iff Finset.univ_nonempty ex3v_pos _).2 fun _ _ _ _ => rfl
  refine ⟨hQ, ?_, ?_⟩
  · unfold tauDLdata; rw [hQ, ex3_c]; norm_num [tauDL]
  · unfold I2data I2; rw [hQ]; simp

/-- Mantel-Haenszel with Simpson's paradox: both strata have odds ratio 2 and MH returns 2, while
the collapsed table has crude odds ratio 4/9 < 1. -/
theorem ex_MH_simpson :
    orMH Finset.univ ![(8 : ℝ), 20] ![2, 40] ![40, 2] ![20, 8] ![70, 70] = 2 ∧
      (8 : ℝ) * 20 / (2 * 40) = 2 ∧ (20 : ℝ) * 8 / (40 * 2) = 2 ∧
      orCrude Finset.univ ![(8 : ℝ), 20] ![2, 40] ![40, 2] ![20, 8] = 4 / 9 := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · unfold orMH; norm_num [Fin.sum_univ_two]
  · unfold orCrude; norm_num [Fin.sum_univ_two]

/-- Peto for the table (3, 1; 1, 3): O - E = 1, V = 4/7, one-step log odds ratio 7/4. -/
theorem ex_peto : petoOE 3 1 1 3 = 1 ∧ petoV 3 1 1 3 = 4 / 7 ∧
    thetaPeto Finset.univ (fun _ : Fin 1 => petoOE 3 1 1 3) (fun _ => petoV 3 1 1 3) = 7 / 4 := by
  have h1 : petoOE 3 1 1 3 = 1 := by norm_num [petoOE]
  have h2 : petoV 3 1 1 3 = 4 / 7 := by norm_num [petoV]
  refine ⟨h1, h2, ?_⟩
  unfold thetaPeto; rw [h1, h2]; norm_num

/-- Stouffer: equal weights on z = 1, 2, 3 give 2 sqrt 3; weights 1, 2, 2 give 11/3. -/
theorem ex_stouffer :
    stouffer Finset.univ (fun _ : Fin 3 => 1) ![(1 : ℝ), 2, 3] = 2 * √3 ∧
      stouffer Finset.univ ![(1 : ℝ), 2, 2] ![1, 2, 3] = 11 / 3 := by
  constructor
  · rw [stouffer_equal]
    simp only [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin]
    have h3 : (0 : ℝ) < √3 := by positivity
    have hsq : √(3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    norm_num
    field_simp
    linarith
  · unfold stouffer
    norm_num [Fin.sum_univ_three]

/-- Rosenthal fail-safe N for k = 5, sum Z = 10, z_alpha = 2: N = 20 and 10 / sqrt 25 = 2. -/
theorem ex_failSafe : failSafeN 10 2 5 = 20 ∧ (10 : ℝ) / √(5 + failSafeN 10 2 5) = 2 := by
  refine ⟨by norm_num [failSafeN], failSafe_stouffer (by norm_num) (by norm_num) 5⟩

/-- Network triangle: d_AB = 1 (v 1), d_AC = 3 (v 2), direct d_BC = 1 (v 1). Indirect 2 (v 3),
combined 5/4 (v 3/4), inconsistency -1 with chi-square 1/4 = Cochran's Q of the two sources. -/
theorem ex_network :
    bucherInd 3 1 = 2 ∧ bucherVar 1 2 = 3 ∧ netVar 1 3 = 3 / 4 ∧ netEst 1 1 2 3 = 5 / 4 ∧
      inconsZ2 1 1 2 3 = 1 / 4 ∧ cochranQ Finset.univ ![(1 : ℝ), 2] ![1, 3] = 1 / 4 := by
  refine ⟨by norm_num [bucherInd], by norm_num [bucherVar], by norm_num [netVar],
    by norm_num [netEst], by norm_num [inconsZ2], ?_⟩
  rw [cochranQ_two (by norm_num) (by norm_num)]; norm_num

/-- Harmonic superadditivity is strict in the three-study example: 1/7 + 2/3 = 17/21 < 45/53. -/
theorem ex3_varRE_sandwich :
    varFE Finset.univ ex3v + 2 / 3 < varRE Finset.univ ex3v 2 ∧
      varRE Finset.univ ex3v 2 < varFE Finset.univ ex3v + 2 := by
  rw [ex3_varFE, ex3_varRE]; constructor <;> norm_num

end

end StatKit.MetaAnalysis

