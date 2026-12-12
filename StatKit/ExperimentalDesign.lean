import StatKit.StateSpaceAndKalman

/-!
# StatKit.ExperimentalDesign: design of experiments and optimal design

Section 0: finite-sample means and the exact Steiner split
sum (a_j - c)^2 = sum (a_j - abar)^2 + n (abar - c)^2.
Section 1: completely randomized design / balanced one-way ANOVA (g groups × r replicates):
exact Pythagorean decomposition SST = SSB + SSW, nonnegativity, shift invariance, quadratic
scaling, SSB = 0 iff all group means agree, SSW = 0 iff every group is constant, mean squares,
F ratio, R^2 ∈ [0, 1] and F in terms of R^2; unbalanced one-way ANOVA (n_i replicates,
N = sum n_i) with SST = SSB + SSW and the weighted grand mean; contrasts: shift invariance,
the Scheffé / Cauchy-Schwarz bound SS_c ≤ SSB, Bessel SS_c + SS_d ≤ SSB for orthogonal contrasts,
and exact decompositions of SSB for two groups and for the Helmert contrasts of three groups.
Section 2: randomized complete block design (t treatments × b blocks): exact orthogonal
decomposition SST = SSTr + SSBl + SSE, SSW_CRD = SSBl + SSE (blocking strictly reduces the
residual SS iff block means vary), SSE = 0 iff the table is additive, shift / scale behaviour,
and the relative efficiency RE = ((b - 1) MSBl + b (t - 1) MSE) / ((b t - 1) MSE)
= 1 + ((b - 1) / (b t - 1)) (MSBl / MSE - 1) with RE > 1 ↔ MSBl > MSE.
Section 3: n × n Latin squares (row / column bijections): exact four-way orthogonal
decomposition SST = SSRow + SSCol + SSTr + SSE, nonnegativity, shift invariance, and SSE = 0 iff
y_ij = rho_i + gamma_j + tau_{L i j}.
Section 4: 2^k full factorials in ±1 coding: Walsh contrasts chi_S, exact orthogonality
sum_x chi_S chi_T = 2^k [S = T], dual orthogonality, Walsh inversion, Parseval and the factorial
ANOVA identity sum (y - ybar)^2 = sum_{S ≠ ∅} 2^k beta_S^2 = sum_{S ≠ ∅} 2^(k-2) eff_S^2, and
factorial versus one-factor-at-a-time variance (4 s2 / 2^k against 2 s2, and against
2 (k + 1) s2 / N at equal budgets).
Section 5: half fractions I = chi_W: exactly 2^(k-1) runs, exact aliasing chi_S = chi_{S Δ W}, the
aliases of S are exactly S and S Δ W, and resolution III / IV / V word-length criteria.
Section 6: simple linear regression on [-1, 1]: information matrix as a weighted sum of
f f^T, det M = Var_xi(X) ≤ 1 (D), tr M^{-1} = (1 + mu_2) / (mu_2 - mu_1^2) ≥ 2 (A),
lambda_min ≤ 1 (E), the prediction variance d(t, xi), sum_i w_i d(x_i, xi) = 2, and the
Kiefer-Wolfowitz equivalence (d(t, xi*) = 1 + t^2 ≤ 2, every design has max d ≥ 2), with the
50/50 endpoint design as the unique optimum.
Section 7: quadratic regression on [-1, 1] with symmetric three-point designs: det M = w (1 - w)^2
≤ 4/27 with unique maximiser w = 1/3, d(t) = 3 - (9/2) t^2 + (9/2) t^4 ≤ 3 with equality at
-1, 0, 1, sum_i w_i d(x_i) = 3, and tr M^{-1} = 2 / (w (1 - w)) minimised at w = 1/2 (trace 8
against 9 at w = 1/3: A- and D-optimality differ).
Section 8: exact numerical examples.
-/

namespace StatKit.ExperimentalDesign

open Finset

noncomputable section

/-! ## 0. Means of finite samples -/

/-- Sample mean of a finite sample a : Fin n → ℝ. -/
def mean {n : ℕ} (a : Fin n → ℝ) : ℝ := (∑ j, a j) / n

theorem card_mul_mean {n : ℕ} (a : Fin n → ℝ) (hn : n ≠ 0) : (n : ℝ) * mean a = ∑ j, a j := by
  have hnX : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold mean; field_simp

/-- Deviations from the mean sum to zero. -/
theorem sum_dev_mean {n : ℕ} (a : Fin n → ℝ) (hn : n ≠ 0) : ∑ j, (a j - mean a) = 0 := by
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [card_mul_mean a hn]; ring

theorem mean_const {n : ℕ} (c : ℝ) (hn : n ≠ 0) : mean (fun _ : Fin n => c) = c := by
  have hnX : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold mean
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem mean_add {n : ℕ} (a b : Fin n → ℝ) : mean (fun j => a j + b j) = mean a + mean b := by
  unfold mean; rw [Finset.sum_add_distrib, add_div]

theorem mean_sub {n : ℕ} (a b : Fin n → ℝ) : mean (fun j => a j - b j) = mean a - mean b := by
  unfold mean; rw [Finset.sum_sub_distrib, sub_div]

theorem mean_add_const {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (hn : n ≠ 0) :
    mean (fun j => a j + c) = mean a + c := by
  rw [mean_add a (fun _ => c), mean_const c hn]

theorem mean_smul {n : ℕ} (a : Fin n → ℝ) (c : ℝ) : mean (fun j => c * a j) = c * mean a := by
  unfold mean; rw [← Finset.mul_sum, mul_div_assoc]

/-- Exact Steiner / König-Huygens split: for every centre c,
sum (a_j - c)^2 = sum (a_j - mean)^2 + n (mean - c)^2. -/
theorem sum_sq_dev_split {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (hn : n ≠ 0) :
    ∑ j, (a j - c) ^ 2 = ∑ j, (a j - mean a) ^ 2 + n * (mean a - c) ^ 2 := by
  have h0 := sum_dev_mean a hn
  have e : ∀ j, (a j - c) ^ 2
      = (a j - mean a) ^ 2 + 2 * (mean a - c) * (a j - mean a) + (mean a - c) ^ 2 := fun j => by ring
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, h0]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The mean minimises the sum of squared deviations. -/
theorem sum_sq_dev_mean_le {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (hn : n ≠ 0) :
    ∑ j, (a j - mean a) ^ 2 ≤ ∑ j, (a j - c) ^ 2 := by
  rw [sum_sq_dev_split a c hn]
  have : (0 : ℝ) ≤ n * (mean a - c) ^ 2 := by positivity
  linarith

/-- A sample has zero sum of squared deviations iff it is constant. -/
theorem sum_sq_dev_eq_zero_iff {n : ℕ} (a : Fin n → ℝ) (hn : n ≠ 0) :
    ∑ j, (a j - mean a) ^ 2 = 0 ↔ ∀ j k, a j = a k := by
  constructor
  · intro h j k
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i - mean a))).1 h
    have hj := h2 j (Finset.mem_univ _)
    have hk := h2 k (Finset.mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hj
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hk
    linarith
  · intro h
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hfun : a = fun _ => a ⟨0, hpos⟩ := funext fun j => h j ⟨0, hpos⟩
    have hm : mean a = a ⟨0, hpos⟩ := by rw [hfun]; exact mean_const _ hn
    apply Finset.sum_eq_zero
    intro j _
    rw [hm, h j ⟨0, hpos⟩]; ring

/-! ## 1. Completely randomized design: balanced one-way ANOVA -/

section CRD

variable {g r : ℕ}

/-- Group mean ybar_i of a balanced layout y : Fin g → Fin r → ℝ. -/
def grpMean (y : Fin g → Fin r → ℝ) (i : Fin g) : ℝ := mean (y i)

/-- Grand mean ybar = (sum_i sum_j y_ij) / (g r). -/
def grandMean (y : Fin g → Fin r → ℝ) : ℝ := (∑ i, ∑ j, y i j) / ((g : ℝ) * r)

/-- Total sum of squares. -/
def sst (y : Fin g → Fin r → ℝ) : ℝ := ∑ i, ∑ j, (y i j - grandMean y) ^ 2

/-- Between-groups (treatment) sum of squares r sum_i (ybar_i - ybar)^2. -/
def ssb (y : Fin g → Fin r → ℝ) : ℝ := (r : ℝ) * ∑ i, (grpMean y i - grandMean y) ^ 2

/-- Within-groups (error) sum of squares. -/
def ssw (y : Fin g → Fin r → ℝ) : ℝ := ∑ i, ∑ j, (y i j - grpMean y i) ^ 2

/-- The grand mean is the mean of the group means. -/
theorem grandMean_eq_mean_grpMean (y : Fin g → Fin r → ℝ) (hr : r ≠ 0) :
    grandMean y = mean (grpMean y) := by
  have hrX : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  unfold grandMean mean grpMean mean
  rw [← Finset.sum_div, div_div, mul_comm]

/-- Group-wise deviations sum to zero. -/
theorem sum_dev_grpMean (y : Fin g → Fin r → ℝ) (hr : r ≠ 0) (i : Fin g) :
    ∑ j, (y i j - grpMean y i) = 0 := sum_dev_mean (y i) hr

/-- Exact Pythagorean one-way ANOVA decomposition SST = SSB + SSW. -/
theorem sst_eq_ssb_add_ssw (y : Fin g → Fin r → ℝ) (hr : r ≠ 0) : sst y = ssb y + ssw y := by
  unfold sst ssb ssw
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_sq_dev_split (y i) (grandMean y) hr]
  unfold grpMean; ring

theorem sst_nonneg (y : Fin g → Fin r → ℝ) : 0 ≤ sst y := by
  unfold sst; positivity

theorem ssb_nonneg (y : Fin g → Fin r → ℝ) : 0 ≤ ssb y := by
  unfold ssb; positivity

theorem ssw_nonneg (y : Fin g → Fin r → ℝ) : 0 ≤ ssw y := by
  unfold ssw; positivity

theorem ssb_le_sst (y : Fin g → Fin r → ℝ) (hr : r ≠ 0) : ssb y ≤ sst y := by
  rw [sst_eq_ssb_add_ssw y hr]; linarith [ssw_nonneg y]

theorem ssw_le_sst (y : Fin g → Fin r → ℝ) (hr : r ≠ 0) : ssw y ≤ sst y := by
  rw [sst_eq_ssb_add_ssw y hr]; linarith [ssb_nonneg y]

theorem grpMean_add_const (y : Fin g → Fin r → ℝ) (c : ℝ) (hr : r ≠ 0) (i : Fin g) :
    grpMean (fun i j => y i j + c) i = grpMean y i + c := mean_add_const (y i) c hr

theorem grandMean_add_const (y : Fin g → Fin r → ℝ) (c : ℝ) (hg : g ≠ 0) (hr : r ≠ 0) :
    grandMean (fun i j => y i j + c) = grandMean y + c := by
  have hgX : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  have hrX : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  unfold grandMean
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem grpMean_smul (y : Fin g → Fin r → ℝ) (a : ℝ) (i : Fin g) :
    grpMean (fun i j => a * y i j) i = a * grpMean y i := mean_smul (y i) a

theorem grandMean_smul (y : Fin g → Fin r → ℝ) (a : ℝ) :
    grandMean (fun i j => a * y i j) = a * grandMean y := by
  unfold grandMean
  simp only [← Finset.mul_sum]
  ring

/-- Shift invariance of SST. -/
theorem sst_add_const (y : Fin g → Fin r → ℝ) (c : ℝ) (hg : g ≠ 0) (hr : r ≠ 0) :
    sst (fun i j => y i j + c) = sst y := by
  unfold sst; rw [grandMean_add_const y c hg hr]
  congr 1; funext i; congr 1; funext j; ring

theorem ssb_add_const (y : Fin g → Fin r → ℝ) (c : ℝ) (hg : g ≠ 0) (hr : r ≠ 0) :
    ssb (fun i j => y i j + c) = ssb y := by
  unfold ssb; rw [grandMean_add_const y c hg hr]
  congr 1; congr 1; funext i; rw [grpMean_add_const y c hr]; ring

theorem ssw_add_const (y : Fin g → Fin r → ℝ) (c : ℝ) (hr : r ≠ 0) :
    ssw (fun i j => y i j + c) = ssw y := by
  unfold ssw
  congr 1; funext i; congr 1; funext j; rw [grpMean_add_const y c hr]; ring

/-- Quadratic scaling of SST. -/
theorem sst_smul (y : Fin g → Fin r → ℝ) (a : ℝ) : sst (fun i j => a * y i j) = a ^ 2 * sst y := by
  unfold sst; rw [grandMean_smul, Finset.mul_sum]
  congr 1; funext i; rw [Finset.mul_sum]; congr 1; funext j; ring

theorem ssb_smul (y : Fin g → Fin r → ℝ) (a : ℝ) : ssb (fun i j => a * y i j) = a ^ 2 * ssb y := by
  unfold ssb; rw [grandMean_smul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1; funext i; rw [grpMean_smul]; ring

theorem ssw_smul (y : Fin g → Fin r → ℝ) (a : ℝ) : ssw (fun i j => a * y i j) = a ^ 2 * ssw y := by
  unfold ssw; rw [Finset.mul_sum]
  congr 1; funext i; rw [Finset.mul_sum]; congr 1; funext j; rw [grpMean_smul]; ring

/-- SSB = 0 iff every group mean equals the grand mean. -/
theorem ssb_eq_zero_iff_grand (y : Fin g → Fin r → ℝ) (hr : r ≠ 0) :
    ssb y = 0 ↔ ∀ i, grpMean y i = grandMean y := by
  have hrX : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  unfold ssb
  rw [mul_eq_zero, or_iff_right hrX,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (grpMean y i - grandMean y))]
  constructor
  · intro h i
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (h i (Finset.mem_univ _))
    linarith
  · intro h i _; rw [h i]; ring

/-- SSB = 0 iff all group means are equal. -/
theorem ssb_eq_zero_iff (y : Fin g → Fin r → ℝ) (hr : r ≠ 0) :
    ssb y = 0 ↔ ∀ i k, grpMean y i = grpMean y k := by
  rw [ssb_eq_zero_iff_grand y hr]
  constructor
  · intro h i k; rw [h i, h k]
  · intro h i
    rw [grandMean_eq_mean_grpMean y hr]
    have hg : g ≠ 0 := by rintro rfl; exact Fin.elim0 i
    have hfun : grpMean y = fun _ => grpMean y i := funext fun k => h k i
    rw [hfun, mean_const _ hg]

/-- SSW = 0 iff every group is constant. -/
theorem ssw_eq_zero_iff (y : Fin g → Fin r → ℝ) (hr : r ≠ 0) :
    ssw y = 0 ↔ ∀ i j k, y i j = y i k := by
  unfold ssw
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)]
  constructor
  · intro h i
    exact (sum_sq_dev_eq_zero_iff (y i) hr).1 (h i (Finset.mem_univ _))
  · intro h i _
    exact (sum_sq_dev_eq_zero_iff (y i) hr).2 (h i)

/-- SST = 0 iff all observations are equal. -/
theorem sst_eq_zero_iff (y : Fin g → Fin r → ℝ) (hr : r ≠ 0) :
    sst y = 0 ↔ ssb y = 0 ∧ ssw y = 0 := by
  rw [sst_eq_ssb_add_ssw y hr]
  constructor
  · intro h; exact ⟨by linarith [ssb_nonneg y, ssw_nonneg y], by linarith [ssb_nonneg y, ssw_nonneg y]⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]; ring

/-- Mean squares and F ratio. -/
def msb (y : Fin g → Fin r → ℝ) : ℝ := ssb y / ((g : ℝ) - 1)
def msw (y : Fin g → Fin r → ℝ) : ℝ := ssw y / ((g : ℝ) * ((r : ℝ) - 1))
def fRatio (y : Fin g → Fin r → ℝ) : ℝ := msb y / msw y
/-- Coefficient of determination R^2 = SSB / SST. -/
def rSq (y : Fin g → Fin r → ℝ) : ℝ := ssb y / sst y

theorem msb_nonneg (y : Fin g → Fin r → ℝ) (hg : 1 ≤ g) : 0 ≤ msb y := by
  unfold msb
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  exact div_nonneg (ssb_nonneg y) (by linarith)

theorem msw_nonneg (y : Fin g → Fin r → ℝ) (hr : 1 ≤ r) : 0 ≤ msw y := by
  unfold msw
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  exact div_nonneg (ssw_nonneg y) (mul_nonneg (Nat.cast_nonneg g) (by linarith))

theorem fRatio_nonneg (y : Fin g → Fin r → ℝ) (hg : 1 ≤ g) (hr : 1 ≤ r) : 0 ≤ fRatio y :=
  div_nonneg (msb_nonneg y hg) (msw_nonneg y hr)

/-- Degrees of freedom add up: (g - 1) + g (r - 1) = g r - 1. -/
theorem df_add (g r : ℝ) : (g - 1) + g * (r - 1) = g * r - 1 := by ring

theorem rSq_nonneg (y : Fin g → Fin r → ℝ) : 0 ≤ rSq y :=
  div_nonneg (ssb_nonneg y) (sst_nonneg y)

theorem rSq_le_one (y : Fin g → Fin r → ℝ) (hr : r ≠ 0) : rSq y ≤ 1 :=
  div_le_one_of_le₀ (ssb_le_sst y hr) (sst_nonneg y)

/-- 1 - R^2 = SSW / SST. -/
theorem one_sub_rSq (y : Fin g → Fin r → ℝ) (hr : r ≠ 0) (h : sst y ≠ 0) :
    1 - rSq y = ssw y / sst y := by
  unfold rSq
  rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h, sst_eq_ssb_add_ssw y hr]; ring

/-- F ratio in terms of R^2. -/
theorem fRatio_eq_rSq (y : Fin g → Fin r → ℝ) (hr : r ≠ 0) (hst : sst y ≠ 0) (hw : ssw y ≠ 0)
    (hg1 : (g : ℝ) - 1 ≠ 0) :
    fRatio y = (rSq y / (1 - rSq y)) * (((g : ℝ) * ((r : ℝ) - 1)) / ((g : ℝ) - 1)) := by
  rw [one_sub_rSq y hr hst]
  unfold fRatio msb msw rSq
  field_simp

end CRD

/-! ## 1b. Unbalanced one-way ANOVA -/

section Unbalanced

variable {g : ℕ} {n : Fin g → ℕ}

/-- Total sample size N = sum_i n_i. -/
def totN (n : Fin g → ℕ) : ℝ := ∑ i, (n i : ℝ)

/-- Grand mean of an unbalanced layout. -/
def ugrand (y : (i : Fin g) → Fin (n i) → ℝ) : ℝ := (∑ i, ∑ j, y i j) / totN n

def usst (y : (i : Fin g) → Fin (n i) → ℝ) : ℝ := ∑ i, ∑ j, (y i j - ugrand y) ^ 2
def ussb (y : (i : Fin g) → Fin (n i) → ℝ) : ℝ := ∑ i, (n i : ℝ) * (mean (y i) - ugrand y) ^ 2
def ussw (y : (i : Fin g) → Fin (n i) → ℝ) : ℝ := ∑ i, ∑ j, (y i j - mean (y i)) ^ 2

/-- Exact unbalanced one-way ANOVA decomposition SST = SSB + SSW (every n_i ≥ 1). -/
theorem usst_eq (y : (i : Fin g) → Fin (n i) → ℝ) (hn : ∀ i, n i ≠ 0) :
    usst y = ussb y + ussw y := by
  unfold usst ussb ussw
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_sq_dev_split (y i) (ugrand y) (hn i)]; ring

/-- The grand mean is the n_i-weighted mean of the group means. -/
theorem ugrand_eq_weighted (y : (i : Fin g) → Fin (n i) → ℝ) (hn : ∀ i, n i ≠ 0) :
    ugrand y = (∑ i, (n i : ℝ) * mean (y i)) / totN n := by
  unfold ugrand
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [card_mul_mean (y i) (hn i)]

theorem ussb_nonneg (y : (i : Fin g) → Fin (n i) → ℝ) : 0 ≤ ussb y := by
  unfold ussb; positivity

theorem ussw_nonneg (y : (i : Fin g) → Fin (n i) → ℝ) : 0 ≤ ussw y := by
  unfold ussw; positivity

theorem ussb_le_usst (y : (i : Fin g) → Fin (n i) → ℝ) (hn : ∀ i, n i ≠ 0) : ussb y ≤ usst y := by
  rw [usst_eq y hn]; linarith [ussw_nonneg y]

/-- Weighted deviations of the group means from the grand mean sum to zero. -/
theorem weighted_dev_zero (y : (i : Fin g) → Fin (n i) → ℝ) (hn : ∀ i, n i ≠ 0) (hN : totN n ≠ 0) :
    ∑ i, (n i : ℝ) * (mean (y i) - ugrand y) = 0 := by
  have h1 : ∑ i, (n i : ℝ) * (mean (y i) - ugrand y)
      = ∑ i, (n i : ℝ) * mean (y i) - totN n * ugrand y := by
    unfold totN; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h1, ugrand_eq_weighted y hn]; field_simp; ring

end Unbalanced

/-! ## 1c. Contrasts -/

section Contrasts

variable {g r : ℕ}

/-- A contrast: coefficients summing to zero. -/
def IsContrast (c : Fin g → ℝ) : Prop := ∑ i, c i = 0

/-- Estimated contrast sum_i c_i ybar_i. -/
def contrastEst (c : Fin g → ℝ) (y : Fin g → Fin r → ℝ) : ℝ := ∑ i, c i * grpMean y i

/-- Contrast sum of squares r (sum c_i ybar_i)^2 / sum c_i^2. -/
def contrastSS (c : Fin g → ℝ) (y : Fin g → Fin r → ℝ) : ℝ :=
  (r : ℝ) * contrastEst c y ^ 2 / ∑ i, c i ^ 2

/-- A contrast only sees the centred group means. -/
theorem contrastEst_centered (c : Fin g → ℝ) (hc : IsContrast c) (y : Fin g → Fin r → ℝ) :
    contrastEst c y = ∑ i, c i * (grpMean y i - grandMean y) := by
  unfold contrastEst
  have : ∑ i, c i * (grpMean y i - grandMean y)
      = ∑ i, c i * grpMean y i - (∑ i, c i) * grandMean y := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [this, hc]; ring

/-- Contrasts are invariant under a common shift. -/
theorem contrastEst_add_const (c : Fin g → ℝ) (hc : IsContrast c) (y : Fin g → Fin r → ℝ) (a : ℝ)
    (hr : r ≠ 0) : contrastEst c (fun i j => y i j + a) = contrastEst c y := by
  unfold contrastEst
  simp only [grpMean_add_const y a hr, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hc]; ring

theorem contrastSS_nonneg (c : Fin g → ℝ) (y : Fin g → Fin r → ℝ) : 0 ≤ contrastSS c y := by
  unfold contrastSS; positivity

/-- Scheffé bound: every contrast sum of squares is at most SSB (Cauchy-Schwarz). -/
theorem contrastSS_le_ssb (c : Fin g → ℝ) (hc : IsContrast c) (y : Fin g → Fin r → ℝ) :
    contrastSS c y ≤ ssb y := by
  unfold contrastSS ssb
  rw [contrastEst_centered c hc]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i => grpMean y i - grandMean y)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (c i)))
    with h0 | hpos
  · rw [← h0, div_zero]; positivity
  · rw [div_le_iff₀ hpos]
    calc (r : ℝ) * (∑ i, c i * (grpMean y i - grandMean y)) ^ 2
        ≤ (r : ℝ) * ((∑ i, c i ^ 2) * ∑ i, (grpMean y i - grandMean y) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hr0
      _ = (r : ℝ) * (∑ i, (grpMean y i - grandMean y) ^ 2) * ∑ i, c i ^ 2 := by ring

/-- Bessel inequality for two orthogonal contrasts: SS_c + SS_d ≤ SSB. -/
theorem contrastSS_add_le_ssb (c d : Fin g → ℝ) (hc : IsContrast c) (hd : IsContrast d)
    (hcd : ∑ i, c i * d i = 0) (hc0 : ∑ i, c i ^ 2 ≠ 0) (hd0 : ∑ i, d i ^ 2 ≠ 0)
    (y : Fin g → Fin r → ℝ) : contrastSS c y + contrastSS d y ≤ ssb y := by
  unfold contrastSS ssb
  rw [contrastEst_centered c hc, contrastEst_centered d hd]
  set D : Fin g → ℝ := fun i => grpMean y i - grandMean y with hD
  set C := ∑ i, c i ^ 2
  set E := ∑ i, d i ^ 2
  set p := ∑ i, c i * D i
  set q := ∑ i, d i * D i
  have hC : 0 < C := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg (c i))) (Ne.symm hc0)
  have hE : 0 < E := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg (d i))) (Ne.symm hd0)
  have key : ∑ i, (D i - p / C * c i - q / E * d i) ^ 2
      = ∑ i, D i ^ 2 - p ^ 2 / C - q ^ 2 / E := by
    have e : ∀ i, (D i - p / C * c i - q / E * d i) ^ 2
        = D i ^ 2 - 2 * (p / C) * (c i * D i) - 2 * (q / E) * (d i * D i)
          + (p / C) ^ 2 * c i ^ 2 + (q / E) ^ 2 * d i ^ 2 + 2 * (p / C) * (q / E) * (c i * d i) :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => e i)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcd]
    field_simp
    ring
  have hnn : 0 ≤ ∑ i, (D i - p / C * c i - q / E * d i) ^ 2 := by positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h2 : p ^ 2 / C + q ^ 2 / E ≤ ∑ i, D i ^ 2 := by linarith
  have h3 : (r : ℝ) * p ^ 2 / C + (r : ℝ) * q ^ 2 / E = (r : ℝ) * (p ^ 2 / C + q ^ 2 / E) := by ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 hr0

/-- Two groups: the single contrast (1, -1) carries all of SSB. -/
theorem contrastSS_two_groups (y : Fin 2 → Fin r → ℝ) (hr : r ≠ 0) :
    contrastSS ![1, -1] y = ssb y := by
  unfold contrastSS contrastEst ssb
  rw [grandMean_eq_mean_grpMean y hr]
  unfold mean
  simp [Fin.sum_univ_two]
  ring

/-- Three groups: Helmert contrasts (1, -1, 0) and (1, 1, -2) decompose SSB exactly. -/
theorem helmert_three (y : Fin 3 → Fin r → ℝ) (hr : r ≠ 0) :
    contrastSS ![1, -1, 0] y + contrastSS ![1, 1, -2] y = ssb y := by
  unfold contrastSS contrastEst ssb
  rw [grandMean_eq_mean_grpMean y hr]
  unfold mean
  simp [Fin.sum_univ_three]
  ring

theorem helmert_three_orth : ∑ i, (![1, -1, 0] : Fin 3 → ℝ) i * (![1, 1, -2] : Fin 3 → ℝ) i = 0 := by
  simp [Fin.sum_univ_three]

theorem helmert_three_contrasts :
    IsContrast (![1, -1, 0] : Fin 3 → ℝ) ∧ IsContrast (![1, 1, -2] : Fin 3 → ℝ) := by
  unfold IsContrast; exact ⟨by norm_num [Fin.sum_univ_three], by norm_num [Fin.sum_univ_three]⟩

end Contrasts

/-! ## 2. Randomized complete block design: two-way additive decomposition -/

section RCBD

variable {t b : ℕ}

/-- Block mean ybar_{.j} (treatments indexed by i : Fin t, blocks by j : Fin b). -/
def blkMean (y : Fin t → Fin b → ℝ) (j : Fin b) : ℝ := mean (fun i => y i j)

/-- Treatment sum of squares (b sum_i (ybar_i. - ybar)^2), the CRD between-groups SS. -/
def sstr (y : Fin t → Fin b → ℝ) : ℝ := ssb y

/-- Block sum of squares t sum_j (ybar_.j - ybar)^2. -/
def ssbl (y : Fin t → Fin b → ℝ) : ℝ := (t : ℝ) * ∑ j, (blkMean y j - grandMean y) ^ 2

/-- Residual (interaction) sum of squares. -/
def sse (y : Fin t → Fin b → ℝ) : ℝ :=
  ∑ i, ∑ j, (y i j - grpMean y i - blkMean y j + grandMean y) ^ 2

theorem grandMean_eq_mean_blkMean (y : Fin t → Fin b → ℝ) :
    grandMean y = mean (blkMean y) := by
  unfold grandMean blkMean mean
  rw [← Finset.sum_div, div_div]
  congr 1
  exact Finset.sum_comm

/-- Treatment-centred residuals have block means ybar_.j - ybar. -/
theorem mean_trt_centered (y : Fin t → Fin b → ℝ) (hb : b ≠ 0) (j : Fin b) :
    mean (fun i => y i j - grpMean y i) = blkMean y j - grandMean y := by
  rw [mean_sub (fun i => y i j) (grpMean y), ← grandMean_eq_mean_grpMean y hb]; rfl

/-- Blocking splits the CRD error: SSW = SSBl + SSE. -/
theorem ssw_eq_ssbl_add_sse (y : Fin t → Fin b → ℝ) (ht : t ≠ 0) (hb : b ≠ 0) :
    ssw y = ssbl y + sse y := by
  unfold ssw ssbl sse
  have h1 : ∑ i, ∑ j, (y i j - grpMean y i) ^ 2 = ∑ j, ∑ i, (y i j - grpMean y i) ^ 2 :=
    Finset.sum_comm
  have h2 : ∑ i, ∑ j, (y i j - grpMean y i - blkMean y j + grandMean y) ^ 2
      = ∑ j, ∑ i, (y i j - grpMean y i - blkMean y j + grandMean y) ^ 2 := Finset.sum_comm
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hs := sum_sq_dev_split (fun i => y i j - grpMean y i) 0 ht
  simp only [sub_zero] at hs
  rw [hs, mean_trt_centered y hb j, add_comm]
  congr 1
  apply Finset.sum_congr rfl; intro i _; ring

/-- Exact three-way orthogonal decomposition SST = SSTr + SSBl + SSE. -/
theorem sst_eq_rcbd (y : Fin t → Fin b → ℝ) (ht : t ≠ 0) (hb : b ≠ 0) :
    sst y = sstr y + ssbl y + sse y := by
  rw [sst_eq_ssb_add_ssw y hb, ssw_eq_ssbl_add_sse y ht hb, sstr]; ring

theorem sstr_nonneg (y : Fin t → Fin b → ℝ) : 0 ≤ sstr y := ssb_nonneg y

theorem ssbl_nonneg (y : Fin t → Fin b → ℝ) : 0 ≤ ssbl y := by
  unfold ssbl; positivity

theorem sse_nonneg (y : Fin t → Fin b → ℝ) : 0 ≤ sse y := by
  unfold sse; positivity

/-- Blocking never increases the residual sum of squares: SSE ≤ SSW_CRD. -/
theorem sse_le_ssw (y : Fin t → Fin b → ℝ) (ht : t ≠ 0) (hb : b ≠ 0) : sse y ≤ ssw y := by
  rw [ssw_eq_ssbl_add_sse y ht hb]; linarith [ssbl_nonneg y]

/-- SSBl = 0 iff every block mean equals the grand mean. -/
theorem ssbl_eq_zero_iff (y : Fin t → Fin b → ℝ) (ht : t ≠ 0) :
    ssbl y = 0 ↔ ∀ j, blkMean y j = grandMean y := by
  have htX : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  unfold ssbl
  rw [mul_eq_zero, or_iff_right htX,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (blkMean y j - grandMean y))]
  constructor
  · intro h j
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (h j (Finset.mem_univ _))
    linarith
  · intro h j _; rw [h j]; ring

/-- Blocking strictly reduces the residual SS iff some block mean differs from the grand mean. -/
theorem sse_lt_ssw_iff (y : Fin t → Fin b → ℝ) (ht : t ≠ 0) (hb : b ≠ 0) :
    sse y < ssw y ↔ ∃ j, blkMean y j ≠ grandMean y := by
  rw [ssw_eq_ssbl_add_sse y ht hb]
  constructor
  · intro h
    by_contra hne
    simp only [not_exists, not_not] at hne
    have := (ssbl_eq_zero_iff y ht).2 hne
    linarith
  · rintro ⟨j, hj⟩
    have hne : ssbl y ≠ 0 := fun h0 => hj ((ssbl_eq_zero_iff y ht).1 h0 j)
    have := lt_of_le_of_ne (ssbl_nonneg y) (Ne.symm hne)
    linarith

/-- SSE = 0 iff the table is additive: y_ij = alpha_i + beta_j. -/
theorem sse_eq_zero_iff (y : Fin t → Fin b → ℝ) (ht : t ≠ 0) (hb : b ≠ 0) :
    sse y = 0 ↔ ∃ α : Fin t → ℝ, ∃ β : Fin b → ℝ, ∀ i j, y i j = α i + β j := by
  constructor
  · intro h
    refine ⟨grpMean y, fun j => blkMean y j - grandMean y, fun i j => ?_⟩
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h i (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg
      (y i j - grpMean y i - blkMean y j + grandMean y))).1 h2 j (Finset.mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    linarith
  · rintro ⟨α, β, hab⟩
    have hy : y = fun i j => α i + β j := funext fun i => funext fun j => hab i j
    have hrow : ∀ i, grpMean y i = α i + mean β := by
      intro i; unfold grpMean; rw [hy]
      have := mean_add (fun _ : Fin b => α i) β
      rw [this, mean_const _ hb]
    have hcol : ∀ j, blkMean y j = mean α + β j := by
      intro j; unfold blkMean; rw [hy]
      have := mean_add α (fun _ : Fin t => β j)
      rw [this, mean_const _ ht]
    have hg : grandMean y = mean α + mean β := by
      rw [grandMean_eq_mean_grpMean y hb]
      have : grpMean y = fun i => α i + mean β := funext hrow
      rw [this, mean_add_const α _ ht]
    unfold sse
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    rw [hrow, hcol, hg, hab]; ring

theorem blkMean_add_const (y : Fin t → Fin b → ℝ) (c : ℝ) (ht : t ≠ 0) (j : Fin b) :
    blkMean (fun i j => y i j + c) j = blkMean y j + c := mean_add_const (fun i => y i j) c ht

theorem blkMean_smul (y : Fin t → Fin b → ℝ) (a : ℝ) (j : Fin b) :
    blkMean (fun i j => a * y i j) j = a * blkMean y j := mean_smul (fun i => y i j) a

theorem ssbl_add_const (y : Fin t → Fin b → ℝ) (c : ℝ) (ht : t ≠ 0) (hb : b ≠ 0) :
    ssbl (fun i j => y i j + c) = ssbl y := by
  unfold ssbl; rw [grandMean_add_const y c ht hb]
  congr 1; congr 1; funext j; rw [blkMean_add_const y c ht]; ring

theorem sse_add_const (y : Fin t → Fin b → ℝ) (c : ℝ) (ht : t ≠ 0) (hb : b ≠ 0) :
    sse (fun i j => y i j + c) = sse y := by
  unfold sse; rw [grandMean_add_const y c ht hb]
  congr 1; funext i; congr 1; funext j
  rw [blkMean_add_const y c ht, grpMean_add_const y c hb]; ring

theorem ssbl_smul (y : Fin t → Fin b → ℝ) (a : ℝ) :
    ssbl (fun i j => a * y i j) = a ^ 2 * ssbl y := by
  unfold ssbl; rw [grandMean_smul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1; funext j; rw [blkMean_smul]; ring

theorem sse_smul (y : Fin t → Fin b → ℝ) (a : ℝ) : sse (fun i j => a * y i j) = a ^ 2 * sse y := by
  unfold sse; rw [grandMean_smul, Finset.mul_sum]
  congr 1; funext i; rw [Finset.mul_sum]; congr 1; funext j
  rw [blkMean_smul, grpMean_smul]; ring

/-- Mean squares of the RCBD. -/
def msbl (y : Fin t → Fin b → ℝ) : ℝ := ssbl y / ((b : ℝ) - 1)
def mse (y : Fin t → Fin b → ℝ) : ℝ := sse y / (((t : ℝ) - 1) * ((b : ℝ) - 1))

/-- RCBD degrees of freedom: (t - 1) + (b - 1) + (t - 1)(b - 1) = t b - 1. -/
theorem rcbd_df (t b : ℝ) : (t - 1) + (b - 1) + (t - 1) * (b - 1) = t * b - 1 := by ring

end RCBD

/-! ## 2b. Relative efficiency of the RCBD versus the CRD -/

/-- Relative efficiency RE = ((b - 1) MSBl + b (t - 1) MSE) / ((b t - 1) MSE)
(estimated CRD error variance over RCBD error variance). -/
def relEff (t b msBl msE : ℝ) : ℝ := ((b - 1) * msBl + b * (t - 1) * msE) / ((b * t - 1) * msE)

/-- RE = 1 + ((b - 1) / (b t - 1)) (MSBl / MSE - 1). -/
theorem relEff_eq (t b msBl msE : ℝ) (hE : msE ≠ 0) (hbt : b * t - 1 ≠ 0) :
    relEff t b msBl msE = 1 + ((b - 1) / (b * t - 1)) * (msBl / msE - 1) := by
  unfold relEff; field_simp; ring

/-- RE - 1 = (b - 1)(MSBl - MSE) / ((b t - 1) MSE). -/
theorem relEff_sub_one (t b msBl msE : ℝ) (hE : msE ≠ 0) (hbt : b * t - 1 ≠ 0) :
    relEff t b msBl msE - 1 = (b - 1) * (msBl - msE) / ((b * t - 1) * msE) := by
  unfold relEff; field_simp; ring

/-- Blocking pays off exactly when MSBl > MSE: RE > 1 ↔ MSBl > MSE. -/
theorem relEff_gt_one_iff (t b msBl msE : ℝ) (hE : 0 < msE) (hb : 1 < b) (ht : 1 ≤ t) :
    1 < relEff t b msBl msE ↔ msE < msBl := by
  have hbt : 0 < b * t - 1 := by nlinarith
  have hden : 0 < (b * t - 1) * msE := mul_pos hbt hE
  have h := relEff_sub_one t b msBl msE hE.ne' hbt.ne'
  constructor
  · intro h1
    have : 0 < (b - 1) * (msBl - msE) / ((b * t - 1) * msE) := by linarith
    have h2 : 0 < (b - 1) * (msBl - msE) := by
      rwa [div_pos_iff_of_pos_right hden] at this
    have := (pos_iff_pos_of_mul_pos h2).1 (by linarith)
    linarith
  · intro h1
    have : 0 < (b - 1) * (msBl - msE) / ((b * t - 1) * msE) :=
      div_pos (mul_pos (by linarith) (by linarith)) hden
    linarith

theorem relEff_eq_one_iff (t b msBl msE : ℝ) (hE : 0 < msE) (hb : 1 < b) (ht : 1 ≤ t) :
    relEff t b msBl msE = 1 ↔ msBl = msE := by
  have hbt : 0 < b * t - 1 := by nlinarith
  have h := relEff_sub_one t b msBl msE hE.ne' hbt.ne'
  constructor
  · intro h1
    rw [h1, sub_self] at h
    have h2 := h.symm
    rw [div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith
    · exact absurd h2 (mul_pos hbt hE).ne'
  · intro h1; subst h1; rw [sub_self, mul_zero, zero_div] at h; linarith

theorem relEff_lt_one_iff (t b msBl msE : ℝ) (hE : 0 < msE) (hb : 1 < b) (ht : 1 ≤ t) :
    relEff t b msBl msE < 1 ↔ msBl < msE := by
  rcases lt_trichotomy msBl msE with h | h | h
  · simp only [h, iff_true]
    have h1 : ¬ (1 < relEff t b msBl msE) := fun hh => absurd ((relEff_gt_one_iff t b msBl msE hE hb ht).1 hh) (not_lt.2 h.le)
    have h2 : relEff t b msBl msE ≠ 1 := fun hh => absurd ((relEff_eq_one_iff t b msBl msE hE hb ht).1 hh) h.ne
    exact lt_of_le_of_ne (not_lt.1 h1) h2
  · subst h
    have := (relEff_eq_one_iff t b msBl msBl hE hb ht).2 rfl
    simp [this]
  · have := (relEff_gt_one_iff t b msBl msE hE hb ht).2 h
    constructor
    · intro hh; linarith
    · intro hh; linarith

/-- RE is strictly increasing in MSBl. -/
theorem relEff_strictMono (t b msE : ℝ) (hE : 0 < msE) (hb : 1 < b) (ht : 1 ≤ t) :
    StrictMono (fun m => relEff t b m msE) := by
  intro m1 m2 h
  have hbt : 0 < b * t - 1 := by nlinarith
  show relEff t b m1 msE < relEff t b m2 msE
  unfold relEff
  apply div_lt_div_of_pos_right _ (mul_pos hbt hE)
  nlinarith

/-! ## 3. Latin square design -/

section Latin

variable {n : ℕ}

/-- A Latin square: every row and every column of the treatment map L is a bijection. -/
structure IsLatin (L : Fin n → Fin n → Fin n) : Prop where
  row : ∀ i, Function.Bijective (L i)
  col : ∀ j, Function.Bijective (fun i => L i j)

/-- The cyclic square L i j = i + j is Latin. -/
theorem isLatin_cyclic [NeZero n] : IsLatin (fun i j : Fin n => i + j) :=
  ⟨fun i => (Equiv.addLeft i).bijective, fun j => (Equiv.addRight j).bijective⟩

variable {L : Fin n → Fin n → Fin n} (hL : IsLatin L)

/-- The column of row i that receives treatment k. -/
def cell (i k : Fin n) : Fin n := (Equiv.ofBijective (L i) (hL.row i)).symm k

include hL in
theorem L_cell (i k : Fin n) : L i (cell hL i k) = k :=
  Equiv.ofBijective_apply_symm_apply (L i) (hL.row i) k

include hL in
theorem cell_L (i j : Fin n) : cell hL i (L i j) = j :=
  Equiv.ofBijective_symm_apply_apply (L i) (hL.row i) j

include hL in
/-- Each treatment occurs exactly once in every column: i ↦ cell i k is a bijection. -/
theorem cell_bij_col (k : Fin n) : Function.Bijective (fun i => cell hL i k) := by
  apply Finite.injective_iff_bijective.1
  intro i iX h
  apply (hL.col (cell hL i k)).1
  show L i (cell hL i k) = L iX (cell hL i k)
  have hX : cell hL i k = cell hL iX k := h
  rw [L_cell hL, hX, L_cell hL]

include hL in
/-- Treatment k is in cell (i, j) iff j = cell i k. -/
theorem L_eq_iff (i j k : Fin n) : L i j = k ↔ j = cell hL i k := by
  constructor
  · rintro rfl; rw [cell_L]
  · rintro rfl; exact L_cell hL i k

variable (y : Fin n → Fin n → ℝ)

/-- Row, column and treatment means and grand mean of an n × n Latin square layout. -/
def rowMean (i : Fin n) : ℝ := (∑ j, y i j) / n
def colMean (j : Fin n) : ℝ := (∑ i, y i j) / n
def trtMean (k : Fin n) : ℝ := (∑ i, y i (cell hL i k)) / n
def lgrand : ℝ := (∑ i, ∑ j, y i j) / ((n : ℝ) * n)

/-- The treatment mean is the mean over the n cells carrying treatment k. -/
theorem trtMean_eq_filter (k : Fin n) :
    trtMean hL y k = (∑ i, ∑ j, if L i j = k then y i j else 0) / n := by
  unfold trtMean
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [L_eq_iff hL, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Latin-square residual y_ij - rbar_i - cbar_j - tbar_{L ij} + 2 ybar. -/
def lres (i j : Fin n) : ℝ :=
  y i j - rowMean y i - colMean y j - trtMean hL y (L i j) + 2 * lgrand y

def lsst : ℝ := ∑ i, ∑ j, (y i j - lgrand y) ^ 2
def lssRow : ℝ := ∑ i : Fin n, ∑ _j : Fin n, (rowMean y i - lgrand y) ^ 2
def lssCol : ℝ := ∑ _i : Fin n, ∑ j : Fin n, (colMean y j - lgrand y) ^ 2
def lssTr : ℝ := ∑ i, ∑ j, (trtMean hL y (L i j) - lgrand y) ^ 2
def lsse : ℝ := ∑ i, ∑ j, (lres hL y i j) ^ 2

variable {y}

theorem sum_row_eq (hn : n ≠ 0) (i : Fin n) : ∑ j, y i j = n * rowMean y i := by
  have hnX : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold rowMean; field_simp

theorem sum_col_eq (hn : n ≠ 0) (j : Fin n) : ∑ i, y i j = n * colMean y j := by
  have hnX : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold colMean; field_simp

theorem sum_trt_eq (hn : n ≠ 0) (k : Fin n) : ∑ i, y i (cell hL i k) = n * trtMean hL y k := by
  have hnX : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold trtMean; field_simp

theorem sum_rowMean (hn : n ≠ 0) : ∑ i, rowMean y i = n * lgrand y := by
  have hnX : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold rowMean lgrand; rw [← Finset.sum_div]; field_simp

theorem sum_colMean (hn : n ≠ 0) : ∑ j, colMean y j = n * lgrand y := by
  have hnX : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold colMean lgrand; rw [← Finset.sum_div, Finset.sum_comm]; field_simp

theorem sum_trtMean (hn : n ≠ 0) : ∑ k, trtMean hL y k = n * lgrand y := by
  have hnX : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h : ∑ k, ∑ i, y i (cell hL i k) = ∑ i, ∑ j, y i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Equiv.sum_comp (Equiv.ofBijective (L i) (hL.row i)).symm (y i)
  unfold trtMean lgrand; rw [← Finset.sum_div, h]; field_simp

include hL in
theorem sum_row_L (F : Fin n → ℝ) (i : Fin n) : ∑ j, F (L i j) = ∑ k, F k :=
  (hL.row i).sum_comp F

include hL in
theorem sum_col_L (F : Fin n → ℝ) (j : Fin n) : ∑ i, F (L i j) = ∑ k, F k :=
  (hL.col j).sum_comp F

theorem sum_col_cell (F : Fin n → ℝ) (k : Fin n) : ∑ i, F (cell hL i k) = ∑ j, F j :=
  (cell_bij_col hL k).sum_comp F

/-- Regrouping a double sum by treatment. -/
theorem sum_by_trt (F : Fin n → ℝ) (G : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, F (L i j) * G i j = ∑ k, F k * ∑ i, G i (cell hL i k) := by
  have h : ∀ i, ∑ j, F (L i j) * G i j = ∑ k, F k * G i (cell hL i k) := by
    intro i
    rw [← Equiv.sum_comp (Equiv.ofBijective (L i) (hL.row i)).symm]
    apply Finset.sum_congr rfl
    intro k _
    show F (L i (cell hL i k)) * G i (cell hL i k) = _
    rw [L_cell hL]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]

theorem rowdev_sum (hn : n ≠ 0) : ∑ i, (rowMean y i - lgrand y) = 0 := by
  rw [Finset.sum_sub_distrib, sum_rowMean hn]; simp

theorem coldev_sum (hn : n ≠ 0) : ∑ j, (colMean y j - lgrand y) = 0 := by
  rw [Finset.sum_sub_distrib, sum_colMean hn]; simp

theorem trtdev_sum (hn : n ≠ 0) : ∑ k, (trtMean hL y k - lgrand y) = 0 := by
  rw [Finset.sum_sub_distrib, sum_trtMean hL hn]; simp

/-- Residuals sum to zero along every row. -/
theorem lres_row_sum (hn : n ≠ 0) (i : Fin n) : ∑ j, lres hL y i j = 0 := by
  unfold lres
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [sum_row_eq hn i, sum_colMean hn, sum_row_L hL (trtMean hL y) i, sum_trtMean hL hn]
  ring

/-- Residuals sum to zero down every column. -/
theorem lres_col_sum (hn : n ≠ 0) (j : Fin n) : ∑ i, lres hL y i j = 0 := by
  unfold lres
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [sum_col_eq hn j, sum_rowMean hn, sum_col_L hL (trtMean hL y) j, sum_trtMean hL hn]
  ring

/-- Residuals sum to zero over the cells of every treatment. -/
theorem lres_trt_sum (hn : n ≠ 0) (k : Fin n) : ∑ i, lres hL y i (cell hL i k) = 0 := by
  unfold lres
  simp only [L_cell hL, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_trt_eq hL hn k, sum_rowMean hn, sum_col_cell hL (colMean y) k, sum_colMean hn]
  ring

/-- Exact four-way orthogonal decomposition SST = SSRow + SSCol + SSTr + SSE. -/
theorem lsst_eq (hn : n ≠ 0) :
    lsst y = lssRow y + lssCol y + lssTr hL y + lsse hL y := by
  unfold lsst lssRow lssCol lssTr lsse
  set G := lgrand y
  set A : Fin n → ℝ := fun i => rowMean y i - G
  set B : Fin n → ℝ := fun j => colMean y j - G
  set C : Fin n → ℝ := fun k => trtMean hL y k - G
  set E : Fin n → Fin n → ℝ := lres hL y
  have hsplit : ∀ i j, y i j - G = A i + B j + C (L i j) + E i j := by
    intro i j; simp only [A, B, C, E, lres, G]; ring
  have hAB : ∑ i, ∑ j, A i * B j = 0 := by
    have h0 : ∑ j, B j = 0 := coldev_sum hn
    simp only [← Finset.mul_sum, h0, mul_zero, Finset.sum_const_zero]
  have hAC : ∑ i, ∑ j, A i * C (L i j) = 0 := by
    have : ∀ i, ∑ j, C (L i j) = 0 := fun i => by rw [sum_row_L hL C i]; exact trtdev_sum hL hn
    simp only [← Finset.mul_sum, this, mul_zero, Finset.sum_const_zero]
  have hAE : ∑ i, ∑ j, A i * E i j = 0 := by
    have h0 : ∀ i, ∑ j, E i j = 0 := lres_row_sum hL hn
    simp only [← Finset.mul_sum, h0, mul_zero, Finset.sum_const_zero]
  have hBC : ∑ i, ∑ j, B j * C (L i j) = 0 := by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, C (L i j) = 0 := fun j => by rw [sum_col_L hL C j]; exact trtdev_sum hL hn
    simp only [← Finset.mul_sum, this, mul_zero, Finset.sum_const_zero]
  have hBE : ∑ i, ∑ j, B j * E i j = 0 := by
    rw [Finset.sum_comm]
    have h0 : ∀ j, ∑ i, E i j = 0 := lres_col_sum hL hn
    simp only [← Finset.mul_sum, h0, mul_zero, Finset.sum_const_zero]
  have hCE : ∑ i, ∑ j, C (L i j) * E i j = 0 := by
    rw [sum_by_trt hL C E]
    have h0 : ∀ k, ∑ i, E i (cell hL i k) = 0 := lres_trt_sum hL hn
    simp only [h0, mul_zero, Finset.sum_const_zero]
  have hexp : ∀ i j, (y i j - G) ^ 2 = A i ^ 2 + B j ^ 2 + C (L i j) ^ 2 + E i j ^ 2
      + 2 * (A i * B j) + 2 * (A i * C (L i j)) + 2 * (A i * E i j)
      + 2 * (B j * C (L i j)) + 2 * (B j * E i j) + 2 * (C (L i j) * E i j) := by
    intro i j; rw [hsplit]; ring
  have two : ∀ F : Fin n → Fin n → ℝ, ∑ i, ∑ j, 2 * F i j = 2 * ∑ i, ∑ j, F i j :=
    fun F => by simp only [Finset.mul_sum]
  simp only [hexp, Finset.sum_add_distrib, two]
  rw [hAB, hAC, hAE, hBC, hBE, hCE]
  simp only [A, B, C, E]
  ring

theorem lssRow_nonneg : 0 ≤ lssRow y := by unfold lssRow; positivity
theorem lssCol_nonneg : 0 ≤ lssCol y := by unfold lssCol; positivity
theorem lssTr_nonneg : 0 ≤ lssTr hL y := by unfold lssTr; positivity
theorem lsse_nonneg : 0 ≤ lsse hL y := by unfold lsse; positivity
theorem lsst_nonneg : 0 ≤ lsst y := by unfold lsst; positivity

theorem lsse_le_lsst (hn : n ≠ 0) : lsse hL y ≤ lsst y := by
  rw [lsst_eq hL hn]; linarith [lssRow_nonneg (y := y), lssCol_nonneg (y := y), lssTr_nonneg hL (y := y)]

theorem lssTr_le_lsst (hn : n ≠ 0) : lssTr hL y ≤ lsst y := by
  rw [lsst_eq hL hn]; linarith [lssRow_nonneg (y := y), lssCol_nonneg (y := y), lsse_nonneg hL (y := y)]

/-- Treatment SS as n times the sum over treatments. -/
theorem lssTr_eq : lssTr hL y = n * ∑ k, (trtMean hL y k - lgrand y) ^ 2 := by
  unfold lssTr
  simp only [sum_row_L hL (fun k => (trtMean hL y k - lgrand y) ^ 2), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem lssRow_eq : lssRow y = n * ∑ i, (rowMean y i - lgrand y) ^ 2 := by
  unfold lssRow
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

theorem lssCol_eq : lssCol y = n * ∑ j, (colMean y j - lgrand y) ^ 2 := by
  unfold lssCol
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

/-- Latin-square degrees of freedom: 3 (n - 1) + (n - 1)(n - 2) = n^2 - 1. -/
theorem latin_df (m : ℝ) : 3 * (m - 1) + (m - 1) * (m - 2) = m ^ 2 - 1 := by ring

/-- Shift invariance of all Latin-square means (each moves by c). -/
theorem rowMean_add (c : ℝ) (hn : n ≠ 0) (i : Fin n) :
    rowMean (fun i j => y i j + c) i = rowMean y i + c := by
  have hnX : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold rowMean
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem colMean_add (c : ℝ) (hn : n ≠ 0) (j : Fin n) :
    colMean (fun i j => y i j + c) j = colMean y j + c := by
  have hnX : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold colMean
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem trtMean_add (c : ℝ) (hn : n ≠ 0) (k : Fin n) :
    trtMean hL (fun i j => y i j + c) k = trtMean hL y k + c := by
  have hnX : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold trtMean
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem lgrand_add (c : ℝ) (hn : n ≠ 0) : lgrand (fun i j => y i j + c) = lgrand y + c := by
  have hnX : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold lgrand
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem lres_add (c : ℝ) (hn : n ≠ 0) (i j : Fin n) :
    lres hL (fun i j => y i j + c) i j = lres hL y i j := by
  unfold lres
  rw [rowMean_add c hn, colMean_add c hn, trtMean_add hL c hn, lgrand_add c hn]; ring

theorem lsse_add (c : ℝ) (hn : n ≠ 0) : lsse hL (fun i j => y i j + c) = lsse hL y := by
  unfold lsse; simp only [lres_add hL c hn]

theorem lssTr_add (c : ℝ) (hn : n ≠ 0) : lssTr hL (fun i j => y i j + c) = lssTr hL y := by
  unfold lssTr; simp only [trtMean_add hL c hn, lgrand_add c hn, add_sub_add_right_eq_sub]

theorem lssRow_add (c : ℝ) (hn : n ≠ 0) : lssRow (fun i j => y i j + c) = lssRow y := by
  unfold lssRow; simp only [rowMean_add c hn, lgrand_add c hn, add_sub_add_right_eq_sub]

theorem lssCol_add (c : ℝ) (hn : n ≠ 0) : lssCol (fun i j => y i j + c) = lssCol y := by
  unfold lssCol; simp only [colMean_add c hn, lgrand_add c hn, add_sub_add_right_eq_sub]

theorem lsst_add (c : ℝ) (hn : n ≠ 0) : lsst (fun i j => y i j + c) = lsst y := by
  unfold lsst; simp only [lgrand_add c hn, add_sub_add_right_eq_sub]

/-- SSE = 0 iff the layout is additive in rows, columns and treatments. -/
theorem lsse_eq_zero_iff (hn : n ≠ 0) :
    lsse hL y = 0 ↔ ∃ ρ γ τ : Fin n → ℝ, ∀ i j, y i j = ρ i + γ j + τ (L i j) := by
  have hnX : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  constructor
  · intro h
    refine ⟨rowMean y, fun j => colMean y j - lgrand y, fun k => trtMean hL y k - lgrand y,
      fun i j => ?_⟩
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h i (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (lres hL y i j))).1 h2 j
      (Finset.mem_univ _)
    have h4 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
    unfold lres at h4
    linarith
  · rintro ⟨ρ, γ, τ, hy⟩
    have hr : ∀ i, rowMean y i = (n * ρ i + ∑ j, γ j + ∑ k, τ k) / n := by
      intro i; unfold rowMean; congr 1
      simp only [hy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sum_row_L hL τ i]
    have hc : ∀ j, colMean y j = (∑ i, ρ i + n * γ j + ∑ k, τ k) / n := by
      intro j; unfold colMean; congr 1
      simp only [hy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sum_col_L hL τ j]
    have ht : ∀ k, trtMean hL y k = (∑ i, ρ i + ∑ j, γ j + n * τ k) / n := by
      intro k; unfold trtMean; congr 1
      simp only [hy, L_cell hL, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, sum_col_cell hL γ k]
    have hg : lgrand y = (n * ∑ i, ρ i + n * ∑ j, γ j + n * ∑ k, τ k) / (n * n) := by
      unfold lgrand; congr 1
      simp only [hy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sum_row_L hL τ, ← Finset.mul_sum]
    unfold lsse
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    unfold lres
    rw [hr, hc, ht, hg, hy]
    field_simp
    ring

end Latin

/-! ## 4. Two-level full factorial designs: Walsh-Hadamard orthogonality -/

section Factorial

variable {k : ℕ}

/-- The ±1 coding of a two-level factor. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sgn_true : sgn true = 1 := rfl
@[simp] theorem sgn_false : sgn false = -1 := rfl

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by rw [sq, sgn_mul_self]

theorem sum_sgn : ∑ b : Bool, sgn b = 0 := by norm_num [Fintype.sum_bool]

/-- Number of design points of the 2^k factorial. -/
theorem card_points : Fintype.card (Fin k → Bool) = 2 ^ k := by simp

/-- Walsh / interaction contrast chi_S(x) = prod_{i in S} sgn (x i). -/
def chi (S : Finset (Fin k)) (x : Fin k → Bool) : ℝ := ∏ i ∈ S, sgn (x i)

theorem chi_eq_prod_ite (S : Finset (Fin k)) (x : Fin k → Bool) :
    chi S x = ∏ i, (if i ∈ S then sgn (x i) else 1) := by
  rw [Finset.prod_ite_mem, Finset.univ_inter]; rfl

@[simp] theorem chi_empty (x : Fin k → Bool) : chi ∅ x = 1 := by simp [chi]

theorem chi_singleton (i : Fin k) (x : Fin k → Bool) : chi {i} x = sgn (x i) := by simp [chi]

theorem chi_sq (S : Finset (Fin k)) (x : Fin k → Bool) : chi S x ^ 2 = 1 := by
  unfold chi; rw [← Finset.prod_pow]; simp [sgn_sq]

theorem chi_mul_self (S : Finset (Fin k)) (x : Fin k → Bool) : chi S x * chi S x = 1 := by
  rw [← sq, chi_sq]

theorem chi_pm (S : Finset (Fin k)) (x : Fin k → Bool) : chi S x = 1 ∨ chi S x = -1 := by
  have h := chi_sq S x
  have : (chi S x - 1) * (chi S x + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linarith
  · right; linarith

theorem chi_ne_zero (S : Finset (Fin k)) (x : Fin k → Bool) : chi S x ≠ 0 := by
  rcases chi_pm S x with h | h <;> rw [h] <;> norm_num

/-- Products of contrasts: chi_S chi_T = chi_{S Δ T}. -/
theorem chi_mul (S T : Finset (Fin k)) (x : Fin k → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  simp only [chi_eq_prod_ite, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [hS, hT, Finset.mem_symmDiff, sgn_mul_self]

/-- Every non-empty contrast is balanced; the empty one sums to 2^k. -/
theorem sum_chi (S : Finset (Fin k)) :
    ∑ x : Fin k → Bool, chi S x = if S = ∅ then 2 ^ k else 0 := by
  simp only [chi_eq_prod_ite]
  rw [← Fintype.prod_sum (fun i b => if i ∈ S then sgn b else (1 : ℝ))]
  have hinner : ∀ i, ∑ b : Bool, (if i ∈ S then sgn b else (1 : ℝ)) = if i ∈ S then 0 else 2 := by
    intro i; by_cases h : i ∈ S <;> norm_num [h, Fintype.sum_bool]
  simp only [hinner]
  split_ifs with hS
  · subst hS; simp
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem sum_chi_ne (S : Finset (Fin k)) (hS : S ≠ ∅) : ∑ x : Fin k → Bool, chi S x = 0 := by
  rw [sum_chi]; simp [hS]

theorem symmDiff_eq_empty_iff (S T : Finset (Fin k)) : symmDiff S T = ∅ ↔ S = T := by
  rw [← Finset.bot_eq_empty, symmDiff_eq_bot]

/-- Exact orthogonality of all 2^k factorial effects. -/
theorem sum_chi_mul (S T : Finset (Fin k)) :
    ∑ x : Fin k → Bool, chi S x * chi T x = if S = T then 2 ^ k else 0 := by
  simp only [chi_mul, sum_chi]
  by_cases h : S = T
  · subst h; simp
  · have hX := mt (symmDiff_eq_empty_iff S T).1 h
    simp [h, hX]

theorem sum_chi_sq (S : Finset (Fin k)) : ∑ x : Fin k → Bool, chi S x ^ 2 = 2 ^ k := by
  simp [chi_sq]

/-- Dual orthogonality: summing over all 2^k effects separates design points. -/
theorem sum_chi_dual (x z : Fin k → Bool) :
    ∑ S : Finset (Fin k), chi S x * chi S z = if x = z then 2 ^ k else 0 := by
  have h1 : ∀ S : Finset (Fin k), chi S x * chi S z = ∏ i ∈ S, (sgn (x i) * sgn (z i)) := by
    intro S; unfold chi; rw [Finset.prod_mul_distrib]
  have h2 : ∑ S : Finset (Fin k), ∏ i ∈ S, (sgn (x i) * sgn (z i))
      = ∏ i, (1 + sgn (x i) * sgn (z i)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  simp only [h1]
  rw [h2]
  split_ifs with hxz
  · subst hxz
    simp only [sgn_mul_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hxz
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hz : z i <;> simp_all

/-- Half-effect (regression coefficient) beta_S = (1 / 2^k) sum_x chi_S(x) y(x). -/
def beta (S : Finset (Fin k)) (y : (Fin k → Bool) → ℝ) : ℝ := (∑ x, chi S x * y x) / 2 ^ k

/-- Yates factorial effect eff_S = 2 beta_S (difference of the two half-means). -/
def eff (S : Finset (Fin k)) (y : (Fin k → Bool) → ℝ) : ℝ := 2 * beta S y

theorem eff_eq (S : Finset (Fin k)) (y : (Fin k → Bool) → ℝ) (hk : 1 ≤ k) :
    eff S y = (∑ x, chi S x * y x) / 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold eff beta
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

/-- The grand-mean coefficient is the average response. -/
theorem beta_empty (y : (Fin k → Bool) → ℝ) : beta ∅ y = (∑ x, y x) / 2 ^ k := by
  unfold beta; simp

/-- Walsh inversion: y(x) = sum_S beta_S chi_S(x). -/
theorem walsh_inversion (y : (Fin k → Bool) → ℝ) (x : Fin k → Bool) :
    ∑ S, beta S y * chi S x = y x := by
  unfold beta
  have h : ∀ S : Finset (Fin k), (∑ z, chi S z * y z) / 2 ^ k * chi S x
      = ∑ z, y z * (chi S z * chi S x) / 2 ^ k := by
    intro S; rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro z _; ring
  rw [Finset.sum_congr rfl (fun S _ => h S), Finset.sum_comm]
  have h2 : ∀ z, ∑ S : Finset (Fin k), y z * (chi S z * chi S x) / 2 ^ k
      = y z * (if z = x then 2 ^ k else 0) / 2 ^ k := by
    intro z; rw [← Finset.sum_div, ← Finset.mul_sum, sum_chi_dual]
  rw [Finset.sum_congr rfl (fun z _ => h2 z)]
  simp only [mul_ite, mul_zero, ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  field_simp

/-- Exact Parseval identity sum_x y(x)^2 = 2^k sum_S beta_S^2. -/
theorem parseval (y : (Fin k → Bool) → ℝ) : ∑ x, y x ^ 2 = 2 ^ k * ∑ S, beta S y ^ 2 := by
  have h1 : ∀ S : Finset (Fin k), 2 ^ k * beta S y ^ 2 = ∑ x, y x * (beta S y * chi S x) := by
    intro S
    have hb : (2 : ℝ) ^ k * beta S y = ∑ x, chi S x * y x := by unfold beta; field_simp
    have e : ∑ x, y x * (beta S y * chi S x) = beta S y * ∑ x, chi S x * y x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [e, ← hb]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun S _ => h1 S), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.mul_sum, walsh_inversion]; ring

/-- Factorial ANOVA identity: the total corrected SS splits over the 2^k - 1 non-empty effects. -/
theorem parseval_centered (y : (Fin k → Bool) → ℝ) :
    ∑ x, (y x - beta ∅ y) ^ 2 = 2 ^ k * ∑ S ∈ Finset.univ.erase ∅, beta S y ^ 2 := by
  have hk : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsum : ∑ x, y x = 2 ^ k * beta ∅ y := by rw [beta_empty]; field_simp
  have hexp : ∑ x, (y x - beta ∅ y) ^ 2
      = ∑ x, y x ^ 2 - 2 * beta ∅ y * ∑ x, y x + 2 ^ k * beta ∅ y ^ 2 := by
    have e : ∀ x, (y x - beta ∅ y) ^ 2 = y x ^ 2 - 2 * beta ∅ y * y x + beta ∅ y ^ 2 :=
      fun x => by ring
    rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, card_points, nsmul_eq_mul]
    push_cast; ring
  rw [hexp, hsum, parseval y, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
  ring

/-- The same identity in terms of Yates effects: SS = sum_{S ≠ ∅} (2^k / 4) eff_S^2. -/
theorem parseval_eff (y : (Fin k → Bool) → ℝ) :
    ∑ x, (y x - beta ∅ y) ^ 2 = ∑ S ∈ Finset.univ.erase ∅, (2 ^ k / 4) * eff S y ^ 2 := by
  rw [parseval_centered, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S _
  unfold eff; ring

/-- For k ≥ 2 the effect weights are 2^(k-2). -/
theorem parseval_eff_pow (y : (Fin k → Bool) → ℝ) (hk : 2 ≤ k) :
    ∑ x, (y x - beta ∅ y) ^ 2 = ∑ S ∈ Finset.univ.erase ∅, 2 ^ (k - 2) * eff S y ^ 2 := by
  rw [parseval_eff]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  apply Finset.sum_congr rfl; intro S _
  rw [Nat.add_sub_cancel, pow_add]; ring

/-- The effect estimates are linear: eff_S(y) = sum_x effCoef_S(x) y(x). -/
def effCoef (S : Finset (Fin k)) (x : Fin k → Bool) : ℝ := 2 * chi S x / 2 ^ k

theorem eff_eq_linear (S : Finset (Fin k)) (y : (Fin k → Bool) → ℝ) :
    eff S y = ∑ x, effCoef S x * y x := by
  unfold eff beta effCoef
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _; ring

/-- Effects of a pure-noise-free model: eff_T of chi_S is 2 [S = T]. -/
theorem eff_chi (S T : Finset (Fin k)) : eff T (chi S) = if T = S then 2 else 0 := by
  unfold eff beta
  rw [sum_chi_mul]
  split_ifs
  · field_simp
  · simp

/-- Effects are linear in the response. -/
theorem eff_add (S : Finset (Fin k)) (y z : (Fin k → Bool) → ℝ) :
    eff S (fun x => y x + z x) = eff S y + eff S z := by
  unfold eff beta
  simp only [mul_add, Finset.sum_add_distrib]; ring

/-- Non-empty effects ignore a constant shift. -/
theorem eff_add_const (S : Finset (Fin k)) (hS : S ≠ ∅) (y : (Fin k → Bool) → ℝ) (c : ℝ) :
    eff S (fun x => y x + c) = eff S y := by
  unfold eff beta
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_chi_ne S hS, zero_mul,
    add_zero]

/-! ### Factorial versus one-factor-at-a-time -/

/-- Variance of the linear estimator sum_x c_x Y_x with independent noise of variance s2. -/
def linVar {ι : Type*} [Fintype ι] (c : ι → ℝ) (s2 : ℝ) : ℝ := s2 * ∑ x, c x ^ 2

/-- Factorial effect variance: 4 s2 / 2^k (all 2^k runs are used for every effect). -/
theorem factorial_var (S : Finset (Fin k)) (s2 : ℝ) : linVar (effCoef S) s2 = 4 * s2 / 2 ^ k := by
  have hk : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold linVar effCoef
  have e : ∀ x, (2 * chi S x / 2 ^ k) ^ 2 = 4 / (2 ^ k) ^ 2 := by
    intro x; rw [div_pow, mul_pow, chi_sq]; norm_num
  simp only [e, Finset.sum_const, Finset.card_univ, card_points, nsmul_eq_mul]
  push_cast
  field_simp

theorem factorial_var_pow (S : Finset (Fin k)) (s2 : ℝ) (hk : 2 ≤ k) :
    linVar (effCoef S) s2 = s2 / 2 ^ (k - 2) := by
  rw [factorial_var]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [Nat.add_sub_cancel, pow_add]; field_simp; ring

/-- OFAT with m replicates at each of the two compared points: difference of two means. -/
def ofatCoef (m : ℕ) : Fin m ⊕ Fin m → ℝ := Sum.elim (fun _ => 1 / m) (fun _ => -1 / m)

theorem ofat_var (m : ℕ) (hm : m ≠ 0) (s2 : ℝ) : linVar (ofatCoef m) s2 = 2 * s2 / m := by
  have hmX : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold linVar ofatCoef
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

/-- Unreplicated OFAT (one run per point): variance 2 s2. -/
theorem ofat_var_one (s2 : ℝ) : linVar (ofatCoef 1) s2 = 2 * s2 := by
  rw [ofat_var 1 one_ne_zero]; simp

/-- With equal budgets N = 2^k = (k + 1) m, OFAT variance is 2 (k + 1) s2 / N. -/
theorem ofat_var_budget (m : ℕ) (hm : m ≠ 0) (s2 : ℝ) (hN : (k + 1) * m = 2 ^ k) :
    linVar (ofatCoef m) s2 = 2 * (k + 1) * s2 / 2 ^ k := by
  have hNX : ((k : ℝ) + 1) * m = 2 ^ k := by exact_mod_cast hN
  have hmX : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [ofat_var m hm, ← hNX]; field_simp

/-- Factorial strictly beats unreplicated OFAT for k ≥ 2. -/
theorem factorial_lt_ofat (S : Finset (Fin k)) (s2 : ℝ) (hs : 0 < s2) (hk : 2 ≤ k) :
    linVar (effCoef S) s2 < linVar (ofatCoef 1) s2 := by
  rw [factorial_var, ofat_var_one]
  have h4 : (4 : ℝ) ≤ 2 ^ k := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- Factorial strictly beats OFAT at equal run budgets for k ≥ 2. -/
theorem factorial_lt_ofat_budget (S : Finset (Fin k)) (m : ℕ) (hm : m ≠ 0) (s2 : ℝ) (hs : 0 < s2)
    (hk : 2 ≤ k) (hN : (k + 1) * m = 2 ^ k) :
    linVar (effCoef S) s2 < linVar (ofatCoef m) s2 := by
  rw [factorial_var, ofat_var_budget m hm s2 hN]
  have hkX : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith

/-- For a single factor the two designs coincide. -/
theorem factorial_eq_ofat_one (S : Finset (Fin 1)) (s2 : ℝ) :
    linVar (effCoef S) s2 = linVar (ofatCoef 1) s2 := by
  rw [factorial_var, ofat_var_one]; norm_num; ring

/-- Relative efficiency of factorial over OFAT at equal budgets: (k + 1) / 2. -/
theorem factorial_ofat_ratio (S : Finset (Fin k)) (m : ℕ) (hm : m ≠ 0) (s2 : ℝ) (hs : 0 < s2)
    (hN : (k + 1) * m = 2 ^ k) :
    linVar (ofatCoef m) s2 / linVar (effCoef S) s2 = ((k : ℝ) + 1) / 2 := by
  rw [factorial_var, ofat_var_budget m hm s2 hN]
  field_simp; ring

end Factorial

/-! ## 5. Fractional factorial designs: half fractions and aliasing -/

section Fractional

variable {k : ℕ}

/-- Principal half fraction defined by I = chi_W. -/
def halfFrac (W : Finset (Fin k)) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun x => chi W x = 1)

theorem mem_halfFrac (W : Finset (Fin k)) (x : Fin k → Bool) : x ∈ halfFrac W ↔ chi W x = 1 := by
  simp [halfFrac]

/-- Sums over the half fraction via the indicator (1 + chi_W) / 2. -/
theorem sum_halfFrac (W : Finset (Fin k)) (f : (Fin k → Bool) → ℝ) :
    ∑ x ∈ halfFrac W, f x = (∑ x, f x + ∑ x, chi W x * f x) / 2 := by
  unfold halfFrac
  rw [Finset.sum_filter, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl; intro x _
  rcases chi_pm W x with h | h <;> rw [h] <;> norm_num

/-- Exact size of the half fraction: |F| * 2 = 2^k. -/
theorem card_halfFrac_mul_two (W : Finset (Fin k)) (hW : W ≠ ∅) :
    ((halfFrac W).card : ℝ) * 2 = 2 ^ k := by
  have h := sum_halfFrac W (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, card_points] at h
  rw [sum_chi_ne W hW] at h
  push_cast at h
  rw [h]; ring

/-- The principal half fraction has exactly 2^(k-1) runs. -/
theorem card_halfFrac (W : Finset (Fin k)) (hW : W ≠ ∅) : (halfFrac W).card = 2 ^ (k - 1) := by
  have h := card_halfFrac_mul_two W hW
  have hk : k ≠ 0 := by
    rintro rfl
    obtain ⟨i, _⟩ := Finset.nonempty_iff_ne_empty.2 hW
    exact Fin.elim0 i
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h2 : ((halfFrac W).card : ℝ) = 2 ^ m := by rw [pow_succ] at h; linarith
  exact_mod_cast h2

/-- Exact aliasing: on the half fraction chi_S = chi_{S Δ W} for every S. -/
theorem alias_exact (W S : Finset (Fin k)) (x : Fin k → Bool) (hx : x ∈ halfFrac W) :
    chi S x = chi (symmDiff S W) x := by
  rw [mem_halfFrac] at hx
  rw [← chi_mul, hx, mul_one]

/-- Contrast sums over the half fraction. -/
theorem sum_halfFrac_chi (W U : Finset (Fin k)) :
    ∑ x ∈ halfFrac W, chi U x
      = ((if U = ∅ then 2 ^ k else 0) + (if W = U then 2 ^ k else 0)) / 2 := by
  rw [sum_halfFrac, sum_chi_mul, sum_chi]

/-- Aliases are exactly S and S Δ W: the half fraction confounds no other pair. -/
theorem alias_iff (W S T : Finset (Fin k)) (hW : W ≠ ∅) :
    (∀ x ∈ halfFrac W, chi S x = chi T x) ↔ T = S ∨ T = symmDiff S W := by
  constructor
  · intro h
    set U := symmDiff S T with hU
    have hone : ∀ x ∈ halfFrac W, chi U x = 1 := by
      intro x hx; rw [hU, ← chi_mul, h x hx, chi_mul_self]
    have hs : ∑ x ∈ halfFrac W, chi U x = (halfFrac W).card := by
      rw [Finset.sum_congr rfl hone]; simp
    rw [sum_halfFrac_chi] at hs
    have hc := card_halfFrac_mul_two W hW
    have hpos : (0 : ℝ) < 2 ^ k := by positivity
    by_cases h1 : U = ∅
    · left; exact ((symmDiff_eq_empty_iff S T).1 h1).symm
    · by_cases h2 : W = U
      · right; rw [h2, hU, symmDiff_symmDiff_cancel_left]
      · simp only [h1, h2, ↓reduceIte] at hs
        linarith
  · rintro (h | h) x hx
    · rw [h]
    · rw [h]; exact alias_exact W S x hx

theorem card_symmDiff_ge (S W : Finset (Fin k)) : W.card - S.card ≤ (symmDiff S W).card := by
  have h1 := Finset.le_card_sdiff S W
  have h2 : W \ S ⊆ symmDiff S W := by
    intro i hi; rw [Finset.mem_sdiff] at hi; rw [Finset.mem_symmDiff]; right; exact hi
  exact le_trans h1 (Finset.card_le_card h2)

/-- Word-length criterion: if |S| + |T| < |W| then S Δ W ≠ T. -/
theorem not_alias_of_card (W S T : Finset (Fin k)) (h : S.card + T.card < W.card) :
    T ≠ symmDiff S W := by
  intro hT
  have := card_symmDiff_ge S W
  rw [← hT] at this
  omega

/-- Resolution III (|W| ≥ 3): no main effect is aliased with the grand mean or another main
effect. -/
theorem resolution_III (W : Finset (Fin k)) (hW : 3 ≤ W.card) (i : Fin k) (T : Finset (Fin k))
    (hT : T.card ≤ 1) : T ≠ symmDiff {i} W :=
  not_alias_of_card W {i} T (by rw [Finset.card_singleton]; omega)

/-- Resolution IV (|W| ≥ 4): no main effect is aliased with any main effect or 2-factor
interaction. -/
theorem resolution_IV (W : Finset (Fin k)) (hW : 4 ≤ W.card) (i : Fin k) (T : Finset (Fin k))
    (hT : T.card ≤ 2) : T ≠ symmDiff {i} W :=
  not_alias_of_card W {i} T (by rw [Finset.card_singleton]; omega)

/-- Resolution V (|W| ≥ 5): no effect of order ≤ 2 is aliased with another of order ≤ 2. -/
theorem resolution_V (W : Finset (Fin k)) (hW : 5 ≤ W.card) (S T : Finset (Fin k))
    (hS : S.card ≤ 2) (hT : T.card ≤ 2) : T ≠ symmDiff S W :=
  not_alias_of_card W S T (by omega)

/-- Resolution IV in estimation form: a main effect agrees on the fraction only with itself
among effects of order ≤ 2. -/
theorem resolution_IV_unique (W : Finset (Fin k)) (hW0 : W ≠ ∅) (hW : 4 ≤ W.card) (i : Fin k)
    (T : Finset (Fin k)) (hT : T.card ≤ 2) (h : ∀ x ∈ halfFrac W, chi {i} x = chi T x) :
    T = {i} := by
  rcases (alias_iff W {i} T hW0).1 h with h1 | h1
  · exact h1
  · exact absurd h1 (resolution_IV W hW i T hT)

/-- Resolution V in estimation form. -/
theorem resolution_V_unique (W : Finset (Fin k)) (hW0 : W ≠ ∅) (hW : 5 ≤ W.card)
    (S T : Finset (Fin k)) (hS : S.card ≤ 2) (hT : T.card ≤ 2)
    (h : ∀ x ∈ halfFrac W, chi S x = chi T x) : T = S := by
  rcases (alias_iff W S T hW0).1 h with h1 | h1
  · exact h1
  · exact absurd h1 (resolution_V W hW S T hS hT)

/-- The defining word itself is aliased with the grand mean. -/
theorem word_alias_mean (W : Finset (Fin k)) (x : Fin k → Bool) (hx : x ∈ halfFrac W) :
    chi W x = chi ∅ x := by
  rw [chi_empty]; exact (mem_halfFrac W x).1 hx

end Fractional

/-! ## 6. Optimal design for simple linear regression on [-1, 1] -/

section LinearDesign

variable {m : ℕ}

/-- A design measure on [-1, 1] with support points x and weights w. -/
structure IsDesign (x w : Fin m → ℝ) : Prop where
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1
  x_mem : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1

/-- Design moments mu_1 = sum w_i x_i and mu_2 = sum w_i x_i^2. -/
def mom1 (x w : Fin m → ℝ) : ℝ := ∑ i, w i * x i
def mom2 (x w : Fin m → ℝ) : ℝ := ∑ i, w i * x i ^ 2

/-- Information matrix M(xi) = [[1, mu_1], [mu_1, mu_2]] of f(x) = (1, x). -/
def infoLin (x w : Fin m → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, mom1 x w; mom1 x w, mom2 x w]

/-- M(xi) is the weighted sum of the rank-one matrices f(x_i) f(x_i)^T. -/
theorem infoLin_eq_sum (x w : Fin m → ℝ) (hξ : IsDesign x w) :
    infoLin x w = ∑ i, w i • Matrix.vecMulVec ![1, x i] ![1, x i] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [infoLin, mom1, mom2, Matrix.sum_apply, hξ.w_sum, sq]

theorem det_infoLin (x w : Fin m → ℝ) : (infoLin x w).det = mom2 x w - mom1 x w ^ 2 := by
  unfold infoLin; rw [Matrix.det_fin_two_of]; ring

theorem mom2_nonneg (x w : Fin m → ℝ) (hξ : IsDesign x w) : 0 ≤ mom2 x w := by
  unfold mom2; exact Finset.sum_nonneg (fun i _ => mul_nonneg (hξ.w_nonneg i) (sq_nonneg _))

theorem sq_le_one_of_mem {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : t ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := ht; nlinarith

theorem mom2_le_one (x w : Fin m → ℝ) (hξ : IsDesign x w) : mom2 x w ≤ 1 := by
  unfold mom2
  calc ∑ i, w i * x i ^ 2 ≤ ∑ i, w i * 1 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (sq_le_one_of_mem (hξ.x_mem i))
          (hξ.w_nonneg i))
    _ = 1 := by simp [hξ.w_sum]

/-- det M(xi) = Var_xi(X) = sum w_i (x_i - mu_1)^2. -/
theorem det_infoLin_eq_var (x w : Fin m → ℝ) (hξ : IsDesign x w) :
    (infoLin x w).det = ∑ i, w i * (x i - mom1 x w) ^ 2 := by
  rw [det_infoLin]
  have e : ∀ i, w i * (x i - mom1 x w) ^ 2
      = w i * x i ^ 2 - 2 * mom1 x w * (w i * x i) + mom1 x w ^ 2 * w i := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hξ.w_sum]
  unfold mom1 mom2; ring

theorem det_infoLin_nonneg (x w : Fin m → ℝ) (hξ : IsDesign x w) : 0 ≤ (infoLin x w).det := by
  rw [det_infoLin_eq_var x w hξ]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hξ.w_nonneg i) (sq_nonneg _))

theorem mom1_sq_le_mom2 (x w : Fin m → ℝ) (hξ : IsDesign x w) : mom1 x w ^ 2 ≤ mom2 x w := by
  have := det_infoLin_nonneg x w hξ; rw [det_infoLin] at this; linarith

/-- D-optimality bound: det M(xi) ≤ 1 on [-1, 1]. -/
theorem det_infoLin_le_one (x w : Fin m → ℝ) (hξ : IsDesign x w) : (infoLin x w).det ≤ 1 := by
  rw [det_infoLin]; nlinarith [mom2_le_one x w hξ, sq_nonneg (mom1 x w)]

/-- The D-optimum is attained exactly when mu_1 = 0 and mu_2 = 1. -/
theorem det_infoLin_eq_one_iff (x w : Fin m → ℝ) (hξ : IsDesign x w) :
    (infoLin x w).det = 1 ↔ mom1 x w = 0 ∧ mom2 x w = 1 := by
  rw [det_infoLin]
  have h2 := mom2_le_one x w hξ
  constructor
  · intro h
    have hm : mom1 x w ^ 2 = 0 := by nlinarith [sq_nonneg (mom1 x w)]
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hm, by nlinarith [sq_nonneg (mom1 x w)]⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]; ring

/-- mu_2 = 1 forces every support point of positive weight to be an endpoint ±1. -/
theorem endpoint_of_mom2_eq_one (x w : Fin m → ℝ) (hξ : IsDesign x w) (h : mom2 x w = 1)
    (i : Fin m) (hi : w i ≠ 0) : x i = 1 ∨ x i = -1 := by
  have hsum : ∑ j, w j * (1 - x j ^ 2) = 0 := by
    have e : ∀ j, w j * (1 - x j ^ 2) = w j - w j * x j ^ 2 := fun j => by ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib, hξ.w_sum]
    unfold mom2 at h; linarith
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ w j * (1 - x j ^ 2) :=
    fun j _ => mul_nonneg (hξ.w_nonneg j) (by linarith [sq_le_one_of_mem (hξ.x_mem j)])
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_univ _)
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd h1 hi
  · have : (x i - 1) * (x i + 1) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 this with h3 | h3
    · left; linarith
    · right; linarith

/-- At the D-optimum exactly half of the mass sits at +1 and half at -1. -/
theorem D_opt_weights (x w : Fin m → ℝ) (hξ : IsDesign x w) (h : (infoLin x w).det = 1) :
    ∑ i ∈ Finset.univ.filter (fun i => x i = 1), w i = 1 / 2 ∧
      ∑ i ∈ Finset.univ.filter (fun i => x i = -1), w i = 1 / 2 := by
  obtain ⟨h1, h2⟩ := (det_infoLin_eq_one_iff x w hξ).1 h
  have hp : ∀ i, (if x i = 1 then w i else 0) = w i * (1 + x i) / 2 := by
    intro i
    by_cases hw : w i = 0
    · simp [hw]
    · rcases endpoint_of_mom2_eq_one x w hξ h2 i hw with hx | hx <;> rw [hx] <;> norm_num
  have hm : ∀ i, (if x i = -1 then w i else 0) = w i * (1 - x i) / 2 := by
    intro i
    by_cases hw : w i = 0
    · simp [hw]
    · rcases endpoint_of_mom2_eq_one x w hξ h2 i hw with hx | hx <;> rw [hx] <;> norm_num
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [hp, hm]
  constructor
  · rw [← Finset.sum_div]
    have e : ∑ i, w i * (1 + x i) = ∑ i, w i + mom1 x w := by
      unfold mom1; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    rw [e, hξ.w_sum, h1]; norm_num
  · rw [← Finset.sum_div]
    have e : ∑ i, w i * (1 - x i) = ∑ i, w i - mom1 x w := by
      unfold mom1; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    rw [e, hξ.w_sum, h1]; norm_num

/-- Two-point design with mass p at -1 and 1 - p at +1. -/
def twoPtX : Fin 2 → ℝ := ![-1, 1]
def twoPtW (p : ℝ) : Fin 2 → ℝ := ![p, 1 - p]

theorem twoPt_isDesign (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsDesign twoPtX (twoPtW p) := by
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i <;> simp [twoPtW] <;> linarith
  · simp [twoPtW, Fin.sum_univ_two]
  · fin_cases i <;> simp [twoPtX]

theorem twoPt_det (p : ℝ) : (infoLin twoPtX (twoPtW p)).det = 4 * p * (1 - p) := by
  rw [det_infoLin]; simp [mom1, mom2, twoPtX, twoPtW, Fin.sum_univ_two]; ring

/-- Exact D-optimality on [-1, 1]: the 50/50 endpoint design is the unique D-optimal
two-point endpoint design. -/
theorem twoPt_det_eq_one_iff (p : ℝ) : (infoLin twoPtX (twoPtW p)).det = 1 ↔ p = 1 / 2 := by
  rw [twoPt_det]
  constructor
  · intro h
    have : (2 * p - 1) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  · rintro rfl; norm_num

/-- Inverse of the information matrix (det ≠ 0). -/
def invLin (x w : Fin m → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (mom2 x w - mom1 x w ^ 2)) • !![mom2 x w, -mom1 x w; -mom1 x w, 1]

theorem infoLin_mul_invLin (x w : Fin m → ℝ) (h : (infoLin x w).det ≠ 0) :
    infoLin x w * invLin x w = 1 := by
  rw [det_infoLin] at h
  unfold infoLin invLin
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem inv_infoLin (x w : Fin m → ℝ) (h : (infoLin x w).det ≠ 0) :
    (infoLin x w)⁻¹ = invLin x w := Matrix.inv_eq_right_inv (infoLin_mul_invLin x w h)

/-- A-criterion: tr M(xi)^{-1} = (1 + mu_2) / (mu_2 - mu_1^2). -/
theorem trace_inv_infoLin (x w : Fin m → ℝ) (h : (infoLin x w).det ≠ 0) :
    ((infoLin x w)⁻¹).trace = (1 + mom2 x w) / (mom2 x w - mom1 x w ^ 2) := by
  rw [inv_infoLin x w h, Matrix.trace_fin_two]
  unfold invLin
  simp
  ring

/-- Exact A-optimality on [-1, 1]: tr M(xi)^{-1} ≥ 2. -/
theorem trace_inv_infoLin_ge_two (x w : Fin m → ℝ) (hξ : IsDesign x w)
    (h : 0 < (infoLin x w).det) : 2 ≤ ((infoLin x w)⁻¹).trace := by
  rw [trace_inv_infoLin x w h.ne']
  rw [det_infoLin] at h
  rw [le_div_iff₀ h]
  nlinarith [mom2_le_one x w hξ, sq_nonneg (mom1 x w)]

/-- A-optimum attained iff mu_1 = 0 and mu_2 = 1 (the same 50/50 endpoint design). -/
theorem trace_inv_infoLin_eq_two_iff (x w : Fin m → ℝ) (hξ : IsDesign x w)
    (h : 0 < (infoLin x w).det) : ((infoLin x w)⁻¹).trace = 2 ↔ mom1 x w = 0 ∧ mom2 x w = 1 := by
  rw [trace_inv_infoLin x w h.ne']
  rw [det_infoLin] at h
  rw [div_eq_iff h.ne']
  have h2 := mom2_le_one x w hξ
  constructor
  · intro he
    have hm : mom1 x w ^ 2 = 0 := by nlinarith [sq_nonneg (mom1 x w)]
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hm, by nlinarith [sq_nonneg (mom1 x w)]⟩
  · rintro ⟨h1, h3⟩; rw [h1, h3]; ring

/-- Standardised prediction variance d(t, xi) = f(t)^T M(xi)^{-1} f(t), f(t) = (1, t). -/
def dLin (x w : Fin m → ℝ) (t : ℝ) : ℝ := dotProduct ![1, t] (Matrix.mulVec (infoLin x w)⁻¹ ![1, t])

theorem dLin_eq (x w : Fin m → ℝ) (h : (infoLin x w).det ≠ 0) (t : ℝ) :
    dLin x w t = (mom2 x w - 2 * mom1 x w * t + t ^ 2) / (mom2 x w - mom1 x w ^ 2) := by
  have hX := h
  rw [det_infoLin] at hX
  unfold dLin
  rw [inv_infoLin x w h]
  unfold invLin
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  field_simp
  ring

/-- Equivalence-theorem identity: sum_i w_i d(x_i, xi) = p = 2 for every non-singular design. -/
theorem sum_w_dLin (x w : Fin m → ℝ) (hξ : IsDesign x w) (h : (infoLin x w).det ≠ 0) :
    ∑ i, w i * dLin x w (x i) = 2 := by
  have hX := h
  rw [det_infoLin] at hX
  simp only [dLin_eq x w h]
  have e : ∀ i, w i * ((mom2 x w - 2 * mom1 x w * x i + x i ^ 2) / (mom2 x w - mom1 x w ^ 2))
      = (mom2 x w * w i - 2 * mom1 x w * (w i * x i) + w i * x i ^ 2)
        / (mom2 x w - mom1 x w ^ 2) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hξ.w_sum, div_eq_iff hX]
  unfold mom1 mom2; ring

/-- Kiefer-Wolfowitz lower bound: some support point has d(x_i, xi) ≥ 2. -/
theorem exists_dLin_ge_two (x w : Fin m → ℝ) (hξ : IsDesign x w) (h : (infoLin x w).det ≠ 0) :
    ∃ i, 2 ≤ dLin x w (x i) := by
  by_contra hne
  simp only [not_exists, not_le] at hne
  have hpos : ∃ i, 0 < w i := by
    by_contra hz
    simp only [not_exists, not_lt] at hz
    have : ∑ i, w i ≤ 0 := Finset.sum_nonpos (fun i _ => hz i)
    rw [hξ.w_sum] at this; linarith
  obtain ⟨i0, hi0⟩ := hpos
  have hlt : ∑ i, w i * dLin x w (x i) < ∑ i, w i * 2 := by
    apply Finset.sum_lt_sum
    · intro i _; exact mul_le_mul_of_nonneg_left (hne i).le (hξ.w_nonneg i)
    · exact ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hne i0) hi0⟩
  rw [sum_w_dLin x w hξ h, ← Finset.sum_mul, hξ.w_sum] at hlt
  linarith

/-- G-optimality: every non-singular design has max(d(-1), d(1)) ≥ 2. -/
theorem dLin_endpoints_sum (x w : Fin m → ℝ) (hξ : IsDesign x w) (h : 0 < (infoLin x w).det) :
    4 ≤ dLin x w 1 + dLin x w (-1) := by
  rw [dLin_eq x w h.ne', dLin_eq x w h.ne']
  rw [det_infoLin] at h
  rw [← add_div, le_div_iff₀ h]
  nlinarith [mom2_le_one x w hξ, sq_nonneg (mom1 x w)]

theorem dLin_max_endpoint_ge_two (x w : Fin m → ℝ) (hξ : IsDesign x w)
    (h : 0 < (infoLin x w).det) : 2 ≤ max (dLin x w 1) (dLin x w (-1)) := by
  have := dLin_endpoints_sum x w hξ h
  rcases le_total (dLin x w 1) (dLin x w (-1)) with h1 | h1
  · rw [max_eq_right h1]; linarith
  · rw [max_eq_left h1]; linarith

/-- At the D-optimal design d(t, xi*) = 1 + t^2. -/
theorem dLin_opt (x w : Fin m → ℝ) (h1 : mom1 x w = 0) (h2 : mom2 x w = 1) (t : ℝ) :
    dLin x w t = 1 + t ^ 2 := by
  have hd : (infoLin x w).det ≠ 0 := by rw [det_infoLin, h1, h2]; norm_num
  rw [dLin_eq x w hd, h1, h2]; ring

/-- Kiefer-Wolfowitz check: d(t, xi*) ≤ 2 = p on [-1, 1]. -/
theorem dLin_opt_le_two (x w : Fin m → ℝ) (h1 : mom1 x w = 0) (h2 : mom2 x w = 1) (t : ℝ)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : dLin x w t ≤ 2 := by
  rw [dLin_opt x w h1 h2]; linarith [sq_le_one_of_mem ht]

theorem dLin_opt_eq_two_iff (x w : Fin m → ℝ) (h1 : mom1 x w = 0) (h2 : mom2 x w = 1) (t : ℝ) :
    dLin x w t = 2 ↔ t = 1 ∨ t = -1 := by
  rw [dLin_opt x w h1 h2]
  constructor
  · intro h
    have : (t - 1) * (t + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h3 | h3
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- E-criterion: smallest eigenvalue of [[1, mu_1], [mu_1, mu_2]]. -/
def eigMinLin (x w : Fin m → ℝ) : ℝ :=
  ((1 + mom2 x w) - Real.sqrt ((1 - mom2 x w) ^ 2 + 4 * mom1 x w ^ 2)) / 2

/-- Largest eigenvalue. -/
def eigMaxLin (x w : Fin m → ℝ) : ℝ :=
  ((1 + mom2 x w) + Real.sqrt ((1 - mom2 x w) ^ 2 + 4 * mom1 x w ^ 2)) / 2

/-- eigMinLin is an eigenvalue: det(M - lambda I) = 0. -/
theorem eigMinLin_charpoly (x w : Fin m → ℝ) :
    (infoLin x w - eigMinLin x w • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  rw [Matrix.det_fin_two]
  have hs := Real.sq_sqrt (show 0 ≤ (1 - mom2 x w) ^ 2 + 4 * mom1 x w ^ 2 by positivity)
  simp [infoLin, eigMinLin]
  nlinarith [hs]

theorem eigMinLin_le_eigMaxLin (x w : Fin m → ℝ) : eigMinLin x w ≤ eigMaxLin x w := by
  unfold eigMinLin eigMaxLin
  have := Real.sqrt_nonneg ((1 - mom2 x w) ^ 2 + 4 * mom1 x w ^ 2)
  linarith

theorem eig_sum (x w : Fin m → ℝ) : eigMinLin x w + eigMaxLin x w = (infoLin x w).trace := by
  unfold eigMinLin eigMaxLin infoLin; rw [Matrix.trace_fin_two]; simp; ring

theorem eig_prod (x w : Fin m → ℝ) : eigMinLin x w * eigMaxLin x w = (infoLin x w).det := by
  have hs := Real.sq_sqrt (show 0 ≤ (1 - mom2 x w) ^ 2 + 4 * mom1 x w ^ 2 by positivity)
  rw [det_infoLin]
  unfold eigMinLin eigMaxLin
  nlinarith [hs]

/-- Exact E-optimality on [-1, 1]: lambda_min ≤ 1. -/
theorem eigMinLin_le_one (x w : Fin m → ℝ) (hξ : IsDesign x w) : eigMinLin x w ≤ 1 := by
  unfold eigMinLin
  have h2 := mom2_le_one x w hξ
  have := Real.sqrt_nonneg ((1 - mom2 x w) ^ 2 + 4 * mom1 x w ^ 2)
  linarith

/-- lambda_min = 1 iff mu_1 = 0 and mu_2 = 1. -/
theorem eigMinLin_eq_one_iff (x w : Fin m → ℝ) (hξ : IsDesign x w) :
    eigMinLin x w = 1 ↔ mom1 x w = 0 ∧ mom2 x w = 1 := by
  have h2 := mom2_le_one x w hξ
  constructor
  · intro h
    unfold eigMinLin at h
    have hsq : Real.sqrt ((1 - mom2 x w) ^ 2 + 4 * mom1 x w ^ 2) = mom2 x w - 1 := by linarith
    have hnn := Real.sqrt_nonneg ((1 - mom2 x w) ^ 2 + 4 * mom1 x w ^ 2)
    have hm2 : mom2 x w = 1 := by linarith
    rw [hm2, sub_self, Real.sqrt_eq_zero (by positivity)] at hsq
    have : mom1 x w ^ 2 = 0 := by nlinarith
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this, hm2⟩
  · rintro ⟨h1, h3⟩
    unfold eigMinLin
    rw [h1, h3]; norm_num

end LinearDesign

/-! ## 7. Optimal design for quadratic regression on [-1, 1] -/

section QuadDesign

variable {m : ℕ}

/-- Moments mu_j = sum_i w_i x_i^j. -/
def momQ (x w : Fin m → ℝ) (j : ℕ) : ℝ := ∑ i, w i * x i ^ j

/-- Information matrix of f(x) = (1, x, x^2): the Hankel moment matrix. -/
def infoQ (x w : Fin m → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![momQ x w 0, momQ x w 1, momQ x w 2; momQ x w 1, momQ x w 2, momQ x w 3;
    momQ x w 2, momQ x w 3, momQ x w 4]

/-- The symmetric three-point design: (1 - w)/2 at -1, w at 0, (1 - w)/2 at +1. -/
def symX : Fin 3 → ℝ := ![-1, 0, 1]
def symW (w : ℝ) : Fin 3 → ℝ := ![(1 - w) / 2, w, (1 - w) / 2]

theorem symW_isDesign (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) : IsDesign symX (symW w) := by
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i <;> simp [symW] <;> linarith
  · simp [symW, Fin.sum_univ_three]; ring
  · fin_cases i <;> simp [symX]

/-- The symmetric design has mu_1 = mu_3 = 0 and mu_2 = mu_4 = 1 - w. -/
theorem infoQ_sym (w : ℝ) :
    infoQ symX (symW w) = !![1, 0, 1 - w; 0, 1 - w, 0; 1 - w, 0, 1 - w] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [infoQ, momQ, symX, symW, Fin.sum_univ_three] <;> ring

/-- Exact determinant det M(w) = w (1 - w)^2. -/
theorem det_infoQ_sym (w : ℝ) : (infoQ symX (symW w)).det = w * (1 - w) ^ 2 := by
  rw [infoQ_sym, Matrix.det_fin_three]
  simp
  ring

/-- The D-optimality certificate 4/27 - w (1 - w)^2 = (3 w - 1)^2 (4 - 3 w) / 27. -/
theorem quad_D_certificate (w : ℝ) : 4 / 27 - w * (1 - w) ^ 2 = (3 * w - 1) ^ 2 * (4 - 3 * w) / 27 := by
  ring

/-- Exact D-optimality: det M(w) ≤ 4/27 on [0, 1]. -/
theorem det_infoQ_sym_le (w : ℝ) (h1 : w ≤ 1) : (infoQ symX (symW w)).det ≤ 4 / 27 := by
  rw [det_infoQ_sym]
  have := quad_D_certificate w
  have : 0 ≤ (3 * w - 1) ^ 2 * (4 - 3 * w) / 27 := by
    apply div_nonneg _ (by norm_num); exact mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- The D-optimum is unique: equal weights 1/3 at -1, 0, +1. -/
theorem det_infoQ_sym_eq_iff (w : ℝ) (h1 : w ≤ 1) :
    (infoQ symX (symW w)).det = 4 / 27 ↔ w = 1 / 3 := by
  rw [det_infoQ_sym]
  constructor
  · intro h
    have hc := quad_D_certificate w
    have h0 : (3 * w - 1) ^ 2 * (4 - 3 * w) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h2 | h2
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2; linarith
    · linarith
  · rintro rfl; norm_num

theorem symW_third : symW (1 / 3) = ![1 / 3, 1 / 3, 1 / 3] := by
  ext i; fin_cases i <;> simp [symW] <;> norm_num

/-- Inverse of the symmetric information matrix (0 < w < 1). -/
def invQ (w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / w, 0, -1 / w; 0, 1 / (1 - w), 0; -1 / w, 0, 1 / ((1 - w) * w)]

theorem infoQ_sym_mul_invQ (w : ℝ) (h0 : 0 < w) (h1 : w < 1) :
    infoQ symX (symW w) * invQ w = 1 := by
  have hw : w ≠ 0 := h0.ne'
  have ha : 1 - w ≠ 0 := by linarith
  rw [infoQ_sym]
  unfold invQ
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

theorem inv_infoQ_sym (w : ℝ) (h0 : 0 < w) (h1 : w < 1) :
    (infoQ symX (symW w))⁻¹ = invQ w := Matrix.inv_eq_right_inv (infoQ_sym_mul_invQ w h0 h1)

/-- A-criterion of the symmetric design: tr M(w)^{-1} = 2 / (w (1 - w)). -/
theorem trace_inv_infoQ_sym (w : ℝ) (h0 : 0 < w) (h1 : w < 1) :
    ((infoQ symX (symW w))⁻¹).trace = 2 / (w * (1 - w)) := by
  have hw : w ≠ 0 := h0.ne'
  have ha : 1 - w ≠ 0 := by linarith
  rw [inv_infoQ_sym w h0 h1, Matrix.trace_fin_three]
  unfold invQ
  simp
  field_simp
  ring

/-- A-optimality among symmetric designs: tr M(w)^{-1} ≥ 8 with equality iff w = 1/2. -/
theorem trace_inv_infoQ_sym_ge (w : ℝ) (h0 : 0 < w) (h1 : w < 1) :
    8 ≤ ((infoQ symX (symW w))⁻¹).trace := by
  rw [trace_inv_infoQ_sym w h0 h1, le_div_iff₀ (by nlinarith)]
  nlinarith [sq_nonneg (2 * w - 1)]

theorem trace_inv_infoQ_sym_eq_iff (w : ℝ) (h0 : 0 < w) (h1 : w < 1) :
    ((infoQ symX (symW w))⁻¹).trace = 8 ↔ w = 1 / 2 := by
  rw [trace_inv_infoQ_sym w h0 h1, div_eq_iff (by nlinarith)]
  constructor
  · intro h
    have : (2 * w - 1) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  · rintro rfl; norm_num

/-- The D-optimal design has trace 9, the A-optimal one trace 8. -/
theorem trace_inv_infoQ_third : ((infoQ symX (symW (1 / 3)))⁻¹).trace = 9 := by
  rw [trace_inv_infoQ_sym _ (by norm_num) (by norm_num)]; norm_num

theorem trace_inv_infoQ_half : ((infoQ symX (symW (1 / 2)))⁻¹).trace = 8 := by
  rw [trace_inv_infoQ_sym _ (by norm_num) (by norm_num)]; norm_num

/-- A-optimality differs from D-optimality for quadratic regression. -/
theorem A_opt_beats_D_opt :
    ((infoQ symX (symW (1 / 2)))⁻¹).trace < ((infoQ symX (symW (1 / 3)))⁻¹).trace := by
  rw [trace_inv_infoQ_third, trace_inv_infoQ_half]; norm_num

theorem D_opt_beats_A_opt :
    (infoQ symX (symW (1 / 2))).det < (infoQ symX (symW (1 / 3))).det := by
  rw [det_infoQ_sym, det_infoQ_sym]; norm_num

/-- Standardised prediction variance d(t, w) = f(t)^T M(w)^{-1} f(t), f(t) = (1, t, t^2). -/
def dQ (w t : ℝ) : ℝ :=
  dotProduct ![1, t, t ^ 2] (Matrix.mulVec (infoQ symX (symW w))⁻¹ ![1, t, t ^ 2])

theorem dQ_eq (w t : ℝ) (h0 : 0 < w) (h1 : w < 1) :
    dQ w t = 1 / w - 2 * t ^ 2 / w + t ^ 2 / (1 - w) + t ^ 4 / ((1 - w) * w) := by
  have hw : w ≠ 0 := h0.ne'
  have ha : 1 - w ≠ 0 := by linarith
  unfold dQ
  rw [inv_infoQ_sym w h0 h1]
  unfold invQ
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  field_simp
  ring

/-- At the D-optimum w = 1/3: d(t) = 3 - (9/2) t^2 + (9/2) t^4. -/
theorem dQ_third (t : ℝ) : dQ (1 / 3) t = 3 - 9 / 2 * t ^ 2 + 9 / 2 * t ^ 4 := by
  rw [dQ_eq _ _ (by norm_num) (by norm_num)]; ring

/-- Kiefer-Wolfowitz check: d(t, xi*) = 3 - (9/2) t^2 (1 - t^2) ≤ 3 = p on [-1, 1]. -/
theorem dQ_third_le (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : dQ (1 / 3) t ≤ 3 := by
  rw [dQ_third]
  have h := sq_le_one_of_mem ht
  nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (sub_nonneg.2 h)]

/-- Equality holds exactly at the support points -1, 0, +1. -/
theorem dQ_third_eq_iff (t : ℝ) : dQ (1 / 3) t = 3 ↔ t = -1 ∨ t = 0 ∨ t = 1 := by
  rw [dQ_third]
  constructor
  · intro h
    have : t ^ 2 * ((t - 1) * (t + 1)) = 0 := by linear_combination 2 / 9 * h
    rcases mul_eq_zero.1 this with h1 | h1
    · right; left; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · right; right; linarith
      · left; linarith
  · rintro (rfl | rfl | rfl) <;> norm_num

theorem dQ_zero (w : ℝ) (h0 : 0 < w) (h1 : w < 1) : dQ w 0 = 1 / w := by
  rw [dQ_eq w 0 h0 h1]; ring

theorem dQ_one (w : ℝ) (h0 : 0 < w) (h1 : w < 1) : dQ w 1 = 2 / (1 - w) := by
  have hw : w ≠ 0 := h0.ne'
  have ha : 1 - w ≠ 0 := by linarith
  rw [dQ_eq w 1 h0 h1]; field_simp; ring

theorem dQ_neg_one (w : ℝ) (h0 : 0 < w) (h1 : w < 1) : dQ w (-1) = 2 / (1 - w) := by
  have hw : w ≠ 0 := h0.ne'
  have ha : 1 - w ≠ 0 := by linarith
  rw [dQ_eq w (-1) h0 h1]; field_simp; ring

/-- Equivalence-theorem identity: sum_i w_i d(x_i) = p = 3 for every symmetric design. -/
theorem sum_w_dQ (w : ℝ) (h0 : 0 < w) (h1 : w < 1) :
    ∑ i, symW w i * dQ w (symX i) = 3 := by
  have hw : w ≠ 0 := h0.ne'
  have ha : 1 - w ≠ 0 := by linarith
  simp only [Fin.sum_univ_three, symW, symX]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [dQ_neg_one w h0 h1, dQ_zero w h0 h1, dQ_one w h0 h1]
  field_simp
  ring

/-- G-optimality among symmetric designs: max(d(0), d(1)) ≥ 3 = p. -/
theorem dQ_max_ge_three (w : ℝ) (h0 : 0 < w) (h1 : w < 1) : 3 ≤ max (dQ w 0) (dQ w 1) := by
  rw [dQ_zero w h0 h1, dQ_one w h0 h1]
  by_cases hw : w ≤ 1 / 3
  · apply le_max_of_le_left
    rw [le_div_iff₀ h0]; linarith
  · apply le_max_of_le_right
    rw [le_div_iff₀ (by linarith)]; linarith

/-- The G-optimum max d = 3 is attained only at w = 1/3 (Kiefer-Wolfowitz: D = G). -/
theorem dQ_max_eq_three_iff (w : ℝ) (h0 : 0 < w) (h1 : w < 1) :
    max (dQ w 0) (dQ w 1) = 3 ↔ w = 1 / 3 := by
  rw [dQ_zero w h0 h1, dQ_one w h0 h1]
  constructor
  · intro h
    have ha := le_max_left (1 / w) (2 / (1 - w))
    have hb := le_max_right (1 / w) (2 / (1 - w))
    rw [h] at ha hb
    rw [div_le_iff₀ h0] at ha
    rw [div_le_iff₀ (by linarith)] at hb
    linarith
  · rintro rfl; norm_num

end QuadDesign

/-! ## 8. Concrete verified examples -/

section Examples

/-- Coefficient recovery: the half-effects of a Walsh expansion are its coefficients. -/
theorem beta_walsh {k : ℕ} (c : Finset (Fin k) → ℝ) (T : Finset (Fin k)) :
    beta T (fun x => ∑ S, c S * chi S x) = c T := by
  unfold beta
  have h : ∑ x, chi T x * ∑ S, c S * chi S x = ∑ S, c S * ∑ x, chi T x * chi S x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    apply Finset.sum_congr rfl; intro x _; ring
  rw [h]
  simp only [sum_chi_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp

/-- 2 × 2 CRD example: groups (1, 3) and (5, 7). -/
def exCRD : Fin 2 → Fin 2 → ℝ := ![![1, 3], ![5, 7]]

theorem ex_crd_grand : grandMean exCRD = 4 := by
  unfold grandMean exCRD; simp [Fin.sum_univ_two]; norm_num

theorem ex_crd_sst : sst exCRD = 20 := by
  unfold sst; rw [ex_crd_grand]; simp [exCRD, Fin.sum_univ_two]; norm_num

theorem ex_crd_ssb : ssb exCRD = 16 := by
  unfold ssb grpMean mean; rw [ex_crd_grand]; simp [exCRD, Fin.sum_univ_two]; norm_num

theorem ex_crd_ssw : ssw exCRD = 4 := by
  unfold ssw grpMean mean; simp [exCRD, Fin.sum_univ_two]; norm_num

/-- The decomposition 20 = 16 + 4. -/
theorem ex_crd_decomp : sst exCRD = ssb exCRD + ssw exCRD := sst_eq_ssb_add_ssw exCRD (by norm_num)

theorem ex_crd_F : fRatio exCRD = 8 := by
  unfold fRatio msb msw; rw [ex_crd_ssb, ex_crd_ssw]; norm_num

theorem ex_crd_rSq : rSq exCRD = 4 / 5 := by
  unfold rSq; rw [ex_crd_ssb, ex_crd_sst]; norm_num

/-- 2 × 2 RCBD example: treatments are rows (1, 4) and (3, 8), blocks are columns. -/
def exRCBD : Fin 2 → Fin 2 → ℝ := ![![1, 4], ![3, 8]]

theorem ex_rcbd_grand : grandMean exRCBD = 4 := by
  unfold grandMean exRCBD; simp [Fin.sum_univ_two]; norm_num

theorem ex_rcbd_sst : sst exRCBD = 26 := by
  unfold sst; rw [ex_rcbd_grand]; simp [exRCBD, Fin.sum_univ_two]; norm_num

theorem ex_rcbd_sstr : sstr exRCBD = 9 := by
  unfold sstr ssb grpMean mean; rw [ex_rcbd_grand]; simp [exRCBD, Fin.sum_univ_two]; norm_num

theorem ex_rcbd_ssbl : ssbl exRCBD = 16 := by
  unfold ssbl blkMean mean; rw [ex_rcbd_grand]; simp [exRCBD, Fin.sum_univ_two]; norm_num

theorem ex_rcbd_sse : sse exRCBD = 1 := by
  unfold sse blkMean grpMean mean; rw [ex_rcbd_grand]; simp [exRCBD, Fin.sum_univ_two]; norm_num

theorem ex_rcbd_decomp : sst exRCBD = sstr exRCBD + ssbl exRCBD + sse exRCBD :=
  sst_eq_rcbd exRCBD (by norm_num) (by norm_num)

/-- Relative efficiency 6: the CRD would need six times as many replicates. -/
theorem ex_rcbd_relEff : relEff 2 2 (msbl exRCBD) (mse exRCBD) = 6 := by
  unfold relEff msbl mse; rw [ex_rcbd_ssbl, ex_rcbd_sse]; norm_num

theorem ex_rcbd_relEff_gt_one : 1 < relEff 2 2 (msbl exRCBD) (mse exRCBD) := by
  rw [ex_rcbd_relEff]; norm_num

/-- 2^2 factorial example y = 10 + 3 A + 2 B + A B in ±1 coding. -/
def exFact (x : Fin 2 → Bool) : ℝ := 10 + 3 * sgn (x 0) + 2 * sgn (x 1) + sgn (x 0) * sgn (x 1)

def exCoef (S : Finset (Fin 2)) : ℝ :=
  if S = ∅ then 10 else if S = {0} then 3 else if S = {1} then 2 else 1

theorem univ_finset_fin_two :
    (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide

theorem exFact_walsh : exFact = fun x => ∑ S, exCoef S * chi S x := by
  funext x
  rw [univ_finset_fin_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h01 : chi {0, 1} x = sgn (x 0) * sgn (x 1) := by
    unfold chi; rw [Finset.prod_pair (by decide)]
  rw [h01, chi_singleton, chi_singleton, chi_empty]
  have h1 : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
  have h2 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have h3 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  simp [exCoef, exFact, h1, h2, h3]
  ring

theorem ex_eff_A : eff {0} exFact = 6 := by
  unfold eff; rw [exFact_walsh, beta_walsh]; simp [exCoef]; norm_num

theorem ex_eff_B : eff {1} exFact = 4 := by
  unfold eff; rw [exFact_walsh, beta_walsh]; simp [exCoef]; norm_num

theorem ex_eff_AB : eff {0, 1} exFact = 2 := by
  unfold eff; rw [exFact_walsh, beta_walsh]
  have h1 : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
  have h2 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have h3 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  simp [exCoef, h1, h2, h3]

theorem ex_fact_mean : beta ∅ exFact = 10 := by
  rw [exFact_walsh, beta_walsh]; simp [exCoef]

/-- Parseval check: corrected SS = 2^2 (3^2 + 2^2 + 1^2) = 56. -/
theorem ex_fact_parseval : ∑ x, (exFact x - beta ∅ exFact) ^ 2 = 56 := by
  rw [parseval_centered]
  have hU : (Finset.univ.erase ∅ : Finset (Finset (Fin 2))) = {{0}, {1}, {0, 1}} := by decide
  rw [hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [exFact_walsh, beta_walsh, beta_walsh, beta_walsh]
  have h1 : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
  have h2 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have h3 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  simp [exCoef, h1, h2, h3]
  norm_num

/-- 2^(3-1) half fraction with I = ABC: four runs, and A is aliased with BC. -/
def wordABC : Finset (Fin 3) := {0, 1, 2}

theorem ex_half_card : (halfFrac wordABC).card = 4 := by
  rw [card_halfFrac wordABC (by decide)]; norm_num

theorem ex_A_alias_BC : ∀ x ∈ halfFrac wordABC, chi {0} x = chi {1, 2} x := by
  intro x hx
  rw [alias_exact wordABC {0} x hx]
  have h : symmDiff ({0} : Finset (Fin 3)) wordABC = {1, 2} := by decide
  rw [h]

theorem ex_ABC_resolution_III : wordABC.card = 3 := by decide

/-- Linear regression: the 50/50 endpoint design has det 1, trace 2 and max d = 2. -/
theorem ex_lin_mom1 : mom1 twoPtX (twoPtW (1 / 2)) = 0 := by
  norm_num [mom1, twoPtX, twoPtW, Fin.sum_univ_two]

theorem ex_lin_mom2 : mom2 twoPtX (twoPtW (1 / 2)) = 1 := by
  norm_num [mom2, twoPtX, twoPtW, Fin.sum_univ_two]

theorem ex_lin_det : (infoLin twoPtX (twoPtW (1 / 2))).det = 1 := by
  rw [twoPt_det]; norm_num

theorem ex_lin_trace : ((infoLin twoPtX (twoPtW (1 / 2)))⁻¹).trace = 2 := by
  rw [trace_inv_infoLin _ _ (by rw [ex_lin_det]; norm_num), ex_lin_mom1, ex_lin_mom2]; norm_num

theorem ex_lin_d_one : dLin twoPtX (twoPtW (1 / 2)) 1 = 2 := by
  rw [dLin_opt _ _ ex_lin_mom1 ex_lin_mom2]; norm_num

theorem ex_lin_d_le : ∀ t ∈ Set.Icc (-1 : ℝ) 1, dLin twoPtX (twoPtW (1 / 2)) t ≤ 2 :=
  fun t ht => dLin_opt_le_two _ _ ex_lin_mom1 ex_lin_mom2 t ht

theorem ex_lin_eigMin : eigMinLin twoPtX (twoPtW (1 / 2)) = 1 := by
  unfold eigMinLin; rw [ex_lin_mom1, ex_lin_mom2]; norm_num

/-- Lopsided 3/4 - 1/4 endpoint design: det 3/4 < 1. -/
theorem ex_lin_lopsided : (infoLin twoPtX (twoPtW (1 / 4))).det = 3 / 4 := by
  rw [twoPt_det]; norm_num

/-- Quadratic regression: D-optimal w = 1/3 (det 4/27, max d = 3, trace 9) versus A-optimal
w = 1/2 (trace 8, det 1/8). -/
theorem ex_quad_det_third : (infoQ symX (symW (1 / 3))).det = 4 / 27 := by
  rw [det_infoQ_sym]; norm_num

theorem ex_quad_det_half : (infoQ symX (symW (1 / 2))).det = 1 / 8 := by
  rw [det_infoQ_sym]; norm_num

theorem ex_quad_d_third_one : dQ (1 / 3) 1 = 3 := by rw [dQ_third]; norm_num

theorem ex_quad_d_third_zero : dQ (1 / 3) 0 = 3 := by rw [dQ_third]; norm_num

theorem ex_quad_d_third_half : dQ (1 / 3) (1 / 2) = 69 / 32 := by rw [dQ_third]; norm_num

theorem ex_quad_d_half_zero : dQ (1 / 2) 0 = 2 := by
  rw [dQ_zero _ (by norm_num) (by norm_num)]; norm_num

theorem ex_quad_d_half_one : dQ (1 / 2) 1 = 4 := by
  rw [dQ_one _ (by norm_num) (by norm_num)]; norm_num

theorem ex_quad_traces :
    ((infoQ symX (symW (1 / 2)))⁻¹).trace = 8 ∧ ((infoQ symX (symW (1 / 3)))⁻¹).trace = 9 :=
  ⟨trace_inv_infoQ_half, trace_inv_infoQ_third⟩

end Examples

end

end StatKit.ExperimentalDesign
