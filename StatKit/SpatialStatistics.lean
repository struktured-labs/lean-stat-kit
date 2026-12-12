import StatKit.QueueingTheory

/-!
# StatKit.SpatialStatistics: semivariograms, variogram models, kriging, Moran's I / Geary's C,
Ripley's K / Besag's L

Geostatistics and spatial statistics, stated exactly. Section 1: the semivariogram
gamma(h) = C(0) - C(h) of a stationary covariance (gamma(0) = 0, symmetry, the Cauchy-Schwarz bound
|C(h)| <= C(0) from a PSD 2 x 2 covariance, 0 <= gamma <= 2 C(0)), the variogram matrix
gamma_ij = Var(Z_i - Z_j) / 2 with nonnegative entries and conditional negative definiteness
(sum a_i a_j gamma_ij = - a^T C a <= 0 for contrasts), and Matheron's estimator (nonnegative, zero
exactly on lag-constant fields, shift invariant, quadratic in scale, orientation free).
Section 2: nugget / sill / range models with the nugget discontinuity and sill limit; spherical
(continuity, derivative 3/2 (1 - u^2), differentiable at the range with zero slope, strict increase,
bounds, concavity on [0, 1]); exponential (derivative, strict increase, 0 <= g < 1, practical range
g(3) > 0.95, limit 1); Gaussian (zero slope at 0, comparisons with the exponential model, limit 1);
Matern 3/2 and 5/2 (derivatives u e^-u and u (1 + u) e^-u / 3, strict increase, limit 1, ordering);
power model (strict increase, unbounded, self-similar, not stationary). Section 3: simple and
ordinary kriging as exact BLUPs: MSE decompositions MSE(w) = MSE(w*) + (w - w*)^T C (w - w*),
closed-form variances s0 - w*.c0 and s0 - w*.c0 - m, sigma_SK^2 = s0 iff c0 = 0 (via the PSD null
lemma), sigma_OK^2 >= sigma_SK^2, unbiasedness, exact interpolation with zero variance, explicit
one- and two-site weights and limits. Section 4: Moran's I and Geary's C (affine and weight-scale
invariance, the exact identity C = ((n - 1) / n) (1 - I) for symmetric uniform-row-sum weights,
I = -1/(n - 1) and C = 1 on the complete graph, C >= 0, |I| <= (n / S_0) R and |I| <= 1).
Section 5: CSR K(r) = pi r^2 (derivative, monotone, convex), L(r) = r, clustering / regularity
characterizations, pair correlation g = 1, F = G = 1 - exp(-lam pi r^2), J = 1, Clark-Evans mean
nearest-neighbour distance 1 / (2 sqrt lam) as an integral, and the empirical K estimator.
Section 6 has exact numerical checks.
-/

namespace StatKit.SpatialStatistics

open Filter Topology Set MeasureTheory

noncomputable section

/-! ## 1. Semivariograms, covariance functions, intrinsic stationarity -/

/-- Semivariogram of a stationary covariance function: gamma(h) = C(0) - C(h). -/
def semivar (C : ℝ → ℝ) (h : ℝ) : ℝ := C 0 - C h

theorem semivar_zero (C : ℝ → ℝ) : semivar C 0 = 0 := by
  unfold semivar; ring

theorem semivar_symm (C : ℝ → ℝ) (hC : ∀ h, C (-h) = C h) (h : ℝ) :
    semivar C (-h) = semivar C h := by
  unfold semivar; rw [hC]

/-- Cauchy-Schwarz for a stationary covariance: positive semidefiniteness of the 2 x 2 covariance
matrix of (Z(s), Z(s + h)) forces |C(h)| <= C(0). -/
theorem cov_abs_le_of_psd2 (C : ℝ → ℝ) (h : ℝ)
    (hpsd : ∀ a b : ℝ, 0 ≤ a ^ 2 * C 0 + 2 * a * b * C h + b ^ 2 * C 0) : |C h| ≤ C 0 := by
  have h1 := hpsd 1 (-1)
  have h2 := hpsd 1 1
  rw [abs_le]; constructor <;> nlinarith

theorem cov_le_of_psd2 (C : ℝ → ℝ) (h : ℝ)
    (hpsd : ∀ a b : ℝ, 0 ≤ a ^ 2 * C 0 + 2 * a * b * C h + b ^ 2 * C 0) : C h ≤ C 0 :=
  (le_abs_self _).trans (cov_abs_le_of_psd2 C h hpsd)

theorem semivar_nonneg (C : ℝ → ℝ) (h : ℝ) (hle : C h ≤ C 0) : 0 ≤ semivar C h :=
  sub_nonneg.mpr hle

theorem semivar_nonneg_of_psd2 (C : ℝ → ℝ) (h : ℝ)
    (hpsd : ∀ a b : ℝ, 0 ≤ a ^ 2 * C 0 + 2 * a * b * C h + b ^ 2 * C 0) : 0 ≤ semivar C h :=
  semivar_nonneg C h (cov_le_of_psd2 C h hpsd)

theorem semivar_le_two_sill (C : ℝ → ℝ) (h : ℝ) (habs : |C h| ≤ C 0) :
    semivar C h ≤ 2 * C 0 := by
  unfold semivar; have := (abs_le.mp habs).1; linarith

theorem semivar_le_two_sill_of_psd2 (C : ℝ → ℝ) (h : ℝ)
    (hpsd : ∀ a b : ℝ, 0 ≤ a ^ 2 * C 0 + 2 * a * b * C h + b ^ 2 * C 0) :
    semivar C h ≤ 2 * C 0 :=
  semivar_le_two_sill C h (cov_abs_le_of_psd2 C h hpsd)

/-- gamma(h) = sill iff the lag is uncorrelated. -/
theorem semivar_eq_sill_iff (C : ℝ → ℝ) (h : ℝ) : semivar C h = C 0 ↔ C h = 0 := by
  unfold semivar; constructor <;> intro H <;> linarith

/-- Recover the covariance from the semivariogram and the sill. -/
theorem cov_of_semivar (C : ℝ → ℝ) (h : ℝ) : C h = C 0 - semivar C h := by
  unfold semivar; ring

/-- Half the variance of an increment: gamma(h) = Var(Z(s+h) - Z(s)) / 2 with
Var(Z(s+h) - Z(s)) = 2 C(0) - 2 C(h). -/
theorem semivar_eq_half_incr_var (C : ℝ → ℝ) (h : ℝ) :
    semivar C h = (2 * C 0 - 2 * C h) / 2 := by
  unfold semivar; ring

/-- Quadratic form of a matrix. -/
def quad {n : ℕ} (C : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : ℝ := ∑ i, ∑ j, v i * v j * C i j

/-- Positive semidefiniteness of a (covariance) matrix. -/
def PSD {n : ℕ} (C : Fin n → Fin n → ℝ) : Prop := ∀ v : Fin n → ℝ, 0 ≤ quad C v

/-- Variogram matrix of a (possibly nonstationary) covariance: gamma_ij = Var(Z_i - Z_j) / 2. -/
def vgMat {n : ℕ} (C : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ := (C i i + C j j) / 2 - C i j

theorem vgMat_self {n : ℕ} (C : Fin n → Fin n → ℝ) (i : Fin n) : vgMat C i i = 0 := by
  unfold vgMat; ring

theorem vgMat_symm {n : ℕ} (C : Fin n → Fin n → ℝ) (hsym : ∀ i j, C i j = C j i) (i j : Fin n) :
    vgMat C i j = vgMat C j i := by
  unfold vgMat; rw [hsym i j]; ring

/-- Difference of two coordinate vectors e_i - e_j. -/
def diffVec {n : ℕ} (i j : Fin n) (k : Fin n) : ℝ := (if k = i then 1 else 0) - (if k = j then 1 else 0)

theorem quad_diffVec {n : ℕ} (C : Fin n → Fin n → ℝ) (i j : Fin n) :
    quad C (diffVec i j) = C i i - C i j - (C j i - C j j) := by
  have key : ∀ a, ∑ b, diffVec i j a * diffVec i j b * C a b = diffVec i j a * (C a i - C a j) := by
    intro a
    rw [show ∑ b, diffVec i j a * diffVec i j b * C a b = diffVec i j a * ∑ b, C a b * diffVec i j b
      from by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring]
    congr 1
    simp [diffVec, mul_sub, Finset.sum_sub_distrib]
  unfold quad; simp only [key]; simp [diffVec, sub_mul, Finset.sum_sub_distrib]

/-- The variogram matrix of a PSD covariance has nonnegative entries. -/
theorem vgMat_nonneg {n : ℕ} (C : Fin n → Fin n → ℝ) (hsym : ∀ i j, C i j = C j i)
    (hC : PSD C) (i j : Fin n) : 0 ≤ vgMat C i j := by
  have h := hC (diffVec i j)
  rw [quad_diffVec, hsym j i] at h
  unfold vgMat; linarith

/-- Conditional negative definiteness of the variogram: for any contrast (sum a_i = 0),
sum_ij a_i a_j gamma_ij = - sum_ij a_i a_j C_ij. -/
theorem cnd_identity {n : ℕ} (C : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    ∑ i, ∑ j, a i * a j * vgMat C i j = - quad C a := by
  have h1 : ∀ i, ∑ j, a i * a j * C i i = a i * C i i * ∑ j, a j := fun i => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ i, ∑ j, a i * a j * C j j = a i * ∑ j, a j * C j j := fun i => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e : ∀ i j, a i * a j * vgMat C i j =
      a i * a j * C i i / 2 + a i * a j * C j j / 2 - a i * a j * C i j := by
    intro i j; unfold vgMat; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, h1, h2, ha,
    mul_zero, ← Finset.sum_mul, zero_mul, zero_div, zero_add]
  unfold quad; ring

theorem cnd_nonpos {n : ℕ} (C : Fin n → Fin n → ℝ) (hC : PSD C) (a : Fin n → ℝ)
    (ha : ∑ i, a i = 0) : ∑ i, ∑ j, a i * a j * vgMat C i j ≤ 0 := by
  rw [cnd_identity C a ha]; linarith [hC a]

/-- Stationary version: gamma_ij = C(0) - C_ij with constant diagonal c. -/
theorem cnd_stationary {n : ℕ} (C : Fin n → Fin n → ℝ) (c : ℝ) (hdiag : ∀ i, C i i = c)
    (hC : PSD C) (a : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    ∑ i, ∑ j, a i * a j * (c - C i j) ≤ 0 := by
  have : ∀ i j, c - C i j = vgMat C i j := by intro i j; unfold vgMat; rw [hdiag, hdiag]; ring
  simp only [this]; exact cnd_nonpos C hC a ha

/-- Variance of a contrast in terms of the variogram (no mean needed): Var(sum a_i Z_i) =
- sum_ij a_i a_j gamma_ij. -/
theorem contrast_var_eq {n : ℕ} (C : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    quad C a = - ∑ i, ∑ j, a i * a j * vgMat C i j := by
  rw [cnd_identity C a ha]; ring

/-- Two-point contrast (1, -1): Var(Z_i - Z_j) = 2 gamma_ij. -/
theorem increment_var_two {n : ℕ} (C : Fin n → Fin n → ℝ) (i j : Fin n) :
    C i i + C j j - 2 * C i j = 2 * vgMat C i j := by
  unfold vgMat; ring

/-- Matheron's method-of-moments semivariogram estimator over a lag class N(h). -/
def matheron {n : ℕ} (N : Finset (Fin n × Fin n)) (z : Fin n → ℝ) : ℝ :=
  (1 / (2 * (N.card : ℝ))) * ∑ p ∈ N, (z p.1 - z p.2) ^ 2

theorem matheron_nonneg {n : ℕ} (N : Finset (Fin n × Fin n)) (z : Fin n → ℝ) :
    0 ≤ matheron N z := by
  unfold matheron
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => sq_nonneg _)

theorem matheron_const {n : ℕ} (N : Finset (Fin n × Fin n)) (c : ℝ) :
    matheron N (fun _ => c) = 0 := by
  unfold matheron; simp

theorem matheron_shift {n : ℕ} (N : Finset (Fin n × Fin n)) (z : Fin n → ℝ) (c : ℝ) :
    matheron N (fun i => z i + c) = matheron N z := by
  unfold matheron
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

theorem matheron_scale {n : ℕ} (N : Finset (Fin n × Fin n)) (z : Fin n → ℝ) (c : ℝ) :
    matheron N (fun i => c * z i) = c ^ 2 * matheron N z := by
  unfold matheron
  rw [show ∑ p ∈ N, (c * z p.1 - c * z p.2) ^ 2 = c ^ 2 * ∑ p ∈ N, (z p.1 - z p.2) ^ 2 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring]
  ring

theorem matheron_affine {n : ℕ} (N : Finset (Fin n × Fin n)) (z : Fin n → ℝ) (a b : ℝ) :
    matheron N (fun i => a * z i + b) = a ^ 2 * matheron N z := by
  rw [matheron_shift N (fun i => a * z i) b, matheron_scale]

/-- Swapping the orientation of every pair leaves the estimator unchanged. -/
theorem matheron_swap {n : ℕ} (N : Finset (Fin n × Fin n)) (z : Fin n → ℝ) :
    matheron (N.image Prod.swap) z = matheron N z := by
  unfold matheron
  rw [Finset.card_image_of_injective _ Prod.swap_injective,
    Finset.sum_image (fun p _ q _ h => Prod.swap_injective h)]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by simp only [Prod.fst_swap, Prod.snd_swap]; ring

/-- The estimator vanishes iff the field agrees on every pair of the lag class (N nonempty). -/
theorem matheron_eq_zero_iff {n : ℕ} (N : Finset (Fin n × Fin n)) (hN : N.Nonempty)
    (z : Fin n → ℝ) : matheron N z = 0 ↔ ∀ p ∈ N, z p.1 = z p.2 := by
  have hc : (0:ℝ) < N.card := by exact_mod_cast hN.card_pos
  unfold matheron
  rw [mul_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg _)]
  constructor
  · rintro (h | h)
    · exfalso; have : (0:ℝ) < 1 / (2 * N.card) := by positivity
      linarith
    · intro p hp; have := h p hp; nlinarith [sq_nonneg (z p.1 - z p.2)]
  · intro h; right; intro p hp; rw [h p hp]; ring

/-- For one pair, the estimator is half the squared increment. -/
theorem matheron_single {n : ℕ} (i j : Fin n) (z : Fin n → ℝ) :
    matheron {(i, j)} z = (z i - z j) ^ 2 / 2 := by
  unfold matheron; simp; ring


/-! ## 2. Parametric variogram models -/

/-- Nugget-effect model: gamma(0) = 0, gamma(h) = c0 + c1 g(h / a) for h /= 0. -/
def nuggetModel (c0 c1 a : ℝ) (g : ℝ → ℝ) (h : ℝ) : ℝ := if h = 0 then 0 else c0 + c1 * g (h / a)

/-- Total sill. -/
def sill (c0 c1 : ℝ) : ℝ := c0 + c1

theorem nuggetModel_zero (c0 c1 a : ℝ) (g : ℝ → ℝ) : nuggetModel c0 c1 a g 0 = 0 := by
  simp [nuggetModel]

theorem nuggetModel_pos (c0 c1 a : ℝ) (g : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    nuggetModel c0 c1 a g h = c0 + c1 * g (h / a) := by
  simp [nuggetModel, hh.ne']

theorem nuggetModel_nonneg (c0 c1 a : ℝ) (g : ℝ → ℝ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hg : ∀ u, 0 ≤ g u) (h : ℝ) : 0 ≤ nuggetModel c0 c1 a g h := by
  unfold nuggetModel; split_ifs
  · exact le_rfl
  · exact add_nonneg hc0 (mul_nonneg hc1 (hg _))

theorem nuggetModel_le_sill (c0 c1 a : ℝ) (g : ℝ → ℝ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hg : ∀ u, g u ≤ 1) (h : ℝ) : nuggetModel c0 c1 a g h ≤ sill c0 c1 := by
  unfold nuggetModel sill; split_ifs
  · linarith
  · nlinarith [hg (h / a)]

/-- The nugget discontinuity: if g is continuous at 0 with g(0) = 0, then gamma(h) -> c0 as h -> 0+,
although gamma(0) = 0. -/
theorem nuggetModel_tendsto_nugget (c0 c1 a : ℝ) (g : ℝ → ℝ) (hg0 : g 0 = 0)
    (hg : ContinuousAt g 0) :
    Tendsto (nuggetModel c0 c1 a g) (𝓝[>] 0) (𝓝 c0) := by
  have hdiv : Tendsto (fun h : ℝ => h / a) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => h / a) (𝓝 0) (𝓝 (0 / a)) :=
      (continuous_id.div_const a).tendsto 0
    rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
  have hcomp : Tendsto (fun h => g (h / a)) (𝓝[>] 0) (𝓝 0) := by
    have := hg.tendsto.comp hdiv; rwa [hg0] at this
  have hlim : Tendsto (fun h => c0 + c1 * g (h / a)) (𝓝[>] 0) (𝓝 (c0 + c1 * 0)) :=
    tendsto_const_nhds.add (hcomp.const_mul c1)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (nuggetModel_pos c0 c1 a g hh).symm

/-- The model approaches the total sill when g -> 1. -/
theorem nuggetModel_tendsto_sill (c0 c1 a : ℝ) (ha : 0 < a) (g : ℝ → ℝ)
    (hg : Tendsto g atTop (𝓝 1)) :
    Tendsto (nuggetModel c0 c1 a g) atTop (𝓝 (sill c0 c1)) := by
  have hdiv : Tendsto (fun h : ℝ => h / a) atTop atTop :=
    tendsto_id.atTop_div_const ha
  have hlim : Tendsto (fun h => c0 + c1 * g (h / a)) atTop (𝓝 (c0 + c1 * 1)) :=
    tendsto_const_nhds.add ((hg.comp hdiv).const_mul c1)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with h hh
  exact (nuggetModel_pos c0 c1 a g hh).symm

/-- The associated covariance C(h) = S - gamma(h) of a bounded model. -/
theorem nuggetModel_cov_zero (c0 c1 a : ℝ) (g : ℝ → ℝ) :
    sill c0 c1 - nuggetModel c0 c1 a g 0 = c0 + c1 := by
  rw [nuggetModel_zero]; unfold sill; ring

/-! ### Spherical model -/

/-- Spherical variogram shape g(u) = (3/2) u - (1/2) u^3 on [0, 1], 1 beyond. -/
def sph (u : ℝ) : ℝ := if u ≤ 1 then 3 / 2 * u - 1 / 2 * u ^ 3 else 1

theorem sph_of_le {u : ℝ} (hu : u ≤ 1) : sph u = 3 / 2 * u - 1 / 2 * u ^ 3 := by
  simp [sph, hu]

theorem sph_of_gt {u : ℝ} (hu : 1 < u) : sph u = 1 := by
  simp [sph, not_le.mpr hu]

theorem sph_zero : sph 0 = 0 := by rw [sph_of_le (by norm_num)]; ring

theorem sph_one : sph 1 = 1 := by rw [sph_of_le le_rfl]; norm_num

theorem sph_half : sph (1 / 2) = 11 / 16 := by rw [sph_of_le (by norm_num)]; norm_num

/-- 1 - g(u) = (1 - u)^2 (u + 2) / 2 on [0, 1]. -/
theorem one_sub_sph {u : ℝ} (hu : u ≤ 1) : 1 - sph u = (1 - u) ^ 2 * (u + 2) / 2 := by
  rw [sph_of_le hu]; ring

theorem sph_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ sph u := by
  unfold sph; split_ifs with h
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr (show u ^ 2 ≤ 1 by nlinarith))]
  · norm_num

theorem sph_le_one {u : ℝ} (hu : 0 ≤ u) : sph u ≤ 1 := by
  by_cases h : u ≤ 1
  · have := one_sub_sph h
    nlinarith [mul_nonneg (sq_nonneg (1 - u)) (show 0 ≤ u + 2 by linarith)]
  · rw [sph_of_gt (not_le.mp h)]

theorem sph_lt_one {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) : sph u < 1 := by
  have := one_sub_sph hu1.le
  have : 0 < (1 - u) ^ 2 * (u + 2) / 2 := by
    have : 0 < 1 - u := by linarith
    positivity
  linarith

theorem sphPoly_hasDerivAt (u : ℝ) :
    HasDerivAt (fun x : ℝ => 3 / 2 * x - 1 / 2 * x ^ 3) (3 / 2 * (1 - u ^ 2)) u := by
  have h := ((hasDerivAt_id' u).const_mul (3 / 2 : ℝ)).sub ((hasDerivAt_pow 3 u).const_mul (1 / 2 : ℝ))
  exact h.congr_deriv (by norm_num; ring)

/-- Derivative on the open range (0, 1) (indeed on (-infinity, 1)). -/
theorem sph_hasDerivAt {u : ℝ} (hu : u < 1) : HasDerivAt sph (3 / 2 * (1 - u ^ 2)) u := by
  refine (sphPoly_hasDerivAt u).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hu] with x hx
  exact sph_of_le (le_of_lt hx)

theorem sph_deriv_pos {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 1) : 0 < 3 / 2 * (1 - u ^ 2) := by
  have : u ^ 2 < 1 := by nlinarith
  linarith

theorem sph_hasDerivAt_of_gt {u : ℝ} (hu : 1 < u) : HasDerivAt sph 0 u := by
  refine (hasDerivAt_const u (1:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with x hx
  exact sph_of_gt hx

/-- The spherical model reaches the sill with zero left derivative at u = 1. -/
theorem sph_hasDerivWithinAt_left_one : HasDerivWithinAt sph 0 (Iic 1) 1 := by
  have h := (sphPoly_hasDerivAt 1).hasDerivWithinAt (s := Iic 1)
  rw [show (3 / 2 * (1 - (1:ℝ) ^ 2)) = 0 by norm_num] at h
  exact h.congr (fun x hx => sph_of_le hx) (sph_of_le le_rfl)

theorem sph_hasDerivWithinAt_right_one : HasDerivWithinAt sph 0 (Ici 1) 1 := by
  have h := (hasDerivAt_const (1:ℝ) (1:ℝ)).hasDerivWithinAt (s := Ici 1)
  refine h.congr (fun x hx => ?_) sph_one
  rcases eq_or_lt_of_le (show (1:ℝ) ≤ x from hx) with e | e
  · rw [← e, sph_one]
  · exact sph_of_gt e

/-- The spherical model is differentiable at the range with derivative 0: it attains the sill smoothly. -/
theorem sph_hasDerivAt_one : HasDerivAt sph 0 1 := by
  have := sph_hasDerivWithinAt_left_one.union sph_hasDerivWithinAt_right_one
  rw [Iic_union_Ici] at this
  exact hasDerivWithinAt_univ.mp this

theorem sph_continuous : Continuous sph := by
  rw [continuous_iff_continuousAt]; intro u
  rcases lt_trichotomy u 1 with h | h | h
  · exact (sph_hasDerivAt h).continuousAt
  · subst h; exact sph_hasDerivAt_one.continuousAt
  · exact (sph_hasDerivAt_of_gt h).continuousAt

theorem sph_strictMonoOn : StrictMonoOn sph (Icc 0 1) := by
  intro x hx y hy hxy
  rw [sph_of_le hx.2, sph_of_le hy.2]
  have hx1 : x < 1 := lt_of_lt_of_le hxy hy.2
  have hk : x ^ 2 + x * y + y ^ 2 < 3 := by nlinarith [hx.1, hy.1, hy.2]
  have hid : (3 / 2 * y - 1 / 2 * y ^ 3) - (3 / 2 * x - 1 / 2 * x ^ 3) =
      (y - x) * (3 - (x ^ 2 + x * y + y ^ 2)) / 2 := by ring
  have : 0 < (y - x) * (3 - (x ^ 2 + x * y + y ^ 2)) / 2 := by
    have : 0 < y - x := by linarith
    have : 0 < 3 - (x ^ 2 + x * y + y ^ 2) := by linarith
    positivity
  linarith

theorem sph_monotoneOn : MonotoneOn sph (Ici 0) := by
  intro x hx y hy hxy
  by_cases hy1 : y ≤ 1
  · exact sph_strictMonoOn.monotoneOn ⟨hx, le_trans hxy hy1⟩ ⟨hy, hy1⟩ hxy
  · rw [sph_of_gt (not_le.mp hy1)]; exact sph_le_one hx

theorem sph_concaveOn : ConcaveOn ℝ (Icc 0 1) sph := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := (convexOn_pow 3).2 (show x ∈ Ici (0:ℝ) from hx.1) (show y ∈ Ici (0:ℝ) from hy.1) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have hxy : a * x + b * y ≤ 1 := by nlinarith [hx.2, hy.2]
  rw [sph_of_le hx.2, sph_of_le hy.2, sph_of_le hxy]
  nlinarith [hc]

/-- Spherical variogram with nugget c0, partial sill c1 and range a. -/
def sphVario (c0 c1 a : ℝ) : ℝ → ℝ := nuggetModel c0 c1 a sph

theorem sphVario_at_range (c0 c1 a : ℝ) (ha : 0 < a) : sphVario c0 c1 a a = sill c0 c1 := by
  unfold sphVario sill; rw [nuggetModel_pos _ _ _ _ ha, div_self ha.ne', sph_one]; ring

theorem sphVario_beyond_range (c0 c1 a : ℝ) (ha : 0 < a) {h : ℝ} (hh : a < h) :
    sphVario c0 c1 a h = sill c0 c1 := by
  unfold sphVario sill
  rw [nuggetModel_pos _ _ _ _ (ha.trans hh), sph_of_gt ((one_lt_div ha).mpr hh)]; ring

theorem sphVario_half_range (c0 c1 a : ℝ) (ha : 0 < a) :
    sphVario c0 c1 a (a / 2) = c0 + 11 / 16 * c1 := by
  unfold sphVario
  rw [nuggetModel_pos _ _ _ _ (by positivity), show a / 2 / a = 1 / 2 by field_simp, sph_half]
  ring

/-! ### Exponential model -/

def expV (u : ℝ) : ℝ := 1 - Real.exp (-u)

theorem expV_zero : expV 0 = 0 := by simp [expV]

theorem expV_hasDerivAt (u : ℝ) : HasDerivAt expV (Real.exp (-u)) u := by
  have h := ((hasDerivAt_neg u).exp).const_sub 1
  exact h.congr_deriv (by ring)

theorem expV_strictMono : StrictMono expV := by
  intro x y h; unfold expV
  have := Real.exp_lt_exp.mpr (neg_lt_neg h); linarith

theorem expV_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ expV u := by
  have := expV_strictMono.monotone hu; rwa [expV_zero] at this

theorem expV_pos {u : ℝ} (hu : 0 < u) : 0 < expV u := by
  have := expV_strictMono hu; rwa [expV_zero] at this

theorem expV_lt_one (u : ℝ) : expV u < 1 := by
  unfold expV; linarith [Real.exp_pos (-u)]

theorem exp_three_gt_twenty : 20 < Real.exp 3 := by
  have h1 := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  have hp : (0:ℝ) < 2.7182818283 := by norm_num
  have h2 : (2.7182818283:ℝ) * 2.7182818283 < Real.exp 1 * Real.exp 1 :=
    mul_lt_mul'' h1 h1 hp.le hp.le
  have h4 : (2.7182818283:ℝ) * 2.7182818283 * 2.7182818283 < Real.exp 1 * Real.exp 1 * Real.exp 1 :=
    mul_lt_mul'' h2 h1 (by positivity) hp.le
  have : Real.exp 1 ^ 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by ring
  rw [this]; linarith

/-- Practical (effective) range: g(3) = 1 - e^(-3) > 0.95. -/
theorem expV_three_gt : (95 / 100 : ℝ) < expV 3 := by
  unfold expV
  have h20 := exp_three_gt_twenty
  have hpos := Real.exp_pos 3
  rw [Real.exp_neg]
  have hinv : (Real.exp 3)⁻¹ * Real.exp 3 = 1 := inv_mul_cancel₀ hpos.ne'
  nlinarith [inv_pos.mpr hpos]


theorem expV_tendsto_one : Tendsto expV atTop (𝓝 1) := by
  have := (tendsto_const_nhds (x := (1:ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  rw [sub_zero] at this; exact this

/-- The exponential model has positive slope 1 at the origin (a rough, non-differentiable field). -/
theorem expV_slope_origin : HasDerivAt expV 1 0 := by
  have := expV_hasDerivAt 0; rwa [neg_zero, Real.exp_zero] at this

/-- g(u) <= u: the exponential model lies below its tangent at the origin. -/
theorem expV_le_self (u : ℝ) : expV u ≤ u := by
  unfold expV; linarith [Real.add_one_le_exp (-u)]

/-! ### Gaussian model -/

def gauV (u : ℝ) : ℝ := 1 - Real.exp (-u ^ 2)

theorem gauV_zero : gauV 0 = 0 := by simp [gauV]

theorem gauV_hasDerivAt (u : ℝ) : HasDerivAt gauV (2 * u * Real.exp (-u ^ 2)) u := by
  have h := ((hasDerivAt_pow 2 u).neg.exp).const_sub 1
  exact h.congr_deriv (by norm_num; ring)

/-- Zero slope at the origin: the Gaussian model is parabolic near 0 (very smooth field). -/
theorem gauV_slope_origin : HasDerivAt gauV 0 0 := by
  have := gauV_hasDerivAt 0; simpa using this

theorem gauV_strictMonoOn : StrictMonoOn gauV (Ici 0) := by
  intro x hx y hy h; unfold gauV
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [show (0:ℝ) ≤ x from hx]
  have := Real.exp_lt_exp.mpr (neg_lt_neg hsq); linarith

theorem gauV_nonneg (u : ℝ) : 0 ≤ gauV u := by
  unfold gauV
  have : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  linarith

theorem gauV_lt_one (u : ℝ) : gauV u < 1 := by
  unfold gauV; linarith [Real.exp_pos (-u ^ 2)]

theorem gauV_even (u : ℝ) : gauV (-u) = gauV u := by simp [gauV]

theorem gauV_tendsto_one : Tendsto gauV atTop (𝓝 1) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop (two_ne_zero (α := ℕ)))
  have := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at this; exact this

/-- Near the origin (0 <= u <= 1) the Gaussian model lies below the exponential model. -/
theorem gauV_le_expV {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : gauV u ≤ expV u := by
  unfold gauV expV
  have : -u ≤ -u ^ 2 := by nlinarith
  have := Real.exp_le_exp.mpr this; linarith

/-- Beyond u = 1 the Gaussian model lies above the exponential model. -/
theorem expV_le_gauV {u : ℝ} (hu1 : 1 ≤ u) : expV u ≤ gauV u := by
  unfold gauV expV
  have : -u ^ 2 ≤ -u := by nlinarith
  have := Real.exp_le_exp.mpr this; linarith

theorem gauV_effective_range : (95 / 100 : ℝ) < gauV (Real.sqrt 3) := by
  have : gauV (Real.sqrt 3) = expV 3 := by
    unfold gauV expV; rw [Real.sq_sqrt (by norm_num)]
  rw [this]; exact expV_three_gt

/-! ### Matern nu = 3/2 and nu = 5/2 -/

def m32 (u : ℝ) : ℝ := 1 - (1 + u) * Real.exp (-u)

def m52 (u : ℝ) : ℝ := 1 - (1 + u + u ^ 2 / 3) * Real.exp (-u)

theorem m32_zero : m32 0 = 0 := by simp [m32]

theorem m52_zero : m52 0 = 0 := by simp [m52]

theorem m32_hasDerivAt (u : ℝ) : HasDerivAt m32 (u * Real.exp (-u)) u := by
  have h := (((hasDerivAt_id' u).const_add 1).mul (hasDerivAt_neg u).exp).const_sub 1
  exact h.congr_deriv (by ring)

theorem m52_hasDerivAt (u : ℝ) :
    HasDerivAt m52 (1 / 3 * u * (1 + u) * Real.exp (-u)) u := by
  have hp : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 3) (1 + 2 * u / 3) u := by
    have := (((hasDerivAt_id' u).const_add 1).add ((hasDerivAt_pow 2 u).div_const 3))
    exact this.congr_deriv (by norm_num)
  have h := (hp.mul (hasDerivAt_neg u).exp).const_sub 1
  exact h.congr_deriv (by ring)

theorem m32_deriv_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ u * Real.exp (-u) :=
  mul_nonneg hu (Real.exp_pos _).le

theorem m52_deriv_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ 1 / 3 * u * (1 + u) * Real.exp (-u) := by
  have := Real.exp_pos (-u)
  have : 0 ≤ 1 + u := by linarith
  positivity

theorem m32_strictMonoOn : StrictMonoOn m32 (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ => (m32_hasDerivAt x).continuousAt.continuousWithinAt) ?_
  intro x hx; rw [interior_Ici] at hx
  rw [(m32_hasDerivAt x).deriv]; exact mul_pos hx (Real.exp_pos _)

theorem m52_strictMonoOn : StrictMonoOn m52 (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ => (m52_hasDerivAt x).continuousAt.continuousWithinAt) ?_
  intro x hx; rw [interior_Ici] at hx
  rw [(m52_hasDerivAt x).deriv]
  have hx' : (0:ℝ) < x := hx
  have := Real.exp_pos (-x)
  have : 0 < 1 + x := by linarith
  positivity

theorem m32_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ m32 u := by
  have := m32_strictMonoOn.monotoneOn (Set.mem_Ici.mpr le_rfl) hu hu
  rwa [m32_zero] at this

theorem m52_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ m52 u := by
  have := m52_strictMonoOn.monotoneOn (Set.mem_Ici.mpr le_rfl) hu hu
  rwa [m52_zero] at this

theorem m32_lt_one {u : ℝ} (hu : 0 ≤ u) : m32 u < 1 := by
  unfold m32
  have : 0 < (1 + u) * Real.exp (-u) := mul_pos (by linarith) (Real.exp_pos _)
  linarith

theorem m52_lt_one {u : ℝ} (hu : 0 ≤ u) : m52 u < 1 := by
  unfold m52
  have : 0 < (1 + u + u ^ 2 / 3) * Real.exp (-u) := mul_pos (by positivity) (Real.exp_pos _)
  linarith

theorem m32_tendsto_one : Tendsto m32 atTop (𝓝 1) := by
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have := (tendsto_const_nhds (x := (1:ℝ))).sub (h0.add h1)
  rw [show (1:ℝ) - (0 + 0) = 1 by norm_num] at this
  exact this.congr fun x => by unfold m32; ring

theorem m52_tendsto_one : Tendsto m52 atTop (𝓝 1) := by
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).div_const 3
  have := (tendsto_const_nhds (x := (1:ℝ))).sub ((h0.add h1).add h2)
  rw [show (1:ℝ) - (0 + 0 + 0 / 3) = 1 by norm_num] at this
  exact this.congr fun x => by unfold m52; ring

/-- Both Matern models have zero slope at the origin (mean-square differentiable fields). -/
theorem m32_slope_origin : HasDerivAt m32 0 0 := by
  have := m32_hasDerivAt 0; simpa using this

theorem m52_slope_origin : HasDerivAt m52 0 0 := by
  have := m52_hasDerivAt 0; simpa using this

/-- Smoothness ordering: m52 <= m32 everywhere (the smoother model rises more slowly). -/
theorem m52_le_m32 (u : ℝ) : m52 u ≤ m32 u := by
  unfold m52 m32
  have := Real.exp_pos (-u)
  nlinarith [mul_nonneg (sq_nonneg u) this.le]

/-- Matern 3/2 lies below the exponential (Matern 1/2) model. -/
theorem m32_le_expV {u : ℝ} (hu : 0 ≤ u) : m32 u ≤ expV u := by
  unfold m32 expV
  have := Real.exp_pos (-u)
  nlinarith [mul_nonneg hu this.le]

/-! ### Power (fractal) model -/

def powV (c α h : ℝ) : ℝ := c * h ^ α

theorem powV_zero (c α : ℝ) (hα : 0 < α) : powV c α 0 = 0 := by
  unfold powV; rw [Real.zero_rpow hα.ne']; ring

theorem powV_nonneg (c α : ℝ) (hc : 0 ≤ c) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ powV c α h :=
  mul_nonneg hc (Real.rpow_nonneg hh α)

theorem powV_strictMonoOn (c α : ℝ) (hc : 0 < c) (hα : 0 < α) : StrictMonoOn (powV c α) (Ici 0) := by
  intro x hx y _ hxy
  unfold powV
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hα) hc

theorem powV_tendsto_atTop (c α : ℝ) (hc : 0 < c) (hα : 0 < α) :
    Tendsto (powV c α) atTop atTop :=
  (tendsto_rpow_atTop hα).const_mul_atTop hc

/-- The power model is unbounded: no sill exists (intrinsic but not second-order stationary). -/
theorem powV_unbounded (c α : ℝ) (hc : 0 < c) (hα : 0 < α) :
    ¬ ∃ M, ∀ h, 0 ≤ h → powV c α h ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨h, hh⟩ := ((powV_tendsto_atTop c α hc hα).eventually (eventually_gt_atTop M)).and
    (eventually_ge_atTop 0) |>.exists
  linarith [hM h hh.2]

/-- Self-similarity: gamma(t h) = t^alpha gamma(h). -/
theorem powV_scale (c α : ℝ) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    powV c α (t * h) = t ^ α * powV c α h := by
  unfold powV; rw [Real.mul_rpow ht hh]; ring

theorem powV_linear (c h : ℝ) : powV c 1 h = c * h := by
  unfold powV; rw [Real.rpow_one]

/-- The power model is not the semivariogram of a stationary covariance with finite sill. -/
theorem powV_not_stationary (c α : ℝ) (hc : 0 < c) (hα : 0 < α) :
    ¬ ∃ C : ℝ → ℝ, (∀ h, |C h| ≤ C 0) ∧ ∀ h, 0 ≤ h → powV c α h = semivar C h := by
  rintro ⟨C, hC, hE⟩
  refine powV_unbounded c α hc hα ⟨2 * C 0, fun h hh => ?_⟩
  rw [hE h hh]; exact semivar_le_two_sill C h (hC h)
/-! ## 3. Simple and ordinary kriging (spatial BLUP) -/

/-- Bilinear form u^T C v. -/
def bil {n : ℕ} (C : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) : ℝ := ∑ i, ∑ j, u i * v j * C i j

theorem bil_eq {n : ℕ} (C : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :
    bil C u v = ∑ i, u i * ∑ j, C i j * v j := by
  unfold bil
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

theorem bil_symm {n : ℕ} (C : Fin n → Fin n → ℝ) (hsym : ∀ i j, C i j = C j i) (u v : Fin n → ℝ) :
    bil C v u = bil C u v := by
  unfold bil; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]; ring

theorem quad_add {n : ℕ} (C : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :
    quad C (fun i => u i + v i) = quad C u + bil C u v + bil C v u + quad C v := by
  simp only [quad, bil, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quad_smul {n : ℕ} (C : Fin n → Fin n → ℝ) (t : ℝ) (v : Fin n → ℝ) :
    quad C (fun i => t * v i) = t ^ 2 * quad C v := by
  unfold quad; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

/-- Mean squared prediction error of the linear predictor sum_i w_i Z_i (centered), with
C = Cov(Z), c0 = Cov(Z, Z_0), s0 = Var(Z_0). -/
def krigMSE {n : ℕ} (C : Fin n → Fin n → ℝ) (c0 : Fin n → ℝ) (s0 : ℝ) (w : Fin n → ℝ) : ℝ :=
  s0 - 2 * ∑ i, w i * c0 i + quad C w

/-- Simple kriging system C w = c0. -/
def SKSystem {n : ℕ} (C : Fin n → Fin n → ℝ) (c0 w : Fin n → ℝ) : Prop :=
  ∀ i, ∑ j, C i j * w j = c0 i

/-- Ordinary kriging system C w + m 1 = c0 with sum w = 1. -/
def OKSystem {n : ℕ} (C : Fin n → Fin n → ℝ) (c0 w : Fin n → ℝ) (m : ℝ) : Prop :=
  (∀ i, ∑ j, C i j * w j + m = c0 i) ∧ ∑ i, w i = 1

/-- Simple kriging predictor mu + sum w_i (Z_i - mu). -/
def skPred {n : ℕ} (μ : ℝ) (w Z : Fin n → ℝ) : ℝ := μ + ∑ i, w i * (Z i - μ)

/-- Ordinary kriging predictor sum w_i Z_i. -/
def okPred {n : ℕ} (w Z : Fin n → ℝ) : ℝ := ∑ i, w i * Z i

/-- The MSE of the zero predictor (w = 0) is the prior variance. -/
theorem krigMSE_zero {n : ℕ} (C : Fin n → Fin n → ℝ) (c0 : Fin n → ℝ) (s0 : ℝ) :
    krigMSE C c0 s0 (fun _ => 0) = s0 := by
  simp [krigMSE, quad]

/-- Exact decomposition around a simple kriging solution (any weights w). -/
theorem sk_decomp {n : ℕ} (C : Fin n → Fin n → ℝ) (hsym : ∀ i j, C i j = C j i)
    (c0 : Fin n → ℝ) (s0 : ℝ) {ws : Fin n → ℝ} (hsys : SKSystem C c0 ws) (w : Fin n → ℝ) :
    krigMSE C c0 s0 w = krigMSE C c0 s0 ws + quad C (fun i => w i - ws i) := by
  have hw : w = fun i => ws i + (w i - ws i) := by funext i; ring
  have hq := quad_add C ws (fun i => w i - ws i)
  rw [← hw] at hq
  have hb1 : bil C (fun i => w i - ws i) ws = ∑ i, (w i - ws i) * c0 i := by
    rw [bil_eq]; simp only [show ∀ i, ∑ j, C i j * ws j = c0 i from hsys]
  have hb2 := bil_symm C hsym (fun i => w i - ws i) ws
  have hlin : ∑ i, w i * c0 i = ∑ i, ws i * c0 i + ∑ i, (w i - ws i) * c0 i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  unfold krigMSE; rw [hq, hlin]; linarith

/-- Simple kriging is the BLUP: its MSE is minimal among all linear predictors. -/
theorem sk_optimal {n : ℕ} (C : Fin n → Fin n → ℝ) (hsym : ∀ i j, C i j = C j i) (hC : PSD C)
    (c0 : Fin n → ℝ) (s0 : ℝ) {ws : Fin n → ℝ} (hsys : SKSystem C c0 ws) (w : Fin n → ℝ) :
    krigMSE C c0 s0 ws ≤ krigMSE C c0 s0 w := by
  rw [sk_decomp C hsym c0 s0 hsys w]; linarith [hC (fun i => w i - ws i)]

/-- Under positive definiteness the simple kriging weights are the unique minimizer. -/
theorem sk_unique {n : ℕ} (C : Fin n → Fin n → ℝ) (hsym : ∀ i j, C i j = C j i)
    (hPD : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < quad C v)
    (c0 : Fin n → ℝ) (s0 : ℝ) {ws : Fin n → ℝ} (hsys : SKSystem C c0 ws) (w : Fin n → ℝ)
    (hw : w ≠ ws) : krigMSE C c0 s0 ws < krigMSE C c0 s0 w := by
  rw [sk_decomp C hsym c0 s0 hsys w]
  have : (fun i => w i - ws i) ≠ 0 := by
    intro h; apply hw; funext i; have := congrFun h i; simp at this; linarith
  linarith [hPD _ this]

/-- quad C ws = sum ws_i c0_i at a simple kriging solution. -/
theorem sk_quad {n : ℕ} (C : Fin n → Fin n → ℝ) (c0 : Fin n → ℝ) {ws : Fin n → ℝ}
    (hsys : SKSystem C c0 ws) : quad C ws = ∑ i, ws i * c0 i := by
  rw [show quad C ws = bil C ws ws from rfl, bil_eq]; simp only [show ∀ i, ∑ j, C i j * ws j = c0 i from hsys]

/-- Closed-form simple kriging variance sigma_SK^2 = s0 - sum ws_i c0_i. -/
theorem sk_variance {n : ℕ} (C : Fin n → Fin n → ℝ) (c0 : Fin n → ℝ) (s0 : ℝ) {ws : Fin n → ℝ}
    (hsys : SKSystem C c0 ws) : krigMSE C c0 s0 ws = s0 - ∑ i, ws i * c0 i := by
  unfold krigMSE; rw [sk_quad C c0 hsys]; ring

theorem sk_variance_le {n : ℕ} (C : Fin n → Fin n → ℝ) (hC : PSD C) (c0 : Fin n → ℝ) (s0 : ℝ)
    {ws : Fin n → ℝ} (hsys : SKSystem C c0 ws) : krigMSE C c0 s0 ws ≤ s0 := by
  rw [sk_variance C c0 s0 hsys]; have := hC ws; rw [sk_quad C c0 hsys] at this; linarith

theorem sk_variance_lt_iff {n : ℕ} (C : Fin n → Fin n → ℝ) (c0 : Fin n → ℝ) (s0 : ℝ)
    {ws : Fin n → ℝ} (hsys : SKSystem C c0 ws) :
    krigMSE C c0 s0 ws < s0 ↔ 0 < ∑ i, ws i * c0 i := by
  rw [sk_variance C c0 s0 hsys]; constructor <;> intro h <;> linarith

/-- If quad (t u + v) >= 0 type positivity holds along a line, the linear coefficient vanishes. -/
theorem lin_coeff_zero {b q : ℝ} (hq : 0 ≤ q) (h : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * q) : b = 0 := by
  set t := -b / (q + 1) with ht
  have hq1 : 0 < q + 1 := by linarith
  have htb : t * (q + 1) = -b := by rw [ht]; field_simp
  have h1 := h t
  have hbt : b = -(t * (q + 1)) := by linarith
  rw [hbt] at h1
  have : t ^ 2 * (q + 2) ≤ 0 := by nlinarith
  have ht0 : t = 0 := by
    have : t ^ 2 ≤ 0 := by
      by_contra hc; have hc' := lt_of_not_ge hc; nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg t))
  rw [hbt, ht0]; ring

/-- For a symmetric PSD matrix, quad C v = 0 forces C v = 0. -/
theorem psd_null {n : ℕ} (C : Fin n → Fin n → ℝ) (hsym : ∀ i j, C i j = C j i) (hC : PSD C)
    (v : Fin n → ℝ) (hv : quad C v = 0) (u : Fin n → ℝ) : bil C u v = 0 := by
  refine lin_coeff_zero (hC u) fun t => ?_
  have h := hC (fun i => v i + t * u i)
  rw [quad_add, hv, quad_smul] at h
  have e1 : bil C v (fun i => t * u i) = t * bil C u v := by
    rw [bil_symm C hsym]; unfold bil; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : bil C (fun i => t * u i) v = t * bil C u v := by
    unfold bil; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2] at h; linarith

/-- No variance reduction (sigma_SK^2 = s0) iff the target is uncorrelated with all data. -/
theorem sk_variance_eq_iff {n : ℕ} (C : Fin n → Fin n → ℝ) (hsym : ∀ i j, C i j = C j i)
    (hC : PSD C) (c0 : Fin n → ℝ) (s0 : ℝ) {ws : Fin n → ℝ} (hsys : SKSystem C c0 ws) :
    krigMSE C c0 s0 ws = s0 ↔ c0 = 0 := by
  rw [sk_variance C c0 s0 hsys]
  constructor
  · intro h
    have hq : quad C ws = 0 := by rw [sk_quad C c0 hsys]; linarith
    have hb := psd_null C hsym hC ws hq c0
    rw [bil_eq] at hb; simp only [show ∀ i, ∑ j, C i j * ws j = c0 i from hsys] at hb
    have hsq : ∑ i, c0 i ^ 2 = 0 := by rw [← hb]; exact Finset.sum_congr rfl fun i _ => by ring
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c0 j))).mp hsq i
      (Finset.mem_univ _)
    simpa using this
  · intro h; subst h; simp

/-- Exact decomposition around an ordinary kriging solution, for every unbiased w. -/
theorem ok_decomp {n : ℕ} (C : Fin n → Fin n → ℝ) (hsym : ∀ i j, C i j = C j i)
    (c0 : Fin n → ℝ) (s0 : ℝ) {ws : Fin n → ℝ} {m : ℝ} (hsys : OKSystem C c0 ws m)
    (w : Fin n → ℝ) (hw1 : ∑ i, w i = 1) :
    krigMSE C c0 s0 w = krigMSE C c0 s0 ws + quad C (fun i => w i - ws i) := by
  have hw : w = fun i => ws i + (w i - ws i) := by funext i; ring
  have hq := quad_add C ws (fun i => w i - ws i)
  rw [← hw] at hq
  have hd0 : ∑ i, (w i - ws i) = 0 := by rw [Finset.sum_sub_distrib, hw1, hsys.2]; ring
  have hb1 : bil C (fun i => w i - ws i) ws = ∑ i, (w i - ws i) * c0 i := by
    rw [bil_eq]
    have : ∀ i, (w i - ws i) * ∑ j, C i j * ws j = (w i - ws i) * c0 i - m * (w i - ws i) := by
      intro i; rw [← hsys.1 i]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hd0]; ring
  have hb2 := bil_symm C hsym (fun i => w i - ws i) ws
  have hlin : ∑ i, w i * c0 i = ∑ i, ws i * c0 i + ∑ i, (w i - ws i) * c0 i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  unfold krigMSE; rw [hq, hlin]; linarith

/-- Ordinary kriging is the BLUP among unbiased (sum w = 1) linear predictors. -/
theorem ok_optimal {n : ℕ} (C : Fin n → Fin n → ℝ) (hsym : ∀ i j, C i j = C j i) (hC : PSD C)
    (c0 : Fin n → ℝ) (s0 : ℝ) {ws : Fin n → ℝ} {m : ℝ} (hsys : OKSystem C c0 ws m)
    (w : Fin n → ℝ) (hw1 : ∑ i, w i = 1) : krigMSE C c0 s0 ws ≤ krigMSE C c0 s0 w := by
  rw [ok_decomp C hsym c0 s0 hsys w hw1]; linarith [hC (fun i => w i - ws i)]

theorem ok_quad {n : ℕ} (C : Fin n → Fin n → ℝ) (c0 : Fin n → ℝ) {ws : Fin n → ℝ} {m : ℝ}
    (hsys : OKSystem C c0 ws m) : quad C ws = ∑ i, ws i * c0 i - m := by
  rw [show quad C ws = bil C ws ws from rfl, bil_eq]
  have : ∀ i, ws i * ∑ j, C i j * ws j = ws i * c0 i - m * ws i := by
    intro i; rw [← hsys.1 i]; ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hsys.2, mul_one]

/-- Closed-form ordinary kriging variance sigma_OK^2 = s0 - sum ws_i c0_i - m. -/
theorem ok_variance {n : ℕ} (C : Fin n → Fin n → ℝ) (c0 : Fin n → ℝ) (s0 : ℝ) {ws : Fin n → ℝ}
    {m : ℝ} (hsys : OKSystem C c0 ws m) : krigMSE C c0 s0 ws = s0 - ∑ i, ws i * c0 i - m := by
  unfold krigMSE; rw [ok_quad C c0 hsys]; ring

/-- Estimating the unknown mean costs nonnegative variance: sigma_OK^2 >= sigma_SK^2. -/
theorem ok_ge_sk {n : ℕ} (C : Fin n → Fin n → ℝ) (hsym : ∀ i j, C i j = C j i) (hC : PSD C)
    (c0 : Fin n → ℝ) (s0 : ℝ) {wsk wok : Fin n → ℝ} {m : ℝ} (hsk : SKSystem C c0 wsk)
    (_hok : OKSystem C c0 wok m) : krigMSE C c0 s0 wsk ≤ krigMSE C c0 s0 wok :=
  sk_optimal C hsym hC c0 s0 hsk wok

/-- The excess of OK over SK is the quadratic form of the weight difference. -/
theorem ok_sub_sk {n : ℕ} (C : Fin n → Fin n → ℝ) (hsym : ∀ i j, C i j = C j i)
    (c0 : Fin n → ℝ) (s0 : ℝ) {wsk wok : Fin n → ℝ} (hsk : SKSystem C c0 wsk) :
    krigMSE C c0 s0 wok - krigMSE C c0 s0 wsk = quad C (fun i => wok i - wsk i) := by
  rw [sk_decomp C hsym c0 s0 hsk wok]; ring

/-- If the SK weights already sum to one they solve the OK system with m = 0. -/
theorem sk_is_ok {n : ℕ} (C : Fin n → Fin n → ℝ) (c0 : Fin n → ℝ) {ws : Fin n → ℝ}
    (hsys : SKSystem C c0 ws) (h1 : ∑ i, ws i = 1) : OKSystem C c0 ws 0 :=
  ⟨fun i => by rw [add_zero]; exact hsys i, h1⟩

/-- Ordinary kriging is unbiased under a constant mean: E[sum w_i Z_i] = mu. -/
theorem okPred_const {n : ℕ} (w : Fin n → ℝ) (hw : ∑ i, w i = 1) (μ : ℝ) :
    okPred w (fun _ => μ) = μ := by
  unfold okPred; rw [← Finset.sum_mul, hw, one_mul]

/-- The simple kriging predictor reproduces the mean on a constant field. -/
theorem skPred_const {n : ℕ} (w : Fin n → ℝ) (μ : ℝ) : skPred μ w (fun _ => μ) = μ := by
  simp [skPred]

/-- The ordinary kriging predictor is translation equivariant. -/
theorem okPred_shift {n : ℕ} (w Z : Fin n → ℝ) (hw : ∑ i, w i = 1) (c : ℝ) :
    okPred w (fun i => Z i + c) = okPred w Z + c := by
  unfold okPred
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]

/-- Unit coordinate vector. -/
def unitVec {n : ℕ} (k : Fin n) (i : Fin n) : ℝ := if i = k then 1 else 0

theorem sum_mul_unitVec {n : ℕ} (k : Fin n) (f : Fin n → ℝ) : ∑ j, f j * unitVec k j = f k := by
  simp [unitVec]

theorem sum_unitVec {n : ℕ} (k : Fin n) : ∑ i, unitVec k i = 1 := by simp [unitVec]

/-- Exact interpolation: at a data site the unit vector solves simple kriging. -/
theorem interp_sk {n : ℕ} (C : Fin n → Fin n → ℝ) (k : Fin n) :
    SKSystem C (fun i => C i k) (unitVec k) := fun i => sum_mul_unitVec k (C i)

theorem interp_ok {n : ℕ} (C : Fin n → Fin n → ℝ) (k : Fin n) :
    OKSystem C (fun i => C i k) (unitVec k) 0 :=
  sk_is_ok C _ (interp_sk C k) (sum_unitVec k)

/-- Zero kriging variance at a data site. -/
theorem interp_variance_zero {n : ℕ} (C : Fin n → Fin n → ℝ) (k : Fin n) :
    krigMSE C (fun i => C i k) (C k k) (unitVec k) = 0 := by
  rw [sk_variance C _ _ (interp_sk C k)]
  rw [show ∑ i, unitVec k i * C i k = ∑ i, C i k * unitVec k i from
    Finset.sum_congr rfl fun i _ => mul_comm _ _, sum_mul_unitVec]; ring

theorem interp_skPred {n : ℕ} (μ : ℝ) (Z : Fin n → ℝ) (k : Fin n) :
    skPred μ (unitVec k) Z = Z k := by
  unfold skPred
  rw [show ∑ i, unitVec k i * (Z i - μ) = ∑ i, (Z i - μ) * unitVec k i from
    Finset.sum_congr rfl fun i _ => mul_comm _ _, sum_mul_unitVec]; ring

theorem interp_okPred {n : ℕ} (Z : Fin n → ℝ) (k : Fin n) : okPred (unitVec k) Z = Z k := by
  unfold okPred
  rw [show ∑ i, unitVec k i * Z i = ∑ i, Z i * unitVec k i from
    Finset.sum_congr rfl fun i _ => mul_comm _ _, sum_mul_unitVec]

/-- At a data site any optimal SK weight vector has zero MSE (when C is PSD). -/
theorem interp_any_sk_zero {n : ℕ} (C : Fin n → Fin n → ℝ) (hsym : ∀ i j, C i j = C j i)
    (hC : PSD C) (k : Fin n) {ws : Fin n → ℝ} (hsys : SKSystem C (fun i => C i k) ws) :
    krigMSE C (fun i => C i k) (C k k) ws = 0 := by
  have h1 := sk_optimal C hsym hC _ (C k k) hsys (unitVec k)
  rw [interp_variance_zero] at h1
  have h2 : 0 ≤ krigMSE C (fun i => C i k) (C k k) ws := by
    rw [sk_decomp C hsym _ _ (interp_sk C k) ws, interp_variance_zero]
    linarith [hC (fun i => ws i - unitVec k i)]
  linarith

/-! ### One and two sites (correlation scale) -/

/-- One site with unit variance and correlation rho with the target. -/
def C1 : Fin 1 → Fin 1 → ℝ := fun _ _ => 1

theorem sk1_system (ρ : ℝ) : SKSystem C1 (fun _ => ρ) (fun _ => ρ) := by
  intro i; simp [C1]

theorem sk1_variance (ρ : ℝ) : krigMSE C1 (fun _ => ρ) 1 (fun _ => ρ) = 1 - ρ ^ 2 := by
  rw [sk_variance _ _ _ (sk1_system ρ)]; simp; ring

theorem ok1_system (ρ : ℝ) : OKSystem C1 (fun _ => ρ) (fun _ => 1) (ρ - 1) := by
  refine ⟨fun i => ?_, by simp⟩; simp [C1]

theorem ok1_variance (ρ : ℝ) : krigMSE C1 (fun _ => ρ) 1 (fun _ => 1) = 2 * (1 - ρ) := by
  rw [ok_variance _ _ _ (ok1_system ρ)]; simp; ring

/-- One site: the OK excess over SK is exactly (1 - rho)^2. -/
theorem ok1_sub_sk1 (ρ : ℝ) :
    krigMSE C1 (fun _ => ρ) 1 (fun _ => 1) - krigMSE C1 (fun _ => ρ) 1 (fun _ => ρ) = (1 - ρ) ^ 2 := by
  rw [ok1_variance, sk1_variance]; ring

theorem sk1_pred (μ ρ z : ℝ) : skPred μ (fun _ : Fin 1 => ρ) (fun _ => z) = μ + ρ * (z - μ) := by
  simp [skPred]

/-- Shrinkage: as rho -> 0 the SK predictor tends to the mean mu. -/
theorem sk1_pred_tendsto_mean (μ z : ℝ) :
    Tendsto (fun ρ => skPred μ (fun _ : Fin 1 => ρ) (fun _ => z)) (𝓝 0) (𝓝 μ) := by
  simp only [sk1_pred]
  have : Tendsto (fun ρ : ℝ => μ + ρ * (z - μ)) (𝓝 0) (𝓝 (μ + 0 * (z - μ))) :=
    ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0)
  simpa using this

/-- Recovery: as rho -> 1 the SK predictor tends to the observation Z_1. -/
theorem sk1_pred_tendsto_obs (μ z : ℝ) :
    Tendsto (fun ρ => skPred μ (fun _ : Fin 1 => ρ) (fun _ => z)) (𝓝 1) (𝓝 z) := by
  simp only [sk1_pred]
  have : Tendsto (fun ρ : ℝ => μ + ρ * (z - μ)) (𝓝 1) (𝓝 (μ + 1 * (z - μ))) :=
    ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 1)
  simpa using this

theorem sk1_variance_tendsto :
    Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝 1) (𝓝 0) := by
  have : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) :=
    ((continuous_const.sub (continuous_pow 2)).tendsto 1)
  simpa using this

/-- Two sites with unit variances and inter-site correlation r. -/
def C2 (r : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1, r], ![r, 1]]

theorem C2_symm (r : ℝ) : ∀ i j, C2 r i j = C2 r j i := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

theorem quad_C2 (r : ℝ) (v : Fin 2 → ℝ) : quad (C2 r) v = v 0 ^ 2 + 2 * r * v 0 * v 1 + v 1 ^ 2 := by
  simp [quad, C2, Fin.sum_univ_two]; ring

theorem C2_psd {r : ℝ} (hr : |r| ≤ 1) : PSD (C2 r) := by
  intro v; rw [quad_C2]
  have := abs_le.mp hr
  nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1), mul_nonneg (sub_nonneg.mpr this.1)
    (sq_nonneg (v 0 - v 1)), mul_nonneg (sub_nonneg.mpr this.2) (sq_nonneg (v 0 + v 1))]

/-- Two-site simple kriging weights. -/
def sk2w (r ρ1 ρ2 : ℝ) : Fin 2 → ℝ := ![(ρ1 - r * ρ2) / (1 - r ^ 2), (ρ2 - r * ρ1) / (1 - r ^ 2)]

theorem sk2_system {r : ℝ} (hr : r ^ 2 ≠ 1) (ρ1 ρ2 : ℝ) :
    SKSystem (C2 r) ![ρ1, ρ2] (sk2w r ρ1 ρ2) := by
  have h : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  intro i; fin_cases i <;> simp [C2, sk2w, Fin.sum_univ_two] <;> field_simp <;> ring

theorem sk2_variance {r : ℝ} (hr : r ^ 2 ≠ 1) (ρ1 ρ2 : ℝ) :
    krigMSE (C2 r) ![ρ1, ρ2] 1 (sk2w r ρ1 ρ2) =
      1 - (ρ1 ^ 2 - 2 * r * ρ1 * ρ2 + ρ2 ^ 2) / (1 - r ^ 2) := by
  have h : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  rw [sk_variance _ _ _ (sk2_system hr ρ1 ρ2)]
  simp [sk2w, Fin.sum_univ_two]; field_simp; ring

/-- Uncorrelated sites (r = 0): the SK weights are the correlations themselves. -/
theorem sk2w_uncorrelated (ρ1 ρ2 : ℝ) : sk2w 0 ρ1 ρ2 = ![ρ1, ρ2] := by
  funext i; fin_cases i <;> simp [sk2w]

/-- Two-site ordinary kriging weights and Lagrange multiplier. -/
def ok2w (r ρ1 ρ2 : ℝ) : Fin 2 → ℝ := ![1 / 2 + (ρ1 - ρ2) / (2 * (1 - r)), 1 / 2 - (ρ1 - ρ2) / (2 * (1 - r))]

def ok2m (r ρ1 ρ2 : ℝ) : ℝ := (ρ1 + ρ2) / 2 - (1 + r) / 2

theorem ok2_system {r : ℝ} (hr : r ≠ 1) (ρ1 ρ2 : ℝ) :
    OKSystem (C2 r) ![ρ1, ρ2] (ok2w r ρ1 ρ2) (ok2m r ρ1 ρ2) := by
  have h : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [C2, ok2w, ok2m, Fin.sum_univ_two] <;> field_simp <;> ring
  · simp [ok2w, Fin.sum_univ_two]; ring

/-- Equal correlations: ordinary kriging averages the two sites. -/
theorem ok2w_equal (r ρ : ℝ) : ok2w r ρ ρ = ![1 / 2, 1 / 2] := by
  funext i; fin_cases i <;> simp [ok2w]

theorem ok2_variance {r : ℝ} (hr : r ≠ 1) (ρ1 ρ2 : ℝ) :
    krigMSE (C2 r) ![ρ1, ρ2] 1 (ok2w r ρ1 ρ2) =
      1 - (ρ1 * (ok2w r ρ1 ρ2 0) + ρ2 * (ok2w r ρ1 ρ2 1)) - ok2m r ρ1 ρ2 := by
  rw [ok_variance _ _ _ (ok2_system hr ρ1 ρ2)]
  simp [Fin.sum_univ_two]; ring

/-- Two sites: sigma_OK^2 >= sigma_SK^2 for every admissible correlation. -/
theorem ok2_ge_sk2 {r : ℝ} (hr : |r| < 1) (ρ1 ρ2 : ℝ) :
    krigMSE (C2 r) ![ρ1, ρ2] 1 (sk2w r ρ1 ρ2) ≤ krigMSE (C2 r) ![ρ1, ρ2] 1 (ok2w r ρ1 ρ2) := by
  have hr2 : r ^ 2 ≠ 1 := by
    intro h; have : |r| ^ 2 = 1 := by rw [sq_abs]; exact h
    nlinarith [abs_nonneg r]
  have hr1 : r ≠ 1 := by intro h; rw [h] at hr; norm_num at hr
  exact ok_ge_sk _ (C2_symm r) (C2_psd hr.le) _ _ (sk2_system hr2 ρ1 ρ2) (ok2_system hr1 ρ1 ρ2)
/-! ## 4. Spatial autocorrelation: Moran's I and Geary's C -/

/-- Sample mean. -/
def xbar {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- Deviations from the sample mean. -/
def dev {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ := x i - xbar x

/-- Centered sum of squares. -/
def SS {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, dev x i ^ 2

/-- Total weight S_0. -/
def S0 {n : ℕ} (W : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, W i j

def moranNum {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, W i j * (dev x i * dev x j)

def gearyNum {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, W i j * (x i - x j) ^ 2

/-- Moran's I. -/
def moranI {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (n / S0 W) * moranNum W x / SS x

/-- Geary's C. -/
def gearyC {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ((n - 1) / (2 * S0 W)) * gearyNum W x / SS x

theorem sum_dev {n : ℕ} (x : Fin n → ℝ) : ∑ i, dev x i = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold dev xbar
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

theorem SS_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ SS x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- SS = sum x_i^2 - n xbar^2. -/
theorem SS_eq {n : ℕ} (x : Fin n → ℝ) : SS x = ∑ i, x i ^ 2 - n * xbar x ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [SS]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum : ∑ i, x i = n * xbar x := by unfold xbar; field_simp
  unfold SS dev
  have : ∀ i, (x i - xbar x) ^ 2 = x i ^ 2 - 2 * xbar x * x i + xbar x ^ 2 := fun i => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- SS = 0 iff the field is constant (n >= 1). -/
theorem SS_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) : SS x = 0 ↔ ∀ i, x i = xbar x := by
  unfold SS
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  constructor
  · intro h i; have := h i (Finset.mem_univ _); unfold dev at this
    have := pow_eq_zero_iff (two_ne_zero) |>.mp this; linarith
  · intro h i _; unfold dev; rw [h i]; ring

theorem xbar_affine {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℝ) (a b : ℝ) :
    xbar (fun i => a * x i + b) = a * xbar x + b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold xbar
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem dev_affine {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) (i : Fin n) :
    dev (fun i => a * x i + b) i = a * dev x i := by
  have hn : n ≠ 0 := (Fin.pos i).ne'
  unfold dev; rw [xbar_affine hn]; ring

theorem SS_affine {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) :
    SS (fun i => a * x i + b) = a ^ 2 * SS x := by
  unfold SS; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [dev_affine]; ring

theorem moranNum_affine {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (a b : ℝ) :
    moranNum W (fun i => a * x i + b) = a ^ 2 * moranNum W x := by
  unfold moranNum; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [dev_affine, dev_affine]; ring

theorem gearyNum_affine {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (a b : ℝ) :
    gearyNum W (fun i => a * x i + b) = a ^ 2 * gearyNum W x := by
  unfold gearyNum; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

/-- Moran's I is invariant under x -> a x + b for every a /= 0 (shift, scale and sign flip). -/
theorem moranI_affine {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) : moranI W (fun i => a * x i + b) = moranI W x := by
  unfold moranI
  rw [moranNum_affine, SS_affine,
    show (n : ℝ) / S0 W * (a ^ 2 * moranNum W x) = a ^ 2 * ((n : ℝ) / S0 W * moranNum W x) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

theorem gearyC_affine {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) : gearyC W (fun i => a * x i + b) = gearyC W x := by
  unfold gearyC
  rw [gearyNum_affine, SS_affine,
    show ((n : ℝ) - 1) / (2 * S0 W) * (a ^ 2 * gearyNum W x) =
      a ^ 2 * (((n : ℝ) - 1) / (2 * S0 W) * gearyNum W x) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

theorem moranI_shift {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (b : ℝ) :
    moranI W (fun i => x i + b) = moranI W x := by
  have := moranI_affine W x one_ne_zero b; simpa using this

theorem gearyC_shift {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (b : ℝ) :
    gearyC W (fun i => x i + b) = gearyC W x := by
  have := gearyC_affine W x one_ne_zero b; simpa using this

theorem moranI_neg {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    moranI W (fun i => -x i) = moranI W x := by
  have := moranI_affine W x (neg_ne_zero.mpr one_ne_zero) 0; simpa using this

theorem gearyC_neg {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    gearyC W (fun i => -x i) = gearyC W x := by
  have := gearyC_affine W x (neg_ne_zero.mpr one_ne_zero) 0; simpa using this

theorem moranI_scale {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) {a : ℝ} (ha : 0 < a) :
    moranI W (fun i => a * x i) = moranI W x := by
  have := moranI_affine W x ha.ne' 0; simpa using this

theorem gearyC_scale {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) {a : ℝ} (ha : 0 < a) :
    gearyC W (fun i => a * x i) = gearyC W x := by
  have := gearyC_affine W x ha.ne' 0; simpa using this

/-- Scaling the weights leaves Moran's I and Geary's C unchanged. -/
theorem moranI_weight_scale {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) :
    moranI (fun i j => t * W i j) x = moranI W x := by
  unfold moranI moranNum S0
  have e1 : ∑ i, ∑ j, t * W i j = t * ∑ i, ∑ j, W i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have e2 : ∑ i, ∑ j, t * W i j * (dev x i * dev x j) = t * ∑ i, ∑ j, W i j * (dev x i * dev x j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  by_cases hS : ∑ i, ∑ j, W i j = 0
  · rw [hS]; simp
  · field_simp

theorem gearyC_weight_scale {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) :
    gearyC (fun i j => t * W i j) x = gearyC W x := by
  unfold gearyC gearyNum S0
  have e1 : ∑ i, ∑ j, t * W i j = t * ∑ i, ∑ j, W i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have e2 : ∑ i, ∑ j, t * W i j * (x i - x j) ^ 2 = t * ∑ i, ∑ j, W i j * (x i - x j) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  by_cases hS : ∑ i, ∑ j, W i j = 0
  · rw [hS]; simp
  · field_simp

/-- Increments equal deviation increments. -/
theorem sub_eq_dev_sub {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : x i - x j = dev x i - dev x j := by
  unfold dev; ring

/-- Geary numerator in deviation form, for symmetric weights with uniform row sums r:
sum_ij W_ij (x_i - x_j)^2 = 2 r SS - 2 sum_ij W_ij d_i d_j. -/
theorem gearyNum_eq {n : ℕ} (W : Fin n → Fin n → ℝ) (hsym : ∀ i j, W i j = W j i) (r : ℝ)
    (hrow : ∀ i, ∑ j, W i j = r) (x : Fin n → ℝ) :
    gearyNum W x = 2 * r * SS x - 2 * moranNum W x := by
  have e : ∀ i j, W i j * (x i - x j) ^ 2 =
      dev x i ^ 2 * W i j + dev x j ^ 2 * W i j - 2 * (W i j * (dev x i * dev x j)) := by
    intro i j; rw [sub_eq_dev_sub]; ring
  have h1 : ∑ i, ∑ j, dev x i ^ 2 * W i j = r * SS x := by
    unfold SS; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hrow]; ring
  have h2 : ∑ i, ∑ j, dev x j ^ 2 * W i j = r * SS x := by
    rw [Finset.sum_comm]; unfold SS; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← Finset.mul_sum]
      have : ∑ i, W i j = r := by rw [← hrow j]; exact Finset.sum_congr rfl fun i _ => hsym i j
      rw [this]; ring
  unfold gearyNum
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2]
  simp only [← Finset.mul_sum]
  unfold moranNum; ring

theorem S0_of_rows {n : ℕ} (W : Fin n → Fin n → ℝ) (r : ℝ) (hrow : ∀ i, ∑ j, W i j = r) :
    S0 W = n * r := by
  unfold S0; simp [hrow]

/-- The exact Moran-Geary identity: C = ((n - 1) / n) (1 - I) for symmetric weights with uniform
row sums (row-standardized symmetric, regular lattices, complete graphs). -/
theorem geary_moran_identity {n : ℕ} (hn : n ≠ 0) (W : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, W i j = W j i) {r : ℝ} (hr : r ≠ 0) (hrow : ∀ i, ∑ j, W i j = r)
    (x : Fin n → ℝ) (hSS : SS x ≠ 0) :
    gearyC W x = ((n - 1) / n) * (1 - moranI W x) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold gearyC moranI
  rw [gearyNum_eq W hsym r hrow, S0_of_rows W r hrow]
  field_simp

/-- Uniform off-diagonal weights of the complete graph. -/
def completeW {n : ℕ} (i j : Fin n) : ℝ := if i = j then 0 else 1

theorem completeW_symm {n : ℕ} (i j : Fin n) : completeW i j = completeW j i := by
  unfold completeW; by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem completeW_mul_sum {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    ∑ j, completeW i j * f j = ∑ j, f j - f i := by
  have : ∀ j, completeW i j * f j = f j - if i = j then f j else 0 := by
    intro j; unfold completeW; split_ifs <;> ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem completeW_row {n : ℕ} (i : Fin n) : ∑ j, completeW i j = n - 1 := by
  have := completeW_mul_sum i (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [this]

theorem S0_complete (n : ℕ) : S0 (completeW (n := n)) = n * (n - 1) :=
  S0_of_rows _ _ completeW_row

theorem moranNum_complete {n : ℕ} (x : Fin n → ℝ) : moranNum completeW x = - SS x := by
  unfold moranNum SS
  have : ∀ i, ∑ j, completeW i j * (dev x i * dev x j) = dev x i * ∑ j, dev x j - dev x i ^ 2 := by
    intro i; rw [completeW_mul_sum, Finset.mul_sum]; ring
  simp only [this, sum_dev, mul_zero, zero_sub, Finset.sum_neg_distrib]

theorem gearyNum_complete {n : ℕ} (x : Fin n → ℝ) : gearyNum completeW x = 2 * n * SS x := by
  have hsym : ∀ i j, completeW (n := n) i j = completeW j i := completeW_symm
  rw [gearyNum_eq completeW hsym (n - 1) completeW_row, moranNum_complete]; ring

/-- On the complete graph Moran's I equals -1/(n - 1) for every non-constant x: the exact
randomization expectation E[I] = -1/(n - 1). -/
theorem moranI_complete {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (hSS : SS x ≠ 0) :
    moranI completeW x = -1 / (n - 1) := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  unfold moranI; rw [moranNum_complete, S0_complete]
  field_simp

/-- On the complete graph Geary's C equals 1 for every non-constant x (E[C] = 1). -/
theorem gearyC_complete {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (hSS : SS x ≠ 0) :
    gearyC completeW x = 1 := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  unfold gearyC; rw [gearyNum_complete, S0_complete]
  field_simp

/-- Geary's C is nonnegative for nonnegative weights. -/
theorem gearyC_nonneg {n : ℕ} (hn : 1 ≤ n) (W : Fin n → Fin n → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (x : Fin n → ℝ) : 0 ≤ gearyC W x := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hS : 0 ≤ S0 W := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hW i j
  have hG : 0 ≤ gearyNum W x :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hW i j) (sq_nonneg _)
  unfold gearyC
  exact div_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) hG) (SS_nonneg x)

/-- Cauchy-Schwarz / Schur bound on the Moran numerator. -/
theorem moranNum_abs_le {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (R : ℝ)
    (hrow : ∀ i, ∑ j, |W i j| ≤ R) (hcol : ∀ j, ∑ i, |W i j| ≤ R) :
    |moranNum W x| ≤ R * SS x := by
  have h1 : |moranNum W x| ≤ ∑ i, ∑ j, |W i j| * ((dev x i ^ 2 + dev x j ^ 2) / 2) := by
    unfold moranNum
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul]
    nlinarith [sq_nonneg (|dev x i| - |dev x j|), sq_abs (dev x i), sq_abs (dev x j)]
  have e : ∀ i j, |W i j| * ((dev x i ^ 2 + dev x j ^ 2) / 2) =
      dev x i ^ 2 * |W i j| / 2 + dev x j ^ 2 * |W i j| / 2 := by intro i j; ring
  have h2 : ∑ i, ∑ j, dev x i ^ 2 * |W i j| / 2 ≤ R * SS x / 2 := by
    calc ∑ i, ∑ j, dev x i ^ 2 * |W i j| / 2 = (∑ i, dev x i ^ 2 * ∑ j, |W i j|) / 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ (∑ i, dev x i ^ 2 * R) / 2 := by
          gcongr with i; exact hrow i
      _ = R * SS x / 2 := by unfold SS; rw [← Finset.sum_mul]; ring
  have h3 : ∑ i, ∑ j, dev x j ^ 2 * |W i j| / 2 ≤ R * SS x / 2 := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, dev x j ^ 2 * |W i j| / 2 = (∑ j, dev x j ^ 2 * ∑ i, |W i j|) / 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ (∑ j, dev x j ^ 2 * R) / 2 := by
          gcongr with j; exact hcol j
      _ = R * SS x / 2 := by unfold SS; rw [← Finset.sum_mul]; ring
  simp only [e, Finset.sum_add_distrib] at h1
  linarith

/-- |I| <= (n / S_0) R when the absolute row and column sums are bounded by R. -/
theorem moranI_abs_le {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (R : ℝ)
    (hrow : ∀ i, ∑ j, |W i j| ≤ R) (hcol : ∀ j, ∑ i, |W i j| ≤ R) (hS : 0 < S0 W)
    (hSS : 0 < SS x) : |moranI W x| ≤ (n / S0 W) * R := by
  have hb := moranNum_abs_le W x R hrow hcol
  have hnS : 0 ≤ (n : ℝ) / S0 W := div_nonneg (Nat.cast_nonneg n) hS.le
  unfold moranI
  rw [abs_div, abs_mul, abs_of_nonneg hnS, abs_of_pos hSS, div_le_iff₀ hSS]
  calc (n : ℝ) / S0 W * |moranNum W x| ≤ (n : ℝ) / S0 W * (R * SS x) :=
        mul_le_mul_of_nonneg_left hb hnS
    _ = (n : ℝ) / S0 W * R * SS x := by ring

/-- |I| <= 1 for nonnegative symmetric weights with uniform row sums. -/
theorem moranI_abs_le_one {n : ℕ} (W : Fin n → Fin n → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (hsym : ∀ i j, W i j = W j i) {r : ℝ} (hr : 0 < r) (hrow : ∀ i, ∑ j, W i j = r)
    (x : Fin n → ℝ) (hSS : 0 < SS x) : |moranI W x| ≤ 1 := by
  have hn : n ≠ 0 := by
    rintro rfl; simp [SS] at hSS
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have habs : ∀ i j, |W i j| = W i j := fun i j => abs_of_nonneg (hW i j)
  have hrow' : ∀ i, ∑ j, |W i j| ≤ r := fun i => by simp only [habs, hrow, le_refl]
  have hcol' : ∀ j, ∑ i, |W i j| ≤ r := fun j => by
    simp only [habs]; rw [← hrow j]; exact le_of_eq (Finset.sum_congr rfl fun i _ => hsym i j)
  have hS0 : S0 W = n * r := S0_of_rows W r hrow
  have := moranI_abs_le W x r hrow' hcol' (by rw [hS0]; positivity) hSS
  rwa [hS0, show (n : ℝ) / (n * r) * r = 1 by field_simp] at this

/-! ## 5. Spatial point patterns: Ripley's K, Besag's L, pair correlation, F / G / J -/

/-- Ripley's K under complete spatial randomness in the plane. -/
def kCSR (r : ℝ) : ℝ := Real.pi * r ^ 2

/-- Besag's variance-stabilized L function. -/
def besagL (K : ℝ → ℝ) (r : ℝ) : ℝ := Real.sqrt (K r / Real.pi)

/-- Pair correlation function g(r) = K'(r) / (2 pi r). -/
def pcf (K : ℝ → ℝ) (r : ℝ) : ℝ := deriv K r / (2 * Real.pi * r)

theorem kCSR_zero : kCSR 0 = 0 := by simp [kCSR]

theorem kCSR_nonneg (r : ℝ) : 0 ≤ kCSR r := mul_nonneg Real.pi_pos.le (sq_nonneg r)

theorem kCSR_hasDerivAt (r : ℝ) : HasDerivAt kCSR (2 * Real.pi * r) r := by
  have h := (hasDerivAt_pow 2 r).const_mul Real.pi
  exact h.congr_deriv (by norm_num; ring)

theorem kCSR_strictMonoOn : StrictMonoOn kCSR (Ici 0) := by
  intro x hx y _ hxy; unfold kCSR
  have : x ^ 2 < y ^ 2 := by nlinarith [show (0:ℝ) ≤ x from hx]
  exact mul_lt_mul_of_pos_left this Real.pi_pos

theorem kCSR_convexOn : ConvexOn ℝ univ kCSR := by
  show ConvexOn ℝ univ (fun r : ℝ => Real.pi * r ^ 2)
  have := (even_two.convexOn_pow (𝕜 := ℝ)).smul Real.pi_pos.le
  simp only [smul_eq_mul] at this
  exact this

/-- K is quadratic: K(t r) = t^2 K(r). -/
theorem kCSR_scale (t r : ℝ) : kCSR (t * r) = t ^ 2 * kCSR r := by unfold kCSR; ring

theorem kCSR_two : kCSR 2 = 4 * Real.pi := by unfold kCSR; ring

theorem besagL_CSR {r : ℝ} (hr : 0 ≤ r) : besagL kCSR r = r := by
  unfold besagL kCSR
  rw [show Real.pi * r ^ 2 / Real.pi = r ^ 2 by field_simp, Real.sqrt_sq hr]

theorem besagL_CSR_sub {r : ℝ} (hr : 0 ≤ r) : besagL kCSR r - r = 0 := by
  rw [besagL_CSR hr]; ring

theorem besagL_CSR_two : besagL kCSR 2 = 2 := besagL_CSR (by norm_num)

theorem besagL_nonneg (K : ℝ → ℝ) (r : ℝ) : 0 ≤ besagL K r := Real.sqrt_nonneg _

/-- Inverse relation: K = pi L^2 whenever K >= 0. -/
theorem kOfL {K : ℝ → ℝ} {r : ℝ} (hK : 0 ≤ K r) : Real.pi * besagL K r ^ 2 = K r := by
  unfold besagL
  rw [Real.sq_sqrt (div_nonneg hK Real.pi_pos.le)]; field_simp

/-- Clustering: K(r) > pi r^2 iff L(r) > r. -/
theorem cluster_iff {K : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    kCSR r < K r ↔ r < besagL K r := by
  unfold besagL kCSR
  rw [Real.lt_sqrt hr, lt_div_iff₀ Real.pi_pos, mul_comm]

/-- Regularity: K(r) < pi r^2 iff L(r) < r. -/
theorem regular_iff {K : ℝ → ℝ} {r : ℝ} (hK : 0 ≤ K r) (hr : 0 ≤ r) :
    K r < kCSR r ↔ besagL K r < r := by
  constructor
  · intro h
    have hr0 : 0 < r := by
      rcases eq_or_lt_of_le hr with e | e
      · subst e; rw [kCSR_zero] at h; linarith
      · exact e
    unfold besagL
    rw [Real.sqrt_lt' hr0, div_lt_iff₀ Real.pi_pos]
    unfold kCSR at h; linarith
  · intro h
    have hr0 : 0 < r := lt_of_le_of_lt (besagL_nonneg K r) h
    unfold besagL at h
    rw [Real.sqrt_lt' hr0, div_lt_iff₀ Real.pi_pos] at h
    unfold kCSR; linarith

/-- Equality case: K(r) = pi r^2 iff L(r) = r. -/
theorem csr_eq_iff {K : ℝ → ℝ} {r : ℝ} (hK : 0 ≤ K r) (hr : 0 ≤ r) :
    K r = kCSR r ↔ besagL K r = r := by
  constructor
  · intro h; unfold besagL; rw [h]; exact besagL_CSR hr
  · intro h; rw [← kOfL hK, h]; rfl

theorem pcf_CSR {r : ℝ} (hr : 0 < r) : pcf kCSR r = 1 := by
  unfold pcf; rw [(kCSR_hasDerivAt r).deriv]
  have : 2 * Real.pi * r ≠ 0 := by positivity
  exact div_self this

/-- Ripley's K of a Poisson cluster-type model K(r) = pi r^2 + c with c > 0 (e.g. small-scale
clustering) has L(r) > r everywhere. -/
theorem cluster_offset {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    r < besagL (fun s => kCSR s + c) r := by
  rw [← cluster_iff hr]; linarith

/-- Nearest-neighbour distance distribution under planar CSR with intensity lam
(equal to the empty-space function by Slivnyak's theorem). -/
def gCSR (lam r : ℝ) : ℝ := 1 - Real.exp (-(lam * Real.pi) * r ^ 2)

/-- Empty-space (spherical contact) distribution F(r) = 1 - P(no point in a disc of area pi r^2). -/
def fCSR (lam r : ℝ) : ℝ := 1 - Real.exp (-(lam * kCSR r))

/-- The J function (1 - G) / (1 - F). -/
def jFun (G F : ℝ → ℝ) (r : ℝ) : ℝ := (1 - G r) / (1 - F r)

theorem fCSR_eq_gCSR (lam r : ℝ) : fCSR lam r = gCSR lam r := by
  unfold fCSR gCSR kCSR; ring_nf

theorem jFun_CSR (lam r : ℝ) : jFun (gCSR lam) (fCSR lam) r = 1 := by
  unfold jFun; rw [fCSR_eq_gCSR]
  have : 1 - gCSR lam r ≠ 0 := by unfold gCSR; simp [Real.exp_ne_zero]
  exact div_self this

theorem gCSR_zero (lam : ℝ) : gCSR lam 0 = 0 := by simp [gCSR]

theorem gCSR_hasDerivAt (lam r : ℝ) :
    HasDerivAt (gCSR lam) (2 * lam * Real.pi * r * Real.exp (-(lam * Real.pi) * r ^ 2)) r := by
  have h := (((hasDerivAt_pow 2 r).const_mul (-(lam * Real.pi))).exp).const_sub 1
  exact h.congr_deriv (by norm_num; ring)

theorem gCSR_strictMonoOn {lam : ℝ} (hlam : 0 < lam) : StrictMonoOn (gCSR lam) (Ici 0) := by
  intro x hx y _ hxy; unfold gCSR
  have : x ^ 2 < y ^ 2 := by nlinarith [show (0:ℝ) ≤ x from hx]
  have hl : 0 < lam * Real.pi := mul_pos hlam Real.pi_pos
  have := Real.exp_lt_exp.mpr (show -(lam * Real.pi) * y ^ 2 < -(lam * Real.pi) * x ^ 2 by nlinarith)
  linarith

theorem gCSR_lt_one (lam r : ℝ) : gCSR lam r < 1 := by
  unfold gCSR; linarith [Real.exp_pos (-(lam * Real.pi) * r ^ 2)]

theorem gCSR_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (r : ℝ) : 0 ≤ gCSR lam r := by
  unfold gCSR
  have : Real.exp (-(lam * Real.pi) * r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg (mul_nonneg hlam Real.pi_pos.le) (sq_nonneg r); linarith)
  linarith

theorem gCSR_tendsto_one {lam : ℝ} (hlam : 0 < lam) : Tendsto (gCSR lam) atTop (𝓝 1) := by
  have hl : 0 < lam * Real.pi := mul_pos hlam Real.pi_pos
  have h2 : Tendsto (fun r : ℝ => lam * Real.pi * r ^ 2) atTop atTop :=
    (tendsto_pow_atTop (two_ne_zero (α := ℕ))).const_mul_atTop hl
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
  have := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at this
  exact this.congr fun r => by simp [gCSR, Function.comp, neg_mul]

/-- Mean nearest-neighbour distance under CSR (Clark-Evans): integral of 1 - G equals
1 / (2 sqrt lam). -/
theorem mean_nn_distance {lam : ℝ} (hlam : 0 < lam) :
    ∫ r in Ioi (0:ℝ), (1 - gCSR lam r) = 1 / (2 * Real.sqrt lam) := by
  have e : ∀ r, 1 - gCSR lam r = Real.exp (-(lam * Real.pi) * r ^ 2) := fun r => by
    unfold gCSR; ring
  simp only [e]
  rw [integral_gaussian_Ioi]
  have : Real.pi / (lam * Real.pi) = lam⁻¹ := by field_simp
  rw [this, Real.sqrt_inv]
  have : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  field_simp

/-- Edge-uncorrected empirical K function: (A / (n (n - 1))) * #{ordered pairs i /= j within r}. -/
def kHat {n : ℕ} (A : ℝ) (d : Fin n → Fin n → ℝ) (r : ℝ) : ℝ :=
  A / (n * (n - 1)) * ∑ i, ∑ j, if i ≠ j ∧ d i j ≤ r then (1:ℝ) else 0

theorem kHat_nonneg {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 ≤ A) (d : Fin n → Fin n → ℝ) (r : ℝ) :
    0 ≤ kHat A d r := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold kHat
  refine mul_nonneg (div_nonneg hA (mul_nonneg (by linarith) (by linarith)))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs <;> norm_num

theorem kHat_mono {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 ≤ A) (d : Fin n → Fin n → ℝ) :
    Monotone (kHat A d) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  intro r s hrs
  unfold kHat
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    (div_nonneg hA (mul_nonneg (by linarith) (by linarith)))
  by_cases h : i ≠ j ∧ d i j ≤ r
  · simp [h.1, h.2, h.2.trans hrs]
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

/-- Once r exceeds every interpoint distance, the empirical K equals the window area A. -/
theorem kHat_large {n : ℕ} (hn : 2 ≤ n) (A : ℝ) (d : Fin n → Fin n → ℝ) (r : ℝ)
    (hr : ∀ i j, d i j ≤ r) : kHat A d r = A := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold kHat
  have : ∀ i : Fin n, ∑ j, (if i ≠ j ∧ d i j ≤ r then (1:ℝ) else 0) = ∑ j, completeW i j := by
    intro i; refine Finset.sum_congr rfl fun j _ => ?_
    unfold completeW
    by_cases h : i = j
    · simp [h]
    · simp [h, hr i j]
  simp only [this, completeW_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  field_simp

/-! ## 6. Concrete numerical examples -/



theorem ex_expV_three : expV 3 = 1 - Real.exp (-3) ∧ (95 / 100 : ℝ) < expV 3 :=
  ⟨rfl, expV_three_gt⟩

/-- Matheron on z = (0, 1, 3) with lag class {(0,1), (1,2)}: (1 + 4) / 4 = 5/4. -/
theorem ex_matheron :
    matheron ({((0 : Fin 3), (1 : Fin 3)), (1, 2)} : Finset (Fin 3 × Fin 3)) ![0, 1, 3] = 5 / 4 := by
  unfold matheron
  rw [Finset.sum_pair (by decide), Finset.card_pair (by decide)]
  simp; norm_num

/-- Matheron with both lag-1 and lag-2 pairs on (0, 1, 3): (1 + 4 + 9) / 6 = 7/3. -/
theorem ex_matheron_all :
    matheron ({((0 : Fin 3), (1 : Fin 3)), (1, 2), (0, 2)} : Finset (Fin 3 × Fin 3)) ![0, 1, 3] =
      7 / 3 := by
  unfold matheron
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.card_insert_of_notMem
    (by decide), Finset.card_pair (by decide)]
  simp; norm_num

theorem ex_sk1 : krigMSE C1 (fun _ => 1 / 2) 1 (fun _ => 1 / 2) = 3 / 4 := by
  rw [sk1_variance]; norm_num

theorem ex_ok1 : krigMSE C1 (fun _ => 1 / 2) 1 (fun _ => 1) = 1 := by
  rw [ok1_variance]; norm_num

theorem ex_sk1_lt_prior : krigMSE C1 (fun _ => 1 / 2) 1 (fun _ => 1 / 2) < 1 := by
  rw [ex_sk1]; norm_num

theorem ex_ok1_gt_sk1 :
    krigMSE C1 (fun _ => 1 / 2) 1 (fun _ => 1 / 2) < krigMSE C1 (fun _ => 1 / 2) 1 (fun _ => 1) := by
  rw [ex_sk1, ex_ok1]; norm_num

theorem ex_sk2_weights : sk2w (1 / 2) (1 / 2) (1 / 2) = ![1 / 3, 1 / 3] := by
  funext i; fin_cases i <;> simp [sk2w] <;> norm_num

theorem ex_sk2 : krigMSE (C2 (1 / 2)) ![1 / 2, 1 / 2] 1 (sk2w (1 / 2) (1 / 2) (1 / 2)) = 2 / 3 := by
  rw [sk2_variance (by norm_num)]; norm_num

theorem ex_ok2_m : ok2m (1 / 2) (1 / 2) (1 / 2) = -1 / 4 := by unfold ok2m; norm_num

theorem ex_ok2 : krigMSE (C2 (1 / 2)) ![1 / 2, 1 / 2] 1 (ok2w (1 / 2) (1 / 2) (1 / 2)) = 3 / 4 := by
  rw [ok2_variance (by norm_num), ok2w_equal, ex_ok2_m]; simp; norm_num

theorem ex_ok2_gt_sk2 :
    krigMSE (C2 (1 / 2)) ![1 / 2, 1 / 2] 1 (sk2w (1 / 2) (1 / 2) (1 / 2)) <
      krigMSE (C2 (1 / 2)) ![1 / 2, 1 / 2] 1 (ok2w (1 / 2) (1 / 2) (1 / 2)) := by
  rw [ex_sk2, ex_ok2]; norm_num

/-- Adding a second correlated site reduces the SK variance from 3/4 to 2/3. -/
theorem ex_sk2_lt_sk1 :
    krigMSE (C2 (1 / 2)) ![1 / 2, 1 / 2] 1 (sk2w (1 / 2) (1 / 2) (1 / 2)) <
      krigMSE C1 (fun _ => 1 / 2) 1 (fun _ => 1 / 2) := by
  rw [ex_sk2, ex_sk1]; norm_num

/-- Rook weights of the 4-cycle 0 - 1 - 2 - 3 - 0. -/
def cycle4W : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0]]

def alt4 : Fin 4 → ℝ := ![1, -1, 1, -1]

theorem ex_alt4_xbar : xbar alt4 = 0 := by
  simp [xbar, alt4, Fin.sum_univ_four]

theorem ex_alt4_SS : SS alt4 = 4 := by
  unfold SS dev; rw [ex_alt4_xbar]; simp [alt4, Fin.sum_univ_four]; norm_num

theorem ex_cycle4_S0 : S0 cycle4W = 8 := by
  simp [S0, cycle4W, Fin.sum_univ_four]; norm_num

/-- Perfect negative autocorrelation on the alternating 4-cycle: I = -1. -/
theorem ex_moranI_cycle4 : moranI cycle4W alt4 = -1 := by
  unfold moranI
  rw [ex_cycle4_S0, ex_alt4_SS]
  unfold moranNum dev; rw [ex_alt4_xbar]
  simp [alt4, cycle4W, Fin.sum_univ_four]; norm_num

/-- Geary's C = 3/2 on the alternating 4-cycle. -/
theorem ex_gearyC_cycle4 : gearyC cycle4W alt4 = 3 / 2 := by
  unfold gearyC
  rw [ex_cycle4_S0, ex_alt4_SS]
  simp [gearyNum, alt4, cycle4W, Fin.sum_univ_four]; norm_num

/-- Consistency with the Moran-Geary identity: (3/4) (1 - (-1)) = 3/2. -/
theorem ex_cycle4_identity : gearyC cycle4W alt4 = ((4:ℝ) - 1) / 4 * (1 - moranI cycle4W alt4) := by
  rw [ex_gearyC_cycle4, ex_moranI_cycle4]; norm_num

/-- Complete graph on 4 nodes with a non-constant field: I = -1/3, C = 1. -/
theorem ex_moranI_K4 : moranI (completeW (n := 4)) alt4 = -1 / 3 := by
  rw [moranI_complete (by norm_num) alt4 (by rw [ex_alt4_SS]; norm_num)]; norm_num

theorem ex_gearyC_K4 : gearyC (completeW (n := 4)) alt4 = 1 :=
  gearyC_complete (by norm_num) alt4 (by rw [ex_alt4_SS]; norm_num)

theorem ex_moranI_K4_ramp : moranI (completeW (n := 4)) ![0, 1, 2, 7] = -1 / 3 := by
  have h : SS (![0, 1, 2, 7] : Fin 4 → ℝ) ≠ 0 := by
    simp [SS, dev, xbar, Fin.sum_univ_four]; norm_num
  rw [moranI_complete (by norm_num) _ h]; norm_num



theorem ex_pcf_two : pcf kCSR 2 = 1 := pcf_CSR (by norm_num)

theorem ex_mean_nn_unit : ∫ r in Ioi (0:ℝ), (1 - gCSR 1 r) = 1 / 2 := by
  rw [mean_nn_distance one_pos, Real.sqrt_one]; norm_num

end

end StatKit.SpatialStatistics
