import StatKit.AsymptoticsAndDeltaMethod

/-!
# StatKit.ExtremeValueTheory: GEV max-stability, return levels, GPD peaks over threshold,
POT tail risk (VaR / ES), Hill and Pareto MLE, extremal index

Classical extreme value theory, stated exactly. The location-scale Gumbel law gets its density
(by HasDerivAt), mode, median, quantile function with both round trips, and exact max-stability
for integer and real powers. The generalized extreme value law (shape xi /= 0) gets positivity,
monotonicity on its support, the Frechet lower / reversed-Weibull upper endpoints, exact
max-stability with the normalizing constants (sigma t^xi, mu + sigma / xi (t^xi - 1)), the
quantile function with both round trips, the explicit Frechet and reversed-Weibull
specializations, and pointwise convergence to the Gumbel law as xi -> 0 (from HasDerivAt of log).
Return levels: exact exceedance probability 1 / T, the Gumbel sandwich
mu + sigma log (T - 1) < z_T < mu + sigma log T, convexity (xi > 0) / concavity (xi < 0) /
linearity (xi = 0) in the Gumbel reduced variate. Generalized Pareto: density by HasDerivAt, exact
threshold stability (Pickands-Balkema-de Haan), mean and second moment as exact improper (and,
for xi < 0, finite-support) integrals of the survival function, the linear mean excess function,
quantiles, and the Poisson-GPD / GEV identity. Peaks-over-threshold Value-at-Risk and Expected
Shortfall: exact tail probability, ES - VaR = mean excess at VaR, ES > VaR, ES / VaR -> 1 / (1 - xi)
as q -> 1 for xi in (0, 1), and monotonicity in q, sigma, xi. Hill estimator invariances, the
Pareto MLE (score, observed = Fisher information n / alpha^2, Cramer-Rao alpha^2 / n, delta
variance xi^2 / k), and the extremal index with the ARMAX(1) process (theta = 1 - rho).
-/

namespace StatKit.ExtremeValueTheory

open Finset Filter Topology MeasureTheory

noncomputable section

/-! ## 0. Real-power helpers and the power-log transform -/

/-- Negative real powers reverse strict order on the positive reals. -/
theorem rpow_lt_rpow_of_neg_exp {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : c < 0) :
    b ^ c < a ^ c := by
  have hb : 0 < b := ha.trans hab
  have h1 : b ^ c = (b ^ (-c))⁻¹ := by rw [Real.rpow_neg hb.le, inv_inv]
  have h2 : a ^ c = (a ^ (-c))⁻¹ := by rw [Real.rpow_neg ha.le, inv_inv]
  rw [h1, h2]
  exact (inv_lt_inv₀ (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos ha _)).mpr
    (Real.rpow_lt_rpow ha.le hab (by linarith))

theorem neg_one_div_neg_of_pos {ξ : ℝ} (hξ : 0 < ξ) : -1 / ξ < 0 :=
  div_neg_of_neg_of_pos (by norm_num) hξ

theorem neg_one_div_pos_of_neg {ξ : ℝ} (hξ : ξ < 0) : 0 < -1 / ξ :=
  div_pos_of_neg_of_neg (by norm_num) hξ

theorem neg_one_div_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) : -1 / ξ ≠ 0 :=
  div_ne_zero (by norm_num) hξ

theorem mul_neg_one_div {ξ : ℝ} (hξ : ξ ≠ 0) : ξ * (-1 / ξ) = -1 := by
  rw [mul_div_assoc', mul_neg_one, neg_div, div_self hξ]

theorem neg_mul_neg_one_div {ξ : ℝ} (hξ : ξ ≠ 0) : -ξ * (-1 / ξ) = 1 := by
  rw [neg_mul, mul_neg_one_div hξ, neg_neg]

theorem neg_one_div_mul_neg {ξ : ℝ} (hξ : ξ ≠ 0) : -1 / ξ * -ξ = 1 := by
  rw [mul_comm, neg_mul_neg_one_div hξ]

/-- The power-log (Box-Cox type) transform g_xi(r) = (r^(-xi) - 1) / xi; the GEV / GPD quantile
functions and the POT Value-at-Risk are affine in it. -/
def powerLog (ξ r : ℝ) : ℝ := (r ^ (-ξ) - 1) / ξ

theorem powerLog_one (ξ : ℝ) : powerLog ξ 1 = 0 := by
  simp [powerLog]

theorem powerLog_eq_exp (ξ : ℝ) {r : ℝ} (hr : 0 < r) :
    powerLog ξ r = (Real.exp (ξ * (-Real.log r)) - 1) / ξ := by
  unfold powerLog
  rw [Real.rpow_def_of_pos hr]
  congr 2
  ring_nf

/-- g_xi is strictly decreasing on (0, infinity) for every xi /= 0. -/
theorem powerLog_strictAntiOn {ξ : ℝ} (hξ : ξ ≠ 0) : StrictAntiOn (powerLog ξ) (Set.Ioi 0) := by
  intro r hr s hs hrs
  simp only [Set.mem_Ioi] at hr hs
  unfold powerLog
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · have h : r ^ (-ξ) < s ^ (-ξ) := Real.rpow_lt_rpow hr.le hrs (by linarith)
    have : (s ^ (-ξ) - 1) / ξ - (r ^ (-ξ) - 1) / ξ < 0 := by
      rw [← sub_div]
      exact div_neg_of_pos_of_neg (by linarith) hneg
    linarith
  · have h : s ^ (-ξ) < r ^ (-ξ) := rpow_lt_rpow_of_neg_exp hr hrs (by linarith)
    exact div_lt_div_of_pos_right (by linarith) hpos

theorem powerLog_pos {ξ r : ℝ} (hξ : ξ ≠ 0) (hr0 : 0 < r) (hr1 : r < 1) : 0 < powerLog ξ r := by
  have h := powerLog_strictAntiOn hξ (Set.mem_Ioi.mpr hr0) (Set.mem_Ioi.mpr one_pos) hr1
  rwa [powerLog_one] at h

theorem powerLog_neg {ξ r : ℝ} (hξ : ξ ≠ 0) (hr1 : 1 < r) : powerLog ξ r < 0 := by
  have h := powerLog_strictAntiOn hξ (Set.mem_Ioi.mpr one_pos)
    (Set.mem_Ioi.mpr (one_pos.trans hr1)) hr1
  rwa [powerLog_one] at h

/-- (exp (xi y) - 1) / xi -> y as xi -> 0, from HasDerivAt of exp. -/
theorem tendsto_expm1_div (y : ℝ) :
    Tendsto (fun ξ : ℝ => (Real.exp (ξ * y) - 1) / ξ) (𝓝[≠] 0) (𝓝 y) := by
  have hd : HasDerivAt (fun ξ : ℝ => Real.exp (ξ * y)) y 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const y).exp
    convert this using 1 <;> simp
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  refine hs.congr' ?_
  filter_upwards with ξ
  rw [slope_def_field]
  simp only [zero_mul, Real.exp_zero, sub_zero]

/-- g_xi(r) -> -log r as xi -> 0: the power-log transform degenerates to the log. -/
theorem tendsto_powerLog {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ξ => powerLog ξ r) (𝓝[≠] 0) (𝓝 (-Real.log r)) := by
  refine (tendsto_expm1_div (-Real.log r)).congr' ?_
  filter_upwards with ξ
  rw [powerLog_eq_exp ξ hr]

/-- (1 + xi z)^(-1 / xi) -> exp (-z) as xi -> 0 (from HasDerivAt of log at 1). -/
theorem tendsto_one_add_mul_rpow (z : ℝ) :
    Tendsto (fun ξ : ℝ => (1 + ξ * z) ^ (-1 / ξ)) (𝓝[≠] 0) (𝓝 (Real.exp (-z))) := by
  have hd : HasDerivAt (fun ξ : ℝ => Real.log (1 + ξ * z)) z 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const z).const_add 1).log (by simp)
    convert h1 using 1 <;> simp
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).neg
  have h2 := (Real.continuous_exp.tendsto _).comp hs
  have hpos : ∀ᶠ ξ in 𝓝[≠] (0 : ℝ), 0 < 1 + ξ * z := by
    have hc : Tendsto (fun ξ : ℝ => 1 + ξ * z) (𝓝 0) (𝓝 1) := by
      have h : Continuous fun ξ : ℝ => 1 + ξ * z := by fun_prop
      simpa using h.tendsto 0
    exact (hc.eventually (lt_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds
  refine h2.congr' ?_
  filter_upwards [hpos] with ξ hξ
  simp only [Function.comp_apply, slope_def_field]
  rw [Real.rpow_def_of_pos hξ]
  congr 1
  simp only [zero_mul, add_zero, Real.log_one, sub_zero]
  ring

/-- t e^(-t) <= e^(-1), the elementary inequality behind the Gumbel mode. -/
theorem mul_exp_neg_le (t : ℝ) : t * Real.exp (-t) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (t - 1)
  have e : Real.exp (t - 1) = Real.exp t * Real.exp (-1) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  have e2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h' : t ≤ Real.exp t * Real.exp (-1) := by rw [← e]; linarith
  calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-1) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [mul_comm (Real.exp t), mul_assoc, e2, mul_one]

theorem mul_exp_neg_lt {t : ℝ} (ht : t ≠ 1) : t * Real.exp (-t) < Real.exp (-1) := by
  have h := Real.add_one_lt_exp (sub_ne_zero.mpr ht)
  have e : Real.exp (t - 1) = Real.exp t * Real.exp (-1) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  have e2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h' : t < Real.exp t * Real.exp (-1) := by rw [← e]; linarith
  calc t * Real.exp (-t) < Real.exp t * Real.exp (-1) * Real.exp (-t) :=
        mul_lt_mul_of_pos_right h' (Real.exp_pos _)
    _ = Real.exp (-1) := by rw [mul_comm (Real.exp t), mul_assoc, e2, mul_one]

/-- u < -log (1 - u) for 0 < u < 1. -/
theorem lt_neg_log_one_sub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : u < -Real.log (1 - u) := by
  have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - u) (by linarith : 1 - u ≠ 1)
  linarith

/-- -log (1 - u) < u / (1 - u) for 0 < u < 1. -/
theorem neg_log_one_sub_lt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    -Real.log (1 - u) < u / (1 - u) := by
  have hpos : 0 < 1 - u := by linarith
  have hne : 1 / (1 - u) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hpos.ne']
    intro h; linarith
  have h := Real.log_lt_sub_one_of_pos (one_div_pos.mpr hpos) hne
  rw [one_div, Real.log_inv] at h
  have e : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
  linarith

/-! ## 1. The Gumbel law -/

/-- Gumbel CDF with location mu and scale sigma. -/
def gumbelCDF (μ σ x : ℝ) : ℝ := Real.exp (-Real.exp (-(x - μ) / σ))

/-- Gumbel density. -/
def gumbelPDF (μ σ x : ℝ) : ℝ := (1 / σ) * Real.exp (-(x - μ) / σ) * gumbelCDF μ σ x

/-- Gumbel quantile function. -/
def gumbelQuantile (μ σ p : ℝ) : ℝ := μ - σ * Real.log (-Real.log p)

theorem gumbelCDF_pos (μ σ x : ℝ) : 0 < gumbelCDF μ σ x := Real.exp_pos _

theorem gumbelCDF_lt_one (μ σ x : ℝ) : gumbelCDF μ σ x < 1 := by
  unfold gumbelCDF
  rw [Real.exp_lt_one_iff]
  have := Real.exp_pos (-(x - μ) / σ)
  linarith

theorem gumbelCDF_mem_Ioo (μ σ x : ℝ) : gumbelCDF μ σ x ∈ Set.Ioo 0 1 :=
  ⟨gumbelCDF_pos μ σ x, gumbelCDF_lt_one μ σ x⟩

theorem gumbelCDF_strictMono {μ σ : ℝ} (hσ : 0 < σ) : StrictMono (gumbelCDF μ σ) := by
  intro x y hxy
  unfold gumbelCDF
  rw [Real.exp_lt_exp, neg_lt_neg_iff, Real.exp_lt_exp]
  exact div_lt_div_of_pos_right (by linarith) hσ

theorem gumbelCDF_at_loc (μ σ : ℝ) : gumbelCDF μ σ μ = Real.exp (-1) := by
  simp [gumbelCDF]

theorem gumbelCDF_standardize (μ σ x : ℝ) :
    gumbelCDF μ σ x = gumbelCDF 0 1 ((x - μ) / σ) := by
  unfold gumbelCDF
  rw [sub_zero, div_one, neg_div]

/-- The Gumbel density is the derivative of the Gumbel CDF. -/
theorem hasDerivAt_gumbelCDF (μ σ x : ℝ) : HasDerivAt (gumbelCDF μ σ) (gumbelPDF μ σ x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y - μ) / σ) (-1 / σ) x :=
    ((hasDerivAt_id x).sub_const μ).neg.div_const σ
  have h2 := h1.exp.neg.exp
  show HasDerivAt (fun y => Real.exp (-Real.exp (-(y - μ) / σ))) _ x
  convert h2 using 1
  unfold gumbelPDF gumbelCDF
  simp only [Pi.neg_apply]
  ring

theorem gumbelPDF_pos {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < gumbelPDF μ σ x := by
  unfold gumbelPDF
  have := gumbelCDF_pos μ σ x
  have := Real.exp_pos (-(x - μ) / σ)
  positivity

/-- The Gumbel mode is mu: the density is maximal at the location. -/
theorem gumbelPDF_le_mode {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) : gumbelPDF μ σ x ≤ gumbelPDF μ σ μ := by
  unfold gumbelPDF gumbelCDF
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_exp_neg_le _) (by positivity)

/-- The Gumbel mode is unique. -/
theorem gumbelPDF_lt_mode {μ σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : x ≠ μ) :
    gumbelPDF μ σ x < gumbelPDF μ σ μ := by
  have ht : Real.exp (-(x - μ) / σ) ≠ 1 := by
    intro h
    rw [Real.exp_eq_one_iff] at h
    have : -(x - μ) = 0 := by
      rcases div_eq_zero_iff.mp h with h | h
      · exact h
      · exact absurd h hσ.ne'
    exact hx (by linarith)
  unfold gumbelPDF gumbelCDF
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left (mul_exp_neg_lt ht) (by positivity)

theorem gumbelPDF_mode_value (μ σ : ℝ) : gumbelPDF μ σ μ = Real.exp (-1) / σ := by
  unfold gumbelPDF gumbelCDF
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero]
  ring

/-- The Gumbel median is mu - sigma log (log 2). -/
theorem gumbelCDF_median {μ σ : ℝ} (hσ : σ ≠ 0) :
    gumbelCDF μ σ (μ - σ * Real.log (Real.log 2)) = 1 / 2 := by
  unfold gumbelCDF
  have e : -(μ - σ * Real.log (Real.log 2) - μ) / σ = Real.log (Real.log 2) := by
    rw [div_eq_iff hσ]; ring
  rw [e, Real.exp_log (Real.log_pos one_lt_two), Real.exp_neg, Real.exp_log two_pos, one_div]

/-- Exact quantile round trip F(Q(p)) = p. -/
theorem gumbelCDF_quantile {μ σ p : ℝ} (hσ : σ ≠ 0) (hp0 : 0 < p) (hp1 : p < 1) :
    gumbelCDF μ σ (gumbelQuantile μ σ p) = p := by
  have hL : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp0 hp1)
  unfold gumbelCDF gumbelQuantile
  have e : -(μ - σ * Real.log (-Real.log p) - μ) / σ = Real.log (-Real.log p) := by
    rw [div_eq_iff hσ]; ring
  rw [e, Real.exp_log hL, neg_neg, Real.exp_log hp0]

/-- Exact quantile round trip Q(F(x)) = x. -/
theorem gumbelQuantile_cdf {μ σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    gumbelQuantile μ σ (gumbelCDF μ σ x) = x := by
  unfold gumbelQuantile gumbelCDF
  rw [Real.log_exp, neg_neg, Real.log_exp]
  have : σ * (-(x - μ) / σ) = -(x - μ) := by field_simp
  linarith

theorem gumbelQuantile_half (μ σ : ℝ) :
    gumbelQuantile μ σ (1 / 2) = μ - σ * Real.log (Real.log 2) := by
  unfold gumbelQuantile
  rw [one_div, Real.log_inv, neg_neg]

theorem gumbelQuantile_strictMonoOn {μ σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (gumbelQuantile μ σ) (Set.Ioo 0 1) := by
  intro p hp q hq hpq
  by_contra h
  push Not at h
  have := (gumbelCDF_strictMono (μ := μ) hσ).monotone h
  rw [gumbelCDF_quantile hσ.ne' hp.1 hp.2, gumbelCDF_quantile hσ.ne' hq.1 hq.2] at this
  linarith

/-- Exponential upper-tail bound 1 - F(x) <= exp (-(x - mu) / sigma). -/
theorem one_sub_gumbelCDF_le (μ σ x : ℝ) :
    1 - gumbelCDF μ σ x ≤ Real.exp (-(x - μ) / σ) := by
  unfold gumbelCDF
  have := Real.add_one_le_exp (-Real.exp (-(x - μ) / σ))
  linarith

theorem exp_neg_div_sub_add_log {σ t : ℝ} (hσ : σ ≠ 0) (ht : 0 < t) (x μ : ℝ) :
    Real.exp (-(x - (μ + σ * Real.log t)) / σ) = Real.exp (-(x - μ) / σ) * t := by
  have e : -(x - (μ + σ * Real.log t)) / σ = -(x - μ) / σ + Real.log t := by
    rw [show -(x - (μ + σ * Real.log t)) = -(x - μ) + σ * Real.log t by ring, add_div,
      mul_comm σ, mul_div_assoc, div_self hσ, mul_one]
  rw [e, Real.exp_add, Real.exp_log ht]

/-- Exact Gumbel max-stability for real powers t > 0: F^t is Gumbel with location
mu + sigma log t. -/
theorem gumbel_max_stable_rpow (μ : ℝ) {σ t : ℝ} (hσ : σ ≠ 0) (ht : 0 < t) (x : ℝ) :
    (gumbelCDF μ σ x) ^ t = gumbelCDF (μ + σ * Real.log t) σ x := by
  unfold gumbelCDF
  rw [← Real.exp_mul, exp_neg_div_sub_add_log hσ ht]
  congr 1
  ring

/-- Exact Gumbel max-stability: the maximum of n i.i.d. Gumbel(mu, sigma) variables is
Gumbel(mu + sigma log n, sigma). -/
theorem gumbel_max_stable (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (gumbelCDF μ σ x) ^ n = gumbelCDF (μ + σ * Real.log n) σ x := by
  rw [← Real.rpow_natCast]
  exact gumbel_max_stable_rpow μ hσ (Nat.cast_pos.mpr hn) x

/-- Gumbel limit of exponential-type maxima: (1 - exp (-(x - mu) / sigma) / n)^n -> F(x). -/
theorem tendsto_gumbel_of_exp_max (μ σ x : ℝ) :
    Tendsto (fun n : ℕ => (1 - Real.exp (-(x - μ) / σ) / (n : ℝ)) ^ n) atTop
      (𝓝 (gumbelCDF μ σ x)) := by
  have h := Real.tendsto_one_add_div_pow_exp (-Real.exp (-(x - μ) / σ))
  refine h.congr (fun n => ?_)
  rw [neg_div, ← sub_eq_add_neg]

/-! ## 2. The generalized extreme value law (xi /= 0) -/

/-- GEV CDF exp (-(1 + xi (x - mu) / sigma)^(-1 / xi)) on 1 + xi (x - mu) / sigma > 0. -/
def gevCDF (μ σ ξ x : ℝ) : ℝ := Real.exp (-((1 + ξ * (x - μ) / σ) ^ (-1 / ξ)))

/-- GEV quantile function. -/
def gevQuantile (μ σ ξ p : ℝ) : ℝ := μ + (σ / ξ) * ((-Real.log p) ^ (-ξ) - 1)

theorem gevCDF_pos (μ σ ξ x : ℝ) : 0 < gevCDF μ σ ξ x := Real.exp_pos _

theorem gevCDF_lt_one {μ σ ξ x : ℝ} (hB : 0 < 1 + ξ * (x - μ) / σ) : gevCDF μ σ ξ x < 1 := by
  unfold gevCDF
  rw [Real.exp_lt_one_iff]
  have := Real.rpow_pos_of_pos hB (-1 / ξ)
  linarith

theorem gev_base_eq {μ σ ξ : ℝ} (hσ : σ ≠ 0) (hξ : ξ ≠ 0) (x : ℝ) :
    1 + ξ * (x - μ) / σ = (ξ / σ) * (x - (μ - σ / ξ)) := by
  field_simp
  ring

/-- Frechet case (xi > 0): the support is the half-line x > mu - sigma / xi. -/
theorem gev_support_frechet {μ σ ξ x : ℝ} (hσ : 0 < σ) (hξ : 0 < ξ) :
    0 < 1 + ξ * (x - μ) / σ ↔ μ - σ / ξ < x := by
  rw [gev_base_eq hσ.ne' hξ.ne']
  have hk : 0 < ξ / σ := div_pos hξ hσ
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith
  · intro h
    exact mul_pos hk (by linarith)

/-- Reversed-Weibull case (xi < 0): the support is the half-line x < mu - sigma / xi. -/
theorem gev_support_weibull {μ σ ξ x : ℝ} (hσ : 0 < σ) (hξ : ξ < 0) :
    0 < 1 + ξ * (x - μ) / σ ↔ x < μ - σ / ξ := by
  rw [gev_base_eq hσ.ne' hξ.ne]
  have hk : ξ / σ < 0 := div_neg_of_neg_of_pos hξ hσ
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith
  · intro h
    exact mul_pos_of_neg_of_neg hk (by linarith)

/-- Reversed-Weibull case: the CDF reaches 1 exactly at the finite upper endpoint. -/
theorem gevCDF_upper_endpoint {μ σ ξ : ℝ} (hσ : σ ≠ 0) (hξ : ξ < 0) :
    gevCDF μ σ ξ (μ - σ / ξ) = 1 := by
  have hξne : ξ ≠ 0 := hξ.ne
  unfold gevCDF
  have e : 1 + ξ * (μ - σ / ξ - μ) / σ = 0 := by
    field_simp
    try ring_nf
  rw [e, Real.zero_rpow (neg_one_div_ne_zero hξ.ne), neg_zero, Real.exp_zero]

/-- The GEV CDF is strictly increasing on its support, for either sign of xi. -/
theorem gevCDF_strictMonoOn {μ σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) :
    StrictMonoOn (gevCDF μ σ ξ) {x | 0 < 1 + ξ * (x - μ) / σ} := by
  intro x hx y hy hxy
  simp only [Set.mem_ofPred_eq] at hx hy
  unfold gevCDF
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · have hb : 1 + ξ * (y - μ) / σ < 1 + ξ * (x - μ) / σ := by
      have h1 : ξ * (y - μ) < ξ * (x - μ) := by nlinarith
      have := div_lt_div_of_pos_right h1 hσ
      linarith
    exact Real.rpow_lt_rpow hy.le hb (neg_one_div_pos_of_neg hneg)
  · have hb : 1 + ξ * (x - μ) / σ < 1 + ξ * (y - μ) / σ := by
      have h1 : ξ * (x - μ) < ξ * (y - μ) := by nlinarith
      have := div_lt_div_of_pos_right h1 hσ
      linarith
    exact rpow_lt_rpow_of_neg_exp hx hb (neg_one_div_neg_of_pos hpos)

/-- Exact GEV max-stability (xi /= 0, real power t > 0): F^t is GEV with the same shape,
scale sigma t^xi and location mu + (sigma / xi)(t^xi - 1). -/
theorem gev_max_stable_rpow {μ σ ξ t : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (ht : 0 < t) {x : ℝ}
    (hB : 0 < 1 + ξ * (x - μ) / σ) :
    (gevCDF μ σ ξ x) ^ t = gevCDF (μ + (σ / ξ) * (t ^ ξ - 1)) (σ * t ^ ξ) ξ x := by
  have hT : 0 < t ^ ξ := Real.rpow_pos_of_pos ht ξ
  have hTne : t ^ ξ ≠ 0 := hT.ne'
  have hσne : σ ≠ 0 := hσ.ne'
  unfold gevCDF
  have e1 : 1 + ξ * (x - (μ + σ / ξ * (t ^ ξ - 1))) / (σ * t ^ ξ)
      = (1 + ξ * (x - μ) / σ) / t ^ ξ := by
    field_simp
    ring
  rw [e1, Real.div_rpow hB.le hT.le, ← Real.rpow_mul ht.le, mul_neg_one_div hξ,
    Real.rpow_neg_one, ← Real.exp_mul, div_inv_eq_mul]
  congr 1
  ring

/-- Exact GEV max-stability for sample size n >= 1. -/
theorem gev_max_stable {μ σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hB : 0 < 1 + ξ * (x - μ) / σ) :
    (gevCDF μ σ ξ x) ^ n
      = gevCDF (μ + (σ / ξ) * ((n : ℝ) ^ ξ - 1)) (σ * (n : ℝ) ^ ξ) ξ x := by
  rw [← Real.rpow_natCast]
  exact gev_max_stable_rpow hσ hξ (Nat.cast_pos.mpr hn) hB

/-- The normalized GEV scale sigma t^xi grows (xi > 0) with t. -/
theorem gev_max_scale_gt {σ ξ t : ℝ} (hσ : 0 < σ) (hξ : 0 < ξ) (ht : 1 < t) : σ < σ * t ^ ξ := by
  have : 1 < t ^ ξ := Real.one_lt_rpow ht hξ
  nlinarith

/-- The normalized GEV scale sigma t^xi shrinks (xi < 0) with t. -/
theorem gev_max_scale_lt {σ ξ t : ℝ} (hσ : 0 < σ) (hξ : ξ < 0) (ht : 1 < t) : σ * t ^ ξ < σ := by
  have : t ^ ξ < 1 := Real.rpow_lt_one_of_one_lt_of_neg ht hξ
  nlinarith

/-- The base of the GEV at its quantile is (-log p)^(-xi) > 0: every quantile is in the support. -/
theorem gev_base_quantile {μ σ ξ p : ℝ} (hσ : σ ≠ 0) (hξ : ξ ≠ 0) :
    1 + ξ * (gevQuantile μ σ ξ p - μ) / σ = (-Real.log p) ^ (-ξ) := by
  unfold gevQuantile
  field_simp
  ring

theorem gevQuantile_mem_support {μ σ ξ p : ℝ} (hσ : σ ≠ 0) (hξ : ξ ≠ 0) (hp0 : 0 < p)
    (hp1 : p < 1) : 0 < 1 + ξ * (gevQuantile μ σ ξ p - μ) / σ := by
  rw [gev_base_quantile hσ hξ]
  exact Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg hp0 hp1)) _

/-- Exact GEV quantile round trip F(Q(p)) = p. -/
theorem gevCDF_quantile {μ σ ξ p : ℝ} (hσ : σ ≠ 0) (hξ : ξ ≠ 0) (hp0 : 0 < p) (hp1 : p < 1) :
    gevCDF μ σ ξ (gevQuantile μ σ ξ p) = p := by
  have hL : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp0 hp1)
  unfold gevCDF
  rw [gev_base_quantile hσ hξ, ← Real.rpow_mul hL.le, neg_mul_neg_one_div hξ, Real.rpow_one,
    neg_neg, Real.exp_log hp0]

/-- Exact GEV quantile round trip Q(F(x)) = x on the support. -/
theorem gevQuantile_cdf {μ σ ξ x : ℝ} (hσ : σ ≠ 0) (hξ : ξ ≠ 0) (hB : 0 < 1 + ξ * (x - μ) / σ) :
    gevQuantile μ σ ξ (gevCDF μ σ ξ x) = x := by
  unfold gevQuantile gevCDF
  rw [Real.log_exp, neg_neg, ← Real.rpow_mul hB.le, neg_one_div_mul_neg hξ, Real.rpow_one]
  field_simp
  ring

theorem gevQuantile_eq_powerLog (μ σ ξ p : ℝ) :
    gevQuantile μ σ ξ p = μ + σ * powerLog ξ (-Real.log p) := by
  unfold gevQuantile powerLog
  ring

/-- The GEV quantile function is strictly increasing on (0, 1). -/
theorem gevQuantile_strictMonoOn {μ σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) :
    StrictMonoOn (gevQuantile μ σ ξ) (Set.Ioo 0 1) := by
  intro p hp q hq hpq
  by_contra h
  push Not at h
  have hmono := (gevCDF_strictMonoOn (μ := μ) hσ hξ).monotoneOn
    (gevQuantile_mem_support hσ.ne' hξ hq.1 hq.2) (gevQuantile_mem_support hσ.ne' hξ hp.1 hp.2) h
  rw [gevCDF_quantile hσ.ne' hξ hp.1 hp.2, gevCDF_quantile hσ.ne' hξ hq.1 hq.2] at hmono
  linarith

/-- Continuity of the GEV family at xi = 0: GEV(mu, sigma, xi) -> Gumbel(mu, sigma)
pointwise as xi -> 0. -/
theorem tendsto_gevCDF_gumbel (μ σ x : ℝ) :
    Tendsto (fun ξ => gevCDF μ σ ξ x) (𝓝[≠] 0) (𝓝 (gumbelCDF μ σ x)) := by
  have h1 := tendsto_one_add_mul_rpow ((x - μ) / σ)
  have h2 := (Real.continuous_exp.tendsto _).comp h1.neg
  have ef : (fun ξ => gevCDF μ σ ξ x)
      = Real.exp ∘ fun ξ => -((1 + ξ * ((x - μ) / σ)) ^ (-1 / ξ)) := by
    funext ξ
    simp only [gevCDF, Function.comp_apply, mul_div_assoc]
  have el : gumbelCDF μ σ x = Real.exp (-Real.exp (-((x - μ) / σ))) := by
    unfold gumbelCDF
    rw [neg_div]
  rw [ef, el]
  exact h2

/-! ### Frechet and reversed-Weibull specializations -/

/-- Frechet CDF with scale s and tail index alpha (x > 0). -/
def frechetCDF (s α x : ℝ) : ℝ := Real.exp (-((x / s) ^ (-α)))

/-- Reversed-Weibull CDF with scale s and shape alpha (x < 0). -/
def weibullCDF (s α x : ℝ) : ℝ := Real.exp (-(((-x) / s) ^ α))

/-- Frechet(s, alpha) is GEV(mu = s, sigma = s / alpha, xi = 1 / alpha). -/
theorem frechetCDF_eq_gev {s α : ℝ} (hs : 0 < s) (hα : 0 < α) (x : ℝ) :
    frechetCDF s α x = gevCDF s (s / α) (1 / α) x := by
  unfold frechetCDF gevCDF
  have e1 : 1 + 1 / α * (x - s) / (s / α) = x / s := by
    field_simp
    ring
  have e2 : -1 / (1 / α) = -α := by
    field_simp
  rw [e1, e2]

/-- Reversed Weibull(s, alpha) is GEV(mu = -s, sigma = s / alpha, xi = -1 / alpha). -/
theorem weibullCDF_eq_gev {s α : ℝ} (hs : 0 < s) (hα : 0 < α) (x : ℝ) :
    weibullCDF s α x = gevCDF (-s) (s / α) (-1 / α) x := by
  unfold weibullCDF gevCDF
  have e1 : 1 + -1 / α * (x - -s) / (s / α) = (-x) / s := by
    field_simp
    ring
  have e2 : -1 / (-1 / α) = α := by
    field_simp
  rw [e1, e2]

theorem frechetCDF_pos (s α x : ℝ) : 0 < frechetCDF s α x := Real.exp_pos _

theorem frechetCDF_lt_one {s α x : ℝ} (hs : 0 < s) (hx : 0 < x) : frechetCDF s α x < 1 := by
  unfold frechetCDF
  rw [Real.exp_lt_one_iff]
  have := Real.rpow_pos_of_pos (div_pos hx hs) (-α)
  linarith

theorem frechetCDF_strictMonoOn {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    StrictMonoOn (frechetCDF s α) (Set.Ioi 0) := by
  intro x hx y _ hxy
  simp only [Set.mem_Ioi] at hx
  unfold frechetCDF
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  exact rpow_lt_rpow_of_neg_exp (div_pos hx hs) (div_lt_div_of_pos_right hxy hs) (by linarith)

/-- Power-law (regularly varying) Frechet tail: 1 - F(x) <= (x / s)^(-alpha). -/
theorem one_sub_frechetCDF_le (s α x : ℝ) : 1 - frechetCDF s α x ≤ (x / s) ^ (-α) := by
  unfold frechetCDF
  have := Real.add_one_le_exp (-((x / s) ^ (-α)))
  linarith

/-- Exact Frechet max-stability (real power t > 0): scale s t^(1 / alpha). -/
theorem frechet_max_stable_rpow {s α t : ℝ} (hs : 0 < s) (hα : 0 < α) (ht : 0 < t) {x : ℝ}
    (hx : 0 < x) : (frechetCDF s α x) ^ t = frechetCDF (s * t ^ (1 / α)) α x := by
  unfold frechetCDF
  have hc : 0 < t ^ (1 / α) := Real.rpow_pos_of_pos ht _
  have e : x / (s * t ^ (1 / α)) = (x / s) / t ^ (1 / α) := by rw [div_div]
  have e2 : 1 / α * -α = -1 := by field_simp
  rw [e, Real.div_rpow (div_pos hx hs).le hc.le, ← Real.rpow_mul ht.le, e2, Real.rpow_neg_one,
    ← Real.exp_mul, div_inv_eq_mul]
  congr 1
  ring

/-- Exact Frechet max-stability: scale s n^(1 / alpha). -/
theorem frechet_max_stable {s α : ℝ} (hs : 0 < s) (hα : 0 < α) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : 0 < x) : (frechetCDF s α x) ^ n = frechetCDF (s * (n : ℝ) ^ (1 / α)) α x := by
  rw [← Real.rpow_natCast]
  exact frechet_max_stable_rpow hs hα (Nat.cast_pos.mpr hn) hx

theorem weibullCDF_pos (s α x : ℝ) : 0 < weibullCDF s α x := Real.exp_pos _

theorem weibullCDF_lt_one {s α x : ℝ} (hs : 0 < s) (hx : x < 0) : weibullCDF s α x < 1 := by
  unfold weibullCDF
  rw [Real.exp_lt_one_iff]
  have := Real.rpow_pos_of_pos (div_pos (neg_pos.mpr hx) hs) α
  linarith

theorem weibullCDF_zero {s α : ℝ} (hα : 0 < α) : weibullCDF s α 0 = 1 := by
  unfold weibullCDF
  rw [neg_zero, zero_div, Real.zero_rpow hα.ne', neg_zero, Real.exp_zero]

theorem weibullCDF_strictMonoOn {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    StrictMonoOn (weibullCDF s α) (Set.Iio 0) := by
  intro x _ y hy hxy
  simp only [Set.mem_Iio] at hy
  unfold weibullCDF
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  exact Real.rpow_lt_rpow (div_pos (neg_pos.mpr hy) hs).le
    (div_lt_div_of_pos_right (by linarith) hs) hα

/-- Exact reversed-Weibull max-stability (real power t > 0): scale s t^(-1 / alpha). -/
theorem weibull_max_stable_rpow {s α t : ℝ} (hs : 0 < s) (hα : 0 < α) (ht : 0 < t) {x : ℝ}
    (hx : x < 0) : (weibullCDF s α x) ^ t = weibullCDF (s * t ^ (-1 / α)) α x := by
  unfold weibullCDF
  have hc : 0 < t ^ (-1 / α) := Real.rpow_pos_of_pos ht _
  have e : (-x) / (s * t ^ (-1 / α)) = ((-x) / s) / t ^ (-1 / α) := by rw [div_div]
  have e2 : -1 / α * α = -1 := by field_simp
  rw [e, Real.div_rpow (div_pos (neg_pos.mpr hx) hs).le hc.le, ← Real.rpow_mul ht.le, e2,
    Real.rpow_neg_one, ← Real.exp_mul, div_inv_eq_mul]
  congr 1
  ring

/-- Exact reversed-Weibull max-stability: scale s n^(-1 / alpha). -/
theorem weibull_max_stable {s α : ℝ} (hs : 0 < s) (hα : 0 < α) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x < 0) : (weibullCDF s α x) ^ n = weibullCDF (s * (n : ℝ) ^ (-1 / α)) α x := by
  rw [← Real.rpow_natCast]
  exact weibull_max_stable_rpow hs hα (Nat.cast_pos.mpr hn) hx

/-! ## 3. Return levels and return periods -/

/-- Gumbel T-period return level: the (1 - 1 / T) quantile. -/
def gumbelReturnLevel (μ σ T : ℝ) : ℝ := μ - σ * Real.log (-Real.log (1 - 1 / T))

/-- GEV T-period return level. -/
def gevReturnLevel (μ σ ξ T : ℝ) : ℝ := μ + (σ / ξ) * ((-Real.log (1 - 1 / T)) ^ (-ξ) - 1)

/-- Gumbel reduced variate y_T = -log (-log (1 - 1 / T)) of the return-level plot. -/
def gumbelReducedVariate (T : ℝ) : ℝ := -Real.log (-Real.log (1 - 1 / T))

/-- GEV return level as a function of the Gumbel reduced variate. -/
def gevRLreduced (μ σ ξ y : ℝ) : ℝ := μ + (σ / ξ) * (Real.exp (ξ * y) - 1)

theorem inv_period_pos {T : ℝ} (hT : 1 < T) : 0 < 1 / T := one_div_pos.mpr (by linarith)

theorem inv_period_lt_one {T : ℝ} (hT : 1 < T) : 1 / T < 1 := by
  rw [div_lt_one (by linarith)]; exact hT

theorem period_prob_pos {T : ℝ} (hT : 1 < T) : 0 < 1 - 1 / T := by
  have := inv_period_lt_one hT; linarith

theorem period_prob_lt_one {T : ℝ} (hT : 1 < T) : 1 - 1 / T < 1 := by
  have := inv_period_pos hT; linarith

theorem neg_log_period_pos {T : ℝ} (hT : 1 < T) : 0 < -Real.log (1 - 1 / T) :=
  neg_pos.mpr (Real.log_neg (period_prob_pos hT) (period_prob_lt_one hT))

theorem gumbelReturnLevel_eq_quantile (μ σ T : ℝ) :
    gumbelReturnLevel μ σ T = gumbelQuantile μ σ (1 - 1 / T) := rfl

theorem gevReturnLevel_eq_quantile (μ σ ξ T : ℝ) :
    gevReturnLevel μ σ ξ T = gevQuantile μ σ ξ (1 - 1 / T) := rfl

/-- The Gumbel return level is exceeded with probability exactly 1 / T. -/
theorem gumbel_return_exceedance {μ σ T : ℝ} (hσ : σ ≠ 0) (hT : 1 < T) :
    1 - gumbelCDF μ σ (gumbelReturnLevel μ σ T) = 1 / T := by
  rw [gumbelReturnLevel_eq_quantile,
    gumbelCDF_quantile hσ (period_prob_pos hT) (period_prob_lt_one hT)]
  ring

/-- The GEV return level is exceeded with probability exactly 1 / T. -/
theorem gev_return_exceedance {μ σ ξ T : ℝ} (hσ : σ ≠ 0) (hξ : ξ ≠ 0) (hT : 1 < T) :
    1 - gevCDF μ σ ξ (gevReturnLevel μ σ ξ T) = 1 / T := by
  rw [gevReturnLevel_eq_quantile,
    gevCDF_quantile hσ hξ (period_prob_pos hT) (period_prob_lt_one hT)]
  ring

/-- The exact inequality -log (1 - 1 / T) > 1 / T. -/
theorem neg_log_period_gt {T : ℝ} (hT : 1 < T) : 1 / T < -Real.log (1 - 1 / T) :=
  lt_neg_log_one_sub (inv_period_pos hT) (inv_period_lt_one hT)

theorem neg_log_period_lt {T : ℝ} (hT : 1 < T) : -Real.log (1 - 1 / T) < 1 / (T - 1) := by
  have h := neg_log_one_sub_lt (inv_period_pos hT) (inv_period_lt_one hT)
  have hT0 : T ≠ 0 := by positivity
  have hT1 : T - 1 ≠ 0 := by
    have : 0 < T - 1 := by linarith
    exact this.ne'
  have e : 1 / T / (1 - 1 / T) = 1 / (T - 1) := by
    field_simp
  rwa [e] at h

/-- Gumbel return levels lie strictly below mu + sigma log T. -/
theorem gumbelReturnLevel_lt {μ σ T : ℝ} (hσ : 0 < σ) (hT : 1 < T) :
    gumbelReturnLevel μ σ T < μ + σ * Real.log T := by
  have h := Real.log_lt_log (inv_period_pos hT) (neg_log_period_gt hT)
  have e : Real.log (1 / T) = -Real.log T := by rw [one_div, Real.log_inv]
  rw [e] at h
  have := mul_lt_mul_of_pos_left h hσ
  unfold gumbelReturnLevel
  linarith

/-- Gumbel return levels lie strictly above mu + sigma log (T - 1). -/
theorem gumbelReturnLevel_gt {μ σ T : ℝ} (hσ : 0 < σ) (hT : 1 < T) :
    μ + σ * Real.log (T - 1) < gumbelReturnLevel μ σ T := by
  have h := Real.log_lt_log (neg_log_period_pos hT) (neg_log_period_lt hT)
  have e : Real.log (1 / (T - 1)) = -Real.log (T - 1) := by rw [one_div, Real.log_inv]
  rw [e] at h
  have := mul_lt_mul_of_pos_left h hσ
  unfold gumbelReturnLevel
  linarith

/-- Asymptotically z_T = mu + sigma log T + o(1) as T -> infinity. -/
theorem tendsto_gumbelReturnLevel_sub {μ σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun T => gumbelReturnLevel μ σ T - (μ + σ * Real.log T)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => 1 - T⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  have h2 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul σ
  rw [Real.log_one, mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with T hT
    have hlow := gumbelReturnLevel_gt (μ := μ) hσ hT
    have e : Real.log (1 - T⁻¹) = Real.log (T - 1) - Real.log T := by
      rw [← Real.log_div (by linarith) (by linarith)]
      congr 1
      field_simp
    simp only [Function.comp_apply]
    rw [e]
    nlinarith
  · filter_upwards [eventually_gt_atTop 1] with T hT
    have := gumbelReturnLevel_lt (μ := μ) hσ hT
    linarith

/-- GEV return levels are strictly increasing in the return period. -/
theorem gevReturnLevel_strictMonoOn {μ σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) :
    StrictMonoOn (gevReturnLevel μ σ ξ) (Set.Ioi 1) := by
  intro T hT S hS hTS
  simp only [Set.mem_Ioi] at hT hS
  rw [gevReturnLevel_eq_quantile, gevReturnLevel_eq_quantile]
  apply gevQuantile_strictMonoOn hσ hξ ⟨period_prob_pos hT, period_prob_lt_one hT⟩
    ⟨period_prob_pos hS, period_prob_lt_one hS⟩
  have := one_div_lt_one_div_of_lt (by linarith) hTS
  linarith

theorem gumbelReturnLevel_strictMonoOn {μ σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (gumbelReturnLevel μ σ) (Set.Ioi 1) := by
  intro T hT S hS hTS
  simp only [Set.mem_Ioi] at hT hS
  rw [gumbelReturnLevel_eq_quantile, gumbelReturnLevel_eq_quantile]
  apply gumbelQuantile_strictMonoOn hσ ⟨period_prob_pos hT, period_prob_lt_one hT⟩
    ⟨period_prob_pos hS, period_prob_lt_one hS⟩
  have := one_div_lt_one_div_of_lt (by linarith) hTS
  linarith

/-- The GEV return level is the GEV curve evaluated at the Gumbel reduced variate. -/
theorem gevReturnLevel_eq_reduced (μ σ ξ : ℝ) {T : ℝ} (hT : 1 < T) :
    gevReturnLevel μ σ ξ T = gevRLreduced μ σ ξ (gumbelReducedVariate T) := by
  unfold gevReturnLevel gevRLreduced gumbelReducedVariate
  rw [Real.rpow_def_of_pos (neg_log_period_pos hT)]
  congr 3
  ring_nf

/-- xi = 0: the Gumbel return level is linear in the reduced variate. -/
theorem gumbelReturnLevel_eq_linear (μ σ T : ℝ) :
    gumbelReturnLevel μ σ T = μ + σ * gumbelReducedVariate T := by
  unfold gumbelReturnLevel gumbelReducedVariate
  ring

theorem gumbelReturnLevel_affine (μ σ : ℝ) {a b : ℝ} (hab : a + b = 1) (y1 y2 : ℝ) :
    μ + σ * (a * y1 + b * y2) = a * (μ + σ * y1) + b * (μ + σ * y2) := by
  have : b = 1 - a := by linarith
  subst this
  ring

/-- xi > 0 (heavy-tailed Frechet): the return-level curve is convex in the reduced variate. -/
theorem gevRLreduced_convexOn {μ σ ξ : ℝ} (hσ : 0 < σ) (hξ : 0 < ξ) :
    ConvexOn ℝ Set.univ (gevRLreduced μ σ ξ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := convexOn_exp.2 (Set.mem_univ (ξ * x)) (Set.mem_univ (ξ * y)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have hc : 0 < σ / ξ := div_pos hσ hξ
  have e : ξ * (a * x + b * y) = a * (ξ * x) + b * (ξ * y) := by ring
  have hm := mul_le_mul_of_nonneg_left h hc.le
  unfold gevRLreduced
  rw [e]
  have key : a * (μ + σ / ξ * (Real.exp (ξ * x) - 1)) + b * (μ + σ / ξ * (Real.exp (ξ * y) - 1))
      - (μ + σ / ξ * (Real.exp (a * (ξ * x) + b * (ξ * y)) - 1))
      = σ / ξ * (a * Real.exp (ξ * x) + b * Real.exp (ξ * y))
        - σ / ξ * Real.exp (a * (ξ * x) + b * (ξ * y)) := by
    have : b = 1 - a := by linarith
    subst this
    ring
  linarith

/-- xi < 0 (bounded reversed Weibull): the return-level curve is concave in the reduced
variate. -/
theorem gevRLreduced_concaveOn {μ σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ < 0) :
    ConcaveOn ℝ Set.univ (gevRLreduced μ σ ξ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := convexOn_exp.2 (Set.mem_univ (ξ * x)) (Set.mem_univ (ξ * y)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have hc : σ / ξ < 0 := div_neg_of_pos_of_neg hσ hξ
  have e : ξ * (a * x + b * y) = a * (ξ * x) + b * (ξ * y) := by ring
  have hm := mul_le_mul_of_nonpos_left h hc.le
  unfold gevRLreduced
  rw [e]
  have key : (μ + σ / ξ * (Real.exp (a * (ξ * x) + b * (ξ * y)) - 1))
      - (a * (μ + σ / ξ * (Real.exp (ξ * x) - 1)) + b * (μ + σ / ξ * (Real.exp (ξ * y) - 1)))
      = σ / ξ * Real.exp (a * (ξ * x) + b * (ξ * y))
        - σ / ξ * (a * Real.exp (ξ * x) + b * Real.exp (ξ * y)) := by
    have : b = 1 - a := by linarith
    subst this
    ring
  linarith

/-- The GEV return-level curve tends to the Gumbel line mu + sigma y as xi -> 0. -/
theorem tendsto_gevRLreduced (μ σ y : ℝ) :
    Tendsto (fun ξ => gevRLreduced μ σ ξ y) (𝓝[≠] 0) (𝓝 (μ + σ * y)) := by
  have h := ((tendsto_expm1_div y).const_mul σ).const_add μ
  refine h.congr' ?_
  filter_upwards with ξ
  unfold gevRLreduced
  ring

/-- xi > 0: GEV return levels dominate the Gumbel line. -/
theorem gevRLreduced_ge_gumbel {μ σ ξ : ℝ} (hσ : 0 < σ) (hξ : 0 < ξ) (y : ℝ) :
    μ + σ * y ≤ gevRLreduced μ σ ξ y := by
  unfold gevRLreduced
  have h := Real.add_one_le_exp (ξ * y)
  have hc : 0 < σ / ξ := div_pos hσ hξ
  have := mul_le_mul_of_nonneg_left (show ξ * y ≤ Real.exp (ξ * y) - 1 by linarith) hc.le
  have e : σ / ξ * (ξ * y) = σ * y := by field_simp
  linarith

/-- xi < 0: GEV return levels lie below the Gumbel line. -/
theorem gevRLreduced_le_gumbel {μ σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ < 0) (y : ℝ) :
    gevRLreduced μ σ ξ y ≤ μ + σ * y := by
  unfold gevRLreduced
  have h := Real.add_one_le_exp (ξ * y)
  have hc : σ / ξ < 0 := div_neg_of_pos_of_neg hσ hξ
  have := mul_le_mul_of_nonpos_left (show ξ * y ≤ Real.exp (ξ * y) - 1 by linarith) hc.le
  have e : σ / ξ * (ξ * y) = σ * y := by
    have : ξ ≠ 0 := hξ.ne
    field_simp
  linarith

theorem gevReturnLevel_ge_gumbel {μ σ ξ T : ℝ} (hσ : 0 < σ) (hξ : 0 < ξ) (hT : 1 < T) :
    gumbelReturnLevel μ σ T ≤ gevReturnLevel μ σ ξ T := by
  rw [gevReturnLevel_eq_reduced μ σ ξ hT, gumbelReturnLevel_eq_linear]
  exact gevRLreduced_ge_gumbel hσ hξ _

theorem gevReturnLevel_le_gumbel {μ σ ξ T : ℝ} (hσ : 0 < σ) (hξ : ξ < 0) (hT : 1 < T) :
    gevReturnLevel μ σ ξ T ≤ gumbelReturnLevel μ σ T := by
  rw [gevReturnLevel_eq_reduced μ σ ξ hT, gumbelReturnLevel_eq_linear]
  exact gevRLreduced_le_gumbel hσ hξ _

/-- xi < 0: return levels never exceed the finite upper endpoint mu - sigma / xi. -/
theorem gevReturnLevel_lt_endpoint {μ σ ξ T : ℝ} (hσ : 0 < σ) (hξ : ξ < 0) (hT : 1 < T) :
    gevReturnLevel μ σ ξ T < μ - σ / ξ := by
  have hB := gevQuantile_mem_support (μ := μ) hσ.ne' hξ.ne (period_prob_pos hT)
    (period_prob_lt_one hT)
  rw [← gevReturnLevel_eq_quantile] at hB
  exact (gev_support_weibull hσ hξ).mp hB

/-! ## 4. Generalized Pareto distribution and peaks over threshold -/

/-- Exponential (xi = 0) GPD survival function. -/
def gpdSurv0 (σ y : ℝ) : ℝ := Real.exp (-y / σ)

/-- GPD survival function (xi /= 0) on 1 + xi y / sigma > 0. -/
def gpdSurv (σ ξ y : ℝ) : ℝ := (1 + ξ * y / σ) ^ (-1 / ξ)

/-- GPD density. -/
def gpdPDF (σ ξ y : ℝ) : ℝ := (1 / σ) * (1 + ξ * y / σ) ^ (-1 / ξ - 1)

theorem gpdSurv_zero (σ ξ : ℝ) : gpdSurv σ ξ 0 = 1 := by
  simp [gpdSurv]

theorem gpdSurv0_zero (σ : ℝ) : gpdSurv0 σ 0 = 1 := by
  simp [gpdSurv0]

theorem gpdSurv_pos {σ ξ y : ℝ} (hB : 0 < 1 + ξ * y / σ) : 0 < gpdSurv σ ξ y :=
  Real.rpow_pos_of_pos hB _

theorem gpd_base_pos_of_nonneg {σ ξ y : ℝ} (hσ : 0 < σ) (hξ : 0 ≤ ξ) (hy : 0 ≤ y) :
    0 < 1 + ξ * y / σ := by
  have : 0 ≤ ξ * y / σ := div_nonneg (mul_nonneg hξ hy) hσ.le
  linarith

/-- GPD support for xi < 0: 0 <= y < -sigma / xi. -/
theorem gpd_base_pos_iff_neg {σ ξ y : ℝ} (hσ : 0 < σ) (hξ : ξ < 0) :
    0 < 1 + ξ * y / σ ↔ y < -σ / ξ := by
  have h := gev_support_weibull (μ := 0) (x := y) hσ hξ
  simp only [sub_zero, zero_sub] at h
  rw [h, neg_div]

theorem gpdSurv_le_one {σ ξ y : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (hy : 0 ≤ y)
    (hB : 0 < 1 + ξ * y / σ) : gpdSurv σ ξ y ≤ 1 := by
  unfold gpdSurv
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · apply Real.rpow_le_one hB.le
    · have : ξ * y ≤ 0 := by nlinarith
      have := div_nonpos_of_nonpos_of_nonneg this hσ.le
      linarith
    · exact (neg_one_div_pos_of_neg hneg).le
  · apply Real.rpow_le_one_of_one_le_of_nonpos
    · have : 0 ≤ ξ * y / σ := div_nonneg (mul_nonneg hpos.le hy) hσ.le
      linarith
    · exact (neg_one_div_neg_of_pos hpos).le

/-- GPD survival = -log of the GEV(0, sigma, xi) CDF (Pickands' representation H = 1 + log G). -/
theorem gpdSurv_eq_neg_log_gev (σ ξ y : ℝ) : gpdSurv σ ξ y = -Real.log (gevCDF 0 σ ξ y) := by
  unfold gevCDF gpdSurv
  rw [Real.log_exp, neg_neg, sub_zero]

theorem gpdCDF_eq_one_add_log_gev (σ ξ y : ℝ) :
    1 - gpdSurv σ ξ y = 1 + Real.log (gevCDF 0 σ ξ y) := by
  rw [gpdSurv_eq_neg_log_gev]
  ring

theorem gevCDF_eq_exp_neg_gpdSurv (u σ ξ x : ℝ) : gevCDF u σ ξ x = Real.exp (-gpdSurv σ ξ (x - u)) :=
  rfl

theorem gumbelCDF_eq_exp_neg_gpdSurv0 (u σ x : ℝ) :
    gumbelCDF u σ x = Real.exp (-gpdSurv0 σ (x - u)) := rfl

/-- The GPD survival function is strictly decreasing on its support. -/
theorem gpdSurv_strictAntiOn {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) :
    StrictAntiOn (gpdSurv σ ξ) {y | 0 < 1 + ξ * y / σ} := by
  intro x hx y hy hxy
  simp only [Set.mem_ofPred_eq] at hx hy
  unfold gpdSurv
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · have hb : 1 + ξ * y / σ < 1 + ξ * x / σ := by
      have h1 : ξ * y < ξ * x := by nlinarith
      have := div_lt_div_of_pos_right h1 hσ
      linarith
    exact Real.rpow_lt_rpow hy.le hb (neg_one_div_pos_of_neg hneg)
  · have hb : 1 + ξ * x / σ < 1 + ξ * y / σ := by
      have h1 : ξ * x < ξ * y := by nlinarith
      have := div_lt_div_of_pos_right h1 hσ
      linarith
    exact rpow_lt_rpow_of_neg_exp hx hb (neg_one_div_neg_of_pos hpos)

theorem gpd_base_hasDerivAt (σ ξ y : ℝ) : HasDerivAt (fun y => 1 + ξ * y / σ) (ξ / σ) y := by
  have := (((hasDerivAt_id y).const_mul ξ).div_const σ).const_add 1
  simpa using this

/-- The GPD density is the derivative of the GPD CDF 1 - S. -/
theorem hasDerivAt_gpdCDF {σ ξ y : ℝ} (hσ : σ ≠ 0) (hξ : ξ ≠ 0) (hB : 0 < 1 + ξ * y / σ) :
    HasDerivAt (fun y => 1 - gpdSurv σ ξ y) (gpdPDF σ ξ y) y := by
  have h := ((gpd_base_hasDerivAt σ ξ y).rpow_const (p := -1 / ξ) (Or.inl hB.ne')).const_sub 1
  show HasDerivAt (fun y => 1 - (1 + ξ * y / σ) ^ (-1 / ξ)) _ y
  convert h using 1
  unfold gpdPDF
  field_simp

theorem gpdPDF_pos {σ ξ y : ℝ} (hσ : 0 < σ) (hB : 0 < 1 + ξ * y / σ) : 0 < gpdPDF σ ξ y := by
  unfold gpdPDF
  have := Real.rpow_pos_of_pos hB (-1 / ξ - 1)
  positivity

/-- Density = survival / (sigma + xi y): the GPD hazard rate is 1 / (sigma + xi y). -/
theorem gpdPDF_eq_hazard {σ ξ y : ℝ} (hσ : 0 < σ) (hB : 0 < 1 + ξ * y / σ) :
    gpdPDF σ ξ y = gpdSurv σ ξ y / (σ + ξ * y) := by
  unfold gpdPDF gpdSurv
  have hs : σ + ξ * y = σ * (1 + ξ * y / σ) := by field_simp
  rw [hs, Real.rpow_sub hB, Real.rpow_one]
  field_simp

theorem hasDerivAt_gpdCDF0 {σ : ℝ} (y : ℝ) :
    HasDerivAt (fun y => 1 - gpdSurv0 σ y) ((1 / σ) * gpdSurv0 σ y) y := by
  have h1 : HasDerivAt (fun y : ℝ => -y / σ) (-1 / σ) y := (hasDerivAt_id y).neg.div_const σ
  have h := h1.exp.const_sub 1
  show HasDerivAt (fun y => 1 - Real.exp (-y / σ)) _ y
  convert h using 1
  unfold gpdSurv0
  ring

/-- Exact Pickands-Balkema-de Haan threshold stability: Y - u | Y > u ~ GPD(sigma + xi u, xi). -/
theorem gpdSurv_threshold_stable {σ ξ u y : ℝ} (hσ : 0 < σ) (hu : 0 < 1 + ξ * u / σ)
    (huy : 0 ≤ 1 + ξ * (u + y) / σ) :
    gpdSurv σ ξ (u + y) / gpdSurv σ ξ u = gpdSurv (σ + ξ * u) ξ y := by
  have hσne := hσ.ne'
  have hsu : σ + ξ * u = σ * (1 + ξ * u / σ) := by field_simp
  have hsupos : 0 < σ + ξ * u := by rw [hsu]; exact mul_pos hσ hu
  have hsune := hsupos.ne'
  have hune := hu.ne'
  unfold gpdSurv
  rw [← Real.div_rpow huy hu.le]
  congr 1
  rw [div_eq_iff hune]
  field_simp
  ring

/-- The threshold-excess scale sigma + xi u is positive on the support. -/
theorem gpd_threshold_scale_pos {σ ξ u : ℝ} (hσ : 0 < σ) (hu : 0 < 1 + ξ * u / σ) :
    0 < σ + ξ * u := by
  have hσne := hσ.ne'
  have hsu : σ + ξ * u = σ * (1 + ξ * u / σ) := by field_simp
  rw [hsu]; exact mul_pos hσ hu

/-- Exponential memorylessness (xi = 0 threshold stability). -/
theorem gpdSurv0_threshold_stable (σ u y : ℝ) :
    gpdSurv0 σ (u + y) / gpdSurv0 σ u = gpdSurv0 σ y := by
  unfold gpdSurv0
  rw [← Real.exp_sub]
  congr 1
  ring

/-- GPD survival tends to the exponential survival as xi -> 0. -/
theorem tendsto_gpdSurv_exp (σ y : ℝ) :
    Tendsto (fun ξ => gpdSurv σ ξ y) (𝓝[≠] 0) (𝓝 (gpdSurv0 σ y)) := by
  have h := tendsto_one_add_mul_rpow (y / σ)
  have e1 : (fun ξ => gpdSurv σ ξ y) = fun ξ : ℝ => (1 + ξ * (y / σ)) ^ (-1 / ξ) := by
    funext ξ
    simp only [gpdSurv, mul_div_assoc]
  have e2 : gpdSurv0 σ y = Real.exp (-(y / σ)) := by
    unfold gpdSurv0
    rw [neg_div]
  rw [e1, e2]
  exact h

/-! ### Exact moments of the GPD as integrals of the survival function -/

/-- GPD mean sigma / (1 - xi). -/
def gpdMean (σ ξ : ℝ) : ℝ := σ / (1 - ξ)

/-- GPD second moment 2 sigma^2 / ((1 - xi)(1 - 2 xi)). -/
def gpdSecondMoment (σ ξ : ℝ) : ℝ := 2 * σ ^ 2 / ((1 - ξ) * (1 - 2 * ξ))

/-- GPD variance sigma^2 / ((1 - xi)^2 (1 - 2 xi)). -/
def gpdVar (σ ξ : ℝ) : ℝ := σ ^ 2 / ((1 - ξ) ^ 2 * (1 - 2 * ξ))

/-- Antiderivative of the GPD survival function. -/
def gpdMeanAntideriv (σ ξ y : ℝ) : ℝ := -(σ / (1 - ξ)) * (1 + ξ * y / σ) ^ (1 - 1 / ξ)

/-- Antiderivative of 2 y S(y). -/
def gpdSecondAntideriv (σ ξ y : ℝ) : ℝ :=
  (1 + ξ * y / σ) ^ (1 - 1 / ξ) *
    (2 * σ / (2 * ξ - 1) * y + 2 * σ ^ 2 / ((2 * ξ - 1) * (1 - ξ)))

theorem gpdVar_eq_second_sub_mean_sq {σ ξ : ℝ} (hξ : ξ < 1 / 2) :
    gpdSecondMoment σ ξ - gpdMean σ ξ ^ 2 = gpdVar σ ξ := by
  have h1 : (1 : ℝ) - ξ ≠ 0 := by
    have : 0 < 1 - ξ := by linarith
    exact this.ne'
  have h2 : (1 : ℝ) - 2 * ξ ≠ 0 := by
    have : 0 < 1 - 2 * ξ := by linarith
    exact this.ne'
  unfold gpdSecondMoment gpdMean gpdVar
  field_simp
  ring

theorem gpdMean_pos {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ < 1) : 0 < gpdMean σ ξ :=
  div_pos hσ (by linarith)

theorem gpdVar_pos {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ < 1 / 2) : 0 < gpdVar σ ξ := by
  unfold gpdVar
  have h1 : 0 < 1 - ξ := by linarith
  have h2 : 0 < 1 - 2 * ξ := by linarith
  positivity

theorem gpdMean_zero (σ : ℝ) : gpdMean σ 0 = σ := by simp [gpdMean]

theorem gpdVar_zero (σ : ℝ) : gpdVar σ 0 = σ ^ 2 := by simp [gpdVar]

theorem hasDerivAt_gpdMeanAntideriv {σ ξ y : ℝ} (hσ : σ ≠ 0) (hξ : ξ ≠ 0) (hξ1 : ξ ≠ 1)
    (hB : 0 < 1 + ξ * y / σ) : HasDerivAt (gpdMeanAntideriv σ ξ) (gpdSurv σ ξ y) y := by
  have h1x : (1 : ℝ) - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ1)
  have h := ((gpd_base_hasDerivAt σ ξ y).rpow_const (p := 1 - 1 / ξ)
    (Or.inl hB.ne')).const_mul (-(σ / (1 - ξ)))
  show HasDerivAt (fun y => -(σ / (1 - ξ)) * (1 + ξ * y / σ) ^ (1 - 1 / ξ)) _ y
  convert h using 1
  rw [show (1 : ℝ) - 1 / ξ - 1 = -1 / ξ by ring]
  unfold gpdSurv
  field_simp
  ring

/-- Exact GPD mean for 0 < xi < 1 as an improper integral: int_0^infinity S = sigma / (1 - xi). -/
theorem integral_gpdSurv {σ ξ : ℝ} (hσ : 0 < σ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∫ y in Set.Ioi (0 : ℝ), gpdSurv σ ξ y = gpdMean σ ξ := by
  have hB : ∀ y ∈ Set.Ici (0 : ℝ), 0 < 1 + ξ * y / σ := fun y hy =>
    gpd_base_pos_of_nonneg hσ hξ0.le hy
  have hBt : Tendsto (fun y : ℝ => 1 + ξ * y / σ) atTop atTop := by
    have h1 : Tendsto (fun y : ℝ => ξ / σ * y) atTop atTop :=
      Tendsto.const_mul_atTop (div_pos hξ0 hσ) tendsto_id
    refine tendsto_atTop_mono (fun y => ?_) h1
    have : ξ / σ * y = ξ * y / σ := by ring
    linarith
  have he : 0 < 1 / ξ - 1 := by
    have := one_lt_one_div hξ0 hξ1
    linarith
  have hlim : Tendsto (gpdMeanAntideriv σ ξ) atTop (𝓝 0) := by
    have h3 := ((tendsto_rpow_neg_atTop he).comp hBt).const_mul (-(σ / (1 - ξ)))
    rw [mul_zero] at h3
    refine h3.congr (fun y => ?_)
    simp only [Function.comp_apply, gpdMeanAntideriv]
    rw [show -(1 / ξ - 1) = 1 - 1 / ξ by ring]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun y hy => hasDerivAt_gpdMeanAntideriv hσ.ne' hξ0.ne' hξ1.ne (hB y hy))
    (fun y hy => (gpdSurv_pos (hB y (Set.mem_Ioi.mp hy).le)).le) hlim]
  unfold gpdMeanAntideriv gpdMean
  simp

/-- Exact GPD mean for xi < 0 (bounded support): int_0^(-sigma / xi) S = sigma / (1 - xi). -/
theorem integral_gpdSurv_bounded {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ < 0) :
    ∫ y in (0 : ℝ)..(-σ / ξ), gpdSurv σ ξ y = gpdMean σ ξ := by
  have hξne : ξ ≠ 0 := hξ.ne
  have hσne : σ ≠ 0 := hσ.ne'
  have hend : 0 ≤ -σ / ξ := div_nonneg_of_nonpos (by linarith) hξ.le
  have hp1 : 0 ≤ 1 - 1 / ξ := by
    have : 1 / ξ < 0 := one_div_neg.mpr hξ
    linarith
  have hp2 : 0 ≤ -1 / ξ := (neg_one_div_pos_of_neg hξ).le
  have hcont : Continuous (gpdMeanAntideriv σ ξ) := by
    unfold gpdMeanAntideriv
    exact continuous_const.mul
      ((by fun_prop : Continuous fun y : ℝ => 1 + ξ * y / σ).rpow_const (fun _ => Or.inr hp1))
  have hcontS : Continuous (gpdSurv σ ξ) := by
    unfold gpdSurv
    exact (by fun_prop : Continuous fun y : ℝ => 1 + ξ * y / σ).rpow_const (fun _ => Or.inr hp2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hend hcont.continuousOn
    (fun y hy => hasDerivAt_gpdMeanAntideriv hσne hξne (by linarith)
      ((gpd_base_pos_iff_neg hσ hξ).mpr hy.2))
    (hcontS.intervalIntegrable _ _)]
  have e : 1 + ξ * (-σ / ξ) / σ = 0 := by
    field_simp
    try ring_nf
  have hpne : (1 : ℝ) - 1 / ξ ≠ 0 := by
    have : 1 / ξ < 0 := one_div_neg.mpr hξ
    linarith
  unfold gpdMeanAntideriv gpdMean
  rw [e, Real.zero_rpow hpne]
  simp

theorem hasDerivAt_gpdSecondAntideriv {σ ξ y : ℝ} (hσ : σ ≠ 0) (hξ : ξ ≠ 0) (hξ1 : ξ ≠ 1)
    (hξ2 : 2 * ξ - 1 ≠ 0) (hB : 0 < 1 + ξ * y / σ) :
    HasDerivAt (gpdSecondAntideriv σ ξ) (2 * y * gpdSurv σ ξ y) y := by
  have h1x : (1 : ℝ) - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ1)
  have hr := (gpd_base_hasDerivAt σ ξ y).rpow_const (p := 1 - 1 / ξ) (Or.inl hB.ne')
  have hl : HasDerivAt (fun y => 2 * σ / (2 * ξ - 1) * y + 2 * σ ^ 2 / ((2 * ξ - 1) * (1 - ξ)))
      (2 * σ / (2 * ξ - 1)) y := by
    have := ((hasDerivAt_id y).const_mul (2 * σ / (2 * ξ - 1))).add_const
      (2 * σ ^ 2 / ((2 * ξ - 1) * (1 - ξ)))
    simpa using this
  have h := hr.mul hl
  show HasDerivAt (fun y => (1 + ξ * y / σ) ^ (1 - 1 / ξ) *
    (2 * σ / (2 * ξ - 1) * y + 2 * σ ^ 2 / ((2 * ξ - 1) * (1 - ξ)))) _ y
  convert h using 1
  rw [show (1 : ℝ) - 1 / ξ - 1 = -1 / ξ by ring,
    show (1 : ℝ) - 1 / ξ = -1 / ξ + 1 by ring, Real.rpow_add_one hB.ne']
  unfold gpdSurv
  field_simp
  ring

/-- Exact GPD second moment for 0 < xi < 1/2 as an improper integral:
int_0^infinity 2 y S(y) dy = 2 sigma^2 / ((1 - xi)(1 - 2 xi)). -/
theorem integral_two_mul_gpdSurv {σ ξ : ℝ} (hσ : 0 < σ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1 / 2) :
    ∫ y in Set.Ioi (0 : ℝ), 2 * y * gpdSurv σ ξ y = gpdSecondMoment σ ξ := by
  have hσne := hσ.ne'
  have hξne := hξ0.ne'
  have h1x : (1 : ℝ) - ξ ≠ 0 := by
    have : 0 < 1 - ξ := by linarith
    exact this.ne'
  have h2x : 2 * ξ - 1 ≠ 0 := by
    have : 2 * ξ - 1 < 0 := by linarith
    exact this.ne
  have hB : ∀ y ∈ Set.Ici (0 : ℝ), 0 < 1 + ξ * y / σ := fun y hy =>
    gpd_base_pos_of_nonneg hσ hξ0.le hy
  have hBt : Tendsto (fun y : ℝ => 1 + ξ * y / σ) atTop atTop := by
    have h1 : Tendsto (fun y : ℝ => ξ / σ * y) atTop atTop :=
      Tendsto.const_mul_atTop (div_pos hξ0 hσ) tendsto_id
    refine tendsto_atTop_mono (fun y => ?_) h1
    have : ξ / σ * y = ξ * y / σ := by ring
    linarith
  have h2 : 2 < 1 / ξ := by
    rw [lt_div_iff₀ hξ0]; linarith
  have he1 : 0 < 1 / ξ - 1 := by linarith
  have he2 : 0 < 1 / ξ - 2 := by linarith
  set a : ℝ := 2 * σ / (2 * ξ - 1) with ha
  set c : ℝ := 2 * σ ^ 2 / ((2 * ξ - 1) * (1 - ξ)) with hc
  have hlim : Tendsto (gpdSecondAntideriv σ ξ) atTop (𝓝 0) := by
    have t1 := ((tendsto_rpow_neg_atTop he2).comp hBt).const_mul (a * σ / ξ)
    have t2 := ((tendsto_rpow_neg_atTop he1).comp hBt).const_mul (c - a * σ / ξ)
    have t3 := t1.add t2
    rw [mul_zero, mul_zero, add_zero] at t3
    refine t3.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    have hBy := hB y hy
    simp only [Function.comp_apply, gpdSecondAntideriv]
    rw [show -(1 / ξ - 2) = (1 - 1 / ξ) + 1 by ring, show -(1 / ξ - 1) = 1 - 1 / ξ by ring,
      Real.rpow_add_one hBy.ne']
    rw [← ha, ← hc]
    field_simp
    ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun y hy => hasDerivAt_gpdSecondAntideriv hσne hξne (by linarith) h2x (hB y hy))
    (fun y hy => by
      have hy0 : 0 < y := Set.mem_Ioi.mp hy
      have := gpdSurv_pos (hB y hy0.le)
      positivity) hlim]
  have h3x : 1 - 2 * ξ ≠ 0 := by
    have : 0 < 1 - 2 * ξ := by linarith
    exact this.ne'
  unfold gpdSecondAntideriv gpdSecondMoment
  simp only [mul_zero, zero_div, add_zero, Real.one_rpow, one_mul, zero_add, zero_sub]
  field_simp
  ring

/-- Exact GPD variance for 0 < xi < 1/2 from the two integrals. -/
theorem gpd_variance_integral {σ ξ : ℝ} (hσ : 0 < σ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1 / 2) :
    (∫ y in Set.Ioi (0 : ℝ), 2 * y * gpdSurv σ ξ y)
      - (∫ y in Set.Ioi (0 : ℝ), gpdSurv σ ξ y) ^ 2 = gpdVar σ ξ := by
  rw [integral_two_mul_gpdSurv hσ hξ0 hξ1, integral_gpdSurv hσ hξ0 (by linarith),
    gpdVar_eq_second_sub_mean_sq hξ1]

/-- Exponential mean: int_0^infinity exp (-y / sigma) dy = sigma. -/
theorem integral_gpdSurv0 {σ : ℝ} (hσ : 0 < σ) :
    ∫ y in Set.Ioi (0 : ℝ), gpdSurv0 σ y = σ := by
  have hd : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun y => -σ * gpdSurv0 σ y) (gpdSurv0 σ y) y := by
    intro y _
    have hσne := hσ.ne'
    have h1 : HasDerivAt (fun y : ℝ => -y / σ) (-1 / σ) y := (hasDerivAt_id y).neg.div_const σ
    have h := h1.exp.const_mul (-σ)
    show HasDerivAt (fun y => -σ * Real.exp (-y / σ)) (Real.exp (-y / σ)) y
    convert h using 1
    field_simp
  have hlim : Tendsto (fun y => -σ * gpdSurv0 σ y) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => -y / σ) atTop atBot := by
      have : Tendsto (fun y : ℝ => -(1 / σ) * y) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by have := one_div_pos.mpr hσ; linarith) tendsto_id
      refine this.congr (fun y => ?_)
      ring
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (-σ)
    rw [mul_zero] at h2
    exact h2
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun y _ => (Real.exp_pos _).le) hlim]
  simp [gpdSurv0]

/-! ### Linear mean excess function -/

/-- GPD mean excess function e(u) = E[Y - u | Y > u] = (sigma + xi u) / (1 - xi). -/
def gpdMEF (σ ξ u : ℝ) : ℝ := (σ + ξ * u) / (1 - ξ)

/-- The mean excess is the mean of the threshold-excess GPD(sigma + xi u, xi). -/
theorem gpdMEF_eq_mean (σ ξ u : ℝ) : gpdMEF σ ξ u = gpdMean (σ + ξ * u) ξ := rfl

/-- Exact integral form of the mean excess function (0 < xi < 1, u >= 0):
int_0^infinity S(u + y) / S(u) dy = (sigma + xi u) / (1 - xi). -/
theorem integral_gpd_excess {σ ξ u : ℝ} (hσ : 0 < σ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hu : 0 ≤ u) :
    ∫ y in Set.Ioi (0 : ℝ), gpdSurv σ ξ (u + y) / gpdSurv σ ξ u = gpdMEF σ ξ u := by
  have hBu := gpd_base_pos_of_nonneg hσ hξ0.le hu
  have hsu := gpd_threshold_scale_pos hσ hBu
  rw [setIntegral_congr_fun measurableSet_Ioi (g := gpdSurv (σ + ξ * u) ξ) (fun y hy =>
    gpdSurv_threshold_stable hσ hBu
      (gpd_base_pos_of_nonneg hσ hξ0.le (by have := Set.mem_Ioi.mp hy; linarith)).le)]
  rw [integral_gpdSurv hsu hξ0 hξ1, gpdMEF_eq_mean]

/-- Exponential memorylessness of the mean excess: e(u) = sigma for every u. -/
theorem integral_gpd0_excess {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), gpdSurv0 σ (u + y) / gpdSurv0 σ u = σ := by
  rw [setIntegral_congr_fun measurableSet_Ioi (g := gpdSurv0 σ) (fun y _ =>
    gpdSurv0_threshold_stable σ u y)]
  exact integral_gpdSurv0 hσ

/-- The mean excess function is exactly linear with slope xi / (1 - xi). -/
theorem gpdMEF_slope (σ ξ u h : ℝ) (hξ : ξ ≠ 1) :
    gpdMEF σ ξ (u + h) - gpdMEF σ ξ u = (ξ / (1 - ξ)) * h := by
  have : (1 : ℝ) - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ)
  unfold gpdMEF
  field_simp
  ring

theorem gpdMEF_affine (σ ξ u : ℝ) : gpdMEF σ ξ u = gpdMean σ ξ + (ξ / (1 - ξ)) * u := by
  unfold gpdMEF gpdMean
  ring

theorem gpdMEF_at_zero (σ ξ : ℝ) : gpdMEF σ ξ 0 = gpdMean σ ξ := by
  simp [gpdMEF, gpdMean]

theorem mef_slope_pos_iff {ξ : ℝ} (hξ : ξ < 1) : 0 < ξ / (1 - ξ) ↔ 0 < ξ := by
  rw [lt_div_iff₀ (by linarith), zero_mul]

theorem mef_slope_neg_iff {ξ : ℝ} (hξ : ξ < 1) : ξ / (1 - ξ) < 0 ↔ ξ < 0 := by
  rw [div_lt_iff₀ (by linarith), zero_mul]

theorem mef_slope_eq_zero_iff {ξ : ℝ} (hξ : ξ < 1) : ξ / (1 - ξ) = 0 ↔ ξ = 0 := by
  have : (1 : ℝ) - ξ ≠ 0 := by
    have : 0 < 1 - ξ := by linarith
    exact this.ne'
  rw [div_eq_zero_iff]
  tauto

/-- Heavy tail (0 < xi < 1): strictly increasing mean excess. -/
theorem gpdMEF_strictMono {σ ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) : StrictMono (gpdMEF σ ξ) := by
  intro u v huv
  have hs := gpdMEF_slope σ ξ u (v - u) hξ1.ne
  rw [add_sub_cancel] at hs
  have := mul_pos ((mef_slope_pos_iff hξ1).mpr hξ0) (sub_pos.mpr huv)
  linarith

/-- Light / bounded tail (xi < 0): strictly decreasing mean excess. -/
theorem gpdMEF_strictAnti {σ ξ : ℝ} (hξ : ξ < 0) : StrictAnti (gpdMEF σ ξ) := by
  intro u v huv
  have hξ1 : ξ < 1 := by linarith
  have hs := gpdMEF_slope σ ξ u (v - u) hξ1.ne
  rw [add_sub_cancel] at hs
  have := mul_neg_of_neg_of_pos ((mef_slope_neg_iff hξ1).mpr hξ) (sub_pos.mpr huv)
  linarith

/-- Exponential (xi = 0): constant mean excess sigma. -/
theorem gpdMEF_exp (σ u : ℝ) : gpdMEF σ 0 u = σ := by
  simp [gpdMEF]

/-- xi < 0: the mean excess vanishes exactly at the upper endpoint -sigma / xi. -/
theorem gpdMEF_endpoint {σ ξ : ℝ} (hξ : ξ ≠ 0) : gpdMEF σ ξ (-σ / ξ) = 0 := by
  unfold gpdMEF
  rw [mul_div_assoc', mul_comm ξ, ← mul_div_assoc', div_self hξ]
  simp

theorem gpdMEF_pos {σ ξ u : ℝ} (hξ : ξ < 1) (h : 0 < σ + ξ * u) : 0 < gpdMEF σ ξ u :=
  div_pos h (by linarith)

/-! ### GPD quantiles -/

/-- GPD quantile function (xi /= 0). -/
def gpdQuantile (σ ξ p : ℝ) : ℝ := (σ / ξ) * ((1 - p) ^ (-ξ) - 1)

/-- Exponential quantile function (xi = 0). -/
def gpdQuantile0 (σ p : ℝ) : ℝ := -σ * Real.log (1 - p)

theorem gpdQuantile_eq_powerLog (σ ξ p : ℝ) : gpdQuantile σ ξ p = σ * powerLog ξ (1 - p) := by
  unfold gpdQuantile powerLog
  ring

theorem gpd_base_quantile {σ ξ p : ℝ} (hσ : σ ≠ 0) (hξ : ξ ≠ 0) :
    1 + ξ * gpdQuantile σ ξ p / σ = (1 - p) ^ (-ξ) := by
  unfold gpdQuantile
  field_simp
  ring

/-- Exact GPD quantile round trip 1 - S(Q(p)) = p. -/
theorem gpd_cdf_quantile {σ ξ p : ℝ} (hσ : σ ≠ 0) (hξ : ξ ≠ 0) (hp : p < 1) :
    1 - gpdSurv σ ξ (gpdQuantile σ ξ p) = p := by
  have h1 : 0 < 1 - p := by linarith
  unfold gpdSurv
  rw [gpd_base_quantile hσ hξ, ← Real.rpow_mul h1.le, neg_mul_neg_one_div hξ, Real.rpow_one]
  ring

/-- Exact exponential quantile round trip. -/
theorem gpd0_cdf_quantile {σ p : ℝ} (hσ : σ ≠ 0) (hp : p < 1) :
    1 - gpdSurv0 σ (gpdQuantile0 σ p) = p := by
  have h1 : 0 < 1 - p := by linarith
  unfold gpdSurv0 gpdQuantile0
  have e : -(-σ * Real.log (1 - p)) / σ = Real.log (1 - p) := by
    rw [div_eq_iff hσ]; ring
  rw [e, Real.exp_log h1]
  ring

theorem gpdQuantile_zero (σ ξ : ℝ) : gpdQuantile σ ξ 0 = 0 := by
  simp [gpdQuantile]

/-- GPD median sigma (2^xi - 1) / xi. -/
theorem gpdQuantile_half (σ ξ : ℝ) : gpdQuantile σ ξ (1 / 2) = σ / ξ * ((2 : ℝ) ^ ξ - 1) := by
  unfold gpdQuantile
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num), Real.rpow_neg
    (by norm_num), inv_inv]

theorem gpdQuantile_strictMonoOn {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) :
    StrictMonoOn (gpdQuantile σ ξ) (Set.Iio 1) := by
  intro p hp q hq hpq
  simp only [Set.mem_Iio] at hp hq
  rw [gpdQuantile_eq_powerLog, gpdQuantile_eq_powerLog]
  apply mul_lt_mul_of_pos_left _ hσ
  exact powerLog_strictAntiOn hξ (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith))
    (by linarith)

/-- GPD quantiles tend to exponential quantiles as xi -> 0. -/
theorem tendsto_gpdQuantile {σ p : ℝ} (hp : p < 1) :
    Tendsto (fun ξ => gpdQuantile σ ξ p) (𝓝[≠] 0) (𝓝 (gpdQuantile0 σ p)) := by
  have h := (tendsto_powerLog (show 0 < 1 - p by linarith)).const_mul σ
  refine (h.congr' ?_).trans ?_
  · exact Eventually.of_forall (fun ξ => (gpdQuantile_eq_powerLog σ ξ p).symm)
  · unfold gpdQuantile0
    rw [show σ * -Real.log (1 - p) = -σ * Real.log (1 - p) by ring]

/-! ### Poisson-GPD model and the GEV law of the maximum -/

/-- P(max <= x) when exceedances of u arrive as a Poisson process of rate lam with GPD(sigma, xi)
excesses: the probability of no exceedance above x. -/
def poissonMaxCDF (lam u σ ξ x : ℝ) : ℝ := Real.exp (-(lam * gpdSurv σ ξ (x - u)))

/-- The Poisson-GPD maximum is exactly GEV with sigma lam^xi and u + (sigma / xi)(lam^xi - 1). -/
theorem poissonMaxCDF_eq_gev {lam u σ ξ x : ℝ} (hl : 0 < lam) (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hB : 0 < 1 + ξ * (x - u) / σ) :
    poissonMaxCDF lam u σ ξ x = gevCDF (u + (σ / ξ) * (lam ^ ξ - 1)) (σ * lam ^ ξ) ξ x := by
  rw [← gev_max_stable_rpow hσ hξ hl hB, gevCDF_eq_exp_neg_gpdSurv, ← Real.exp_mul]
  unfold poissonMaxCDF
  congr 1
  ring

/-- xi = 0: the Poisson-exponential maximum is exactly Gumbel with location u + sigma log lam. -/
theorem poissonMaxCDF0_eq_gumbel {lam u σ x : ℝ} (hl : 0 < lam) (hσ : σ ≠ 0) :
    Real.exp (-(lam * gpdSurv0 σ (x - u))) = gumbelCDF (u + σ * Real.log lam) σ x := by
  rw [← gumbel_max_stable_rpow u hσ hl x, gumbelCDF_eq_exp_neg_gpdSurv0, ← Real.exp_mul]
  congr 1
  ring

theorem poissonMaxCDF_pos (lam u σ ξ x : ℝ) : 0 < poissonMaxCDF lam u σ ξ x := Real.exp_pos _

theorem poissonMaxCDF_at_threshold (lam u σ ξ : ℝ) : poissonMaxCDF lam u σ ξ u = Real.exp (-lam) := by
  simp [poissonMaxCDF, gpdSurv]

/-! ## 5. Peaks-over-threshold Value-at-Risk and Expected Shortfall -/

/-- POT Value-at-Risk at level q for threshold u, exceedance rate pu, GPD(sigma, xi), xi /= 0. -/
def potVaR (u σ ξ pu q : ℝ) : ℝ := u + (σ / ξ) * (((1 - q) / pu) ^ (-ξ) - 1)

/-- POT Value-at-Risk for xi = 0. -/
def potVaR0 (u σ pu q : ℝ) : ℝ := u + σ * Real.log (pu / (1 - q))

/-- POT Expected Shortfall (CVaR) for xi < 1. -/
def potES (u σ ξ pu q : ℝ) : ℝ := (potVaR u σ ξ pu q + σ - ξ * u) / (1 - ξ)

/-- POT Expected Shortfall for xi = 0. -/
def potES0 (u σ pu q : ℝ) : ℝ := potVaR0 u σ pu q + σ

theorem potVaR_eq_powerLog (u σ ξ pu q : ℝ) :
    potVaR u σ ξ pu q = u + σ * powerLog ξ ((1 - q) / pu) := by
  unfold potVaR powerLog
  ring

/-- VaR - u is the GPD quantile at 1 - (1 - q) / pu. -/
theorem potVaR_sub_eq_gpdQuantile (u σ ξ pu q : ℝ) :
    potVaR u σ ξ pu q - u = gpdQuantile σ ξ (1 - (1 - q) / pu) := by
  unfold potVaR gpdQuantile
  rw [sub_sub_cancel]
  ring

/-- Exact tail probability: P(X > VaR_q) = pu S(VaR_q - u) = 1 - q. -/
theorem potVaR_tail {u σ ξ pu q : ℝ} (hσ : σ ≠ 0) (hξ : ξ ≠ 0) (hpu : 0 < pu) (hq : q < 1) :
    pu * gpdSurv σ ξ (potVaR u σ ξ pu q - u) = 1 - q := by
  have hr : 0 < (1 - q) / pu := div_pos (by linarith) hpu
  rw [potVaR_sub_eq_gpdQuantile]
  have h := gpd_cdf_quantile (p := 1 - (1 - q) / pu) hσ hξ (by linarith)
  have : gpdSurv σ ξ (gpdQuantile σ ξ (1 - (1 - q) / pu)) = (1 - q) / pu := by linarith
  rw [this]
  field_simp

/-- Exact tail probability for xi = 0. -/
theorem potVaR0_tail {u σ pu q : ℝ} (hσ : σ ≠ 0) (hpu : 0 < pu) (hq : q < 1) :
    pu * gpdSurv0 σ (potVaR0 u σ pu q - u) = 1 - q := by
  have h1 : 0 < 1 - q := by linarith
  unfold gpdSurv0 potVaR0
  have e : -(u + σ * Real.log (pu / (1 - q)) - u) / σ = -Real.log (pu / (1 - q)) := by
    rw [div_eq_iff hσ]; ring
  rw [e, Real.exp_neg, Real.exp_log (div_pos hpu h1)]
  field_simp

/-- sigma + xi (VaR - u) = sigma ((1 - q) / pu)^(-xi) > 0: VaR is always inside the support. -/
theorem potVaR_scale {u σ ξ pu q : ℝ} (hξ : ξ ≠ 0) :
    σ + ξ * (potVaR u σ ξ pu q - u) = σ * ((1 - q) / pu) ^ (-ξ) := by
  unfold potVaR
  field_simp
  ring

theorem potVaR_scale_pos {u σ ξ pu q : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (hpu : 0 < pu) (hq : q < 1) :
    0 < σ + ξ * (potVaR u σ ξ pu q - u) := by
  rw [potVaR_scale hξ]
  exact mul_pos hσ (Real.rpow_pos_of_pos (div_pos (by linarith) hpu) _)

/-- VaR exceeds the threshold when q > 1 - pu. -/
theorem potVaR_gt_threshold {u σ ξ pu q : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (hpu : 0 < pu)
    (hq0 : 1 - pu < q) (hq : q < 1) : u < potVaR u σ ξ pu q := by
  rw [potVaR_eq_powerLog]
  have hr0 : 0 < (1 - q) / pu := div_pos (by linarith) hpu
  have hr1 : (1 - q) / pu < 1 := by rw [div_lt_one hpu]; linarith
  have := mul_pos hσ (powerLog_pos hξ hr0 hr1)
  linarith

theorem potES_eq (u σ ξ pu q : ℝ) :
    potES u σ ξ pu q = potVaR u σ ξ pu q / (1 - ξ) + (σ - ξ * u) / (1 - ξ) := by
  unfold potES
  ring

/-- ES - VaR equals the GPD mean excess at VaR - u. -/
theorem potES_sub_potVaR {u σ ξ pu q : ℝ} (hξ : ξ ≠ 1) :
    potES u σ ξ pu q - potVaR u σ ξ pu q = gpdMEF σ ξ (potVaR u σ ξ pu q - u) := by
  have : (1 : ℝ) - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ)
  unfold potES gpdMEF
  field_simp
  ring

/-- Exact excess formula ES - VaR = (sigma + xi (VaR - u)) / (1 - xi). -/
theorem potES_sub_potVaR_explicit {u σ ξ pu q : ℝ} (hξ : ξ ≠ 1) :
    potES u σ ξ pu q - potVaR u σ ξ pu q = (σ + ξ * (potVaR u σ ξ pu q - u)) / (1 - ξ) :=
  potES_sub_potVaR hξ

/-- ES strictly exceeds VaR. -/
theorem potVaR_lt_potES {u σ ξ pu q : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (hξ1 : ξ < 1) (hpu : 0 < pu)
    (hq : q < 1) : potVaR u σ ξ pu q < potES u σ ξ pu q := by
  have h := potES_sub_potVaR (u := u) (pu := pu) (q := q) (σ := σ) hξ1.ne
  have := gpdMEF_pos hξ1 (potVaR_scale_pos (u := u) hσ hξ hpu hq)
  linarith

/-- ES = u + sigma (g + 1) / (1 - xi) with g the power-log of (1 - q) / pu. -/
theorem potES_eq_powerLog {u σ ξ pu q : ℝ} (hξ : ξ ≠ 1) :
    potES u σ ξ pu q = u + σ * (powerLog ξ ((1 - q) / pu) + 1) / (1 - ξ) := by
  have : (1 : ℝ) - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ)
  unfold potES
  rw [potVaR_eq_powerLog]
  field_simp
  ring

/-- VaR is strictly increasing in the confidence level q. -/
theorem potVaR_strictMonoOn_q {u σ ξ pu : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (hpu : 0 < pu) :
    StrictMonoOn (potVaR u σ ξ pu) (Set.Iio 1) := by
  intro q hq r hr hqr
  simp only [Set.mem_Iio] at hq hr
  rw [potVaR_eq_powerLog, potVaR_eq_powerLog]
  have := powerLog_strictAntiOn hξ (Set.mem_Ioi.mpr (div_pos (by linarith : (0:ℝ) < 1 - r) hpu))
    (Set.mem_Ioi.mpr (div_pos (by linarith : (0:ℝ) < 1 - q) hpu))
    (div_lt_div_of_pos_right (by linarith) hpu)
  have := mul_lt_mul_of_pos_left this hσ
  linarith

/-- ES is strictly increasing in q. -/
theorem potES_strictMonoOn_q {u σ ξ pu : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (hξ1 : ξ < 1)
    (hpu : 0 < pu) : StrictMonoOn (potES u σ ξ pu) (Set.Iio 1) := by
  intro q hq r hr hqr
  rw [potES_eq, potES_eq]
  have := potVaR_strictMonoOn_q (u := u) hσ hξ hpu hq hr hqr
  have := div_lt_div_of_pos_right this (by linarith : (0:ℝ) < 1 - ξ)
  linarith

/-- VaR is strictly increasing in sigma (q > 1 - pu). -/
theorem potVaR_strictMono_sigma {u ξ pu q σ1 σ2 : ℝ} (hξ : ξ ≠ 0) (hpu : 0 < pu)
    (hq0 : 1 - pu < q) (hq : q < 1) (h12 : σ1 < σ2) : potVaR u σ1 ξ pu q < potVaR u σ2 ξ pu q := by
  rw [potVaR_eq_powerLog, potVaR_eq_powerLog]
  have hr0 : 0 < (1 - q) / pu := div_pos (by linarith) hpu
  have hr1 : (1 - q) / pu < 1 := by rw [div_lt_one hpu]; linarith
  have := mul_lt_mul_of_pos_right h12 (powerLog_pos hξ hr0 hr1)
  linarith

/-- ES is strictly increasing in sigma (q > 1 - pu, xi < 1). -/
theorem potES_strictMono_sigma {u ξ pu q σ1 σ2 : ℝ} (hξ : ξ ≠ 0) (hξ1 : ξ < 1) (hpu : 0 < pu)
    (hq0 : 1 - pu < q) (hq : q < 1) (h12 : σ1 < σ2) : potES u σ1 ξ pu q < potES u σ2 ξ pu q := by
  rw [potES_eq_powerLog hξ1.ne, potES_eq_powerLog hξ1.ne]
  have hr0 : 0 < (1 - q) / pu := div_pos (by linarith) hpu
  have hr1 : (1 - q) / pu < 1 := by rw [div_lt_one hpu]; linarith
  have hg := powerLog_pos hξ hr0 hr1
  have := mul_lt_mul_of_pos_right h12 (by linarith : 0 < powerLog ξ ((1 - q) / pu) + 1)
  have := div_lt_div_of_pos_right this (by linarith : (0:ℝ) < 1 - ξ)
  linarith

/-- The power-log transform is strictly increasing in the shape xi (secant slopes of exp). -/
theorem powerLog_strictMono_xi {r ξ1 ξ2 : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (h1 : ξ1 ≠ 0)
    (h2 : ξ2 ≠ 0) (h12 : ξ1 < ξ2) : powerLog ξ1 r < powerLog ξ2 r := by
  have hL : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hLne := hL.ne'
  have hlr : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
  have hs := strictConvexOn_exp.secant_strict_mono (Set.mem_univ 0) (Set.mem_univ (ξ1 * -Real.log r))
    (Set.mem_univ (ξ2 * -Real.log r)) (mul_ne_zero h1 hLne) (mul_ne_zero h2 hLne)
    (mul_lt_mul_of_pos_right h12 hL)
  simp only [Real.exp_zero, sub_zero] at hs
  rw [powerLog_eq_exp ξ1 hr0, powerLog_eq_exp ξ2 hr0]
  have e1 : (Real.exp (ξ1 * -Real.log r) - 1) / ξ1
      = -Real.log r * ((Real.exp (ξ1 * -Real.log r) - 1) / (ξ1 * -Real.log r)) := by
    field_simp
  have e2 : (Real.exp (ξ2 * -Real.log r) - 1) / ξ2
      = -Real.log r * ((Real.exp (ξ2 * -Real.log r) - 1) / (ξ2 * -Real.log r)) := by
    field_simp
  rw [e1, e2]
  exact mul_lt_mul_of_pos_left hs hL

/-- VaR is strictly increasing in the tail index xi (q > 1 - pu). -/
theorem potVaR_strictMono_xi {u σ pu q ξ1 ξ2 : ℝ} (hσ : 0 < σ) (hpu : 0 < pu) (hq0 : 1 - pu < q)
    (hq : q < 1) (h1 : ξ1 ≠ 0) (h2 : ξ2 ≠ 0) (h12 : ξ1 < ξ2) :
    potVaR u σ ξ1 pu q < potVaR u σ ξ2 pu q := by
  rw [potVaR_eq_powerLog, potVaR_eq_powerLog]
  have hr0 : 0 < (1 - q) / pu := div_pos (by linarith) hpu
  have hr1 : (1 - q) / pu < 1 := by rw [div_lt_one hpu]; linarith
  have := mul_lt_mul_of_pos_left (powerLog_strictMono_xi hr0 hr1 h1 h2 h12) hσ
  linarith

/-- ES is strictly increasing in xi (q > 1 - pu, xi < 1). -/
theorem potES_strictMono_xi {u σ pu q ξ1 ξ2 : ℝ} (hσ : 0 < σ) (hpu : 0 < pu) (hq0 : 1 - pu < q)
    (hq : q < 1) (h1 : ξ1 ≠ 0) (h2 : ξ2 ≠ 0) (h12 : ξ1 < ξ2) (h21 : ξ2 < 1) :
    potES u σ ξ1 pu q < potES u σ ξ2 pu q := by
  rw [potES_eq_powerLog (by linarith), potES_eq_powerLog h21.ne]
  have hr0 : 0 < (1 - q) / pu := div_pos (by linarith) hpu
  have hr1 : (1 - q) / pu < 1 := by rw [div_lt_one hpu]; linarith
  have hg1 := powerLog_pos h1 hr0 hr1
  have hg := powerLog_strictMono_xi hr0 hr1 h1 h2 h12
  have ha : σ * (powerLog ξ1 ((1 - q) / pu) + 1) < σ * (powerLog ξ2 ((1 - q) / pu) + 1) :=
    mul_lt_mul_of_pos_left (by linarith) hσ
  have hpos : 0 < σ * (powerLog ξ1 ((1 - q) / pu) + 1) := mul_pos hσ (by linarith)
  have hb : σ * (powerLog ξ1 ((1 - q) / pu) + 1) / (1 - ξ1)
      < σ * (powerLog ξ2 ((1 - q) / pu) + 1) / (1 - ξ1) :=
    div_lt_div_of_pos_right ha (by linarith)
  have hc : σ * (powerLog ξ2 ((1 - q) / pu) + 1) / (1 - ξ1)
      ≤ σ * (powerLog ξ2 ((1 - q) / pu) + 1) / (1 - ξ2) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  linarith

/-- VaR tends to infinity as q -> 1 when xi > 0. -/
theorem tendsto_potVaR_atTop {u σ ξ pu : ℝ} (hσ : 0 < σ) (hξ : 0 < ξ) (hpu : 0 < pu) :
    Tendsto (potVaR u σ ξ pu) (𝓝[<] 1) atTop := by
  have hr : Tendsto (fun q : ℝ => (1 - q) / pu) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun q : ℝ => (1 - q) / pu := by fun_prop
      have := hc.tendsto 1
      simp only [sub_self, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact div_pos (by simp only [Set.mem_Iio] at hq; linarith) hpu
  have h1 := (tendsto_rpow_atTop hξ).comp (tendsto_inv_nhdsGT_zero.comp hr)
  have h2 : Tendsto (fun q => ((1 - q) / pu) ^ (-ξ)) (𝓝[<] 1) atTop := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq' : 0 < (1 - q) / pu := div_pos (by simp only [Set.mem_Iio] at hq; linarith) hpu
    simp only [Function.comp_apply]
    rw [Real.rpow_neg hq'.le, Real.inv_rpow hq'.le]
  have h3 := h2.const_mul_atTop (div_pos hσ hξ)
  rw [tendsto_atTop] at h3 ⊢
  intro b
  filter_upwards [h3 (b - (u - σ / ξ))] with q hq
  unfold potVaR
  rw [show u + σ / ξ * (((1 - q) / pu) ^ (-ξ) - 1)
    = σ / ξ * ((1 - q) / pu) ^ (-ξ) + (u - σ / ξ) by ring]
  linarith

/-- The heavy-tail ES / VaR multiplier: ES_q / VaR_q -> 1 / (1 - xi) as q -> 1 (0 < xi < 1). -/
theorem tendsto_potES_div_potVaR {u σ ξ pu : ℝ} (hσ : 0 < σ) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (hpu : 0 < pu) :
    Tendsto (fun q => potES u σ ξ pu q / potVaR u σ ξ pu q) (𝓝[<] 1) (𝓝 (1 / (1 - ξ))) := by
  have hV := tendsto_potVaR_atTop (u := u) hσ hξ hpu
  have h0 : Tendsto (fun q => (σ - ξ * u) / (1 - ξ) / potVaR u σ ξ pu q) (𝓝[<] 1) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hV
  have h := (tendsto_const_nhds (x := 1 / (1 - ξ))).add h0
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hV.eventually_gt_atTop 0] with q hq
  rw [potES_eq]
  field_simp

/-- xi -> 0 continuity of VaR: potVaR -> potVaR0. -/
theorem tendsto_potVaR_xi {u σ pu q : ℝ} (hpu : 0 < pu) (hq : q < 1) :
    Tendsto (fun ξ => potVaR u σ ξ pu q) (𝓝[≠] 0) (𝓝 (potVaR0 u σ pu q)) := by
  have hr : 0 < (1 - q) / pu := div_pos (by linarith) hpu
  have h := ((tendsto_powerLog hr).const_mul σ).const_add u
  refine (h.congr' (Eventually.of_forall fun ξ => (potVaR_eq_powerLog u σ ξ pu q).symm)).trans ?_
  unfold potVaR0
  rw [← Real.log_inv, inv_div]

theorem potES0_sub_potVaR0 (u σ pu q : ℝ) : potES0 u σ pu q - potVaR0 u σ pu q = σ := by
  unfold potES0
  ring

theorem potVaR0_lt_potES0 {u σ pu q : ℝ} (hσ : 0 < σ) : potVaR0 u σ pu q < potES0 u σ pu q := by
  unfold potES0
  linarith

theorem potES_xi_zero (u σ pu q : ℝ) : potES u σ 0 pu q = potVaR u σ 0 pu q + σ := by
  simp [potES]

theorem potVaR0_strictMonoOn_q {u σ pu : ℝ} (hσ : 0 < σ) (hpu : 0 < pu) :
    StrictMonoOn (potVaR0 u σ pu) (Set.Iio 1) := by
  intro q hq r hr hqr
  simp only [Set.mem_Iio] at hq hr
  unfold potVaR0
  have h := Real.log_lt_log (div_pos hpu (by linarith : (0:ℝ) < 1 - q))
    (div_lt_div_of_pos_left hpu (by linarith) (by linarith : 1 - r < 1 - q))
  have := mul_lt_mul_of_pos_left h hσ
  linarith

/-! ## 6. Hill estimator and the Pareto maximum-likelihood estimator -/

/-- Hill estimator from the top k + 1 order statistics x 0 >= x 1 >= ... >= x k > 0:
(1 / k) sum_{i < k} log (x i / x k). -/
def hillEst (k : ℕ) (x : ℕ → ℝ) : ℝ := (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, Real.log (x i / x k)

theorem hillEst_nonneg {k : ℕ} {x : ℕ → ℝ} (hpos : 0 < x k) (hord : ∀ i < k, x k ≤ x i) :
    0 ≤ hillEst k x := by
  unfold hillEst
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro i hi
  exact Real.log_nonneg ((one_le_div hpos).mpr (hord i (Finset.mem_range.mp hi)))

theorem hillEst_pos {k : ℕ} {x : ℕ → ℝ} (hpos : 0 < x k) (hord : ∀ i < k, x k ≤ x i)
    {j : ℕ} (hj : j < k) (hstrict : x k < x j) : 0 < hillEst k x := by
  unfold hillEst
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply mul_pos (by positivity)
  apply Finset.sum_pos'
  · intro i hi
    exact Real.log_nonneg ((one_le_div hpos).mpr (hord i (Finset.mem_range.mp hi)))
  · exact ⟨j, Finset.mem_range.mpr hj, Real.log_pos ((one_lt_div hpos).mpr hstrict)⟩

/-- Exact scale invariance of the Hill estimator. -/
theorem hillEst_scale {k : ℕ} {c : ℝ} (hc : c ≠ 0) (x : ℕ → ℝ) :
    hillEst k (fun i => c * x i) = hillEst k x := by
  unfold hillEst
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_div_mul_left _ _ hc]

/-- Exact power equivariance: hill(x^r) = r hill(x). -/
theorem hillEst_rpow {k : ℕ} {x : ℕ → ℝ} (hx : ∀ i ≤ k, 0 < x i) (r : ℝ) :
    hillEst k (fun i => x i ^ r) = r * hillEst k x := by
  unfold hillEst
  have hk := hx k le_rfl
  have hs : ∑ i ∈ Finset.range k, Real.log (x i ^ r / x k ^ r)
      = r * ∑ i ∈ Finset.range k, Real.log (x i / x k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := hx i (Finset.mem_range.mp hi).le
    rw [← Real.div_rpow hi'.le hk.le, Real.log_rpow (div_pos hi' hk)]
  simp only
  rw [hs]
  ring

/-- Hill = mean log of the top k minus the log of the (k + 1)-th order statistic. -/
theorem hillEst_eq_mean_log_sub {k : ℕ} (hk : 0 < k) {x : ℕ → ℝ} (hx : ∀ i ≤ k, 0 < x i) :
    hillEst k x = (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, Real.log (x i) - Real.log (x k) := by
  unfold hillEst
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hs : ∑ i ∈ Finset.range k, Real.log (x i / x k)
      = ∑ i ∈ Finset.range k, Real.log (x i) - k * Real.log (x k) := by
    have hl : ∀ i ∈ Finset.range k, Real.log (x i / x k) = Real.log (x i) - Real.log (x k) :=
      fun i hi => Real.log_div (hx i (Finset.mem_range.mp hi).le).ne' (hx k le_rfl).ne'
    rw [Finset.sum_congr rfl hl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [hs]
  field_simp

/-- The Hill estimator is monotone in the top order statistics. -/
theorem hillEst_mono {k : ℕ} {x y : ℕ → ℝ} (hk : x k = y k) (hpos : 0 < x k)
    (hord : ∀ i < k, x k ≤ x i) (hxy : ∀ i < k, x i ≤ y i) : hillEst k x ≤ hillEst k y := by
  unfold hillEst
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [← hk]
  apply Real.log_le_log (div_pos (lt_of_lt_of_le hpos (hord i hi')) hpos)
  exact div_le_div_of_nonneg_right (hxy i hi') hpos.le

/-- Pareto(xm, alpha) log-likelihood of a sample x 0, ..., x (n - 1). -/
def paretoLogLik (n : ℕ) (xm : ℝ) (x : ℕ → ℝ) (α : ℝ) : ℝ :=
  n * Real.log α + n * α * Real.log xm - (α + 1) * ∑ i ∈ Finset.range n, Real.log (x i)

/-- Pareto score function d loglik / d alpha. -/
def paretoScore (n : ℕ) (xm : ℝ) (x : ℕ → ℝ) (α : ℝ) : ℝ :=
  n / α + n * Real.log xm - ∑ i ∈ Finset.range n, Real.log (x i)

/-- Sum of log-excesses sum log (x i / xm). -/
def paretoLogSum (n : ℕ) (xm : ℝ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range n, Real.log (x i / xm)

/-- Pareto MLE alpha_hat = 1 / ((1 / n) sum log (x i / xm)). -/
def paretoMLE (n : ℕ) (xm : ℝ) (x : ℕ → ℝ) : ℝ := 1 / ((1 / (n : ℝ)) * paretoLogSum n xm x)

/-- Fisher information n / alpha^2 of a Pareto sample of size n. -/
def paretoFisherInfo (n : ℕ) (α : ℝ) : ℝ := n / α ^ 2

theorem sum_log_eq_logSum {n : ℕ} {xm : ℝ} (hxm : 0 < xm) {x : ℕ → ℝ} (hx : ∀ i < n, 0 < x i) :
    ∑ i ∈ Finset.range n, Real.log (x i) = paretoLogSum n xm x + n * Real.log xm := by
  unfold paretoLogSum
  have hl : ∀ i ∈ Finset.range n, Real.log (x i / xm) = Real.log (x i) - Real.log xm :=
    fun i hi => Real.log_div (hx i (Finset.mem_range.mp hi)).ne' hxm.ne'
  rw [Finset.sum_congr rfl hl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

theorem paretoLogSum_pos {n : ℕ} {xm : ℝ} (hxm : 0 < xm) {x : ℕ → ℝ} (hn : 0 < n)
    (hx : ∀ i < n, xm < x i) : 0 < paretoLogSum n xm x := by
  unfold paretoLogSum
  exact Finset.sum_pos (fun i hi => Real.log_pos ((one_lt_div hxm).mpr (hx i (Finset.mem_range.mp hi))))
    ⟨0, Finset.mem_range.mpr hn⟩

theorem paretoMLE_eq {n : ℕ} (hn : 0 < n) (xm : ℝ) (x : ℕ → ℝ) :
    paretoMLE n xm x = n / paretoLogSum n xm x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold paretoMLE
  rw [one_div_mul_eq_div, one_div_div]

theorem paretoMLE_pos {n : ℕ} {xm : ℝ} (hxm : 0 < xm) {x : ℕ → ℝ} (hn : 0 < n)
    (hx : ∀ i < n, xm < x i) : 0 < paretoMLE n xm x := by
  rw [paretoMLE_eq hn]
  exact div_pos (by exact_mod_cast hn) (paretoLogSum_pos hxm hn hx)

/-- The score is the derivative of the Pareto log-likelihood. -/
theorem hasDerivAt_paretoLogLik (n : ℕ) (xm : ℝ) (x : ℕ → ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (paretoLogLik n xm x) (paretoScore n xm x α) α := by
  have h1 := (Real.hasDerivAt_log hα.ne').const_mul (n : ℝ)
  have h2 := ((hasDerivAt_id α).const_mul (n : ℝ)).mul_const (Real.log xm)
  have h3 := ((hasDerivAt_id α).add_const (1 : ℝ)).mul_const
    (∑ i ∈ Finset.range n, Real.log (x i))
  have h : HasDerivAt (fun a => (n : ℝ) * Real.log a + (n : ℝ) * a * Real.log xm
      - (a + 1) * ∑ i ∈ Finset.range n, Real.log (x i))
      ((n : ℝ) * α⁻¹ + (n : ℝ) * 1 * Real.log xm - 1 * ∑ i ∈ Finset.range n, Real.log (x i)) α :=
    (h1.add h2).sub h3
  show HasDerivAt (fun a => (n : ℝ) * Real.log a + (n : ℝ) * a * Real.log xm
      - (a + 1) * ∑ i ∈ Finset.range n, Real.log (x i)) _ α
  convert h using 1
  unfold paretoScore
  rw [div_eq_mul_inv]
  ring

/-- The observed information -d score / d alpha = n / alpha^2 does not depend on the data. -/
theorem hasDerivAt_paretoScore (n : ℕ) (xm : ℝ) (x : ℕ → ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (paretoScore n xm x) (-paretoFisherInfo n α) α := by
  have h : HasDerivAt (fun a : ℝ => (n : ℝ) * a⁻¹ + n * Real.log xm
      - ∑ i ∈ Finset.range n, Real.log (x i)) ((n : ℝ) * -(α ^ 2)⁻¹) α :=
    (((hasDerivAt_inv hα.ne').const_mul (n : ℝ)).add_const _).sub_const _
  have e : paretoScore n xm x = fun a : ℝ => (n : ℝ) * a⁻¹ + n * Real.log xm
      - ∑ i ∈ Finset.range n, Real.log (x i) := by
    funext a
    unfold paretoScore
    rw [div_eq_mul_inv]
  rw [e]
  convert h using 1
  unfold paretoFisherInfo
  rw [div_eq_mul_inv]
  ring

/-- The score is strictly decreasing: the log-likelihood is strictly concave. -/
theorem paretoScore_strictAntiOn {n : ℕ} (hn : 0 < n) (xm : ℝ) (x : ℕ → ℝ) :
    StrictAntiOn (paretoScore n xm x) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  unfold paretoScore
  have := div_lt_div_of_pos_left (show (0 : ℝ) < n by exact_mod_cast hn) ha hab
  linarith

/-- The score vanishes at the MLE. -/
theorem paretoScore_mle {n : ℕ} (hn : 0 < n) {xm : ℝ} (hxm : 0 < xm) {x : ℕ → ℝ}
    (hx : ∀ i < n, xm < x i) : paretoScore n xm x (paretoMLE n xm x) = 0 := by
  have hL := paretoLogSum_pos hxm hn hx
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold paretoScore
  rw [sum_log_eq_logSum hxm (fun i hi => hxm.trans (hx i hi)), paretoMLE_eq hn]
  field_simp
  ring

/-- Exact log-likelihood gap L(alpha_hat) - L(alpha) = n (alpha / alpha_hat - 1 - log (alpha / alpha_hat)). -/
theorem paretoLogLik_gap {n : ℕ} (hn : 0 < n) {xm : ℝ} (hxm : 0 < xm) {x : ℕ → ℝ}
    (hx : ∀ i < n, xm < x i) {α : ℝ} (hα : 0 < α) :
    paretoLogLik n xm x (paretoMLE n xm x) - paretoLogLik n xm x α
      = n * (α / paretoMLE n xm x - 1 - Real.log (α / paretoMLE n xm x)) := by
  have hL := paretoLogSum_pos hxm hn hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := paretoMLE_pos hxm hn hx
  unfold paretoLogLik
  rw [sum_log_eq_logSum hxm (fun i hi => hxm.trans (hx i hi)), Real.log_div hα.ne' hm.ne']
  rw [paretoMLE_eq hn, Real.log_div hn'.ne' hL.ne']
  field_simp
  ring

/-- The MLE maximizes the Pareto log-likelihood. -/
theorem paretoLogLik_le_mle {n : ℕ} (hn : 0 < n) {xm : ℝ} (hxm : 0 < xm) {x : ℕ → ℝ}
    (hx : ∀ i < n, xm < x i) {α : ℝ} (hα : 0 < α) :
    paretoLogLik n xm x α ≤ paretoLogLik n xm x (paretoMLE n xm x) := by
  have hg := paretoLogLik_gap hn hxm hx hα
  have hm := paretoMLE_pos hxm hn hx
  have hl := Real.log_le_sub_one_of_pos (div_pos hα hm)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := mul_nonneg hn'.le (show 0 ≤ α / paretoMLE n xm x - 1 - Real.log (α / paretoMLE n xm x)
    by linarith)
  linarith

/-- The MLE is the unique maximizer. -/
theorem paretoLogLik_lt_mle {n : ℕ} (hn : 0 < n) {xm : ℝ} (hxm : 0 < xm) {x : ℕ → ℝ}
    (hx : ∀ i < n, xm < x i) {α : ℝ} (hα : 0 < α) (hne : α ≠ paretoMLE n xm x) :
    paretoLogLik n xm x α < paretoLogLik n xm x (paretoMLE n xm x) := by
  have hg := paretoLogLik_gap hn hxm hx hα
  have hm := paretoMLE_pos hxm hn hx
  have h1 : α / paretoMLE n xm x ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hm.ne']
    exact hne
  have hl := Real.log_lt_sub_one_of_pos (div_pos hα hm) h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := mul_pos hn' (show 0 < α / paretoMLE n xm x - 1 - Real.log (α / paretoMLE n xm x)
    by linarith)
  linarith

/-- The Hill estimator is the reciprocal Pareto MLE with xm = x k. -/
theorem hillEst_eq_inv_paretoMLE (k : ℕ) (x : ℕ → ℝ) : hillEst k x = 1 / paretoMLE k (x k) x := by
  unfold hillEst paretoMLE paretoLogSum
  rw [one_div_one_div]

theorem paretoFisherInfo_pos {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) : 0 < paretoFisherInfo n α := by
  unfold paretoFisherInfo
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- Cramer-Rao bound 1 / I(alpha) = alpha^2 / n. -/
theorem pareto_cramerRao (n : ℕ) (α : ℝ) :
    1 / paretoFisherInfo n α = α ^ 2 / n := by
  unfold paretoFisherInfo
  rw [one_div_div]

/-- Fisher information is additive over observations: I_n = n I_1. -/
theorem paretoFisherInfo_additive (n : ℕ) (α : ℝ) : paretoFisherInfo n α = n * paretoFisherInfo 1 α := by
  unfold paretoFisherInfo
  push_cast
  ring

/-- Delta method for the shape xi = 1 / alpha: asymptotic variance (1 / alpha)^2 / k = xi^2 / k. -/
theorem pareto_shape_deltaVar {k : ℕ} (hk : 0 < k) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun a : ℝ => 1 / a) (-(1 / α ^ 2)) α ∧
      StatKit.AsymptoticsAndDeltaMethod.deltaVar (-(1 / α ^ 2)) (1 / paretoFisherInfo k α)
        = (1 / α) ^ 2 / k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨?_, ?_⟩
  · have h := hasDerivAt_inv hα.ne'
    simpa [one_div] using h
  · rw [pareto_cramerRao k α]
    unfold StatKit.AsymptoticsAndDeltaMethod.deltaVar
    field_simp

/-! ## 7. Extremal index and clustering of extremes -/

/-- Mean cluster size 1 / theta. -/
def meanClusterSize (θ : ℝ) : ℝ := 1 / θ

/-- Effective number of independent extremes theta n. -/
def effSampleSize (θ : ℝ) (n : ℕ) : ℝ := θ * n

theorem meanClusterSize_ge_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : 1 ≤ meanClusterSize θ := by
  unfold meanClusterSize
  rw [le_div_iff₀ hθ0]
  linarith

theorem meanClusterSize_eq_one_iff {θ : ℝ} (hθ0 : 0 < θ) : meanClusterSize θ = 1 ↔ θ = 1 := by
  unfold meanClusterSize
  rw [div_eq_iff hθ0.ne', one_mul]
  exact eq_comm

theorem meanClusterSize_gt_one_iff {θ : ℝ} (hθ0 : 0 < θ) : 1 < meanClusterSize θ ↔ θ < 1 := by
  unfold meanClusterSize
  rw [lt_div_iff₀ hθ0, one_mul]

theorem effSampleSize_le {θ : ℝ} (hθ1 : θ ≤ 1) (n : ℕ) : effSampleSize θ n ≤ n := by
  unfold effSampleSize
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem effSampleSize_mul_cluster {θ : ℝ} (hθ : θ ≠ 0) (n : ℕ) :
    effSampleSize θ n * meanClusterSize θ = n := by
  unfold effSampleSize meanClusterSize
  field_simp

/-- Clustering raises P(M_n <= x): F^(n theta) >= F^n. -/
theorem clustered_maxLaw_ge {F θ : ℝ} (n : ℕ) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hθ1 : θ ≤ 1) : F ^ (n : ℝ) ≤ F ^ ((n : ℝ) * θ) :=
  Real.rpow_le_rpow_of_exponent_ge hF0 hF1 (mul_le_of_le_one_right (Nat.cast_nonneg n) hθ1)

/-- Strict version for F < 1, theta < 1, n >= 1. -/
theorem clustered_maxLaw_gt {F θ : ℝ} {n : ℕ} (hn : 0 < n) (hF0 : 0 < F) (hF1 : F < 1)
    (hθ1 : θ < 1) : F ^ (n : ℝ) < F ^ ((n : ℝ) * θ) :=
  Real.rpow_lt_rpow_of_exponent_gt hF0 hF1 (mul_lt_of_lt_one_right (by exact_mod_cast hn) hθ1)

/-- The dependent maximum law is the i.i.d. maximum law raised to theta. -/
theorem clustered_maxLaw_eq {F : ℝ} (hF : 0 ≤ F) (n : ℕ) (θ : ℝ) :
    F ^ ((n : ℝ) * θ) = (F ^ (n : ℝ)) ^ θ := Real.rpow_mul hF _ _

/-- Gumbel under clustering: G^theta is Gumbel shifted by sigma log theta <= 0. -/
theorem gumbel_clustered {μ σ θ : ℝ} (hσ : σ ≠ 0) (hθ : 0 < θ) (x : ℝ) :
    (gumbelCDF μ σ x) ^ θ = gumbelCDF (μ + σ * Real.log θ) σ x :=
  gumbel_max_stable_rpow μ hσ hθ x

theorem gumbel_clustered_shift_nonpos {σ θ : ℝ} (hσ : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    σ * Real.log θ ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hσ.le (Real.log_nonpos hθ0.le hθ1)

/-- Clustering lowers return levels by exactly sigma log (1 / theta). -/
theorem gumbelReturnLevel_clustered (μ σ θ T : ℝ) :
    gumbelReturnLevel (μ + σ * Real.log θ) σ T = gumbelReturnLevel μ σ T + σ * Real.log θ := by
  unfold gumbelReturnLevel
  ring

theorem gumbelReturnLevel_clustered_le {μ σ θ T : ℝ} (hσ : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    gumbelReturnLevel (μ + σ * Real.log θ) σ T ≤ gumbelReturnLevel μ σ T := by
  rw [gumbelReturnLevel_clustered]
  linarith [gumbel_clustered_shift_nonpos hσ hθ0 hθ1]

/-- GEV under clustering: G^theta is GEV with scale sigma theta^xi. -/
theorem gev_clustered {μ σ ξ θ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (hθ : 0 < θ) {x : ℝ}
    (hB : 0 < 1 + ξ * (x - μ) / σ) :
    (gevCDF μ σ ξ x) ^ θ = gevCDF (μ + (σ / ξ) * (θ ^ ξ - 1)) (σ * θ ^ ξ) ξ x :=
  gev_max_stable_rpow hσ hξ hθ hB

/-! ### The ARMAX(1) process X_t = max (rho X_(t-1), (1 - rho) Z_t) -/

/-- Unit Frechet CDF exp (-1 / x). -/
def frechet1 (x : ℝ) : ℝ := Real.exp (-(1 / x))

/-- ARMAX(1) path driven by innovations Z. -/
def armaxPath (ρ X0 : ℝ) (Z : ℕ → ℝ) : ℕ → ℝ
  | 0 => X0
  | t + 1 => max (ρ * armaxPath ρ X0 Z t) ((1 - ρ) * Z (t + 1))

/-- Pathwise key lemma: all of X_0..X_n are <= x iff X_0 <= x and every scaled innovation is. -/
theorem armaxPath_le_iff {ρ X0 x : ℝ} {Z : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hx : 0 < x)
    (n : ℕ) : (∀ t ≤ n, armaxPath ρ X0 Z t ≤ x) ↔
      X0 ≤ x ∧ ∀ t, 1 ≤ t → t ≤ n → (1 - ρ) * Z t ≤ x := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact ⟨by simpa [armaxPath] using h 0 le_rfl, fun t h1 h2 => absurd (h1.trans h2) (by omega)⟩
    · rintro ⟨h, -⟩ t ht
      have : t = 0 := by omega
      subst this
      simpa [armaxPath] using h
  | succ n ih =>
    constructor
    · intro h
      have hn := ih.mp (fun t ht => h t (by omega))
      refine ⟨hn.1, fun t h1 h2 => ?_⟩
      rcases Nat.lt_or_ge t (n + 1) with hlt | hge
      · exact hn.2 t h1 (by omega)
      · have : t = n + 1 := by omega
        subst this
        have := h (n + 1) le_rfl
        simp only [armaxPath, max_le_iff] at this
        exact this.2
    · rintro ⟨h0, hz⟩ t ht
      have hn := ih.mpr ⟨h0, fun t h1 h2 => hz t h1 (by omega)⟩
      rcases Nat.lt_or_ge t (n + 1) with hlt | hge
      · exact hn t (by omega)
      · have : t = n + 1 := by omega
        subst this
        simp only [armaxPath, max_le_iff]
        have hp := hn n le_rfl
        exact ⟨by nlinarith, hz (n + 1) (by omega) le_rfl⟩

/-- Stationarity of the unit-Frechet ARMAX(1): P(rho X <= x) P((1 - rho) Z <= x) = F(x). -/
theorem armax_stationary {ρ x : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hx : 0 < x) :
    frechet1 (x / ρ) * frechet1 (x / (1 - ρ)) = frechet1 x := by
  have h1 : (1 : ℝ) - ρ ≠ 0 := by
    have : 0 < 1 - ρ := by linarith
    exact this.ne'
  have hρne := hρ0.ne'
  have hxne := hx.ne'
  unfold frechet1
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

/-- Law of max (X_0, ..., X_n): F(x) F_Z(x / (1 - rho))^n, from the pathwise lemma. -/
def armaxMaxCDF (ρ : ℝ) (n : ℕ) (x : ℝ) : ℝ := frechet1 x * frechet1 (x / (1 - ρ)) ^ n

theorem armaxMaxCDF_succ (ρ : ℝ) (n : ℕ) (x : ℝ) :
    armaxMaxCDF ρ (n + 1) x = armaxMaxCDF ρ n x * frechet1 (x / (1 - ρ)) := by
  unfold armaxMaxCDF
  ring

/-- Closed form exp (-(1 + n (1 - rho)) / x). -/
theorem armaxMaxCDF_eq {ρ : ℝ} (hρ1 : ρ < 1) {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    armaxMaxCDF ρ n x = Real.exp (-((1 + n * (1 - ρ)) / x)) := by
  have h1 : (1 : ℝ) - ρ ≠ 0 := by
    have : 0 < 1 - ρ := by linarith
    exact this.ne'
  unfold armaxMaxCDF frechet1
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- Clustering raises the ARMAX maximum law above the i.i.d. law F(x)^(n + 1). -/
theorem armaxMaxCDF_ge_iid {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    frechet1 x ^ (n + 1) ≤ armaxMaxCDF ρ n x := by
  rw [armaxMaxCDF_eq hρ1 hx.ne', frechet1, ← Real.exp_nat_mul, Real.exp_le_exp]
  have : (n : ℝ) * (1 - ρ) ≤ n := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  push_cast
  rw [show ((n : ℝ) + 1) * -(1 / x) = -((n + 1) / x) by ring, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (by linarith) hx.le

/-- Exact extremal index theta = 1 - rho:
log P(M_n <= x) / log F(x)^(n + 1) -> 1 - rho. -/
theorem armax_extremalIndex {ρ : ℝ} (hρ1 : ρ < 1) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => Real.log (armaxMaxCDF ρ n x) / Real.log (frechet1 x ^ (n + 1)))
      atTop (𝓝 (1 - ρ)) := by
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ρ).const_add (1 - ρ)
  rw [mul_zero, add_zero] at h
  refine h.congr (fun n => ?_)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hxne := hx.ne'
  rw [armaxMaxCDF_eq hρ1 hxne, Real.log_exp, Real.log_pow, frechet1, Real.log_exp]
  push_cast
  field_simp
  ring

/-- Normalized ARMAX maximum: P(M_n <= (n + 1) x) -> F(x)^(1 - rho) = F(x)^theta. -/
theorem armax_normalized_limit {ρ : ℝ} (hρ1 : ρ < 1) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => armaxMaxCDF ρ n (((n : ℝ) + 1) * x)) atTop
      (𝓝 (frechet1 x ^ (1 - ρ))) := by
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ρ).const_add (1 - ρ)
  rw [mul_zero, add_zero] at h
  have h2 := (Real.continuous_exp.tendsto _).comp ((h.div_const x).neg)
  have e : frechet1 x ^ (1 - ρ) = Real.exp (-((1 - ρ) / x)) := by
    unfold frechet1
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [e]
  refine h2.congr (fun n => ?_)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hxne := hx.ne'
  rw [Function.comp_apply, armaxMaxCDF_eq hρ1 (by positivity)]
  congr 1
  field_simp
  ring

/-- The i.i.d. unit-Frechet maximum is max-stable: F((n + 1) x)^(n + 1) = F(x). -/
theorem frechet1_max_stable {x : ℝ} (hx : 0 < x) (n : ℕ) :
    frechet1 (((n : ℝ) + 1) * x) ^ (n + 1) = frechet1 x := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hxne := hx.ne'
  unfold frechet1
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- ARMAX extremal index and mean cluster size. -/
theorem armax_cluster {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 < 1 - ρ ∧ 1 - ρ ≤ 1 ∧ meanClusterSize (1 - ρ) = 1 / (1 - ρ) ∧ 1 ≤ meanClusterSize (1 - ρ) :=
  ⟨by linarith, by linarith, rfl, meanClusterSize_ge_one (by linarith) (by linarith)⟩

/-! ## 8. Concrete verified examples -/

/-- Gumbel max-stability at n = 2. -/
theorem example_gumbel_two (x : ℝ) : (gumbelCDF 0 1 x) ^ 2 = gumbelCDF (Real.log 2) 1 x := by
  have h := gumbel_max_stable 0 one_ne_zero (n := 2) (by norm_num) x
  rw [show (0 : ℝ) + 1 * Real.log ((2 : ℕ) : ℝ) = Real.log 2 by push_cast; ring] at h
  exact h

theorem example_gumbel_two_values :
    (gumbelCDF 0 1 0) ^ 2 = Real.exp (-2) ∧ gumbelCDF (Real.log 2) 1 0 = Real.exp (-2) := by
  refine ⟨?_, ?_⟩
  · rw [gumbelCDF_at_loc, sq, ← Real.exp_add]
    norm_num
  · unfold gumbelCDF
    rw [show -(0 - Real.log 2) / 1 = Real.log 2 by ring, Real.exp_log two_pos]

theorem rpow_neg_half_of_sq {a : ℝ} (ha : 0 < a) : (a ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) = a⁻¹ := by
  rw [← Real.rpow_mul ha.le, show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]

theorem rpow_half_of_sq {a : ℝ} (ha : 0 < a) : (a ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = a := by
  rw [← Real.rpow_mul ha.le, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]

/-- GEV at xi = 1/2: F(2) = exp (-1/4). -/
theorem example_gev_half_value : gevCDF 0 1 (1 / 2) 2 = Real.exp (-(1 / 4)) := by
  unfold gevCDF
  rw [show (1 : ℝ) + 1 / 2 * (2 - 0) / 1 = 2 by norm_num, show (-1 : ℝ) / (1 / 2) = -2 by norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_two]
  norm_num

/-- GEV quantile at xi = 1/2: Q(exp (-1/4)) = 2, the return level for 1 - 1 / T = exp (-1/4). -/
theorem example_gev_half_quantile : gevQuantile 0 1 (1 / 2) (Real.exp (-(1 / 4))) = 2 := by
  unfold gevQuantile
  rw [Real.log_exp, neg_neg, show (1 : ℝ) / 4 = (1 / 2) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
    rpow_neg_half_of_sq (by norm_num)]
  norm_num

/-- GEV max-stability at xi = 1/2, t = 4: G^4 = GEV(2, 2, 1/2). -/
theorem example_gev_half_max_stable {x : ℝ} (hB : 0 < 1 + 1 / 2 * (x - 0) / 1) :
    (gevCDF 0 1 (1 / 2) x) ^ (4 : ℝ) = gevCDF 2 2 (1 / 2) x := by
  have h := gev_max_stable_rpow (μ := 0) (σ := 1) (ξ := 1 / 2) (t := 4) one_pos (by norm_num)
    (by norm_num) hB
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num, rpow_half_of_sq (by norm_num)]
  rw [h4, show (0 : ℝ) + 1 / (1 / 2) * (2 - 1) = 2 by norm_num, show (1 : ℝ) * 2 = 2 by norm_num] at h
  exact h

/-- GPD(sigma = 2, xi = 1/3): mean 3, variance 27, mean excess 3 + u / 2. -/
theorem example_gpd_moments :
    gpdMean 2 (1 / 3) = 3 ∧ gpdVar 2 (1 / 3) = 27 ∧ gpdSecondMoment 2 (1 / 3) = 36 ∧
      ∀ u, gpdMEF 2 (1 / 3) u = 3 + u / 2 := by
  refine ⟨by unfold gpdMean; norm_num, by unfold gpdVar; norm_num,
    by unfold gpdSecondMoment; norm_num, fun u => by unfold gpdMEF; ring⟩

theorem example_gpd_integrals :
    (∫ y in Set.Ioi (0 : ℝ), gpdSurv 2 (1 / 3) y) = 3 ∧
      (∫ y in Set.Ioi (0 : ℝ), 2 * y * gpdSurv 2 (1 / 3) y) = 36 := by
  refine ⟨?_, ?_⟩
  · rw [integral_gpdSurv (by norm_num) (by norm_num) (by norm_num)]
    unfold gpdMean; norm_num
  · rw [integral_two_mul_gpdSurv (by norm_num) (by norm_num) (by norm_num)]
    unfold gpdSecondMoment; norm_num

theorem example_gpd_variance :
    (∫ y in Set.Ioi (0 : ℝ), 2 * y * gpdSurv 2 (1 / 3) y)
      - (∫ y in Set.Ioi (0 : ℝ), gpdSurv 2 (1 / 3) y) ^ 2 = 27 := by
  rw [gpd_variance_integral (by norm_num) (by norm_num) (by norm_num)]
  unfold gpdVar; norm_num

theorem example_gpd_value : gpdSurv 2 (1 / 3) 12 = 1 / 27 := by
  unfold gpdSurv
  rw [show (1 : ℝ) + 1 / 3 * 12 / 2 = 3 by norm_num, show (-1 : ℝ) / (1 / 3) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

theorem example_gpd_threshold :
    gpdSurv 2 (1 / 3) (6 + 6) / gpdSurv 2 (1 / 3) 6 = gpdSurv 4 (1 / 3) 6 := by
  have h := gpdSurv_threshold_stable (σ := 2) (ξ := 1 / 3) (u := 6) (y := 6) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (2 : ℝ) + 1 / 3 * 6 = 4 by norm_num] at h
  exact h

theorem example_gpd_mef_integral (u : ℝ) (hu : 0 ≤ u) :
    ∫ y in Set.Ioi (0 : ℝ), gpdSurv 2 (1 / 3) (u + y) / gpdSurv 2 (1 / 3) u = 3 + u / 2 := by
  rw [integral_gpd_excess (by norm_num) (by norm_num) (by norm_num) hu]
  unfold gpdMEF; ring

/-- POT at xi = 1/2, sigma = 1, u = 0, pu = 1, q = 0.99: VaR = 18, ES = 38. -/
theorem example_pot_half : potVaR 0 1 (1 / 2) 1 (99 / 100) = 18 ∧ potES 0 1 (1 / 2) 1 (99 / 100) = 38 := by
  have hv : potVaR 0 1 (1 / 2) 1 (99 / 100) = 18 := by
    unfold potVaR
    rw [show ((1 : ℝ) - 99 / 100) / 1 = (1 / 10) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      rpow_neg_half_of_sq (by norm_num)]
    norm_num
  refine ⟨hv, ?_⟩
  unfold potES
  rw [hv]
  norm_num

/-- The heavy-tail ES / VaR multiplier at xi = 1/2 is 2. -/
theorem example_pot_ratio :
    Tendsto (fun q => potES 0 1 (1 / 2) 1 q / potVaR 0 1 (1 / 2) 1 q) (𝓝[<] 1) (𝓝 2) := by
  have h := tendsto_potES_div_potVaR (u := 0) (σ := 1) (ξ := 1 / 2) (pu := 1) one_pos (by norm_num)
    (by norm_num) one_pos
  rwa [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num] at h

/-- Hill on the sample 8, 4, 2 (k = 2): (3/2) log 2. -/
theorem example_hill : hillEst 2 (fun i => (8 : ℝ) / 2 ^ i) = 3 / 2 * Real.log 2 := by
  unfold hillEst
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (8 : ℝ) / 2 ^ 0 / (8 / 2 ^ 2) = 2 ^ 2 by norm_num,
    show (8 : ℝ) / 2 ^ 1 / (8 / 2 ^ 2) = 2 by norm_num, Real.log_pow]
  push_cast
  ring

theorem example_hill_scale :
    hillEst 2 (fun i => 3 * ((8 : ℝ) / 2 ^ i)) = 3 / 2 * Real.log 2 := by
  rw [hillEst_scale (by norm_num), example_hill]

theorem example_hill_power :
    hillEst 2 (fun i => ((8 : ℝ) / 2 ^ i) ^ (2 : ℝ)) = 3 * Real.log 2 := by
  rw [hillEst_rpow (fun i _ => by positivity), example_hill]
  ring

/-- ARMAX at rho = 1/4: theta = 3/4 and mean cluster size 4/3. -/
theorem example_armax_quarter :
    (1 : ℝ) - 1 / 4 = 3 / 4 ∧ meanClusterSize (1 - 1 / 4) = 4 / 3 := by
  refine ⟨by norm_num, ?_⟩
  unfold meanClusterSize
  norm_num

theorem example_armax_quarter_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => Real.log (armaxMaxCDF (1 / 4) n x) / Real.log (frechet1 x ^ (n + 1)))
      atTop (𝓝 (3 / 4)) := by
  have h := armax_extremalIndex (ρ := 1 / 4) (by norm_num) hx
  rwa [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h

/-- Pareto information example: n = 10, alpha = 2 gives I = 5/2 and Cramer-Rao bound 2/5. -/
theorem example_pareto_info : paretoFisherInfo 10 2 = 5 / 2 ∧ 1 / paretoFisherInfo 10 2 = 2 / 5 := by
  unfold paretoFisherInfo
  norm_num

end

end StatKit.ExtremeValueTheory
