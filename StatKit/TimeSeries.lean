import Mathlib

/-!
# StatKit.TimeSeries: AR(1), MA(1), Yule-Walker, spectral densities, long-run variance

Exact, closed-form second-order theory of the two basic stationary linear time-series models:

* the stationary AR(1) process `X_t = φ X_{t-1} + ε_t` (`|φ| < 1`, innovation variance
  `σ2 > 0`): stationary variance `ar1Var`, autocovariance `ar1Gamma`, autocorrelation `ar1Rho`,
  the exact Yule-Walker equations and parameter recovery, the exact `h`-step mean squared
  prediction error `ar1MSPE` (monotone, converging to `ar1Var`), and the spectral density
  `ar1Spec` (positive, even, `2π`-periodic, peaked at `0` or `π` according to the sign of `φ`);
* the MA(1) process `X_t = ε_t + θ ε_{t-1}`: autocovariance `ma1Gamma`, lag-one autocorrelation
  `ma1Rho1` with the sharp bound `|ρ₁| ≤ 1 / 2` (equality iff `|θ| = 1`), the invertibility
  duality `ρ₁(1 / θ) = ρ₁(θ)`, and the spectral density `ma1Spec`;
* the exact finite-sample variance of the sample mean of any stationary series, as a quadratic
  form `sampleMeanVarQuad` and in Bartlett's triangular-weight form `sampleMeanVarBartlett`,
  proven equal; the AR(1) long-run variance `ar1LongRunVar`, its exact ratio
  `(1 + φ) / (1 - φ)` to the marginal variance, and the effective sample size;
* concrete numerical examples.
-/

namespace StatKit.TimeSeries

open Finset Filter

noncomputable section

/-! ## AR(1) -/

/-- Stationary variance of AR(1): `σ2 / (1 - φ ^ 2)`. -/
def ar1Var (φ σ2 : ℝ) : ℝ := σ2 / (1 - φ ^ 2)

/-- Autocovariance of stationary AR(1) at lag `h`. -/
def ar1Gamma (φ σ2 : ℝ) (h : ℕ) : ℝ := σ2 * φ ^ h / (1 - φ ^ 2)

/-- Autocorrelation of stationary AR(1) at lag `h`. -/
def ar1Rho (φ : ℝ) (h : ℕ) : ℝ := φ ^ h

/-- Mean squared prediction error of the optimal `h`-step linear AR(1) forecast. -/
def ar1MSPE (φ σ2 : ℝ) (h : ℕ) : ℝ := σ2 * (1 - φ ^ (2 * h)) / (1 - φ ^ 2)

/-- Spectral density of AR(1). -/
def ar1Spec (φ σ2 ω : ℝ) : ℝ := σ2 / (2 * Real.pi * (1 - 2 * φ * Real.cos ω + φ ^ 2))

/-- Long-run variance (spectral density at zero times `2π`) of AR(1). -/
def ar1LongRunVar (φ σ2 : ℝ) : ℝ := σ2 / (1 - φ) ^ 2

/-- Effective sample size of `n` AR(1) observations for estimating the mean. -/
def ar1EffSampleSize (φ n : ℝ) : ℝ := n * (1 - φ) / (1 + φ)

theorem sq_lt_one_of_abs_lt_one {φ : ℝ} (hφ : |φ| < 1) : φ ^ 2 < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hφ
  nlinarith

theorem one_sub_sq_pos {φ : ℝ} (hφ : |φ| < 1) : 0 < 1 - φ ^ 2 := by
  linarith [sq_lt_one_of_abs_lt_one hφ]

theorem ar1Var_pos {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) : 0 < ar1Var φ σ2 :=
  div_pos hσ (one_sub_sq_pos hφ)

theorem le_ar1Var {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) : σ2 ≤ ar1Var φ σ2 := by
  have hp := one_sub_sq_pos hφ
  rw [ar1Var, le_div_iff₀ hp]
  nlinarith [mul_nonneg hσ.le (sq_nonneg φ)]

theorem ar1Var_eq_iff {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) : ar1Var φ σ2 = σ2 ↔ φ = 0 := by
  have hp := one_sub_sq_pos hφ
  rw [ar1Var, div_eq_iff hp.ne']
  constructor
  · intro h
    have h0 : σ2 * φ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · linarith
    · exact (pow_eq_zero_iff two_ne_zero).mp h1
  · rintro rfl
    ring

theorem lt_ar1Var {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) (h0 : φ ≠ 0) : σ2 < ar1Var φ σ2 :=
  lt_of_le_of_ne (le_ar1Var hφ hσ) (fun h => h0 ((ar1Var_eq_iff hφ hσ).mp h.symm))

theorem ar1Gamma_zero (φ σ2 : ℝ) : ar1Gamma φ σ2 0 = ar1Var φ σ2 := by
  simp [ar1Gamma, ar1Var]

theorem ar1Gamma_div_zero {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) (h : ℕ) :
    ar1Gamma φ σ2 h / ar1Gamma φ σ2 0 = ar1Rho φ h := by
  have hv : ar1Gamma φ σ2 0 ≠ 0 := by rw [ar1Gamma_zero]; exact (ar1Var_pos hφ hσ).ne'
  rw [div_eq_iff hv]
  simp only [ar1Gamma, ar1Rho, pow_zero]
  ring

theorem ar1Rho_zero (φ : ℝ) : ar1Rho φ 0 = 1 := by simp [ar1Rho]

theorem ar1Rho_one (φ : ℝ) : ar1Rho φ 1 = φ := by simp [ar1Rho]

theorem abs_ar1Rho_le_one {φ : ℝ} (hφ : |φ| < 1) (h : ℕ) : |ar1Rho φ h| ≤ 1 := by
  rw [ar1Rho, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hφ.le

theorem tendsto_ar1Rho {φ : ℝ} (hφ : |φ| < 1) :
    Filter.Tendsto (fun h => ar1Rho φ h) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one hφ

theorem ar1_yule_walker_zero {φ σ2 : ℝ} (hφ : |φ| < 1) :
    ar1Gamma φ σ2 0 = φ * ar1Gamma φ σ2 1 + σ2 := by
  have hp := (one_sub_sq_pos hφ).ne'
  simp only [ar1Gamma, pow_zero, pow_one]
  field_simp
  ring

theorem ar1_yule_walker_succ (φ σ2 : ℝ) (h : ℕ) :
    ar1Gamma φ σ2 (h + 1) = φ * ar1Gamma φ σ2 h := by
  simp only [ar1Gamma, pow_succ]
  ring

theorem ar1_yule_walker_phi {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) :
    ar1Gamma φ σ2 1 / ar1Gamma φ σ2 0 = φ := by
  rw [ar1Gamma_div_zero hφ hσ, ar1Rho_one]

theorem ar1_yule_walker_sigma {φ σ2 : ℝ} (hφ : |φ| < 1) :
    ar1Gamma φ σ2 0 * (1 - (ar1Rho φ 1) ^ 2) = σ2 := by
  have hp := (one_sub_sq_pos hφ).ne'
  simp only [ar1Gamma, ar1Rho, pow_zero, pow_one, mul_one]
  field_simp

theorem ar1MSPE_eq (φ σ2 : ℝ) (h : ℕ) : ar1MSPE φ σ2 h = ar1Var φ σ2 * (1 - φ ^ (2 * h)) := by
  simp only [ar1MSPE, ar1Var]
  ring

theorem ar1MSPE_zero (φ σ2 : ℝ) : ar1MSPE φ σ2 0 = 0 := by simp [ar1MSPE]

theorem ar1MSPE_one {φ σ2 : ℝ} (hφ : |φ| < 1) : ar1MSPE φ σ2 1 = σ2 := by
  have hp := (one_sub_sq_pos hφ).ne'
  rw [ar1MSPE, mul_one, mul_div_assoc, div_self hp, mul_one]

theorem sq_pow_le_one {φ : ℝ} (hφ : |φ| < 1) (h : ℕ) : (φ ^ 2) ^ h ≤ 1 :=
  pow_le_one₀ (sq_nonneg φ) (sq_lt_one_of_abs_lt_one hφ).le

theorem ar1MSPE_nonneg {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) (h : ℕ) : 0 ≤ ar1MSPE φ σ2 h := by
  rw [ar1MSPE_eq, pow_mul]
  exact mul_nonneg (ar1Var_pos hφ hσ).le (by linarith [sq_pow_le_one hφ h])

theorem ar1MSPE_le_ar1Var {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) (h : ℕ) :
    ar1MSPE φ σ2 h ≤ ar1Var φ σ2 := by
  rw [ar1MSPE_eq, pow_mul]
  have hv := ar1Var_pos hφ hσ
  have h0 : 0 ≤ (φ ^ 2) ^ h := pow_nonneg (sq_nonneg φ) h
  nlinarith

theorem ar1MSPE_monotone {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) : Monotone (ar1MSPE φ σ2) := by
  apply monotone_nat_of_le_succ
  intro h
  rw [ar1MSPE_eq, ar1MSPE_eq, pow_mul, pow_mul, pow_succ (φ ^ 2) h]
  have hv := ar1Var_pos hφ hσ
  have hle : (φ ^ 2) ^ h * φ ^ 2 ≤ (φ ^ 2) ^ h :=
    mul_le_of_le_one_right (pow_nonneg (sq_nonneg φ) h) (sq_lt_one_of_abs_lt_one hφ).le
  nlinarith

theorem ar1MSPE_strictMono {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) (h0 : φ ≠ 0) :
    StrictMono (ar1MSPE φ σ2) := by
  apply strictMono_nat_of_lt_succ
  intro h
  rw [ar1MSPE_eq, ar1MSPE_eq, pow_mul, pow_mul, pow_succ (φ ^ 2) h]
  have hv := ar1Var_pos hφ hσ
  have hsq : 0 < φ ^ 2 := by positivity
  have hlt : (φ ^ 2) ^ h * φ ^ 2 < (φ ^ 2) ^ h :=
    mul_lt_of_lt_one_right (pow_pos hsq h) (sq_lt_one_of_abs_lt_one hφ)
  nlinarith

theorem tendsto_ar1MSPE {φ σ2 : ℝ} (hφ : |φ| < 1) :
    Filter.Tendsto (ar1MSPE φ σ2) Filter.atTop (nhds (ar1Var φ σ2)) := by
  have hfun : ar1MSPE φ σ2 = fun h => ar1Var φ σ2 * (1 - (φ ^ 2) ^ h) := by
    funext h
    rw [ar1MSPE_eq, pow_mul]
  rw [hfun]
  have habs : |φ ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg φ)]
    exact sq_lt_one_of_abs_lt_one hφ
  have h0 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have h2 := (h1.sub h0).const_mul (ar1Var φ σ2)
  simpa using h2

theorem ar1_spec_denom_ge (φ ω : ℝ) : (1 - |φ|) ^ 2 ≤ 1 - 2 * φ * Real.cos ω + φ ^ 2 := by
  have h1 : φ * Real.cos ω ≤ |φ| := by
    calc φ * Real.cos ω ≤ |φ * Real.cos ω| := le_abs_self _
      _ = |φ| * |Real.cos ω| := abs_mul _ _
      _ ≤ |φ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ω) (abs_nonneg _)
      _ = |φ| := mul_one _
  have h2 : |φ| ^ 2 = φ ^ 2 := sq_abs φ
  nlinarith

theorem ar1_spec_denom_pos {φ : ℝ} (hφ : |φ| < 1) (ω : ℝ) :
    0 < 1 - 2 * φ * Real.cos ω + φ ^ 2 :=
  lt_of_lt_of_le (pow_pos (by linarith) 2) (ar1_spec_denom_ge φ ω)

theorem ar1Spec_pos {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) (ω : ℝ) : 0 < ar1Spec φ σ2 ω :=
  div_pos hσ (mul_pos (mul_pos two_pos Real.pi_pos) (ar1_spec_denom_pos hφ ω))

theorem ar1Spec_neg (φ σ2 ω : ℝ) : ar1Spec φ σ2 (-ω) = ar1Spec φ σ2 ω := by
  simp [ar1Spec, Real.cos_neg]

theorem ar1Spec_add_two_pi (φ σ2 ω : ℝ) : ar1Spec φ σ2 (ω + 2 * Real.pi) = ar1Spec φ σ2 ω := by
  simp [ar1Spec, Real.cos_add_two_pi]

theorem ar1Spec_periodic (φ σ2 : ℝ) : Function.Periodic (ar1Spec φ σ2) (2 * Real.pi) :=
  fun ω => ar1Spec_add_two_pi φ σ2 ω

theorem ar1Spec_white (σ2 ω : ℝ) : ar1Spec 0 σ2 ω = σ2 / (2 * Real.pi) := by
  simp [ar1Spec]

theorem ar1Spec_zero_eq (φ σ2 : ℝ) :
    ar1Spec φ σ2 0 = σ2 / (2 * Real.pi * (1 - φ) ^ 2) := by
  simp only [ar1Spec, Real.cos_zero]
  ring_nf

theorem ar1Spec_le_zero {φ σ2 : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hσ : 0 ≤ σ2) (ω : ℝ) :
    ar1Spec φ σ2 ω ≤ ar1Spec φ σ2 0 := by
  unfold ar1Spec
  rw [Real.cos_zero]
  have hD0 : 0 < 1 - 2 * φ * 1 + φ ^ 2 := by nlinarith
  apply div_le_div_of_nonneg_left hσ (mul_pos (mul_pos two_pos Real.pi_pos) hD0)
  apply mul_le_mul_of_nonneg_left _ (mul_pos two_pos Real.pi_pos).le
  nlinarith [mul_nonneg hφ0 (sub_nonneg.mpr (Real.cos_le_one ω))]

theorem ar1Spec_le_pi {φ σ2 : ℝ} (hφ0 : -1 < φ) (hφ1 : φ ≤ 0) (hσ : 0 ≤ σ2) (ω : ℝ) :
    ar1Spec φ σ2 ω ≤ ar1Spec φ σ2 Real.pi := by
  unfold ar1Spec
  rw [Real.cos_pi]
  have hDπ : 0 < 1 - 2 * φ * (-1) + φ ^ 2 := by nlinarith
  apply div_le_div_of_nonneg_left hσ (mul_pos (mul_pos two_pos Real.pi_pos) hDπ)
  apply mul_le_mul_of_nonneg_left _ (mul_pos two_pos Real.pi_pos).le
  nlinarith [mul_nonneg (neg_nonneg.mpr hφ1)
    (by linarith [Real.neg_one_le_cos ω] : (0 : ℝ) ≤ Real.cos ω + 1)]

/-! ## MA(1) -/

/-- Autocovariance of MA(1) at lag `h`. -/
def ma1Gamma (θ σ2 : ℝ) (h : ℕ) : ℝ :=
  if h = 0 then (1 + θ ^ 2) * σ2 else if h = 1 then θ * σ2 else 0

/-- Lag-one autocorrelation of MA(1). -/
def ma1Rho1 (θ : ℝ) : ℝ := θ / (1 + θ ^ 2)

/-- Spectral density of MA(1). -/
def ma1Spec (θ σ2 ω : ℝ) : ℝ := σ2 * (1 + 2 * θ * Real.cos ω + θ ^ 2) / (2 * Real.pi)

theorem ma1Gamma_zero (θ σ2 : ℝ) : ma1Gamma θ σ2 0 = (1 + θ ^ 2) * σ2 := by simp [ma1Gamma]

theorem ma1Gamma_one (θ σ2 : ℝ) : ma1Gamma θ σ2 1 = θ * σ2 := by simp [ma1Gamma]

theorem ma1Gamma_of_two_le (θ σ2 : ℝ) {h : ℕ} (hh : 2 ≤ h) : ma1Gamma θ σ2 h = 0 := by
  have h0 : h ≠ 0 := by omega
  have h1 : h ≠ 1 := by omega
  simp [ma1Gamma, h0, h1]

theorem ma1Gamma_zero_pos (θ : ℝ) {σ2 : ℝ} (hσ : 0 < σ2) : 0 < ma1Gamma θ σ2 0 := by
  rw [ma1Gamma_zero]; positivity

theorem ma1Gamma_div_zero (θ : ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    ma1Gamma θ σ2 1 / ma1Gamma θ σ2 0 = ma1Rho1 θ := by
  rw [ma1Gamma_one, ma1Gamma_zero, ma1Rho1, mul_div_mul_right _ _ hσ.ne']

theorem abs_ma1Rho1_le_half (θ : ℝ) : |ma1Rho1 θ| ≤ 1 / 2 := by
  have hp : 0 < 1 + θ ^ 2 := by positivity
  rw [ma1Rho1, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  nlinarith [sq_nonneg (|θ| - 1), sq_abs θ]

theorem abs_ma1Rho1_eq_half_iff (θ : ℝ) : |ma1Rho1 θ| = 1 / 2 ↔ |θ| = 1 := by
  have hp : 0 < 1 + θ ^ 2 := by positivity
  have hs : |θ| ^ 2 = θ ^ 2 := sq_abs θ
  rw [ma1Rho1, abs_div, abs_of_pos hp, div_eq_iff hp.ne']
  constructor
  · intro h
    have h2 : (|θ| - 1) ^ 2 = 0 := by nlinarith
    have h3 := (pow_eq_zero_iff two_ne_zero).mp h2
    linarith
  · intro h
    rw [h] at hs ⊢
    nlinarith

theorem abs_ma1Rho1_lt_half {θ : ℝ} (hθ : |θ| ≠ 1) : |ma1Rho1 θ| < 1 / 2 :=
  lt_of_le_of_ne (abs_ma1Rho1_le_half θ) (fun h => hθ ((abs_ma1Rho1_eq_half_iff θ).mp h))

theorem ma1Rho1_inv {θ : ℝ} (hθ : θ ≠ 0) : ma1Rho1 (1 / θ) = ma1Rho1 θ := by
  have h1 : 1 + θ ^ 2 ≠ 0 := by positivity
  have h2 : 1 + (1 / θ) ^ 2 ≠ 0 := by positivity
  unfold ma1Rho1
  rw [div_eq_div_iff h2 h1]
  field_simp
  ring

theorem ma1_spec_inner_ge (θ ω : ℝ) : (1 - |θ|) ^ 2 ≤ 1 + 2 * θ * Real.cos ω + θ ^ 2 := by
  have h := ar1_spec_denom_ge (-θ) ω
  rw [abs_neg] at h
  nlinarith

theorem ma1_spec_inner_nonneg (θ ω : ℝ) : 0 ≤ 1 + 2 * θ * Real.cos ω + θ ^ 2 :=
  le_trans (sq_nonneg _) (ma1_spec_inner_ge θ ω)

theorem ma1Spec_nonneg (θ : ℝ) {σ2 : ℝ} (hσ : 0 ≤ σ2) (ω : ℝ) : 0 ≤ ma1Spec θ σ2 ω :=
  div_nonneg (mul_nonneg hσ (ma1_spec_inner_nonneg θ ω)) (by positivity)

theorem ma1Spec_pos {θ σ2 : ℝ} (hθ : |θ| ≠ 1) (hσ : 0 < σ2) (ω : ℝ) : 0 < ma1Spec θ σ2 ω := by
  have h1 : 0 < (1 - |θ|) ^ 2 := by
    have : 1 - |θ| ≠ 0 := fun h => hθ (by linarith)
    positivity
  exact div_pos (mul_pos hσ (lt_of_lt_of_le h1 (ma1_spec_inner_ge θ ω))) (by positivity)

theorem ma1Spec_neg (θ σ2 ω : ℝ) : ma1Spec θ σ2 (-ω) = ma1Spec θ σ2 ω := by
  simp [ma1Spec, Real.cos_neg]

theorem ma1Spec_add_two_pi (θ σ2 ω : ℝ) : ma1Spec θ σ2 (ω + 2 * Real.pi) = ma1Spec θ σ2 ω := by
  simp [ma1Spec, Real.cos_add_two_pi]

theorem ma1Spec_periodic (θ σ2 : ℝ) : Function.Periodic (ma1Spec θ σ2) (2 * Real.pi) :=
  fun ω => ma1Spec_add_two_pi θ σ2 ω

theorem ma1Spec_le_zero {θ σ2 : ℝ} (hθ : 0 ≤ θ) (hσ : 0 ≤ σ2) (ω : ℝ) :
    ma1Spec θ σ2 ω ≤ ma1Spec θ σ2 0 := by
  unfold ma1Spec
  rw [Real.cos_zero]
  have hD : 1 + 2 * θ * Real.cos ω + θ ^ 2 ≤ 1 + 2 * θ * 1 + θ ^ 2 := by
    nlinarith [mul_nonneg hθ (sub_nonneg.mpr (Real.cos_le_one ω))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD hσ) (by positivity)

theorem ma1Spec_le_pi {θ σ2 : ℝ} (hθ : θ ≤ 0) (hσ : 0 ≤ σ2) (ω : ℝ) :
    ma1Spec θ σ2 ω ≤ ma1Spec θ σ2 Real.pi := by
  unfold ma1Spec
  rw [Real.cos_pi]
  have hD : 1 + 2 * θ * Real.cos ω + θ ^ 2 ≤ 1 + 2 * θ * (-1) + θ ^ 2 := by
    nlinarith [mul_nonneg (neg_nonneg.mpr hθ)
      (by linarith [Real.neg_one_le_cos ω] : (0 : ℝ) ≤ Real.cos ω + 1)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD hσ) (by positivity)

/-! ## Variance of the sample mean -/

/-- Exact variance of the sample mean of `n` observations of a stationary series with
autocovariance `γ`, as the quadratic form `n⁻² ∑ᵢ ∑ⱼ γ |i - j|`. -/
def sampleMeanVarQuad (γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, γ (Nat.dist i j)) / ((n : ℝ) ^ 2)

/-- Bartlett's triangular-weight form of the variance of the sample mean. -/
def sampleMeanVarBartlett (γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (γ 0 + 2 * ∑ h ∈ Finset.Ico 1 n, (1 - (h : ℝ) / (n : ℝ)) * γ h) / (n : ℝ)

theorem sum_dist_last (γ : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, γ (Nat.dist i n) = ∑ h ∈ range n, γ (h + 1) := by
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  congr 1
  unfold Nat.dist
  omega

theorem sum_sum_dist_range (γ : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, γ (Nat.dist i j) =
      2 * ∑ h ∈ range n, ((n : ℝ) - h) * γ h - n * γ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hG : ∑ h ∈ range (n + 1), (((n + 1 : ℕ) : ℝ) - h) * γ h =
        ∑ h ∈ range n, ((n : ℝ) - h) * γ h + ∑ h ∈ range (n + 1), γ h := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun h => γ h)]
      have hs : ∑ h ∈ range n, (((n + 1 : ℕ) : ℝ) - h) * γ h =
          ∑ h ∈ range n, ((n : ℝ) - h) * γ h + ∑ h ∈ range n, γ h := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro h _
        push_cast
        ring
      rw [hs]
      push_cast
      ring
    have hrow : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), γ (Nat.dist i j) =
        ∑ i ∈ range n, ∑ j ∈ range n, γ (Nat.dist i j) +
          2 * ∑ i ∈ range n, γ (Nat.dist i n) + γ 0 := by
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib, Nat.dist_self]
      have hc : ∑ j ∈ range n, γ (Nat.dist n j) = ∑ i ∈ range n, γ (Nat.dist i n) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.dist_comm]
      rw [hc]
      ring
    rw [hrow, ih, hG, sum_dist_last, Finset.sum_range_succ' γ]
    push_cast
    ring

theorem sum_fin_dist_eq_range (γ : ℕ → ℝ) (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, γ (Nat.dist i j) =
      ∑ i ∈ range n, ∑ j ∈ range n, γ (Nat.dist i j) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Fin.sum_univ_eq_sum_range]

theorem sampleMeanVarQuad_eq_bartlett (γ : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    sampleMeanVarQuad γ n = sampleMeanVarBartlett γ n := by
  unfold sampleMeanVarQuad sampleMeanVarBartlett
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h2 : ∑ h ∈ range n, ((n : ℝ) - h) * γ h =
      n * γ 0 + ∑ h ∈ Ico 1 n, ((n : ℝ) - h) * γ h := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
    simp
  have h3 : ∑ h ∈ Ico 1 n, (1 - (h : ℝ) / n) * γ h =
      (∑ h ∈ Ico 1 n, ((n : ℝ) - h) * γ h) / n := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro h _
    field_simp
  rw [sum_fin_dist_eq_range, sum_sum_dist_range, h2, h3]
  field_simp
  ring

theorem sampleMeanVarBartlett_white (γ : ℕ → ℝ) (n : ℕ) (hw : ∀ h, 1 ≤ h → γ h = 0) :
    sampleMeanVarBartlett γ n = γ 0 / n := by
  unfold sampleMeanVarBartlett
  rw [Finset.sum_eq_zero (fun h hh => by rw [hw h (Finset.mem_Ico.mp hh).1, mul_zero])]
  simp

theorem sampleMeanVarQuad_white (γ : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (hw : ∀ h, 1 ≤ h → γ h = 0) :
    sampleMeanVarQuad γ n = γ 0 / n := by
  rw [sampleMeanVarQuad_eq_bartlett γ hn, sampleMeanVarBartlett_white γ n hw]

/-! ## AR(1) long-run variance and effective sample size -/

theorem ar1LongRunVar_pos {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) : 0 < ar1LongRunVar φ σ2 := by
  have : φ < 1 := (abs_lt.mp hφ).2
  have h1 : 0 < (1 - φ) ^ 2 := pow_pos (by linarith) 2
  exact div_pos hσ h1

theorem ar1LongRunVar_eq_spec (φ σ2 : ℝ) :
    ar1LongRunVar φ σ2 = 2 * Real.pi * ar1Spec φ σ2 0 := by
  rw [ar1Spec_zero_eq, ar1LongRunVar]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [mul_div_assoc', mul_div_mul_left σ2 _ hpi]

theorem ar1LongRunVar_div_var {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) :
    ar1LongRunVar φ σ2 / ar1Var φ σ2 = (1 + φ) / (1 - φ) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hφ
  have ha : 1 - φ ≠ 0 := by linarith
  have hb : 1 + φ ≠ 0 := by linarith
  have hc : 1 - φ ^ 2 ≠ 0 := (one_sub_sq_pos hφ).ne'
  unfold ar1LongRunVar ar1Var
  rw [div_div_div_cancel_left' _ _ hσ.ne', div_eq_div_iff (pow_ne_zero 2 ha) ha]
  ring

theorem ar1Var_lt_longRunVar {φ σ2 : ℝ} (h0 : 0 < φ) (h1 : φ < 1) (hσ : 0 < σ2) :
    ar1Var φ σ2 < ar1LongRunVar φ σ2 := by
  unfold ar1Var ar1LongRunVar
  apply div_lt_div_of_pos_left hσ (pow_pos (by linarith) 2)
  nlinarith

theorem ar1LongRunVar_lt_var {φ σ2 : ℝ} (h0 : -1 < φ) (h1 : φ < 0) (hσ : 0 < σ2) :
    ar1LongRunVar φ σ2 < ar1Var φ σ2 := by
  unfold ar1Var ar1LongRunVar
  apply div_lt_div_of_pos_left hσ (by nlinarith)
  nlinarith

theorem ar1EffSampleSize_eq {φ σ2 : ℝ} (hφ : |φ| < 1) (hσ : 0 < σ2) (n : ℝ) :
    ar1EffSampleSize φ n = n * ar1Var φ σ2 / ar1LongRunVar φ σ2 := by
  have hr := ar1LongRunVar_div_var hφ hσ
  have hr' : ar1Var φ σ2 / ar1LongRunVar φ σ2 = (1 - φ) / (1 + φ) := by
    rw [← inv_div, hr, inv_div]
  rw [ar1EffSampleSize, mul_div_assoc, mul_div_assoc, hr']

theorem ar1EffSampleSize_lt {φ n : ℝ} (h0 : 0 < φ) (h1 : φ < 1) (hn : 0 < n) :
    ar1EffSampleSize φ n < n := by
  unfold ar1EffSampleSize
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

theorem lt_ar1EffSampleSize {φ n : ℝ} (h0 : -1 < φ) (h1 : φ < 0) (hn : 0 < n) :
    n < ar1EffSampleSize φ n := by
  unfold ar1EffSampleSize
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-! ## Concrete examples -/

theorem ex_ar1Var : ar1Var (1 / 2) 3 = 4 := by norm_num [ar1Var]

theorem ex_ar1Gamma_one : ar1Gamma (1 / 2) 3 1 = 2 := by norm_num [ar1Gamma]

theorem ex_ar1Gamma_two : ar1Gamma (1 / 2) 3 2 = 1 := by norm_num [ar1Gamma]

theorem ex_ar1MSPE_two : ar1MSPE (1 / 2) 3 2 = 15 / 4 := by norm_num [ar1MSPE]

theorem ex_ar1LongRunVar : ar1LongRunVar (1 / 2) 3 = 12 := by norm_num [ar1LongRunVar]

theorem ex_ar1LongRunVar_div_var : ar1LongRunVar (1 / 2) 3 / ar1Var (1 / 2) 3 = 3 := by
  rw [ex_ar1LongRunVar, ex_ar1Var]; norm_num

theorem ex_ar1EffSampleSize : ar1EffSampleSize (1 / 2) 30 = 10 := by
  norm_num [ar1EffSampleSize]

theorem ex_ar1Spec_zero : ar1Spec (1 / 2) 3 0 = 6 / Real.pi := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [ar1Spec, Real.cos_zero]
  field_simp
  ring

theorem ex_ar1Spec_pi : ar1Spec (1 / 2) 3 Real.pi = 2 / (3 * Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [ar1Spec, Real.cos_pi]
  field_simp
  ring

theorem ex_ma1Rho1_half : ma1Rho1 (1 / 2) = 2 / 5 := by norm_num [ma1Rho1]

theorem ex_ma1Rho1_two : ma1Rho1 2 = 2 / 5 := by norm_num [ma1Rho1]

theorem ex_ma1Rho1_half_eq_two : ma1Rho1 (1 / 2) = ma1Rho1 2 := by
  rw [ex_ma1Rho1_half, ex_ma1Rho1_two]

end

end StatKit.TimeSeries
