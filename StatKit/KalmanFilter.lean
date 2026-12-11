import Mathlib
import StatKit.NormalNormal

/-!
# StatKit.KalmanFilter: 1D Kalman filter, MMSE optimality and the steady-state Riccati equation

Scalar state-space model `x' = a x + w`, `w ~ (0, q)`; observation `y = h x + v`, `v ~ (0, r)`.

* Definitions: `kfPredict a q m p = (a m, a² p + q)`, `kfGain h r p = p h / (h² p + r)`,
  `kfUpdateMean h r m p y = m + K (y - h m)`, `kfUpdateVar h r p = (1 - K h) p`.
* Algebra / numerical stability: `kfUpdateVar_eq` (closed form `p r / (h² p + r)`),
  `kfUpdateVar_joseph` (Joseph form), `kfUpdateVar_nonneg`, `kfUpdateVar_pos`, `kfUpdateVar_le`,
  `kfUpdateVar_lt_iff` (`< p` iff `h ≠ 0`), `kfUpdateVar_precision` (`1/p' = 1/p + h²/r`),
  `kfUpdateMean_info` (`m'/p' = m/p + h y / r`).
* MMSE: `linearUpdateMSE h r p G = (1 - G h)² p + G² r`; `linearUpdateMSE_eq` (exact excess
  `= p' + (G - K)² (h² p + r)`), `kfUpdateVar_le_mse`, `linearUpdateMSE_eq_iff` (equality iff
  `G = K`: the Kalman gain is the UNIQUE MMSE linear gain).
* Bayesian bridge (`h = 1`): `kfUpdateVar_eq_postVar`, `kfUpdateMean_eq_postMean`,
  `kf_posterior_eq`: the Kalman update is exactly the `StatKit.NormalNormal` posterior
  `gaussianReal`, for one observation.
* Steady state (random walk `a = h = 1`): `riccatiFixedPoint q r = (q + √(q² + 4qr))/2`
  (prior / predicted variance) and `riccatiPostFixedPoint q r = (-q + √(q² + 4qr))/2`
  (posterior variance), `riccatiFixedPoint_eq_post_add` (`prior = post + q`), positivity,
  fixed-point equations `riccatiMap_fixed`, `riccatiPost_fixed`, and uniqueness among positive
  reals `riccatiMap_fixed_unique`, `riccatiPost_fixed_unique`; steady-state gain
  `steadyGain_mul_r` (`K* r = post`).
* Examples: `p = r = 4, y = 6` gives `K = 1/2, m' = 3, p' = 2`; `q = 3, r = 4` gives
  `(∓3 + √57)/2`; `q = 2, r = 4` gives the rational fixed points `post = 2`, `prior = 4`,
  `K* = 1/2`.

Not covered: convergence of the Riccati iteration to the fixed point, vector/matrix filters,
non-Gaussian noise (the MMSE statements are second-moment algebra for linear gains).
-/

open Real
open scoped NNReal

namespace StatKit.KalmanFilter

noncomputable section

/-! ## 1. Predict and update -/

/-- Prediction step: `(a m, a² p + q)`. -/
def kfPredict (a q m p : ℝ) : ℝ × ℝ := (a * m, a ^ 2 * p + q)

/-- Kalman gain `p h / (h² p + r)`. -/
def kfGain (h r p : ℝ) : ℝ := p * h / (h ^ 2 * p + r)

/-- Updated mean `m + K (y - h m)`. -/
def kfUpdateMean (h r m p y : ℝ) : ℝ := m + kfGain h r p * (y - h * m)

/-- Updated variance `(1 - K h) p`. -/
def kfUpdateVar (h r p : ℝ) : ℝ := (1 - kfGain h r p * h) * p

theorem kfPredict_fst (a q m p : ℝ) : (kfPredict a q m p).1 = a * m := rfl

theorem kfPredict_snd (a q m p : ℝ) : (kfPredict a q m p).2 = a ^ 2 * p + q := rfl

theorem kfPredict_snd_nonneg {a q p : ℝ} (m : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ (kfPredict a q m p).2 := by
  rw [kfPredict_snd]; positivity

/-! ## 2. Algebraic and numerical-stability identities -/

/-- Closed form `p' = p r / (h² p + r)`. -/
theorem kfUpdateVar_eq {h r p : ℝ} (hS : h ^ 2 * p + r ≠ 0) :
    kfUpdateVar h r p = p * r / (h ^ 2 * p + r) := by
  simp only [kfUpdateVar, kfGain]
  generalize hSd : h ^ 2 * p + r = S at *
  field_simp
  subst hSd
  ring

/-- **Joseph form** `p' = (1 - K h)² p + K² r`. -/
theorem kfUpdateVar_joseph {h r p : ℝ} (hS : h ^ 2 * p + r ≠ 0) :
    kfUpdateVar h r p = (1 - kfGain h r p * h) ^ 2 * p + kfGain h r p ^ 2 * r := by
  simp only [kfUpdateVar, kfGain]
  generalize hSd : h ^ 2 * p + r = S at *
  field_simp
  subst hSd
  ring

theorem joseph_nonneg {h r p : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    0 ≤ (1 - kfGain h r p * h) ^ 2 * p + kfGain h r p ^ 2 * r := by
  positivity

/-- The updated variance is nonnegative for `p, r ≥ 0` (no further hypotheses). -/
theorem kfUpdateVar_nonneg {h r p : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) : 0 ≤ kfUpdateVar h r p := by
  by_cases hS : h ^ 2 * p + r = 0
  · simp [kfUpdateVar, kfGain, hS, hp]
  · rw [kfUpdateVar_joseph hS]; exact joseph_nonneg hp hr

theorem kfUpdateVar_pos {h r p : ℝ} (hp : 0 < p) (hr : 0 < r) : 0 < kfUpdateVar h r p := by
  rw [kfUpdateVar_eq (by positivity)]; positivity

theorem kfUpdateVar_le {h r p : ℝ} (hp : 0 < p) (hr : 0 < r) : kfUpdateVar h r p ≤ p := by
  rw [kfUpdateVar_eq (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg h, mul_nonneg (sq_nonneg h) hp.le]

/-- **Strict variance reduction** iff the observation is informative (`h ≠ 0`). -/
theorem kfUpdateVar_lt_iff {h r p : ℝ} (hp : 0 < p) (hr : 0 < r) :
    kfUpdateVar h r p < p ↔ h ≠ 0 := by
  rw [kfUpdateVar_eq (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · rintro hlt rfl; simp at hlt
  · intro hh
    have : 0 < h ^ 2 := by positivity
    nlinarith [mul_pos this hp]

theorem kfUpdateVar_eq_self_of_h_zero (r p : ℝ) : kfUpdateVar 0 r p = p := by
  simp [kfUpdateVar]

/-- **Information form**: precisions add, `1/p' = 1/p + h²/r`. -/
theorem kfUpdateVar_precision {h r p : ℝ} (hp : 0 < p) (hr : 0 < r) :
    1 / kfUpdateVar h r p = 1 / p + h ^ 2 / r := by
  have hS : 0 < h ^ 2 * p + r := by positivity
  rw [kfUpdateVar_eq hS.ne']
  field_simp
  ring

/-- **Information form of the mean**: `m'/p' = m/p + h y / r`. -/
theorem kfUpdateMean_info {h r p : ℝ} (hp : 0 < p) (hr : 0 < r) (m y : ℝ) :
    kfUpdateMean h r m p y / kfUpdateVar h r p = m / p + h * y / r := by
  have hS : 0 < h ^ 2 * p + r := by positivity
  rw [kfUpdateVar_eq hS.ne']
  unfold kfUpdateMean kfGain
  field_simp
  ring

/-! ## 3. Unique MMSE optimality of the Kalman gain -/

/-- Posterior MSE of the linear update `m + G (y - h m)` when the prior error has variance `p`
and the observation noise variance `r` (uncorrelated). -/
def linearUpdateMSE (h r p G : ℝ) : ℝ := (1 - G * h) ^ 2 * p + G ^ 2 * r

theorem linearUpdateMSE_kfGain {h r p : ℝ} (hS : h ^ 2 * p + r ≠ 0) :
    linearUpdateMSE h r p (kfGain h r p) = kfUpdateVar h r p :=
  (kfUpdateVar_joseph hS).symm

/-- **Exact excess-MSE identity.** -/
theorem linearUpdateMSE_eq {h r p : ℝ} (hS : h ^ 2 * p + r ≠ 0) (G : ℝ) :
    linearUpdateMSE h r p G = kfUpdateVar h r p + (G - kfGain h r p) ^ 2 * (h ^ 2 * p + r) := by
  rw [kfUpdateVar_eq hS]
  simp only [linearUpdateMSE, kfGain]
  generalize hSd : h ^ 2 * p + r = S at *
  field_simp
  subst hSd
  ring

/-- The Kalman gain minimises the MSE over all linear gains. -/
theorem kfUpdateVar_le_mse {h r p : ℝ} (hS : 0 < h ^ 2 * p + r) (G : ℝ) :
    kfUpdateVar h r p ≤ linearUpdateMSE h r p G := by
  rw [linearUpdateMSE_eq hS.ne']
  have := mul_nonneg (sq_nonneg (G - kfGain h r p)) hS.le
  linarith

/-- **Uniqueness**: MSE equals the Kalman variance iff `G` is the Kalman gain. -/
theorem linearUpdateMSE_eq_iff {h r p : ℝ} (hS : 0 < h ^ 2 * p + r) (G : ℝ) :
    linearUpdateMSE h r p G = kfUpdateVar h r p ↔ G = kfGain h r p := by
  rw [linearUpdateMSE_eq hS.ne']
  constructor
  · intro h0
    have h1 : (G - kfGain h r p) ^ 2 * (h ^ 2 * p + r) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
    · exact absurd h2 hS.ne'
  · rintro rfl; simp

/-- Any other gain is strictly worse. -/
theorem kfUpdateVar_lt_mse {h r p : ℝ} (hS : 0 < h ^ 2 * p + r) {G : ℝ}
    (hG : G ≠ kfGain h r p) : kfUpdateVar h r p < linearUpdateMSE h r p G :=
  lt_of_le_of_ne (kfUpdateVar_le_mse hS G) fun h0 =>
    hG ((linearUpdateMSE_eq_iff hS G).1 h0.symm)

/-! ## 4. Exact Bayesian conjugacy bridge (`h = 1`) -/

theorem kfUpdateVar_eq_postVar {p r : ℝ≥0} (hp : p ≠ 0) (hr : r ≠ 0) :
    kfUpdateVar 1 r p = (NormalNormal.postVar p r 1 : ℝ) := by
  have hp' : (0 : ℝ) < p := by positivity
  have hr' : (0 : ℝ) < r := by positivity
  rw [NormalNormal.coe_postVar, kfUpdateVar_eq (by positivity)]
  field_simp
  ring

theorem kfUpdateMean_eq_postMean {p r : ℝ≥0} (hp : p ≠ 0) (hr : r ≠ 0) (m y : ℝ) :
    kfUpdateMean 1 r m p y = NormalNormal.postMean m p r [y] := by
  have hp' : (0 : ℝ) < p := by positivity
  have hr' : (0 : ℝ) < r := by positivity
  rw [NormalNormal.postMean, NormalNormal.coe_postVar]
  simp only [List.length_singleton, List.sum_singleton, Nat.cast_one]
  unfold kfUpdateMean kfGain
  field_simp
  ring

theorem postVar_one_eq_toNNReal {p r : ℝ≥0} (hp : p ≠ 0) (hr : r ≠ 0) :
    NormalNormal.postVar p r 1 = (kfUpdateVar 1 r p).toNNReal := by
  ext
  rw [Real.coe_toNNReal _ (kfUpdateVar_nonneg (h := 1) p.coe_nonneg r.coe_nonneg),
    kfUpdateVar_eq_postVar hp hr]

/-- **The Kalman update IS the Bayes posterior**: prior `N(m, p)`, one observation `y = x + v`,
`v ~ N(0, r)`: the exact posterior measure is `N(m', p')` with the Kalman mean and variance. -/
theorem kf_posterior_eq {p r : ℝ≥0} (hp : p ≠ 0) (hr : r ≠ 0) (m y : ℝ) :
    NormalNormal.posterior m p r [y] =
      ProbabilityTheory.gaussianReal (kfUpdateMean 1 r m p y) (kfUpdateVar 1 r p).toNNReal := by
  rw [NormalNormal.posterior_eq_gaussianReal hp hr, kfUpdateMean_eq_postMean hp hr,
    List.length_singleton, postVar_one_eq_toNNReal hp hr]

theorem kf_posterior_mean {p r : ℝ≥0} (hp : p ≠ 0) (hr : r ≠ 0) (m y : ℝ) :
    ∫ x, x ∂(NormalNormal.posterior m p r [y]) = kfUpdateMean 1 r m p y := by
  rw [NormalNormal.posterior_mean hp hr, kfUpdateMean_eq_postMean hp hr]

theorem kf_posterior_variance {p r : ℝ≥0} (hp : p ≠ 0) (hr : r ≠ 0) (m y : ℝ) :
    ProbabilityTheory.variance (fun x => x) (NormalNormal.posterior m p r [y]) =
      kfUpdateVar 1 r p := by
  rw [NormalNormal.posterior_variance hp hr, kfUpdateVar_eq_postVar hp hr, List.length_singleton]

/-! ## 5. Steady-state algebraic Riccati equation (random walk `a = h = 1`) -/

/-- One predict-after-update cycle on the PRIOR (predicted) variance. -/
def riccatiMap (q r p : ℝ) : ℝ := (kfPredict 1 q 0 (kfUpdateVar 1 r p)).2

theorem riccatiMap_eq (q r p : ℝ) : riccatiMap q r p = kfUpdateVar 1 r p + q := by
  simp [riccatiMap, kfPredict]

/-- Prior (predicted-variance) fixed point `(q + √(q² + 4qr)) / 2`. -/
def riccatiFixedPoint (q r : ℝ) : ℝ := (q + Real.sqrt (q ^ 2 + 4 * q * r)) / 2

/-- Posterior-variance fixed point `(-q + √(q² + 4qr)) / 2`. -/
def riccatiPostFixedPoint (q r : ℝ) : ℝ := (-q + Real.sqrt (q ^ 2 + 4 * q * r)) / 2

theorem riccatiFixedPoint_eq_post_add (q r : ℝ) :
    riccatiFixedPoint q r = riccatiPostFixedPoint q r + q := by
  unfold riccatiFixedPoint riccatiPostFixedPoint; ring

section Riccati

variable {q r : ℝ}

theorem sqrt_disc_sq (hq : 0 < q) (hr : 0 < r) :
    Real.sqrt (q ^ 2 + 4 * q * r) ^ 2 = q ^ 2 + 4 * q * r :=
  Real.sq_sqrt (by positivity)

theorem q_lt_sqrt_disc (hq : 0 < q) (hr : 0 < r) : q < Real.sqrt (q ^ 2 + 4 * q * r) :=
  (Real.lt_sqrt hq.le).2 (by nlinarith [mul_pos hq hr])

theorem riccatiPostFixedPoint_pos (hq : 0 < q) (hr : 0 < r) : 0 < riccatiPostFixedPoint q r := by
  unfold riccatiPostFixedPoint; linarith [q_lt_sqrt_disc hq hr]

theorem riccatiFixedPoint_pos (hq : 0 < q) (hr : 0 < r) : 0 < riccatiFixedPoint q r := by
  rw [riccatiFixedPoint_eq_post_add]; linarith [riccatiPostFixedPoint_pos hq hr]

/-- Posterior quadratic `P² + q P - q r = 0`. -/
theorem riccatiPost_quadratic (hq : 0 < q) (hr : 0 < r) :
    riccatiPostFixedPoint q r ^ 2 + q * riccatiPostFixedPoint q r - q * r = 0 := by
  unfold riccatiPostFixedPoint
  linear_combination (1 / 4 : ℝ) * sqrt_disc_sq hq hr

/-- Prior quadratic `P² - q P - q r = 0`. -/
theorem riccati_quadratic (hq : 0 < q) (hr : 0 < r) :
    riccatiFixedPoint q r ^ 2 - q * riccatiFixedPoint q r - q * r = 0 := by
  unfold riccatiFixedPoint
  linear_combination (1 / 4 : ℝ) * sqrt_disc_sq hq hr

/-- **Posterior fixed point**: predicting then updating returns `P_post`. -/
theorem riccatiPost_fixed (hq : 0 < q) (hr : 0 < r) :
    kfUpdateVar 1 r (riccatiPostFixedPoint q r + q) = riccatiPostFixedPoint q r := by
  have hP := riccatiPostFixedPoint_pos hq hr
  rw [kfUpdateVar_eq (by positivity), div_eq_iff (by positivity)]
  linear_combination -(riccatiPost_quadratic hq hr)

/-- **Prior fixed point**: updating then predicting returns `P_prior`. -/
theorem riccatiMap_fixed (hq : 0 < q) (hr : 0 < r) :
    riccatiMap q r (riccatiFixedPoint q r) = riccatiFixedPoint q r := by
  rw [riccatiMap_eq, riccatiFixedPoint_eq_post_add, riccatiPost_fixed hq hr]

/-- Uniqueness of the prior fixed point among positive reals. -/
theorem riccatiMap_fixed_unique (hq : 0 < q) (hr : 0 < r) {p : ℝ} (hp : 0 < p)
    (hfix : riccatiMap q r p = p) : p = riccatiFixedPoint q r := by
  rw [riccatiMap_eq, kfUpdateVar_eq (by positivity)] at hfix
  have hS : (0 : ℝ) < 1 ^ 2 * p + r := by positivity
  have hquad : p ^ 2 - q * p - q * r = 0 := by
    field_simp at hfix; linear_combination -hfix
  set s := Real.sqrt (q ^ 2 + 4 * q * r)
  have hs := sqrt_disc_sq hq hr
  have hfac : (p - riccatiFixedPoint q r) * (p - (q - s) / 2) = 0 := by
    unfold riccatiFixedPoint; linear_combination hquad - (1 / 4 : ℝ) * hs
  rcases mul_eq_zero.1 hfac with h | h
  · linarith
  · linarith [q_lt_sqrt_disc hq hr]

/-- Uniqueness of the posterior fixed point among positive reals. -/
theorem riccatiPost_fixed_unique (hq : 0 < q) (hr : 0 < r) {p : ℝ} (hp : 0 < p)
    (hfix : kfUpdateVar 1 r (p + q) = p) : p = riccatiPostFixedPoint q r := by
  rw [kfUpdateVar_eq (by positivity), div_eq_iff (by positivity)] at hfix
  have hquad : p ^ 2 + q * p - q * r = 0 := by linear_combination -hfix
  set s := Real.sqrt (q ^ 2 + 4 * q * r)
  have hs := sqrt_disc_sq hq hr
  have hfac : (p - riccatiPostFixedPoint q r) * (p - (-q - s) / 2) = 0 := by
    unfold riccatiPostFixedPoint; linear_combination hquad - (1 / 4 : ℝ) * hs
  rcases mul_eq_zero.1 hfac with h | h
  · linarith
  · have : 0 ≤ s := Real.sqrt_nonneg _
    linarith

/-- Steady-state gain times `r` is the posterior fixed point: `K* r = P_post`. -/
theorem steadyGain_mul_r (hq : 0 < q) (hr : 0 < r) :
    kfGain 1 r (riccatiFixedPoint q r) * r = riccatiPostFixedPoint q r := by
  have hP := riccatiFixedPoint_pos hq hr
  have h := riccatiPost_fixed hq hr
  rw [← riccatiFixedPoint_eq_post_add, kfUpdateVar_eq (by positivity)] at h
  rw [← h, kfGain]
  ring

end Riccati

/-! ## 6. Concrete examples -/

theorem ex_gain : kfGain 1 4 4 = 1 / 2 := by norm_num [kfGain]

theorem ex_mean : kfUpdateMean 1 4 0 4 6 = 3 := by norm_num [kfUpdateMean, kfGain]

theorem ex_var : kfUpdateVar 1 4 4 = 2 := by norm_num [kfUpdateVar, kfGain]

theorem ex_precision : 1 / kfUpdateVar 1 4 4 = 1 / 4 + 1 ^ 2 / 4 ∧ 1 / kfUpdateVar 1 4 4 = 1 / 2 :=
  ⟨kfUpdateVar_precision (by norm_num) (by norm_num), by rw [ex_var]⟩

theorem ex_q3_post : riccatiPostFixedPoint 3 4 = (-3 + Real.sqrt 57) / 2 := by
  unfold riccatiPostFixedPoint; norm_num

theorem ex_q3_prior : riccatiFixedPoint 3 4 = (3 + Real.sqrt 57) / 2 := by
  unfold riccatiFixedPoint; norm_num

theorem sqrt_36 : Real.sqrt (2 ^ 2 + 4 * 2 * 4) = 6 := by
  rw [show (2 : ℝ) ^ 2 + 4 * 2 * 4 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem ex_q2_post : riccatiPostFixedPoint 2 4 = 2 := by
  unfold riccatiPostFixedPoint; rw [sqrt_36]; norm_num

theorem ex_q2_prior : riccatiFixedPoint 2 4 = 4 := by
  unfold riccatiFixedPoint; rw [sqrt_36]; norm_num

theorem ex_q2_gain : kfGain 1 4 (riccatiFixedPoint 2 4) = 1 / 2 := by
  rw [ex_q2_prior]; norm_num [kfGain]

/-- Direct check of the `q = 2, r = 4` steady state: `4 → update → 2 → predict → 4`. -/
theorem ex_q2_cycle : kfUpdateVar 1 4 4 = 2 ∧ riccatiMap 2 4 4 = 4 := by
  refine ⟨ex_var, ?_⟩
  rw [riccatiMap_eq, ex_var]; norm_num

end

end StatKit.KalmanFilter
