import StatKit.SpatialStatistics

/-!
# StatKit.StateSpaceAndKalman: scalar linear-Gaussian state-space models, Kalman predict / update,
Joseph form and MMSE optimality, information filter, discrete algebraic Riccati equation,
steady-state filter and EWMA, Rauch-Tung-Striebel smoother, prediction-error likelihood,
multivariate Joseph-form PSD preservation

Model: x_t = a x_{t-1} + w_t with Var(w_t) = Q >= 0 and y_t = c x_t + v_t with Var(v_t) = R > 0.
Section 1: predict step (a m, a^2 P + Q), positivity, monotonicity, contraction, exact k-step
forecasts a^k m and a^(2k) P + Q sum_j a^(2j) (geometric closed form, random walk P + k Q,
convergence to the stationary variance Q / (1 - a^2)). Section 2: innovation variance
S = c^2 P + R, Kalman gain K = c P / S with 0 <= c K < 1, monotonicity in P and R, the limits
K -> 0 as R -> infinity and c K -> 1 as R -> 0+. Section 3: update step, the c = 1 convex
combination (Normal-Normal Bayes), P_upd = P R / S, the Joseph form (1 - K c)^2 P + K^2 R with
the exact MMSE decomposition josephVar K = updVar + S (K - K*)^2 for every gain K and uniqueness
of the minimiser, variance reduction below P and below R / c^2. Section 4: information filter
(precision additivity 1 / P_upd = 1 / P + c^2 / R, canonical mean update, order invariance and
fusion of two observations, n repeated observations). Section 5: the Riccati map
a^2 P R / (c^2 P + R) + Q (monotone, concave, bounded), the random-walk-plus-noise DARE root
(Q + sqrt(Q^2 + 4 Q R)) / 2 (unique positive fixed point), the steady-state gain
K_inf^2 + q K_inf - q = 0 with q = Q / R, its closed form and strict monotonicity in q, the
EWMA equivalence; the general DARE root of c^2 P^2 + ((1 - a^2) R - c^2 Q) P - Q R = 0,
uniqueness, bracketing, the contraction |r(P) - P_inf| <= rho |P - P_inf| with rho < 1 and
convergence of the Riccati iteration. Section 6: RTS smoother gain / mean / variance, the exact
decomposition P_s = P_f Q / (a^2 P_f + Q) + G^2 P_s_next, 0 <= P_s <= P_f, strict reduction,
terminal and Q = 0 cases. Section 7: Gaussian innovation log-likelihood, maximisation at S = nu^2
and at S_hat = (1 / T) sum nu_t^2, derivative, NIS. Section 8: multivariate Joseph form
(I - K H) P (I - K H)^T + K R K^T: symmetric and PSD for every gain, scalar reduction, expansion,
collapse to (I - K H) P under the normal equation and the matrix MMSE decomposition.
Section 9 has exact numerical checks.
-/

namespace StatKit.StateSpaceAndKalman

open Filter Topology Set

noncomputable section

/-- Squares of nonzero reals are positive. -/
theorem sq_pos_of_ne {c : ℝ} (hc : c ≠ 0) : 0 < c ^ 2 := sq_pos_of_ne_zero hc

/-! ## 1. Predict step and k-step forecasts -/

/-- Predicted mean a m. -/
def predMean (a m : ℝ) : ℝ := a * m

/-- Predicted variance a^2 P + Q. -/
def predVar (a Q P : ℝ) : ℝ := a ^ 2 * P + Q

theorem predMean_zero (a : ℝ) : predMean a 0 = 0 := by unfold predMean; ring

theorem predMean_add (a m₁ m₂ : ℝ) : predMean a (m₁ + m₂) = predMean a m₁ + predMean a m₂ := by
  unfold predMean; ring

theorem predMean_smul (a k m : ℝ) : predMean a (k * m) = k * predMean a m := by
  unfold predMean; ring

theorem predVar_nonneg {a Q P : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) : 0 ≤ predVar a Q P := by
  unfold predVar; positivity

theorem predVar_pos {a Q P : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q) : 0 < predVar a Q P := by
  unfold predVar; positivity

theorem predVar_ge_Q {a Q P : ℝ} (hP : 0 ≤ P) : Q ≤ predVar a Q P := by
  unfold predVar; nlinarith [mul_nonneg (sq_nonneg a) hP]

theorem predVar_zero_a (Q P : ℝ) : predVar 0 Q P = Q := by unfold predVar; ring

theorem predVar_one (Q P : ℝ) : predVar 1 Q P = P + Q := by unfold predVar; ring

theorem predVar_neg_a (a Q P : ℝ) : predVar (-a) Q P = predVar a Q P := by unfold predVar; ring

theorem predVar_mono_P {a Q P₁ P₂ : ℝ} (h : P₁ ≤ P₂) : predVar a Q P₁ ≤ predVar a Q P₂ := by
  unfold predVar; nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 h)]

theorem predVar_strictMono_P {a Q P₁ P₂ : ℝ} (ha : a ≠ 0) (h : P₁ < P₂) :
    predVar a Q P₁ < predVar a Q P₂ := by
  unfold predVar; nlinarith [mul_pos (sq_pos_of_ne ha) (sub_pos.2 h)]

theorem predVar_mono_Q {a Q₁ Q₂ P : ℝ} (h : Q₁ ≤ Q₂) : predVar a Q₁ P ≤ predVar a Q₂ P := by
  unfold predVar; linarith

theorem predVar_strictMono_Q {a Q₁ Q₂ P : ℝ} (h : Q₁ < Q₂) : predVar a Q₁ P < predVar a Q₂ P := by
  unfold predVar; linarith

/-- Without process noise a stable transition (|a| < 1) strictly contracts the variance. -/
theorem predVar_contract {a P : ℝ} (ha : |a| < 1) (hP : 0 < P) : predVar a 0 P < P := by
  have h2 : a ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg a]
  unfold predVar; nlinarith

/-- Q / (1 - a^2) is a fixed point of the predict step. -/
theorem predVar_stat {a : ℝ} (ha : a ^ 2 ≠ 1) (Q : ℝ) :
    predVar a Q (Q / (1 - a ^ 2)) = Q / (1 - a ^ 2) := by
  have h : 1 - a ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  unfold predVar; field_simp; ring

/-- Deviation from the stationary variance is multiplied by a^2. -/
theorem predVar_sub_stat {a : ℝ} (ha : a ^ 2 ≠ 1) (Q P : ℝ) :
    predVar a Q P - Q / (1 - a ^ 2) = a ^ 2 * (P - Q / (1 - a ^ 2)) := by
  have h := predVar_stat ha Q
  unfold predVar at h ⊢; linarith

theorem predVar_le_stat {a Q P : ℝ} (ha : a ^ 2 < 1) (hP : P ≤ Q / (1 - a ^ 2)) :
    predVar a Q P ≤ Q / (1 - a ^ 2) :=
  (predVar_mono_P hP).trans_eq (predVar_stat ha.ne Q)

/-- k-step forecast mean a^k m. -/
def fcMean (a m : ℝ) (k : ℕ) : ℝ := a ^ k * m

/-- k-step forecast variance (iterated predict step). -/
def fcVar (a Q P : ℝ) : ℕ → ℝ
  | 0 => P
  | k + 1 => predVar a Q (fcVar a Q P k)

theorem fcMean_zero (a m : ℝ) : fcMean a m 0 = m := by unfold fcMean; ring

theorem fcMean_succ (a m : ℝ) (k : ℕ) : fcMean a m (k + 1) = predMean a (fcMean a m k) := by
  unfold fcMean predMean; ring

theorem fcMean_add (a m : ℝ) (k j : ℕ) : fcMean a (fcMean a m k) j = fcMean a m (k + j) := by
  unfold fcMean; ring

theorem fcMean_tendsto_zero {a : ℝ} (ha : |a| < 1) (m : ℝ) :
    Tendsto (fun k => fcMean a m k) atTop (𝓝 0) := by
  simpa [fcMean] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).mul_const m

theorem fcVar_succ (a Q P : ℝ) (k : ℕ) : fcVar a Q P (k + 1) = predVar a Q (fcVar a Q P k) := rfl

/-- Exact k-step forecast variance a^(2k) P + Q sum_{j<k} a^(2j). -/
theorem fcVar_eq (a Q P : ℝ) (k : ℕ) :
    fcVar a Q P k = a ^ (2 * k) * P + Q * ∑ j ∈ Finset.range k, a ^ (2 * j) := by
  induction k with
  | zero => simp [fcVar]
  | succ k ih =>
    rw [fcVar_succ, ih, predVar, Finset.sum_range_succ']
    have h1 : a ^ (2 * (k + 1)) = a ^ 2 * a ^ (2 * k) := by ring
    have h2 : ∀ j : ℕ, a ^ (2 * (j + 1)) = a ^ 2 * a ^ (2 * j) := fun j => by ring
    simp only [h1, h2, ← Finset.mul_sum]
    ring

/-- Geometric closed form of the forecast variance when a^2 /= 1. -/
theorem fcVar_geom {a : ℝ} (ha : a ^ 2 ≠ 1) (Q P : ℝ) (k : ℕ) :
    fcVar a Q P k = (a ^ 2) ^ k * P + Q * (((a ^ 2) ^ k - 1) / (a ^ 2 - 1)) := by
  rw [fcVar_eq, ← geom_sum_eq ha]
  simp only [pow_mul]

/-- Random walk: the forecast variance grows linearly, P + k Q. -/
theorem fcVar_rw (Q P : ℝ) (k : ℕ) : fcVar 1 Q P k = P + k * Q := by
  induction k with
  | zero => simp [fcVar]
  | succ k ih => rw [fcVar_succ, ih, predVar]; push_cast; ring

theorem fcVar_nonneg {a Q P : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (k : ℕ) : 0 ≤ fcVar a Q P k := by
  induction k with
  | zero => exact hP
  | succ k ih => exact predVar_nonneg ih hQ

theorem fcVar_ge_Q {a Q P : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (k : ℕ) : Q ≤ fcVar a Q P (k + 1) :=
  predVar_ge_Q (fcVar_nonneg hP hQ k)

theorem fcVar_rw_strictMono {Q : ℝ} (hQ : 0 < Q) (P : ℝ) (k : ℕ) :
    fcVar 1 Q P k < fcVar 1 Q P (k + 1) := by
  rw [fcVar_rw, fcVar_rw]; push_cast; linarith

theorem fcVar_rw_tendsto {Q : ℝ} (hQ : 0 < Q) (P : ℝ) :
    Tendsto (fun k => fcVar 1 Q P k) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - P) / Q)
  refine ⟨n, fun k hk => ?_⟩
  rw [fcVar_rw]
  have hk' : (n : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : b - P < n * Q := by rwa [div_lt_iff₀ hQ] at hn
  nlinarith

theorem fcVar_le_stat {a Q P : ℝ} (ha : a ^ 2 < 1) (hP : P ≤ Q / (1 - a ^ 2)) (k : ℕ) :
    fcVar a Q P k ≤ Q / (1 - a ^ 2) := by
  induction k with
  | zero => exact hP
  | succ k ih => exact predVar_le_stat ha ih

/-- Exact geometric approach to the stationary variance. -/
theorem fcVar_sub_stat {a : ℝ} (ha : a ^ 2 ≠ 1) (Q P : ℝ) (k : ℕ) :
    fcVar a Q P k - Q / (1 - a ^ 2) = (a ^ 2) ^ k * (P - Q / (1 - a ^ 2)) := by
  induction k with
  | zero => simp [fcVar]
  | succ k ih =>
    rw [fcVar_succ, predVar_sub_stat ha, ih]; ring

/-- For a stable model the forecast variance converges to Q / (1 - a^2). -/
theorem fcVar_tendsto_stat {a : ℝ} (ha : a ^ 2 < 1) (Q P : ℝ) :
    Tendsto (fun k => fcVar a Q P k) atTop (𝓝 (Q / (1 - a ^ 2))) := by
  have h0 : Tendsto (fun k : ℕ => (a ^ 2) ^ k * (P - Q / (1 - a ^ 2))) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg a) ha).mul_const
      (P - Q / (1 - a ^ 2))
    rwa [zero_mul] at this
  have h1 := h0.const_add (Q / (1 - a ^ 2))
  rw [add_zero] at h1
  refine h1.congr (fun k => ?_)
  have := fcVar_sub_stat ha.ne Q P k
  linarith

/-! ## 2. Innovation variance and Kalman gain -/

/-- Innovation variance S = c^2 P + R. -/
def innovVar (c R P : ℝ) : ℝ := c ^ 2 * P + R

/-- Kalman gain K = c P / (c^2 P + R). -/
def kalmanGain (c R P : ℝ) : ℝ := c * P / (c ^ 2 * P + R)

theorem innovVar_pos {c R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) : 0 < innovVar c R P := by
  unfold innovVar; positivity

theorem innovVar_ge_R {c R P : ℝ} (hP : 0 ≤ P) : R ≤ innovVar c R P := by
  unfold innovVar; nlinarith [mul_nonneg (sq_nonneg c) hP]

theorem innovVar_mono_P {c R P₁ P₂ : ℝ} (h : P₁ ≤ P₂) : innovVar c R P₁ ≤ innovVar c R P₂ := by
  unfold innovVar; nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.2 h)]

theorem cK_eq (c R P : ℝ) : c * kalmanGain c R P = c ^ 2 * P / (c ^ 2 * P + R) := by
  unfold kalmanGain; ring

theorem cK_nonneg {c R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) : 0 ≤ c * kalmanGain c R P := by
  rw [cK_eq]; positivity

theorem cK_lt_one {c R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) : c * kalmanGain c R P < 1 := by
  have hS : 0 < c ^ 2 * P + R := by positivity
  rw [cK_eq, div_lt_one hS]; linarith

theorem cK_pos {c R P : ℝ} (hc : c ≠ 0) (hP : 0 < P) (hR : 0 < R) : 0 < c * kalmanGain c R P := by
  have hc2 := sq_pos_of_ne hc
  rw [cK_eq]; positivity

theorem one_sub_cK {c R P : ℝ} (hS : c ^ 2 * P + R ≠ 0) :
    1 - c * kalmanGain c R P = R / (c ^ 2 * P + R) := by
  rw [cK_eq]; field_simp; ring

theorem kalmanGain_zero_c (R P : ℝ) : kalmanGain 0 R P = 0 := by unfold kalmanGain; simp

theorem kalmanGain_zero_P (c R : ℝ) : kalmanGain c R 0 = 0 := by unfold kalmanGain; simp

theorem kalmanGain_neg_c (c R P : ℝ) : kalmanGain (-c) R P = -kalmanGain c R P := by
  unfold kalmanGain; rw [neg_sq]; ring

theorem kalmanGain_nonneg {c R P : ℝ} (hc : 0 ≤ c) (hP : 0 ≤ P) (hR : 0 < R) :
    0 ≤ kalmanGain c R P := by
  unfold kalmanGain; positivity

/-- The gain depends on (P, R) only through their ratio. -/
theorem kalmanGain_scale {c R P l : ℝ} (hl : l ≠ 0) (hS : c ^ 2 * P + R ≠ 0) :
    kalmanGain c (l * R) (l * P) = kalmanGain c R P := by
  unfold kalmanGain
  rw [show c ^ 2 * (l * P) + l * R = l * (c ^ 2 * P + R) by ring]
  field_simp

/-- Noiseless measurement: K = 1 / c. -/
theorem kalmanGain_noiseless {c P : ℝ} (hc : c ≠ 0) (hP : P ≠ 0) : kalmanGain c 0 P = 1 / c := by
  unfold kalmanGain; field_simp; ring

/-- c K is strictly increasing in the prior variance. -/
theorem cK_strictMono_P {c R P₁ P₂ : ℝ} (hc : c ≠ 0) (hR : 0 < R) (hP₁ : 0 ≤ P₁) (h : P₁ < P₂) :
    c * kalmanGain c R P₁ < c * kalmanGain c R P₂ := by
  have hc2 := sq_pos_of_ne hc
  have hS₁ : 0 < c ^ 2 * P₁ + R := by positivity
  have hS₂ : 0 < c ^ 2 * P₂ + R := by nlinarith
  rw [cK_eq, cK_eq, div_lt_div_iff₀ hS₁ hS₂]
  nlinarith [mul_pos (mul_pos hc2 hR) (sub_pos.2 h)]

/-- c K is strictly decreasing in the measurement noise. -/
theorem cK_strictAnti_R {c R₁ R₂ P : ℝ} (hc : c ≠ 0) (hP : 0 < P) (hR₁ : 0 < R₁) (h : R₁ < R₂) :
    c * kalmanGain c R₂ P < c * kalmanGain c R₁ P := by
  have hc2 := sq_pos_of_ne hc
  have hS₁ : 0 < c ^ 2 * P + R₁ := by positivity
  have hS₂ : 0 < c ^ 2 * P + R₂ := by nlinarith
  rw [cK_eq, cK_eq, div_lt_div_iff₀ hS₂ hS₁]
  nlinarith [mul_pos (mul_pos hc2 hP) (sub_pos.2 h)]

/-- Very noisy measurements are ignored: K -> 0 as R -> infinity. -/
theorem kalmanGain_tendsto_zero (c P : ℝ) :
    Tendsto (fun R => kalmanGain c R P) atTop (𝓝 0) := by
  have hg : Tendsto (fun R : ℝ => c ^ 2 * P + R) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b - c ^ 2 * P, fun x hx => by linarith⟩
  exact (tendsto_const_nhds (x := c * P)).div_atTop hg

/-- Noiseless measurements are trusted: c K -> 1 as R -> 0+. -/
theorem cK_tendsto_one {c P : ℝ} (hc : c ≠ 0) (hP : 0 < P) :
    Tendsto (fun R => c * kalmanGain c R P) (𝓝[>] 0) (𝓝 1) := by
  have hc2 : 0 < c ^ 2 * P := mul_pos (sq_pos_of_ne hc) hP
  have hcont : ContinuousAt (fun R : ℝ => c ^ 2 * P / (c ^ 2 * P + R)) 0 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by show c ^ 2 * P + 0 ≠ 0; rw [add_zero]; exact hc2.ne')
  have h1 : c ^ 2 * P / (c ^ 2 * P + 0) = 1 := by
    rw [add_zero, div_self hc2.ne']
  have h2 := hcont.tendsto
  rw [h1] at h2
  exact (h2.mono_left nhdsWithin_le_nhds).congr (fun R => (cK_eq c R P).symm)


/-! ## 3. Update step, Joseph form, MMSE optimality of the Kalman gain -/

/-- Filtered mean m + K (y - c m). -/
def updMean (c R m P y : ℝ) : ℝ := m + kalmanGain c R P * (y - c * m)

/-- Filtered variance (1 - K c) P. -/
def updVar (c R P : ℝ) : ℝ := (1 - kalmanGain c R P * c) * P

/-- Joseph-form posterior variance for an arbitrary gain K. -/
def josephVar (c R P K : ℝ) : ℝ := (1 - K * c) ^ 2 * P + K ^ 2 * R

/-- With c = 1 the filtered mean is the convex combination (1 - K) m + K y. -/
theorem updMean_one (R m P y : ℝ) :
    updMean 1 R m P y = (1 - kalmanGain 1 R P) * m + kalmanGain 1 R P * y := by
  unfold updMean; ring

/-- c = 1 recovers the Normal-Normal posterior mean (R m + P y) / (P + R). -/
theorem updMean_one_bayes {R P : ℝ} (hS : P + R ≠ 0) (m y : ℝ) :
    updMean 1 R m P y = (R * m + P * y) / (P + R) := by
  unfold updMean kalmanGain
  rw [show (1 : ℝ) ^ 2 * P + R = P + R by ring]
  field_simp; ring

/-- Zero innovation leaves the mean unchanged. -/
theorem updMean_no_innov (c R m P : ℝ) : updMean c R m P (c * m) = m := by
  unfold updMean; ring

theorem updMean_c_zero (R m P y : ℝ) : updMean 0 R m P y = m := by
  unfold updMean; rw [kalmanGain_zero_c]; ring

theorem updMean_shift_y (c R m P y d : ℝ) :
    updMean c R m P (y + d) = updMean c R m P y + kalmanGain c R P * d := by
  unfold updMean; ring

theorem kalmanGain_one_nonneg {R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) : 0 ≤ kalmanGain 1 R P :=
  kalmanGain_nonneg zero_le_one hP hR

theorem kalmanGain_one_lt_one {R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) : kalmanGain 1 R P < 1 := by
  have := cK_lt_one (c := 1) hP hR; rwa [one_mul] at this

/-- With c = 1 the filtered mean lies between the prior mean and the observation. -/
theorem updMean_one_between {R P m y : ℝ} (hP : 0 ≤ P) (hR : 0 < R) (hmy : m ≤ y) :
    m ≤ updMean 1 R m P y ∧ updMean 1 R m P y ≤ y := by
  have h0 := kalmanGain_one_nonneg hP hR
  have h1 := kalmanGain_one_lt_one hP hR
  rw [updMean_one]
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 hmy), mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hmy)]

theorem updVar_eq {c R P : ℝ} (hS : c ^ 2 * P + R ≠ 0) : updVar c R P = P * R / (c ^ 2 * P + R) := by
  unfold updVar kalmanGain; field_simp; ring

theorem updVar_eq_cK (c R P : ℝ) : updVar c R P = (1 - c * kalmanGain c R P) * P := by
  unfold updVar; ring

theorem updVar_nonneg {c R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) : 0 ≤ updVar c R P := by
  have hS : 0 < c ^ 2 * P + R := by positivity
  rw [updVar_eq hS.ne']; positivity

theorem updVar_pos {c R P : ℝ} (hP : 0 < P) (hR : 0 < R) : 0 < updVar c R P := by
  have hS : 0 < c ^ 2 * P + R := by positivity
  rw [updVar_eq hS.ne']; positivity

/-- Measuring never increases the variance. -/
theorem updVar_le {c R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) : updVar c R P ≤ P := by
  have hS : 0 < c ^ 2 * P + R := by positivity
  rw [updVar_eq hS.ne', div_le_iff₀ hS]
  nlinarith [mul_nonneg (sq_nonneg c) (mul_nonneg hP hP)]

/-- An informative measurement (c /= 0) strictly reduces the variance. -/
theorem updVar_lt {c R P : ℝ} (hc : c ≠ 0) (hP : 0 < P) (hR : 0 < R) : updVar c R P < P := by
  have hc2 := sq_pos_of_ne hc
  have hS : 0 < c ^ 2 * P + R := by positivity
  rw [updVar_eq hS.ne', div_lt_iff₀ hS]
  nlinarith [mul_pos hc2 (mul_pos hP hP)]

/-- The filtered variance is strictly below the measurement-equivalent variance R / c^2. -/
theorem updVar_lt_R_div {c R P : ℝ} (hc : c ≠ 0) (hP : 0 ≤ P) (hR : 0 < R) :
    updVar c R P < R / c ^ 2 := by
  have hc2 := sq_pos_of_ne hc
  have hS : 0 < c ^ 2 * P + R := by positivity
  rw [updVar_eq hS.ne', div_lt_div_iff₀ hS hc2]
  nlinarith [mul_pos hR hR]

theorem updVar_c_zero (R P : ℝ) : updVar 0 R P = P := by
  unfold updVar; rw [kalmanGain_zero_c]; ring

theorem updVar_one {R P : ℝ} (hS : P + R ≠ 0) : updVar 1 R P = P * R / (P + R) := by
  rw [updVar_eq (by rwa [one_pow, one_mul])]; rw [one_pow, one_mul]

theorem updVar_mono_P {c R P₁ P₂ : ℝ} (hR : 0 < R) (hP₁ : 0 ≤ P₁) (h : P₁ ≤ P₂) :
    updVar c R P₁ ≤ updVar c R P₂ := by
  have hS₁ : 0 < c ^ 2 * P₁ + R := by positivity
  have hS₂ : 0 < c ^ 2 * P₂ + R := by nlinarith [mul_nonneg (sq_nonneg c) (hP₁.trans h)]
  rw [updVar_eq hS₁.ne', updVar_eq hS₂.ne', div_le_div_iff₀ hS₁ hS₂]
  nlinarith [mul_nonneg (mul_nonneg hR.le hR.le) (sub_nonneg.2 h)]

theorem updVar_strictMono_P {c R P₁ P₂ : ℝ} (hR : 0 < R) (hP₁ : 0 ≤ P₁) (h : P₁ < P₂) :
    updVar c R P₁ < updVar c R P₂ := by
  have hS₁ : 0 < c ^ 2 * P₁ + R := by positivity
  have hS₂ : 0 < c ^ 2 * P₂ + R := by nlinarith [mul_nonneg (sq_nonneg c) (hP₁.trans h.le)]
  rw [updVar_eq hS₁.ne', updVar_eq hS₂.ne', div_lt_div_iff₀ hS₁ hS₂]
  nlinarith [mul_pos (mul_pos hR hR) (sub_pos.2 h)]

theorem updVar_mono_R {c R₁ R₂ P : ℝ} (hP : 0 ≤ P) (hR₁ : 0 < R₁) (h : R₁ ≤ R₂) :
    updVar c R₁ P ≤ updVar c R₂ P := by
  have hS₁ : 0 < c ^ 2 * P + R₁ := by positivity
  have hS₂ : 0 < c ^ 2 * P + R₂ := by nlinarith [mul_nonneg (sq_nonneg c) hP]
  rw [updVar_eq hS₁.ne', updVar_eq hS₂.ne', div_le_div_iff₀ hS₁ hS₂]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg c) (mul_nonneg hP hP)) (sub_nonneg.2 h)]

/-- A noiseless measurement collapses the variance: updVar -> 0 as R -> 0+. -/
theorem updVar_tendsto_zero {c P : ℝ} (hc : c ≠ 0) (hP : 0 < P) :
    Tendsto (fun R => updVar c R P) (𝓝[>] 0) (𝓝 0) := by
  have hc2 : 0 < c ^ 2 * P := mul_pos (sq_pos_of_ne hc) hP
  have hcont : ContinuousAt (fun R : ℝ => P * R / (c ^ 2 * P + R)) 0 :=
    (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id)
      (by show c ^ 2 * P + 0 ≠ 0; rw [add_zero]; exact hc2.ne')
  have h2 := hcont.tendsto
  have h1 : P * 0 / (c ^ 2 * P + 0) = 0 := by simp
  rw [h1] at h2
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  have hR0 : (0 : ℝ) < R := hR
  exact (updVar_eq (by positivity)).symm

theorem josephVar_nonneg {c R P : ℝ} (hP : 0 ≤ P) (hR : 0 ≤ R) (K : ℝ) : 0 ≤ josephVar c R P K := by
  unfold josephVar; positivity

theorem josephVar_expand (c R P K : ℝ) :
    josephVar c R P K = innovVar c R P * K ^ 2 - 2 * c * P * K + P := by
  unfold josephVar innovVar; ring

/-- Exact MMSE decomposition: for every gain K,
josephVar K = updVar + (c^2 P + R) (K - K_kalman)^2. -/
theorem josephVar_decomp {c R P : ℝ} (hS : c ^ 2 * P + R ≠ 0) (K : ℝ) :
    josephVar c R P K = updVar c R P + (c ^ 2 * P + R) * (K - kalmanGain c R P) ^ 2 := by
  rw [updVar_eq hS]; unfold josephVar kalmanGain; field_simp; ring

/-- The Kalman gain minimises the Joseph-form variance over all gains. -/
theorem josephVar_ge {c R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) (K : ℝ) :
    updVar c R P ≤ josephVar c R P K := by
  have hS : 0 < c ^ 2 * P + R := by positivity
  rw [josephVar_decomp hS.ne']
  nlinarith [mul_nonneg hS.le (sq_nonneg (K - kalmanGain c R P))]

/-- The minimiser is unique. -/
theorem josephVar_eq_iff {c R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) (K : ℝ) :
    josephVar c R P K = updVar c R P ↔ K = kalmanGain c R P := by
  have hS : 0 < c ^ 2 * P + R := by positivity
  rw [josephVar_decomp hS.ne']
  constructor
  · intro h
    have h1 : (c ^ 2 * P + R) * (K - kalmanGain c R P) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hS.ne'
    · exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2)
  · intro h; rw [h]; ring

theorem josephVar_gain {c R P : ℝ} (hS : c ^ 2 * P + R ≠ 0) :
    josephVar c R P (kalmanGain c R P) = updVar c R P := by
  rw [josephVar_decomp hS]; ring

theorem josephVar_lt {c R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) {K : ℝ} (hK : K ≠ kalmanGain c R P) :
    updVar c R P < josephVar c R P K :=
  lt_of_le_of_ne (josephVar_ge hP hR K) (fun h => hK ((josephVar_eq_iff hP hR K).mp h.symm))

theorem josephVar_zero_gain (c R P : ℝ) : josephVar c R P 0 = P := by unfold josephVar; ring

theorem josephVar_inv_gain {c : ℝ} (hc : c ≠ 0) (R P : ℝ) : josephVar c R P (1 / c) = R / c ^ 2 := by
  unfold josephVar; field_simp; ring

/-- The excess variance is symmetric around the Kalman gain. -/
theorem josephVar_symm_gain {c R P : ℝ} (hS : c ^ 2 * P + R ≠ 0) (d : ℝ) :
    josephVar c R P (kalmanGain c R P + d) = josephVar c R P (kalmanGain c R P - d) := by
  rw [josephVar_decomp hS, josephVar_decomp hS]; ring

/-- The excess of a perturbed gain K* + d is exactly S d^2. -/
theorem josephVar_excess {c R P : ℝ} (hS : c ^ 2 * P + R ≠ 0) (d : ℝ) :
    josephVar c R P (kalmanGain c R P + d) - updVar c R P = (c ^ 2 * P + R) * d ^ 2 := by
  rw [josephVar_decomp hS]; ring

/-! ## 4. Information (precision / canonical) filter -/

/-- Exact precision additivity 1 / P_upd = 1 / P + c^2 / R. -/
theorem precision_add {c R P : ℝ} (hP : 0 < P) (hR : 0 < R) :
    1 / updVar c R P = 1 / P + c ^ 2 / R := by
  have hS : 0 < c ^ 2 * P + R := by positivity
  rw [updVar_eq hS.ne']; field_simp; ring

theorem infoGain_nonneg (c : ℝ) {R : ℝ} (hR : 0 < R) : 0 ≤ c ^ 2 / R := by positivity

theorem infoGain_pos {c R : ℝ} (hc : c ≠ 0) (hR : 0 < R) : 0 < c ^ 2 / R :=
  div_pos (sq_pos_of_ne hc) hR

theorem precision_lt {c R P : ℝ} (hc : c ≠ 0) (hP : 0 < P) (hR : 0 < R) :
    1 / P < 1 / updVar c R P := by
  rw [precision_add hP hR]; linarith [infoGain_pos hc hR]

/-- Canonical-parameter update: m_upd / P_upd = m / P + (c / R) y. -/
theorem canonical_mean {c R P : ℝ} (hP : 0 < P) (hR : 0 < R) (m y : ℝ) :
    updMean c R m P y / updVar c R P = m / P + c / R * y := by
  have hS : 0 < c ^ 2 * P + R := by positivity
  rw [updVar_eq hS.ne']; unfold updMean kalmanGain; field_simp; ring

theorem updMean_eq_canonical {c R P : ℝ} (hP : 0 < P) (hR : 0 < R) (m y : ℝ) :
    updMean c R m P y = updVar c R P * (m / P + c / R * y) := by
  rw [← canonical_mean hP hR, mul_div_cancel₀ _ (updVar_pos hP hR).ne']

theorem precision_one {R P : ℝ} (hP : 0 < P) (hR : 0 < R) :
    1 / updVar 1 R P = 1 / P + 1 / R := by
  rw [precision_add hP hR, one_pow]

theorem updVar_one_inv {R P : ℝ} (hP : 0 < P) (hR : 0 < R) :
    updVar 1 R P = 1 / (1 / P + 1 / R) := by
  rw [← precision_one hP hR, one_div_one_div]

/-- Two sequential c = 1 updates: precisions add. -/
theorem seq_precision {R₁ R₂ P : ℝ} (hP : 0 < P) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    1 / updVar 1 R₂ (updVar 1 R₁ P) = 1 / P + 1 / R₁ + 1 / R₂ := by
  rw [precision_one (updVar_pos hP hR₁) hR₂, precision_one hP hR₁]

/-- The order of two independent observations does not matter (variance). -/
theorem seq_var_comm {R₁ R₂ P : ℝ} (hP : 0 < P) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    updVar 1 R₂ (updVar 1 R₁ P) = updVar 1 R₁ (updVar 1 R₂ P) := by
  have h : 1 / updVar 1 R₂ (updVar 1 R₁ P) = 1 / updVar 1 R₁ (updVar 1 R₂ P) := by
    rw [seq_precision hP hR₁ hR₂, seq_precision hP hR₂ hR₁]; ring
  have := congrArg (fun x => 1 / x) h
  simpa only [one_div_one_div] using this

theorem seq_canonical {R₁ R₂ P : ℝ} (hP : 0 < P) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (m y₁ y₂ : ℝ) :
    updMean 1 R₂ (updMean 1 R₁ m P y₁) (updVar 1 R₁ P) y₂ / updVar 1 R₂ (updVar 1 R₁ P)
      = m / P + y₁ / R₁ + y₂ / R₂ := by
  rw [canonical_mean (updVar_pos hP hR₁) hR₂, canonical_mean hP hR₁]; ring

/-- The order of two independent observations does not matter (mean). -/
theorem seq_mean_comm {R₁ R₂ P : ℝ} (hP : 0 < P) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (m y₁ y₂ : ℝ) :
    updMean 1 R₂ (updMean 1 R₁ m P y₁) (updVar 1 R₁ P) y₂
      = updMean 1 R₁ (updMean 1 R₂ m P y₂) (updVar 1 R₂ P) y₁ := by
  have h₁ := seq_canonical hP hR₁ hR₂ m y₁ y₂
  have h₂ := seq_canonical hP hR₂ hR₁ m y₂ y₁
  have hv := seq_var_comm hP hR₁ hR₂
  have hpos := updVar_pos (c := 1) (updVar_pos (c := 1) hP hR₁) hR₂
  rw [← hv] at h₂
  have h3 : updMean 1 R₂ (updMean 1 R₁ m P y₁) (updVar 1 R₁ P) y₂ / updVar 1 R₂ (updVar 1 R₁ P)
      = updMean 1 R₁ (updMean 1 R₂ m P y₂) (updVar 1 R₂ P) y₁ / updVar 1 R₂ (updVar 1 R₁ P) := by
    rw [h₁, h₂]; ring
  exact (div_left_inj' hpos.ne').mp h3

/-- Fusion: two observations equal one observation with variance R₁ R₂ / (R₁ + R₂). -/
theorem seq_fusion_var {R₁ R₂ P : ℝ} (hP : 0 < P) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    updVar 1 R₂ (updVar 1 R₁ P) = updVar 1 (R₁ * R₂ / (R₁ + R₂)) P := by
  have hRf : 0 < R₁ * R₂ / (R₁ + R₂) := by positivity
  have h : 1 / updVar 1 R₂ (updVar 1 R₁ P) = 1 / updVar 1 (R₁ * R₂ / (R₁ + R₂)) P := by
    rw [seq_precision hP hR₁ hR₂, precision_one hP hRf]; field_simp; ring
  have := congrArg (fun x => 1 / x) h
  simpa only [one_div_one_div] using this

/-- Fusion of the means: the precision-weighted average observation. -/
theorem seq_fusion_mean {R₁ R₂ P : ℝ} (hP : 0 < P) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (m y₁ y₂ : ℝ) :
    updMean 1 R₂ (updMean 1 R₁ m P y₁) (updVar 1 R₁ P) y₂
      = updMean 1 (R₁ * R₂ / (R₁ + R₂)) m P ((R₂ * y₁ + R₁ * y₂) / (R₁ + R₂)) := by
  have hRf : 0 < R₁ * R₂ / (R₁ + R₂) := by positivity
  have hpos := updVar_pos (c := 1) (updVar_pos (c := 1) hP hR₁) hR₂
  have h₁ := seq_canonical hP hR₁ hR₂ m y₁ y₂
  have h₂ := canonical_mean (c := 1) hP hRf m ((R₂ * y₁ + R₁ * y₂) / (R₁ + R₂))
  rw [← seq_fusion_var hP hR₁ hR₂] at h₂
  have h3 : updMean 1 R₂ (updMean 1 R₁ m P y₁) (updVar 1 R₁ P) y₂ / updVar 1 R₂ (updVar 1 R₁ P)
      = updMean 1 (R₁ * R₂ / (R₁ + R₂)) m P ((R₂ * y₁ + R₁ * y₂) / (R₁ + R₂))
        / updVar 1 R₂ (updVar 1 R₁ P) := by
    rw [h₁, h₂]; field_simp; ring
  exact (div_left_inj' hpos.ne').mp h3

/-- Variance after n repeated observations with the same noise variance R. -/
def repVar (R P : ℝ) : ℕ → ℝ
  | 0 => P
  | n + 1 => updVar 1 R (repVar R P n)

theorem repVar_pos {R P : ℝ} (hP : 0 < P) (hR : 0 < R) (n : ℕ) : 0 < repVar R P n := by
  induction n with
  | zero => exact hP
  | succ n ih => exact updVar_pos ih hR

/-- Precision after n observations: 1 / P + n / R. -/
theorem repVar_precision {R P : ℝ} (hP : 0 < P) (hR : 0 < R) (n : ℕ) :
    1 / repVar R P n = 1 / P + n / R := by
  induction n with
  | zero => simp [repVar]
  | succ n ih =>
    show 1 / updVar 1 R (repVar R P n) = _
    rw [precision_one (repVar_pos hP hR n) hR, ih]; push_cast; ring

theorem repVar_eq {R P : ℝ} (hP : 0 < P) (hR : 0 < R) (n : ℕ) :
    repVar R P n = P * R / (R + n * P) := by
  have h := repVar_precision hP hR n
  have hpos := repVar_pos hP hR n
  have hd : 0 < R + n * P := by positivity
  have h2 : repVar R P n = 1 / (1 / P + n / R) := by rw [← h, one_div_one_div]
  rw [h2]; field_simp

theorem repVar_tendsto_zero {R P : ℝ} (hP : 0 < P) (hR : 0 < R) :
    Tendsto (fun n => repVar R P n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 1 / P + n / R) atTop atTop := by
    have h0 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hR
    rw [Filter.tendsto_atTop_atTop] at h0 ⊢
    intro b
    obtain ⟨i, hi⟩ := h0 (b - 1 / P)
    exact ⟨i, fun n hn => by have := hi n hn; linarith⟩
  have h2 := h1.inv_tendsto_atTop
  refine h2.congr (fun n => ?_)
  show (1 / P + n / R)⁻¹ = repVar R P n
  rw [← repVar_precision hP hR n]; simp

/-! ## 5. Riccati map, DARE, steady-state filter and EWMA -/

/-- Filtering part of the Riccati map: P R / (c^2 P + R) (the updated variance). -/
def filtPart (c R P : ℝ) : ℝ := P * R / (c ^ 2 * P + R)

/-- One-step Riccati operator for the predicted variance. -/
def riccatiMap (a c Q R P : ℝ) : ℝ := a ^ 2 * filtPart c R P + Q

theorem filtPart_eq_updVar {c R P : ℝ} (hS : c ^ 2 * P + R ≠ 0) : filtPart c R P = updVar c R P :=
  (updVar_eq hS).symm

theorem riccatiMap_eq_pred_upd {a c Q R P : ℝ} (hS : c ^ 2 * P + R ≠ 0) :
    riccatiMap a c Q R P = predVar a Q (updVar c R P) := by
  unfold riccatiMap predVar; rw [filtPart_eq_updVar hS]

theorem filtPart_nonneg {c R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) : 0 ≤ filtPart c R P := by
  unfold filtPart; positivity

theorem filtPart_le {c R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) : filtPart c R P ≤ P := by
  have hS : 0 < c ^ 2 * P + R := by positivity
  rw [filtPart_eq_updVar hS.ne']; exact updVar_le hP hR

theorem filtPart_lt_R_div {c R P : ℝ} (hc : c ≠ 0) (hP : 0 ≤ P) (hR : 0 < R) :
    filtPart c R P < R / c ^ 2 := by
  have hS : 0 < c ^ 2 * P + R := by positivity
  rw [filtPart_eq_updVar hS.ne']; exact updVar_lt_R_div hc hP hR

/-- Exact difference identity f(P₁) - f(P₂) = R^2 (P₁ - P₂) / (S₁ S₂). -/
theorem filtPart_sub {c R P₁ P₂ : ℝ} (h₁ : c ^ 2 * P₁ + R ≠ 0) (h₂ : c ^ 2 * P₂ + R ≠ 0) :
    filtPart c R P₁ - filtPart c R P₂
      = R ^ 2 * (P₁ - P₂) / ((c ^ 2 * P₁ + R) * (c ^ 2 * P₂ + R)) := by
  unfold filtPart; rw [div_sub_div _ _ h₁ h₂]; congr 1; ring

theorem filtPart_strictMono {c R P₁ P₂ : ℝ} (hR : 0 < R) (hP₁ : 0 ≤ P₁) (h : P₁ < P₂) :
    filtPart c R P₁ < filtPart c R P₂ := by
  have hS₁ : 0 < c ^ 2 * P₁ + R := by positivity
  have hS₂ : 0 < c ^ 2 * P₂ + R := by nlinarith [mul_nonneg (sq_nonneg c) (hP₁.trans h.le)]
  rw [filtPart_eq_updVar hS₁.ne', filtPart_eq_updVar hS₂.ne']
  exact updVar_strictMono_P hR hP₁ h

theorem filtPart_mono {c R P₁ P₂ : ℝ} (hR : 0 < R) (hP₁ : 0 ≤ P₁) (h : P₁ ≤ P₂) :
    filtPart c R P₁ ≤ filtPart c R P₂ := by
  rcases h.lt_or_eq with h | h
  · exact (filtPart_strictMono hR hP₁ h).le
  · rw [h]

/-- Concavity of the filtering map on [0, infinity). -/
theorem filtPart_concave {c R : ℝ} (hR : 0 < R) : ConcaveOn ℝ (Ici 0) (filtPart c R) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy s t hs ht hst
  simp only [mem_Ici] at hx hy
  simp only [smul_eq_mul]
  obtain rfl : t = 1 - s := by linarith
  have hu : 0 < c ^ 2 * x + R := by positivity
  have hv : 0 < c ^ 2 * y + R := by positivity
  have hw : 0 < c ^ 2 * (s * x + (1 - s) * y) + R := by
    have : 0 ≤ s * x + (1 - s) * y := by positivity
    positivity
  unfold filtPart
  rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hu.ne' hv.ne', div_le_div_iff₀ (by positivity) hw]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hs ht) (sq_nonneg c))
    (mul_nonneg (mul_nonneg hR.le hR.le) (sq_nonneg (x - y)))]

theorem riccatiMap_ge_Q {a c Q R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) : Q ≤ riccatiMap a c Q R P := by
  unfold riccatiMap; nlinarith [mul_nonneg (sq_nonneg a) (filtPart_nonneg (c := c) hP hR)]

theorem riccatiMap_pos {a c Q R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) (hQ : 0 < Q) :
    0 < riccatiMap a c Q R P :=
  hQ.trans_le (riccatiMap_ge_Q hP hR)

theorem riccatiMap_mono {a c Q R P₁ P₂ : ℝ} (hR : 0 < R) (hP₁ : 0 ≤ P₁) (h : P₁ ≤ P₂) :
    riccatiMap a c Q R P₁ ≤ riccatiMap a c Q R P₂ := by
  unfold riccatiMap
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 (filtPart_mono (c := c) hR hP₁ h))]

theorem riccatiMap_strictMono {a c Q R P₁ P₂ : ℝ} (ha : a ≠ 0) (hR : 0 < R) (hP₁ : 0 ≤ P₁)
    (h : P₁ < P₂) : riccatiMap a c Q R P₁ < riccatiMap a c Q R P₂ := by
  unfold riccatiMap
  nlinarith [mul_pos (sq_pos_of_ne ha) (sub_pos.2 (filtPart_strictMono (c := c) hR hP₁ h))]

theorem riccatiMap_concave {a c Q R : ℝ} (hR : 0 < R) : ConcaveOn ℝ (Ici 0) (riccatiMap a c Q R) := by
  have h := ((filtPart_concave (c := c) hR).smul (sq_nonneg a)).add_const Q
  refine h.congr (fun P _ => ?_)
  simp [riccatiMap, smul_eq_mul]

theorem riccatiMap_sub {a c Q R P₁ P₂ : ℝ} (h₁ : c ^ 2 * P₁ + R ≠ 0) (h₂ : c ^ 2 * P₂ + R ≠ 0) :
    riccatiMap a c Q R P₁ - riccatiMap a c Q R P₂
      = a ^ 2 * R ^ 2 * (P₁ - P₂) / ((c ^ 2 * P₁ + R) * (c ^ 2 * P₂ + R)) := by
  have := filtPart_sub (c := c) h₁ h₂
  unfold riccatiMap
  rw [show a ^ 2 * filtPart c R P₁ + Q - (a ^ 2 * filtPart c R P₂ + Q)
    = a ^ 2 * (filtPart c R P₁ - filtPart c R P₂) by ring, this]
  ring

/-- Filtering helps: the Riccati map lies below the open-loop predict step. -/
theorem riccatiMap_le_predVar {a c Q R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) :
    riccatiMap a c Q R P ≤ predVar a Q P := by
  unfold riccatiMap predVar
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 (filtPart_le (c := c) hP hR))]

/-- Observability bound: the Riccati map is bounded uniformly in P (even for |a| >= 1). -/
theorem riccatiMap_lt_bound {a c Q R P : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hP : 0 ≤ P) (hR : 0 < R) :
    riccatiMap a c Q R P < a ^ 2 * (R / c ^ 2) + Q := by
  unfold riccatiMap
  nlinarith [mul_pos (sq_pos_of_ne ha) (sub_pos.2 (filtPart_lt_R_div hc hP hR))]

/-! ### Random walk plus noise (a = c = 1) -/

/-- Positive DARE root for a = c = 1: (Q + sqrt(Q^2 + 4 Q R)) / 2. -/
def dareRoot (Q R : ℝ) : ℝ := (Q + Real.sqrt (Q ^ 2 + 4 * Q * R)) / 2

theorem sqrt_disc_sq {Q R : ℝ} (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    Real.sqrt (Q ^ 2 + 4 * Q * R) ^ 2 = Q ^ 2 + 4 * Q * R :=
  Real.sq_sqrt (by positivity)

theorem Q_lt_sqrt_disc {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : Q < Real.sqrt (Q ^ 2 + 4 * Q * R) :=
  (Real.lt_sqrt hQ.le).2 (by nlinarith [mul_pos hQ hR])

theorem dareRoot_sq {Q R : ℝ} (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    dareRoot Q R ^ 2 = Q * dareRoot Q R + Q * R := by
  have h := sqrt_disc_sq hQ hR
  unfold dareRoot; nlinarith [h]

theorem dareRoot_gt_Q {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : Q < dareRoot Q R := by
  have := Q_lt_sqrt_disc hQ hR
  unfold dareRoot; linarith

theorem dareRoot_pos {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : 0 < dareRoot Q R :=
  hQ.trans (dareRoot_gt_Q hQ hR)

theorem dareRoot_lt {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : dareRoot Q R < Q + R := by
  have h : Real.sqrt (Q ^ 2 + 4 * Q * R) < Q + 2 * R :=
    (Real.sqrt_lt' (by positivity)).2 (by nlinarith [mul_pos hR hR])
  unfold dareRoot; linarith

theorem dareRoot_sq_gt {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : Q * R < dareRoot Q R ^ 2 := by
  rw [dareRoot_sq hQ.le hR.le]; nlinarith [dareRoot_pos hQ hR]

theorem riccatiMap_rw (Q R P : ℝ) : riccatiMap 1 1 Q R P = P * R / (P + R) + Q := by
  unfold riccatiMap filtPart; ring

/-- Fixed-point equation for a = c = 1 is the quadratic P^2 - Q P - Q R = 0. -/
theorem riccati_rw_fixed_iff {Q R P : ℝ} (hS : P + R ≠ 0) :
    riccatiMap 1 1 Q R P = P ↔ P ^ 2 = Q * P + Q * R := by
  rw [riccatiMap_rw, div_add' _ _ _ hS, div_eq_iff hS]
  constructor <;> intro h <;> nlinarith [h]

theorem dareRoot_fixed {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    riccatiMap 1 1 Q R (dareRoot Q R) = dareRoot Q R := by
  have hD := dareRoot_pos hQ hR
  rw [riccati_rw_fixed_iff (by positivity)]
  exact dareRoot_sq hQ.le hR.le

/-- Uniqueness of the positive fixed point. -/
theorem dareRoot_unique {Q R P : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hP : 0 < P)
    (hfix : riccatiMap 1 1 Q R P = P) : P = dareRoot Q R := by
  have hP2 := (riccati_rw_fixed_iff (by positivity)).1 hfix
  have hD2 := dareRoot_sq hQ.le hR.le
  have hDQ := dareRoot_gt_Q hQ hR
  have h : (P - dareRoot Q R) * (P + dareRoot Q R - Q) = 0 := by linear_combination hP2 - hD2
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

/-- Steady-state filtered variance P_{t|t} = P_inf - Q. -/
theorem steady_filtVar {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    updVar 1 R (dareRoot Q R) = dareRoot Q R - Q := by
  have h := dareRoot_fixed hQ hR
  have hD := dareRoot_pos hQ hR
  rw [riccatiMap_eq_pred_upd (by positivity), predVar_one] at h
  linarith

theorem steady_filtVar_pos {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : 0 < dareRoot Q R - Q := by
  linarith [dareRoot_gt_Q hQ hR]

/-- Steady-state Kalman gain. -/
def kInf (Q R : ℝ) : ℝ := kalmanGain 1 R (dareRoot Q R)

theorem kInf_eq (Q R : ℝ) : kInf Q R = dareRoot Q R / (dareRoot Q R + R) := by
  unfold kInf kalmanGain; ring

theorem kInf_pos {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : 0 < kInf Q R := by
  have := dareRoot_pos hQ hR
  rw [kInf_eq]; positivity

theorem kInf_lt_one {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : kInf Q R < 1 := by
  have := dareRoot_pos hQ hR
  rw [kInf_eq, div_lt_one (by positivity)]; linarith

/-- Steady-state filtered variance equals K_inf R. -/
theorem steady_filtVar_eq_kInf {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    updVar 1 R (dareRoot Q R) = kInf Q R * R := by
  have := dareRoot_pos hQ hR
  rw [updVar_one (by positivity), kInf_eq]; ring

theorem kInf_eq_ratio {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) : kInf Q R = (dareRoot Q R - Q) / R := by
  rw [← steady_filtVar hQ hR, steady_filtVar_eq_kInf hQ hR]; field_simp

/-- K_inf solves K^2 + q K - q = 0 with q = Q / R. -/
theorem kInf_quad {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    kInf Q R ^ 2 + (Q / R) * kInf Q R - Q / R = 0 := by
  have hD2 := dareRoot_sq hQ.le hR.le
  rw [kInf_eq_ratio hQ hR]
  field_simp
  linear_combination hD2

/-- Positive-root uniqueness for K^2 + q K - q = 0. -/
theorem gain_quad_unique {q K₁ K₂ : ℝ} (hq : 0 ≤ q) (h₁ : 0 < K₁) (h₂ : 0 < K₂)
    (e₁ : K₁ ^ 2 + q * K₁ - q = 0) (e₂ : K₂ ^ 2 + q * K₂ - q = 0) : K₁ = K₂ := by
  have h : (K₁ - K₂) * (K₁ + K₂ + q) = 0 := by linear_combination e₁ - e₂
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

/-- Closed form K_inf = (-q + sqrt(q^2 + 4 q)) / 2 with q = Q / R. -/
theorem kInf_closed {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    kInf Q R = (-(Q / R) + Real.sqrt ((Q / R) ^ 2 + 4 * (Q / R))) / 2 := by
  have hq : 0 < Q / R := div_pos hQ hR
  have hs := Real.sq_sqrt (show 0 ≤ (Q / R) ^ 2 + 4 * (Q / R) by positivity)
  have hlt : Q / R < Real.sqrt ((Q / R) ^ 2 + 4 * (Q / R)) :=
    (Real.lt_sqrt hq.le).2 (by linarith)
  refine gain_quad_unique hq.le (kInf_pos hQ hR) (by linarith) (kInf_quad hQ hR) ?_
  nlinarith [hs]

/-- The steady-state gain is strictly increasing in the signal-to-noise ratio Q / R. -/
theorem kInf_strictMono_snr {Q₁ R₁ Q₂ R₂ : ℝ} (hQ₁ : 0 < Q₁) (hR₁ : 0 < R₁) (hQ₂ : 0 < Q₂)
    (hR₂ : 0 < R₂) (h : Q₁ / R₁ < Q₂ / R₂) : kInf Q₁ R₁ < kInf Q₂ R₂ := by
  have e₁ := kInf_quad hQ₁ hR₁
  have e₂ := kInf_quad hQ₂ hR₂
  have k₁ := kInf_pos hQ₁ hR₁
  have k₂ := kInf_pos hQ₂ hR₂
  have l₂ := kInf_lt_one hQ₂ hR₂
  have hq₁ : 0 < Q₁ / R₁ := div_pos hQ₁ hR₁
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hq₁.le (sub_nonneg.2 hc), mul_pos (sub_pos.2 h) (sub_pos.2 l₂),
    mul_nonneg (sub_nonneg.2 hc) (add_pos k₁ k₂).le]

/-- Steady-state filter = EWMA with smoothing parameter K_inf. -/
theorem steady_ewma {Q R : ℝ} (m y : ℝ) :
    updMean 1 R m (dareRoot Q R) y = (1 - kInf Q R) * m + kInf Q R * y := by
  rw [updMean_one]; rfl

/-- Exponentially weighted moving average. -/
def ewma (α m₀ : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => m₀
  | n + 1 => (1 - α) * ewma α m₀ y n + α * y n

theorem ewma_succ (α m₀ : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    ewma α m₀ y (n + 1) = (1 - α) * ewma α m₀ y n + α * y n := rfl

/-- Running the steady-state Kalman filter is exactly the EWMA recursion. -/
theorem ewma_steady_filter (Q R m₀ : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    ewma (kInf Q R) m₀ y (n + 1) = updMean 1 R (ewma (kInf Q R) m₀ y n) (dareRoot Q R) (y n) := by
  rw [ewma_succ, steady_ewma]

/-- Constant input: geometric approach to the level. -/
theorem ewma_const (α m₀ v : ℝ) (n : ℕ) :
    ewma α m₀ (fun _ => v) n = v + (1 - α) ^ n * (m₀ - v) := by
  induction n with
  | zero => simp [ewma]
  | succ n ih => rw [ewma_succ, ih]; ring

theorem ewma_const_tendsto {α : ℝ} (h0 : 0 < α) (h1 : α < 2) (m₀ v : ℝ) :
    Tendsto (fun n => ewma α m₀ (fun _ => v) n) atTop (𝓝 v) := by
  have habs : |1 - α| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const (m₀ - v)).const_add v
  rw [zero_mul, add_zero] at h
  exact h.congr (fun n => (ewma_const α m₀ v n).symm)

/-- The EWMA forgets its initial condition geometrically. -/
theorem ewma_init_diff (α m₀ m₁ : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    ewma α m₀ y n - ewma α m₁ y n = (1 - α) ^ n * (m₀ - m₁) := by
  induction n with
  | zero => simp [ewma]
  | succ n ih =>
    rw [ewma_succ, ewma_succ]
    rw [show (1 - α) * ewma α m₀ y n + α * y n - ((1 - α) * ewma α m₁ y n + α * y n)
      = (1 - α) * (ewma α m₀ y n - ewma α m₁ y n) by ring, ih]
    ring

/-- The EWMA is a weighted average: it lies in [lo, hi] when inputs and start do. -/
theorem ewma_mem_Icc {α m₀ lo hi : ℝ} {y : ℕ → ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hm : m₀ ∈ Icc lo hi) (hy : ∀ n, y n ∈ Icc lo hi) (n : ℕ) : ewma α m₀ y n ∈ Icc lo hi := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    rw [ewma_succ]
    obtain ⟨a1, a2⟩ := ih
    obtain ⟨b1, b2⟩ := hy n
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 a1),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 a2), mul_nonneg h0 (sub_nonneg.2 b1),
      mul_nonneg h0 (sub_nonneg.2 b2)]

/-! ### General scalar DARE -/

/-- Linear coefficient (1 - a^2) R - c^2 Q of the DARE quadratic. -/
def dareB (a c Q R : ℝ) : ℝ := (1 - a ^ 2) * R - c ^ 2 * Q

/-- Positive root of c^2 P^2 + ((1 - a^2) R - c^2 Q) P - Q R = 0. -/
def dareGen (a c Q R : ℝ) : ℝ :=
  (-dareB a c Q R + Real.sqrt (dareB a c Q R ^ 2 + 4 * c ^ 2 * Q * R)) / (2 * c ^ 2)

/-- DARE quadratic. -/
def dareQuad (a c Q R P : ℝ) : ℝ := c ^ 2 * P ^ 2 + dareB a c Q R * P - Q * R

theorem dare_disc_pos {a c Q R : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) :
    dareB a c Q R ^ 2 < dareB a c Q R ^ 2 + 4 * c ^ 2 * Q * R := by
  have := sq_pos_of_ne hc; nlinarith [mul_pos (mul_pos this hQ) hR]

theorem dare_sqrt_sq {a c Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    Real.sqrt (dareB a c Q R ^ 2 + 4 * c ^ 2 * Q * R) ^ 2 = dareB a c Q R ^ 2 + 4 * c ^ 2 * Q * R :=
  Real.sq_sqrt (by positivity)

theorem dare_b_lt_sqrt {a c Q R : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) :
    dareB a c Q R < Real.sqrt (dareB a c Q R ^ 2 + 4 * c ^ 2 * Q * R) :=
  Real.lt_sqrt_of_sq_lt (dare_disc_pos hc hQ hR)

theorem dare_neg_b_lt_sqrt {a c Q R : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) :
    -dareB a c Q R < Real.sqrt (dareB a c Q R ^ 2 + 4 * c ^ 2 * Q * R) :=
  Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; exact dare_disc_pos hc hQ hR)

theorem dareGen_pos {a c Q R : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) : 0 < dareGen a c Q R := by
  have h := dare_b_lt_sqrt (a := a) hc hQ hR
  have hc2 := sq_pos_of_ne hc
  unfold dareGen
  apply div_pos _ (by positivity)
  linarith

theorem dareGen_quad {a c Q R : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) :
    dareQuad a c Q R (dareGen a c Q R) = 0 := by
  have hs := dare_sqrt_sq (a := a) (c := c) hQ hR
  have hc2 := (sq_pos_of_ne hc).ne'
  unfold dareQuad dareGen
  set s := Real.sqrt (dareB a c Q R ^ 2 + 4 * c ^ 2 * Q * R) with hsdef
  field_simp
  linear_combination hs

/-- c^2 P_inf + dareB = (sqrt disc + dareB) / 2 > 0. -/
theorem dareGen_lin_pos {a c Q R : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) :
    0 < c ^ 2 * dareGen a c Q R + dareB a c Q R := by
  have h := dare_neg_b_lt_sqrt (a := a) hc hQ hR
  have hc2 := (sq_pos_of_ne hc).ne'
  have : c ^ 2 * dareGen a c Q R + dareB a c Q R
      = (Real.sqrt (dareB a c Q R ^ 2 + 4 * c ^ 2 * Q * R) + dareB a c Q R) / 2 := by
    unfold dareGen; field_simp; ring
  rw [this]; linarith

/-- P - r(P) = dareQuad(P) / (c^2 P + R). -/
theorem sub_riccati_eq {a c Q R P : ℝ} (hS : c ^ 2 * P + R ≠ 0) :
    P - riccatiMap a c Q R P = dareQuad a c Q R P / (c ^ 2 * P + R) := by
  rw [eq_div_iff hS]
  unfold riccatiMap filtPart dareQuad dareB
  rw [show (P - (a ^ 2 * (P * R / (c ^ 2 * P + R)) + Q)) * (c ^ 2 * P + R)
      = P * (c ^ 2 * P + R) - a ^ 2 * (P * R / (c ^ 2 * P + R) * (c ^ 2 * P + R))
        - Q * (c ^ 2 * P + R) by ring, div_mul_cancel₀ _ hS]
  ring

theorem riccati_fixed_iff {a c Q R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) :
    riccatiMap a c Q R P = P ↔ dareQuad a c Q R P = 0 := by
  have hS : 0 < c ^ 2 * P + R := by positivity
  have h := sub_riccati_eq (a := a) (Q := Q) hS.ne'
  constructor
  · intro hf
    rw [hf, sub_self] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right hS.ne'
  · intro hq
    rw [hq, zero_div] at h
    linarith

theorem dareGen_fixed {a c Q R : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) :
    riccatiMap a c Q R (dareGen a c Q R) = dareGen a c Q R :=
  (riccati_fixed_iff (dareGen_pos hc hQ hR).le hR).2 (dareGen_quad hc hQ hR)

/-- Uniqueness of the nonnegative fixed point of the general Riccati map. -/
theorem dareGen_unique {a c Q R P : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) (hP : 0 ≤ P)
    (hfix : riccatiMap a c Q R P = P) : P = dareGen a c Q R := by
  have e₁ := (riccati_fixed_iff hP hR).1 hfix
  have e₂ := dareGen_quad (a := a) hc hQ hR
  have hl := dareGen_lin_pos (a := a) hc hQ hR
  have hc2 := sq_pos_of_ne hc
  unfold dareQuad at e₁ e₂
  have h : (P - dareGen a c Q R) * (c ^ 2 * (P + dareGen a c Q R) + dareB a c Q R) = 0 := by
    linear_combination e₁ - e₂
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · nlinarith [mul_nonneg hc2.le hP]

theorem dareGen_rw {Q R : ℝ} : dareGen 1 1 Q R = dareRoot Q R := by
  have hb : dareB 1 1 Q R = -Q := by unfold dareB; ring
  unfold dareGen dareRoot
  rw [hb, show (-Q) ^ 2 + 4 * (1 : ℝ) ^ 2 * Q * R = Q ^ 2 + 4 * Q * R by ring]
  ring

theorem dareGen_gt_Q {a c Q R : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) :
    Q < dareGen a c Q R := by
  have hP := dareGen_pos (a := a) hc hQ hR
  have hfix := dareGen_fixed (a := a) hc hQ hR
  have hf : 0 < filtPart c R (dareGen a c Q R) := by unfold filtPart; positivity
  unfold riccatiMap at hfix
  nlinarith [mul_pos (sq_pos_of_ne ha) hf]

/-- Bracketing from below. -/
theorem riccati_bracket_below {a c Q R P : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) (hP : 0 ≤ P)
    (h : P ≤ dareGen a c Q R) : riccatiMap a c Q R P ≤ dareGen a c Q R := by
  have := riccatiMap_mono (a := a) (c := c) (Q := Q) hR hP h
  rwa [dareGen_fixed hc hQ hR] at this

/-- Bracketing from above. -/
theorem riccati_bracket_above {a c Q R P : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R)
    (h : dareGen a c Q R ≤ P) : dareGen a c Q R ≤ riccatiMap a c Q R P := by
  have := riccatiMap_mono (a := a) (c := c) (Q := Q) hR (dareGen_pos hc hQ hR).le h
  rwa [dareGen_fixed hc hQ hR] at this

/-- Contraction rate a^2 R / (c^2 P_inf + R). -/
def contrRate (a c Q R : ℝ) : ℝ := a ^ 2 * R / (c ^ 2 * dareGen a c Q R + R)

theorem contrRate_nonneg {a c Q R : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) :
    0 ≤ contrRate a c Q R := by
  have := dareGen_pos (a := a) hc hQ hR
  unfold contrRate; positivity

theorem contrRate_lt_one {a c Q R : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) :
    contrRate a c Q R < 1 := by
  have hP := dareGen_pos (a := a) hc hQ hR
  have hfix := dareGen_fixed (a := a) hc hQ hR
  have hS : 0 < c ^ 2 * dareGen a c Q R + R := by positivity
  have h : riccatiMap a c Q R (dareGen a c Q R) = contrRate a c Q R * dareGen a c Q R + Q := by
    unfold riccatiMap filtPart contrRate; field_simp
  rw [hfix] at h
  by_contra hc1
  push Not at hc1
  nlinarith [mul_le_mul_of_nonneg_right hc1 hP.le]

/-- Contraction toward the DARE root. -/
theorem riccati_contract {a c Q R P : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) (hP : 0 ≤ P) :
    |riccatiMap a c Q R P - dareGen a c Q R| ≤ contrRate a c Q R * |P - dareGen a c Q R| := by
  have hD := dareGen_pos (a := a) hc hQ hR
  have hS : 0 < c ^ 2 * P + R := by positivity
  have hSD : 0 < c ^ 2 * dareGen a c Q R + R := by positivity
  have h := riccatiMap_sub (a := a) (Q := Q) hS.ne' hSD.ne'
  rw [dareGen_fixed hc hQ hR] at h
  rw [h, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 2 * R ^ 2),
    abs_of_pos (mul_pos hS hSD)]
  unfold contrRate
  rw [div_le_iff₀ (mul_pos hS hSD)]
  have hRS : R ≤ c ^ 2 * P + R := by nlinarith [mul_nonneg (sq_nonneg c) hP]
  have e : a ^ 2 * R / (c ^ 2 * dareGen a c Q R + R) * |P - dareGen a c Q R|
      * ((c ^ 2 * P + R) * (c ^ 2 * dareGen a c Q R + R))
      = a ^ 2 * R * |P - dareGen a c Q R| * (c ^ 2 * P + R) := by
    field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_left hRS
    (by positivity : (0 : ℝ) ≤ a ^ 2 * R * |P - dareGen a c Q R|)
  nlinarith [this]

theorem riccati_iter_nonneg {a c Q R P : ℝ} (hR : 0 < R) (hQ : 0 ≤ Q) (hP : 0 ≤ P) (n : ℕ) :
    0 ≤ (riccatiMap a c Q R)^[n] P := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hQ.trans (riccatiMap_ge_Q ih hR)

/-- Geometric convergence bound for the Riccati iteration. -/
theorem riccati_iter_bound {a c Q R P : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) (hP : 0 ≤ P)
    (n : ℕ) : |(riccatiMap a c Q R)^[n] P - dareGen a c Q R|
      ≤ contrRate a c Q R ^ n * |P - dareGen a c Q R| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc |riccatiMap a c Q R ((riccatiMap a c Q R)^[n] P) - dareGen a c Q R|
        ≤ contrRate a c Q R * |(riccatiMap a c Q R)^[n] P - dareGen a c Q R| :=
          riccati_contract hc hQ hR (riccati_iter_nonneg hR hQ.le hP n)
      _ ≤ contrRate a c Q R * (contrRate a c Q R ^ n * |P - dareGen a c Q R|) :=
          mul_le_mul_of_nonneg_left ih (contrRate_nonneg hc hQ hR)
      _ = contrRate a c Q R ^ (n + 1) * |P - dareGen a c Q R| := by ring

/-- The Riccati iteration converges to the DARE root from every P_0 >= 0. -/
theorem riccati_iter_tendsto {a c Q R P : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) (hP : 0 ≤ P) :
    Tendsto (fun n => (riccatiMap a c Q R)^[n] P) atTop (𝓝 (dareGen a c Q R)) := by
  have hlim : Tendsto (fun n : ℕ => contrRate a c Q R ^ n * |P - dareGen a c Q R|) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (contrRate_nonneg (a := a) hc hQ hR)
      (contrRate_lt_one hc hQ hR)).mul_const |P - dareGen a c Q R|
    rwa [zero_mul] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [Real.norm_eq_abs]
  exact riccati_iter_bound hc hQ hR hP n

/-- Iterates started below the root stay below it. -/
theorem riccati_iter_below {a c Q R P : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R) (hP : 0 ≤ P)
    (h : P ≤ dareGen a c Q R) (n : ℕ) : (riccatiMap a c Q R)^[n] P ≤ dareGen a c Q R := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact riccati_bracket_below hc hQ hR (riccati_iter_nonneg hR hQ.le hP n) ih

/-- Iterates started above the root stay above it. -/
theorem riccati_iter_above {a c Q R P : ℝ} (hc : c ≠ 0) (hQ : 0 < Q) (hR : 0 < R)
    (h : dareGen a c Q R ≤ P) (n : ℕ) : dareGen a c Q R ≤ (riccatiMap a c Q R)^[n] P := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact riccati_bracket_above hc hQ hR ih

/-! ## 6. Rauch-Tung-Striebel fixed-interval smoother -/

/-- Smoother gain G = a P_filt / P_pred_next. -/
def rtsGain (a Pf Ppn : ℝ) : ℝ := a * Pf / Ppn

/-- Smoothed mean m_filt + G (m_smooth_next - m_pred_next). -/
def rtsMean (mf G msn mpn : ℝ) : ℝ := mf + G * (msn - mpn)

/-- Smoothed variance P_filt + G^2 (P_smooth_next - P_pred_next). -/
def rtsVar (Pf G Psn Ppn : ℝ) : ℝ := Pf + G ^ 2 * (Psn - Ppn)

/-- Exact decomposition P_s = P_f Q / (a^2 P_f + Q) + G^2 P_s_next. -/
theorem rts_decomp {a Q Pf Psn : ℝ} (hPp : a ^ 2 * Pf + Q ≠ 0) :
    rtsVar Pf (rtsGain a Pf (a ^ 2 * Pf + Q)) Psn (a ^ 2 * Pf + Q)
      = Pf * Q / (a ^ 2 * Pf + Q) + rtsGain a Pf (a ^ 2 * Pf + Q) ^ 2 * Psn := by
  unfold rtsVar rtsGain
  generalize hSg : a ^ 2 * Pf + Q = S at hPp ⊢
  have hQ : Q = S - a ^ 2 * Pf := by linarith
  subst hQ
  field_simp
  ring

/-- Smoothing keeps the variance nonnegative. -/
theorem rtsVar_nonneg {a Q Pf Psn : ℝ} (hPf : 0 ≤ Pf) (hQ : 0 ≤ Q) (hPsn : 0 ≤ Psn)
    (hPp : 0 < a ^ 2 * Pf + Q) :
    0 ≤ rtsVar Pf (rtsGain a Pf (a ^ 2 * Pf + Q)) Psn (a ^ 2 * Pf + Q) := by
  rw [rts_decomp hPp.ne']; positivity

/-- Smoothing never increases the variance. -/
theorem rtsVar_le {Pf G Psn Ppn : ℝ} (h : Psn ≤ Ppn) : rtsVar Pf G Psn Ppn ≤ Pf := by
  unfold rtsVar; nlinarith [mul_nonneg (sq_nonneg G) (sub_nonneg.2 h)]

theorem rtsVar_lt {Pf G Psn Ppn : ℝ} (hG : G ≠ 0) (h : Psn < Ppn) : rtsVar Pf G Psn Ppn < Pf := by
  unfold rtsVar; nlinarith [mul_pos (sq_pos_of_ne hG) (sub_pos.2 h)]

theorem rtsGain_ne_zero {a Pf Ppn : ℝ} (ha : a ≠ 0) (hPf : 0 < Pf) (hPp : 0 < Ppn) :
    rtsGain a Pf Ppn ≠ 0 :=
  div_ne_zero (mul_ne_zero ha hPf.ne') hPp.ne'

/-- Fundamental RTS sandwich 0 <= P_s <= P_f. -/
theorem rts_sandwich {a Q Pf Psn : ℝ} (hPf : 0 ≤ Pf) (hQ : 0 ≤ Q) (hPsn : 0 ≤ Psn)
    (hPp : 0 < a ^ 2 * Pf + Q) (h : Psn ≤ a ^ 2 * Pf + Q) :
    0 ≤ rtsVar Pf (rtsGain a Pf (a ^ 2 * Pf + Q)) Psn (a ^ 2 * Pf + Q)
      ∧ rtsVar Pf (rtsGain a Pf (a ^ 2 * Pf + Q)) Psn (a ^ 2 * Pf + Q) ≤ Pf :=
  ⟨rtsVar_nonneg hPf hQ hPsn hPp, rtsVar_le h⟩

/-- Strict reduction when the next smoothed variance is strictly below the prediction. -/
theorem rts_strict {a Q Pf Psn : ℝ} (ha : a ≠ 0) (hPf : 0 < Pf) (hQ : 0 ≤ Q)
    (h : Psn < a ^ 2 * Pf + Q) :
    rtsVar Pf (rtsGain a Pf (a ^ 2 * Pf + Q)) Psn (a ^ 2 * Pf + Q) < Pf := by
  have hPp : 0 < a ^ 2 * Pf + Q := by have := sq_pos_of_ne ha; positivity
  exact rtsVar_lt (rtsGain_ne_zero ha hPf hPp) h

theorem rtsVar_terminal (Pf G Ppn : ℝ) : rtsVar Pf G Ppn Ppn = Pf := by unfold rtsVar; ring

theorem rtsMean_terminal (mf G mpn : ℝ) : rtsMean mf G mpn mpn = mf := by unfold rtsMean; ring

theorem rtsGain_Q_zero {a Pf : ℝ} (ha : a ≠ 0) (hPf : Pf ≠ 0) : rtsGain a Pf (a ^ 2 * Pf) = 1 / a := by
  unfold rtsGain; field_simp

/-- Zero process noise: P_s = P_s_next / a^2. -/
theorem rtsVar_Q_zero {a Pf Psn : ℝ} (ha : a ≠ 0) (hPf : Pf ≠ 0) :
    rtsVar Pf (rtsGain a Pf (a ^ 2 * Pf)) Psn (a ^ 2 * Pf) = Psn / a ^ 2 := by
  rw [rtsGain_Q_zero ha hPf]; unfold rtsVar; field_simp; ring

/-- The smoothed variance never drops below the floor P_f Q / (a^2 P_f + Q). -/
theorem rtsVar_ge_floor {a Q Pf Psn : ℝ} (hPsn : 0 ≤ Psn) (hPp : 0 < a ^ 2 * Pf + Q) :
    Pf * Q / (a ^ 2 * Pf + Q) ≤ rtsVar Pf (rtsGain a Pf (a ^ 2 * Pf + Q)) Psn (a ^ 2 * Pf + Q) := by
  rw [rts_decomp hPp.ne']; nlinarith [mul_nonneg (sq_nonneg (rtsGain a Pf (a ^ 2 * Pf + Q))) hPsn]

theorem rtsVar_mono_Psn {Pf G Psn₁ Psn₂ Ppn : ℝ} (h : Psn₁ ≤ Psn₂) :
    rtsVar Pf G Psn₁ Ppn ≤ rtsVar Pf G Psn₂ Ppn := by
  unfold rtsVar; nlinarith [mul_nonneg (sq_nonneg G) (sub_nonneg.2 h)]

theorem rtsVar_reduction (Pf G Psn Ppn : ℝ) : Pf - rtsVar Pf G Psn Ppn = G ^ 2 * (Ppn - Psn) := by
  unfold rtsVar; ring

theorem rtsVar_eq_filt_iff {Pf G Psn Ppn : ℝ} (hG : G ≠ 0) : rtsVar Pf G Psn Ppn = Pf ↔ Psn = Ppn := by
  unfold rtsVar
  constructor
  · intro h
    have h1 : G ^ 2 * (Psn - Ppn) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h2) hG
    · linarith
  · intro h; rw [h]; ring

/-- 0 <= a G < 1 for the smoother gain when Q > 0. -/
theorem a_rtsGain_bounds {a Q Pf : ℝ} (hPf : 0 ≤ Pf) (hQ : 0 < Q) :
    0 ≤ a * rtsGain a Pf (a ^ 2 * Pf + Q) ∧ a * rtsGain a Pf (a ^ 2 * Pf + Q) < 1 := by
  have hPp : 0 < a ^ 2 * Pf + Q := by positivity
  have e : a * rtsGain a Pf (a ^ 2 * Pf + Q) = a ^ 2 * Pf / (a ^ 2 * Pf + Q) := by
    unfold rtsGain; ring
  rw [e]
  exact ⟨by positivity, (div_lt_one hPp).2 (by linarith)⟩

theorem rtsGain_rw (Pf Q : ℝ) : rtsGain 1 Pf (predVar 1 Q Pf) = Pf / (Pf + Q) := by
  unfold rtsGain predVar; ring

/-- Random walk: the smoothed mean is a convex combination of filtered and next smoothed means. -/
theorem rtsMean_rw (mf G msn : ℝ) : rtsMean mf G msn (predMean 1 mf) = (1 - G) * mf + G * msn := by
  unfold rtsMean predMean; ring

theorem rtsMean_shift (mf G msn mpn d : ℝ) :
    rtsMean (mf + d) G (msn + d) (mpn + d) = rtsMean mf G msn mpn + d := by
  unfold rtsMean; ring

/-! ## 7. Prediction-error decomposition and innovation log-likelihood -/

/-- Gaussian log-likelihood of one innovation nu with variance S. -/
def innovLogLik (S ν : ℝ) : ℝ := -(1 / 2) * (Real.log (2 * Real.pi * S) + ν ^ 2 / S)

/-- Total log-likelihood by the prediction-error decomposition. -/
def totalLogLik {T : ℕ} (S ν : Fin T → ℝ) : ℝ := ∑ t, innovLogLik (S t) (ν t)

/-- Normalised innovation squared. -/
def nis (S ν : ℝ) : ℝ := ν ^ 2 / S

theorem innovLogLik_split {S : ℝ} (hS : 0 < S) (ν : ℝ) :
    innovLogLik S ν = -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log S - ν ^ 2 / (2 * S) := by
  unfold innovLogLik
  rw [Real.log_mul (by positivity) hS.ne']
  ring

/-- A zero residual is the most likely one. -/
theorem innovLogLik_le_zero_resid {S : ℝ} (hS : 0 < S) (ν : ℝ) : innovLogLik S ν ≤ innovLogLik S 0 := by
  unfold innovLogLik
  have h := div_nonneg (sq_nonneg ν) hS.le
  have h0 : (0 : ℝ) ^ 2 / S = 0 := by simp
  rw [h0]; linarith

theorem innovLogLik_lt_zero_resid {S ν : ℝ} (hS : 0 < S) (hν : ν ≠ 0) :
    innovLogLik S ν < innovLogLik S 0 := by
  unfold innovLogLik
  have h := div_pos (sq_pos_of_ne hν) hS
  have h0 : (0 : ℝ) ^ 2 / S = 0 := by simp
  rw [h0]; linarith

/-- S = nu^2 maximises the one-step innovation log-likelihood. -/
theorem innovLogLik_max {S ν : ℝ} (hS : 0 < S) (hν : ν ≠ 0) :
    innovLogLik S ν ≤ innovLogLik (ν ^ 2) ν := by
  have hν2 := sq_pos_of_ne hν
  rw [innovLogLik_split hS, innovLogLik_split hν2]
  have hx : 0 < ν ^ 2 / S := div_pos hν2 hS
  have hlog := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div hν2.ne' hS.ne'] at hlog
  have e : ν ^ 2 / (2 * ν ^ 2) = 1 / 2 := by rw [div_eq_iff (by positivity)]; ring
  have e2 : ν ^ 2 / (2 * S) = (ν ^ 2 / S) / 2 := by ring
  rw [e, e2]; linarith

/-- The maximiser is unique. -/
theorem innovLogLik_max_strict {S ν : ℝ} (hS : 0 < S) (hν : ν ≠ 0) (hne : S ≠ ν ^ 2) :
    innovLogLik S ν < innovLogLik (ν ^ 2) ν := by
  have hν2 := sq_pos_of_ne hν
  rw [innovLogLik_split hS, innovLogLik_split hν2]
  have hx : 0 < ν ^ 2 / S := div_pos hν2 hS
  have hx1 : ν ^ 2 / S ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq hS.ne'] at h; exact hne h.symm
  have hlog := Real.log_lt_sub_one_of_pos hx hx1
  rw [Real.log_div hν2.ne' hS.ne'] at hlog
  have e : ν ^ 2 / (2 * ν ^ 2) = 1 / 2 := by rw [div_eq_iff (by positivity)]; ring
  have e2 : ν ^ 2 / (2 * S) = (ν ^ 2 / S) / 2 := by ring
  rw [e, e2]; linarith

theorem innovLogLik_at_max {ν : ℝ} (hν : ν ≠ 0) :
    innovLogLik (ν ^ 2) ν = -(1 / 2) * (Real.log (2 * Real.pi * ν ^ 2) + 1) := by
  unfold innovLogLik; rw [div_self (sq_pos_of_ne hν).ne']

/-- Derivative of the innovation log-likelihood in S. -/
theorem innovLogLik_hasDerivAt {S : ℝ} (hS : 0 < S) (ν : ℝ) :
    HasDerivAt (fun s => innovLogLik s ν) (-(1 / 2) * (1 / S - ν ^ 2 / S ^ 2)) S := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) S := by
    simpa using (hasDerivAt_id S).const_mul (2 * Real.pi)
  have h2 := h1.log (by positivity)
  have h3 : HasDerivAt (fun s : ℝ => ν ^ 2 / s) (-(ν ^ 2) / S ^ 2) S := by
    have := (hasDerivAt_inv hS.ne').const_mul (ν ^ 2)
    convert this using 1
    · funext s; exact div_eq_mul_inv _ _
    · ring
  have h4 := (h2.add h3).const_mul (-(1 / 2))
  convert h4 using 1
  · funext s; rfl
  · rw [div_mul_eq_div_div, div_self hπ]; ring

/-- The derivative vanishes exactly at the maximiser S = nu^2. -/
theorem innovLogLik_deriv_zero {ν : ℝ} (hν : ν ≠ 0) :
    -(1 / 2) * (1 / ν ^ 2 - ν ^ 2 / (ν ^ 2) ^ 2) = 0 := by
  rw [sq (ν ^ 2), div_mul_eq_div_div, div_self (sq_pos_of_ne hν).ne', sub_self, mul_zero]

/-- Rescaling (S, nu) -> (c^2 S, c nu) shifts the log-likelihood by the Jacobian -log |c|. -/
theorem innovLogLik_scale {c S : ℝ} (hc : c ≠ 0) (hS : 0 < S) (ν : ℝ) :
    innovLogLik (c ^ 2 * S) (c * ν) = innovLogLik S ν - Real.log |c| := by
  unfold innovLogLik
  rw [Real.log_abs, show 2 * Real.pi * (c ^ 2 * S) = c ^ 2 * (2 * Real.pi * S) by ring,
    Real.log_mul (sq_pos_of_ne hc).ne' (by positivity), Real.log_pow,
    show (c * ν) ^ 2 / (c ^ 2 * S) = ν ^ 2 / S by
      rw [mul_pow]; exact mul_div_mul_left _ _ (sq_pos_of_ne hc).ne']
  push_cast; ring

theorem totalLogLik_const {T : ℕ} (S : ℝ) (ν : Fin T → ℝ) :
    totalLogLik (fun _ => S) ν = -(1 / 2) * (T * Real.log (2 * Real.pi * S) + (∑ t, ν t ^ 2) / S) := by
  unfold totalLogLik innovLogLik
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_div]

theorem totalLogLik_zero (S ν : Fin 0 → ℝ) : totalLogLik S ν = 0 := by
  unfold totalLogLik; simp

/-- With a common variance, S_hat = (1 / T) sum nu_t^2 maximises the total log-likelihood. -/
theorem totalLogLik_max {T : ℕ} (hT : 0 < T) (ν : Fin T → ℝ) (hA : 0 < ∑ t, ν t ^ 2) {S : ℝ}
    (hS : 0 < S) :
    totalLogLik (fun _ => S) ν ≤ totalLogLik (fun _ => (∑ t, ν t ^ 2) / T) ν := by
  rw [totalLogLik_const, totalLogLik_const]
  set A := ∑ t, ν t ^ 2 with hAdef
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hσ : 0 < A / T := div_pos hA hTr
  have hx : 0 < (A / T) / S := div_pos hσ hS
  have hlog := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div hσ.ne' hS.ne'] at hlog
  rw [Real.log_mul (by positivity) hS.ne', Real.log_mul (by positivity) hσ.ne']
  have e1 : A / (A / T) = T := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hA.ne']
  have e2 : A / S = T * ((A / T) / S) := by field_simp
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left hlog hTr.le]

/-- The maximiser is unique. -/
theorem totalLogLik_max_strict {T : ℕ} (hT : 0 < T) (ν : Fin T → ℝ) (hA : 0 < ∑ t, ν t ^ 2) {S : ℝ}
    (hS : 0 < S) (hne : S ≠ (∑ t, ν t ^ 2) / T) :
    totalLogLik (fun _ => S) ν < totalLogLik (fun _ => (∑ t, ν t ^ 2) / T) ν := by
  rw [totalLogLik_const, totalLogLik_const]
  set A := ∑ t, ν t ^ 2 with hAdef
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hσ : 0 < A / T := div_pos hA hTr
  have hx : 0 < (A / T) / S := div_pos hσ hS
  have hx1 : (A / T) / S ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq hS.ne'] at h; exact hne h.symm
  have hlog := Real.log_lt_sub_one_of_pos hx hx1
  rw [Real.log_div hσ.ne' hS.ne'] at hlog
  rw [Real.log_mul (by positivity) hS.ne', Real.log_mul (by positivity) hσ.ne']
  have e1 : A / (A / T) = T := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hA.ne']
  have e2 : A / S = T * ((A / T) / S) := by field_simp
  rw [e1, e2]
  nlinarith [mul_lt_mul_of_pos_left hlog hTr]

theorem nis_nonneg {S : ℝ} (hS : 0 ≤ S) (ν : ℝ) : 0 ≤ nis S ν := by unfold nis; positivity

theorem nis_eq_zero_iff {S : ℝ} (hS : 0 < S) (ν : ℝ) : nis S ν = 0 ↔ ν = 0 := by
  unfold nis
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact (pow_eq_zero_iff two_ne_zero).mp h
    · exact absurd h hS.ne'
  · intro h; left; rw [h]; ring

theorem nis_scale {c : ℝ} (hc : c ≠ 0) (S ν : ℝ) : nis (c ^ 2 * S) (c * ν) = nis S ν := by
  unfold nis; rw [mul_pow]; exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

theorem nis_eq_one_iff {S : ℝ} (hS : 0 < S) (ν : ℝ) : nis S ν = 1 ↔ S = ν ^ 2 := by
  unfold nis; rw [div_eq_one_iff_eq hS.ne', eq_comm]

/-- NIS of the Kalman innovation y - c m with S = c^2 P + R. -/
theorem nis_innov_le {c R P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) (m y : ℝ) :
    nis (innovVar c R P) (y - c * m) ≤ (y - c * m) ^ 2 / R := by
  unfold nis
  exact div_le_div_of_nonneg_left (sq_nonneg _) hR (innovVar_ge_R hP)

/-! ## 8. Multivariate Joseph form: symmetry and PSD for every gain -/

section Multivariate

open Matrix

variable {p q : ℕ}

/-- Multivariate Joseph form (I - K H) P (I - K H)^T + K R K^T. -/
def mvJoseph (P : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (H : Matrix (Fin q) (Fin p) ℝ) (K : Matrix (Fin p) (Fin q) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ

/-- Congruence: v^T (A M A^T) v = (A^T v)^T M (A^T v). -/
theorem quad_congr {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (M : Matrix (Fin b) (Fin b) ℝ)
    (v : Fin a → ℝ) : v ⬝ᵥ ((A * M * Aᵀ) *ᵥ v) = (Aᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Aᵀ *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v A, mulVec_transpose]

theorem psd_congr {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) {M : Matrix (Fin b) (Fin b) ℝ}
    (hM : ∀ w, 0 ≤ w ⬝ᵥ (M *ᵥ w)) (v : Fin a → ℝ) : 0 ≤ v ⬝ᵥ ((A * M * Aᵀ) *ᵥ v) := by
  rw [quad_congr]; exact hM _

/-- The Joseph form is positive semidefinite for EVERY gain K. -/
theorem mvJoseph_psd (P : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (H : Matrix (Fin q) (Fin p) ℝ) (K : Matrix (Fin p) (Fin q) ℝ)
    (hP : ∀ v, 0 ≤ v ⬝ᵥ (P *ᵥ v)) (hR : ∀ w, 0 ≤ w ⬝ᵥ (R *ᵥ w)) (v : Fin p → ℝ) :
    0 ≤ v ⬝ᵥ (mvJoseph P R H K *ᵥ v) := by
  unfold mvJoseph
  rw [add_mulVec, dotProduct_add]
  exact add_nonneg (psd_congr _ hP v) (psd_congr _ hR v)

/-- The Joseph form is symmetric for every gain K. -/
theorem mvJoseph_symm {P : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin q) (Fin q) ℝ}
    (H : Matrix (Fin q) (Fin p) ℝ) (K : Matrix (Fin p) (Fin q) ℝ) (hP : Pᵀ = P) (hR : Rᵀ = R) :
    (mvJoseph P R H K)ᵀ = mvJoseph P R H K := by
  unfold mvJoseph
  simp only [transpose_add, transpose_mul, transpose_transpose, hP, hR, Matrix.mul_assoc]

theorem mvJoseph_zero_gain (P : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (H : Matrix (Fin q) (Fin p) ℝ) : mvJoseph P R H 0 = P := by
  simp [mvJoseph]

/-- For p = m = 1 the matrix Joseph form is the scalar Joseph form. -/
theorem mvJoseph_scalar (c R P K : ℝ) :
    mvJoseph !![P] !![R] !![c] !![K] 0 0 = josephVar c R P K := by
  simp [mvJoseph, josephVar, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMul, dotProduct]
  ring

/-- Expansion P - K H P - P H^T K^T + K (H P H^T + R) K^T. -/
theorem mvJoseph_expand (P : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin q) (Fin q) ℝ)
    (H : Matrix (Fin q) (Fin p) ℝ) (K : Matrix (Fin p) (Fin q) ℝ) :
    mvJoseph P R H K = P - K * H * P - P * Hᵀ * Kᵀ + K * (H * P * Hᵀ + R) * Kᵀ := by
  unfold mvJoseph
  rw [transpose_sub, transpose_one, transpose_mul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- Under the normal equation K (H P H^T + R) = P H^T the Joseph form collapses to (I - K H) P. -/
theorem mvJoseph_normal {P : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin q) (Fin q) ℝ}
    {H : Matrix (Fin q) (Fin p) ℝ} {K : Matrix (Fin p) (Fin q) ℝ}
    (hK : K * (H * P * Hᵀ + R) = P * Hᵀ) : mvJoseph P R H K = (1 - K * H) * P := by
  rw [mvJoseph_expand, hK, Matrix.sub_mul, Matrix.one_mul]
  abel

theorem innovCov_symm {P : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin q) (Fin q) ℝ}
    (H : Matrix (Fin q) (Fin p) ℝ) (hP : Pᵀ = P) (hR : Rᵀ = R) :
    (H * P * Hᵀ + R)ᵀ = H * P * Hᵀ + R := by
  simp only [transpose_add, transpose_mul, transpose_transpose, hP, hR, Matrix.mul_assoc]

theorem innovCov_psd {P : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin q) (Fin q) ℝ}
    (H : Matrix (Fin q) (Fin p) ℝ) (hP : ∀ v, 0 ≤ v ⬝ᵥ (P *ᵥ v)) (hR : ∀ w, 0 ≤ w ⬝ᵥ (R *ᵥ w))
    (w : Fin q → ℝ) : 0 ≤ w ⬝ᵥ ((H * P * Hᵀ + R) *ᵥ w) := by
  rw [add_mulVec, dotProduct_add]
  exact add_nonneg (psd_congr _ hP w) (hR w)

/-- Matrix MMSE decomposition: for every gain K,
J(K) = J(K0) + (K - K0) S (K - K0)^T whenever K0 solves the normal equation. -/
theorem mvJoseph_mmse {P : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin q) (Fin q) ℝ}
    {H : Matrix (Fin q) (Fin p) ℝ} {K₀ : Matrix (Fin p) (Fin q) ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R)
    (hK0 : K₀ * (H * P * Hᵀ + R) = P * Hᵀ) (K : Matrix (Fin p) (Fin q) ℝ) :
    mvJoseph P R H K = mvJoseph P R H K₀ + (K - K₀) * (H * P * Hᵀ + R) * (K - K₀)ᵀ := by
  rw [mvJoseph_expand, mvJoseph_expand]
  have hS := innovCov_symm H hP hR
  generalize hSg : H * P * Hᵀ + R = S at hS hK0 ⊢
  have hHP : H * P = S * K₀ᵀ := by
    have := congrArg Matrix.transpose hK0
    rw [transpose_mul, transpose_mul, transpose_transpose, hP, hS] at this
    exact this.symm
  rw [Matrix.mul_assoc K H P, Matrix.mul_assoc K₀ H P, hHP, ← hK0, transpose_sub]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- Matrix MMSE optimality: the normal-equation gain minimises every quadratic form of the
Joseph covariance. -/
theorem mvJoseph_optimal {P : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin q) (Fin q) ℝ}
    {H : Matrix (Fin q) (Fin p) ℝ} {K₀ : Matrix (Fin p) (Fin q) ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R)
    (hPpsd : ∀ v, 0 ≤ v ⬝ᵥ (P *ᵥ v)) (hRpsd : ∀ w, 0 ≤ w ⬝ᵥ (R *ᵥ w))
    (hK0 : K₀ * (H * P * Hᵀ + R) = P * Hᵀ) (K : Matrix (Fin p) (Fin q) ℝ) (v : Fin p → ℝ) :
    v ⬝ᵥ (mvJoseph P R H K₀ *ᵥ v) ≤ v ⬝ᵥ (mvJoseph P R H K *ᵥ v) := by
  rw [mvJoseph_mmse hP hR hK0 K, add_mulVec, dotProduct_add]
  have := psd_congr (K - K₀) (innovCov_psd H hPpsd hRpsd) v
  linarith

end Multivariate

/-! ## 9. Exact numerical checks -/

/-- Random walk + noise with Q = 2, R = 4: P_inf = 4. -/
theorem ex_dareRoot : dareRoot 2 4 = 4 := by
  unfold dareRoot
  rw [show (2 : ℝ) ^ 2 + 4 * 2 * 4 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem ex_dare_fixed : riccatiMap 1 1 2 4 4 = 4 := by unfold riccatiMap filtPart; norm_num

theorem ex_kInf : kInf 2 4 = 1 / 2 := by rw [kInf_eq, ex_dareRoot]; norm_num

theorem ex_kInf_quad : (1 / 2 : ℝ) ^ 2 + (2 / 4) * (1 / 2) - 2 / 4 = 0 := by
  have := kInf_quad (Q := 2) (R := 4) (by norm_num) (by norm_num)
  rwa [ex_kInf] at this

theorem ex_steady_filtVar : updVar 1 4 (dareRoot 2 4) = 2 := by
  rw [ex_dareRoot, updVar_one (by norm_num)]; norm_num

theorem ex_steady_precision : 1 / updVar 1 4 (dareRoot 2 4) = 1 / 4 + 1 / 4 := by
  rw [ex_dareRoot]; exact precision_one (by norm_num) (by norm_num)

theorem ex_steady_precision_value : 1 / updVar 1 4 (dareRoot 2 4) = 1 / 2 := by
  rw [ex_steady_filtVar]

theorem ex_dareGen_rw : dareGen 1 1 2 4 = 4 := by rw [dareGen_rw, ex_dareRoot]

/-- One-step update at m = 0, P = 4, c = 1, R = 4, y = 6. -/
theorem ex_innovVar : innovVar 1 4 4 = 8 := by unfold innovVar; norm_num

theorem ex_gain : kalmanGain 1 4 4 = 1 / 2 := by unfold kalmanGain; norm_num

theorem ex_updMean : updMean 1 4 0 4 6 = 3 := by unfold updMean; rw [ex_gain]; norm_num

theorem ex_updVar : updVar 1 4 4 = 2 := by unfold updVar; rw [ex_gain]; norm_num

theorem ex_joseph_opt : josephVar 1 4 4 (1 / 2) = 2 := by unfold josephVar; norm_num

theorem ex_joseph_subopt : josephVar 1 4 4 1 = 4 := by unfold josephVar; norm_num

theorem ex_joseph_gap : updVar 1 4 4 < josephVar 1 4 4 1 := by
  rw [ex_updVar, ex_joseph_subopt]; norm_num

/-- The gap 2 equals S d^2 = 8 (1/2)^2. -/
theorem ex_joseph_excess : josephVar 1 4 4 1 - updVar 1 4 4 = innovVar 1 4 4 * (1 - 1 / 2) ^ 2 := by
  rw [ex_joseph_subopt, ex_updVar, ex_innovVar]; norm_num

theorem ex_precision : 1 / updVar 1 4 4 = 1 / 4 + 1 / 4 := precision_one (by norm_num) (by norm_num)

/-- RTS at a = 1, Q = 2, P_filt = 2, P_pred_next = 4, P_smooth_next = 2. -/
theorem ex_rts_pred : predVar 1 2 2 = 4 := by unfold predVar; norm_num

theorem ex_rtsGain : rtsGain 1 2 4 = 1 / 2 := by unfold rtsGain; norm_num

theorem ex_rtsVar : rtsVar 2 (rtsGain 1 2 4) 2 4 = 3 / 2 := by
  rw [ex_rtsGain]; unfold rtsVar; norm_num

theorem ex_rts_reduction : 2 - rtsVar 2 (rtsGain 1 2 4) 2 4 = 1 / 2 := by rw [ex_rtsVar]; norm_num

theorem ex_rts_decomp : rtsVar 2 (rtsGain 1 2 4) 2 4 = 2 * 2 / 4 + (1 / 2) ^ 2 * 2 := by
  rw [ex_rtsVar]; norm_num

/-- 3-step random-walk forecast variance P + 3 Q. -/
theorem ex_fc3 (Q P : ℝ) : fcVar 1 Q P 3 = P + 3 * Q := by rw [fcVar_rw]; norm_num

/-- General DARE at a = 1/2, c = 1, Q = 7/4, R = 2: P_inf = 2 and contraction rate 1/8. -/
theorem ex_dareGen : dareGen (1 / 2) 1 (7 / 4) 2 = 2 := by
  unfold dareGen dareB
  rw [show ((1 - (1 / 2 : ℝ) ^ 2) * 2 - 1 ^ 2 * (7 / 4)) ^ 2 + 4 * 1 ^ 2 * (7 / 4) * 2 = (15 / 4) ^ 2 by
    norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem ex_dareGen_fixed : riccatiMap (1 / 2) 1 (7 / 4) 2 2 = 2 := by unfold riccatiMap filtPart; norm_num

theorem ex_contrRate : contrRate (1 / 2) 1 (7 / 4) 2 = 1 / 8 := by
  unfold contrRate; rw [ex_dareGen]; norm_num

theorem ex_repVar : repVar 4 4 3 = 1 := by
  rw [repVar_eq (by norm_num) (by norm_num)]; norm_num

theorem ex_seq_fusion : updVar 1 4 (updVar 1 4 4) = 4 / 3 := by
  rw [seq_fusion_var (by norm_num) (by norm_num) (by norm_num), updVar_one (by norm_num)]; norm_num

theorem ex_ewma : ewma (1 / 2) 0 (fun _ => 4) 2 = 3 := by rw [ewma_const]; norm_num

theorem ex_nis : nis 4 2 = 1 := by unfold nis; norm_num

theorem ex_innovLogLik_mle : innovLogLik 1 2 ≤ innovLogLik 4 2 := by
  have := innovLogLik_max (S := 1) (ν := 2) one_pos two_ne_zero
  rwa [show (2 : ℝ) ^ 2 = 4 by norm_num] at this

theorem ex_mvJoseph : mvJoseph !![(4 : ℝ)] !![4] !![1] !![1] 0 0 = 4 := by
  rw [mvJoseph_scalar, ex_joseph_subopt]

end

end StatKit.StateSpaceAndKalman
