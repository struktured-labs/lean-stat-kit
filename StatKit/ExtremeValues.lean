import Mathlib

/-!
# StatKit.ExtremeValues: order statistics, GEV max-stability, peaks-over-threshold and the Hill estimator

* finite-sample maxima / minima of i.i.d. samples: `maxCDF F n x = F x ^ n`,
  `minSurv S n x = S x ^ n` (bounds, monotonicity in `x` and `n`), the exact union upper bound
  `1 - (1 - p) ^ n ≤ n p` and the exact Bonferroni lower bound
  `n p - n (n - 1) / 2 p² ≤ 1 - (1 - p) ^ n`;
* the maximum of `n` standard exponentials, centred at `log n`, converges to the Gumbel law:
  `(1 - exp (-x) / n) ^ n → exp (-exp (-x))`;
* the three GEV max-stable families (Gumbel, Fréchet, reversed Weibull) with exact
  max-stability identities;
* peaks over threshold: exponential memorylessness, generalized Pareto (GPD) survival with exact
  Pickands / Balkema-de Haan threshold stability `S(u + y) / S(u) = GPD(ξ, β + ξ u)(y)`, the exact
  Pareto-to-GPD excess identity, and the linear GPD mean excess function;
* the Hill tail-index estimator: positivity, exact scale invariance, and the Pareto MLE
  `α̂ = 1 / hill` as the unique global maximiser of the Pareto log-likelihood;
* concrete numerical examples.
-/

namespace StatKit.ExtremeValues
open Finset Real Filter

/-! ## Finite-sample maxima and minima -/

/-- CDF of the maximum of `n` i.i.d. draws with CDF `F`. -/
def maxCDF (F : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := (F x) ^ n

/-- Survival function of the minimum of `n` i.i.d. draws with survival function `S`. -/
def minSurv (S : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := (S x) ^ n

theorem maxCDF_nonneg {F : ℝ → ℝ} (n : ℕ) {x : ℝ} (h0 : 0 ≤ F x) : 0 ≤ maxCDF F n x :=
  pow_nonneg h0 n

theorem maxCDF_le_one {F : ℝ → ℝ} (n : ℕ) {x : ℝ} (h0 : 0 ≤ F x) (h1 : F x ≤ 1) :
    maxCDF F n x ≤ 1 :=
  pow_le_one₀ h0 h1

theorem maxCDF_mono_x {F : ℝ → ℝ} (n : ℕ) (hF : Monotone F) (h0 : ∀ x, 0 ≤ F x) :
    Monotone (maxCDF F n) := fun _ _ hxy => pow_le_pow_left₀ (h0 _) (hF hxy) n

theorem maxCDF_anti_n {F : ℝ → ℝ} {x : ℝ} (h0 : 0 ≤ F x) (h1 : F x ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    maxCDF F n x ≤ maxCDF F m x :=
  pow_le_pow_of_le_one h0 h1 hmn

theorem minSurv_nonneg {S : ℝ → ℝ} (n : ℕ) {x : ℝ} (h0 : 0 ≤ S x) : 0 ≤ minSurv S n x :=
  pow_nonneg h0 n

theorem minSurv_le_one {S : ℝ → ℝ} (n : ℕ) {x : ℝ} (h0 : 0 ≤ S x) (h1 : S x ≤ 1) :
    minSurv S n x ≤ 1 :=
  pow_le_one₀ h0 h1

theorem minSurv_anti_x {S : ℝ → ℝ} (n : ℕ) (hS : Antitone S) (h0 : ∀ x, 0 ≤ S x) :
    Antitone (minSurv S n) := fun _ _ hxy => pow_le_pow_left₀ (h0 _) (hS hxy) n

theorem minSurv_anti_n {S : ℝ → ℝ} {x : ℝ} (h0 : 0 ≤ S x) (h1 : S x ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    minSurv S n x ≤ minSurv S m x :=
  pow_le_pow_of_le_one h0 h1 hmn

/-- Exact union (Boole) upper bound: `P(max exceeds) = 1 - (1 - p) ^ n ≤ n p`. -/
theorem one_sub_pow_le_mul {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    1 - (1 - p) ^ n ≤ (n : ℝ) * p := by
  have h := one_add_mul_le_pow (a := -p) (by linarith) n
  have e : (1 : ℝ) + -p = 1 - p := by ring
  rw [e] at h
  linarith

theorem nat_mul_pred_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | n
  · simp
  · push_cast
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-- Exact second-order Bonferroni lower bound for `1 - (1 - p) ^ n`. -/
theorem bonferroni_lower {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (n : ℝ) * p - ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ^ 2 ≤ 1 - (1 - p) ^ n := by
  suffices h : ∀ n : ℕ, (1 - p) ^ n ≤ 1 - (n : ℝ) * p + ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ^ 2 by
    have := h n
    linarith
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hq : 0 ≤ 1 - p := by linarith
    have hnn := nat_mul_pred_nonneg n
    have hp3 : 0 ≤ p ^ 3 := pow_nonneg hp0 3
    have step : (1 - p) ^ (n + 1) ≤
        (1 - (n : ℝ) * p + ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ^ 2) * (1 - p) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih hq
    have key : (1 - ((n + 1 : ℕ) : ℝ) * p + (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) * p ^ 2)
        - (1 - (n : ℝ) * p + ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ^ 2) * (1 - p)
        = ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ^ 3 := by
      push_cast
      ring
    have : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ^ 3 :=
      mul_nonneg (div_nonneg hnn (by norm_num)) hp3
    linarith

/-! ## Gumbel law -/

/-- Standard Gumbel CDF. -/
noncomputable def gumbelCDF (x : ℝ) : ℝ := Real.exp (-Real.exp (-x))

theorem gumbelCDF_pos (x : ℝ) : 0 < gumbelCDF x := Real.exp_pos _

theorem gumbelCDF_lt_one (x : ℝ) : gumbelCDF x < 1 := by
  unfold gumbelCDF
  rw [Real.exp_lt_one_iff]
  have := Real.exp_pos (-x)
  linarith

theorem gumbelCDF_strictMono : StrictMono gumbelCDF := by
  intro x y hxy
  unfold gumbelCDF
  rw [Real.exp_lt_exp, neg_lt_neg_iff, Real.exp_lt_exp]
  linarith

theorem gumbelCDF_zero : gumbelCDF 0 = Real.exp (-1) := by
  simp [gumbelCDF]

/-- The maximum of `n` standard exponentials minus `log n` converges in law to the Gumbel law:
`P(max ≤ x + log n) = (1 - exp (-x) / n) ^ n → exp (-exp (-x))`. -/
theorem tendsto_expMax_gumbel (x : ℝ) :
    Tendsto (fun n : ℕ => (1 - Real.exp (-x) / (n : ℝ)) ^ n) atTop (nhds (gumbelCDF x)) := by
  have h := Real.tendsto_one_add_div_pow_exp (-Real.exp (-x))
  refine h.congr (fun n => ?_)
  rw [neg_div, ← sub_eq_add_neg]

theorem exp_neg_add_log {x t : ℝ} (ht : 0 < t) :
    Real.exp (-(x + Real.log t)) = Real.exp (-x) / t := by
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log t), Real.exp_log ht, div_eq_mul_inv]

/-- Exact Gumbel max-stability (integer sample size). -/
theorem gumbel_max_stable (x : ℝ) {n : ℕ} (hn : 0 < n) :
    (gumbelCDF (x + Real.log n)) ^ n = gumbelCDF x := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold gumbelCDF
  rw [← Real.exp_nat_mul, exp_neg_add_log hn']
  congr 1
  field_simp

/-- Exact Gumbel max-stability (real power `t > 0`). -/
theorem gumbel_max_stable_rpow (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (gumbelCDF (x + Real.log t)) ^ t = gumbelCDF x := by
  unfold gumbelCDF
  rw [← Real.exp_mul, exp_neg_add_log ht]
  congr 1
  field_simp

/-! ## Fréchet law -/

/-- Fréchet CDF with shape `α` (for `x > 0`). -/
noncomputable def frechetCDF (α x : ℝ) : ℝ := Real.exp (-(x ^ (-α)))

theorem frechetCDF_pos (α x : ℝ) : 0 < frechetCDF α x := Real.exp_pos _

theorem frechetCDF_lt_one (α : ℝ) {x : ℝ} (hx : 0 < x) : frechetCDF α x < 1 := by
  unfold frechetCDF
  rw [Real.exp_lt_one_iff]
  have := Real.rpow_pos_of_pos hx (-α)
  linarith

/-- `b ^ (-c) < a ^ (-c)` for `0 < a < b` and `c > 0`. -/
theorem rpow_neg_lt_rpow_neg {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) :
    b ^ (-c) < a ^ (-c) := by
  rw [Real.rpow_neg ha.le, Real.rpow_neg (ha.trans hab).le]
  exact (inv_lt_inv₀ (Real.rpow_pos_of_pos (ha.trans hab) c) (Real.rpow_pos_of_pos ha c)).mpr
    (Real.rpow_lt_rpow ha.le hab hc)

theorem frechetCDF_strictMonoOn {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (frechetCDF α) (Set.Ioi 0) := by
  intro x hx y _ hxy
  unfold frechetCDF
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  exact rpow_neg_lt_rpow_neg hx hxy hα

/-- Exact Fréchet max-stability. -/
theorem frechet_max_stable {α x : ℝ} {n : ℕ} (hn : 0 < n) (hα : 0 < α) (hx : 0 < x) :
    (frechetCDF α ((n : ℝ) ^ (1 / α) * x)) ^ n = frechetCDF α x := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold frechetCDF
  rw [← Real.exp_nat_mul, Real.mul_rpow (Real.rpow_nonneg hn'.le _) hx.le,
    ← Real.rpow_mul hn'.le]
  have e : 1 / α * -α = -1 := by field_simp
  rw [e, Real.rpow_neg_one]
  congr 1
  field_simp

/-! ## Reversed Weibull law -/

/-- Reversed-Weibull CDF with shape `α` (for `x ≤ 0`). -/
noncomputable def weibullCDF (α x : ℝ) : ℝ := Real.exp (-((-x) ^ α))

theorem weibullCDF_pos (α x : ℝ) : 0 < weibullCDF α x := Real.exp_pos _

theorem weibullCDF_le_one (α : ℝ) {x : ℝ} (hx : x ≤ 0) : weibullCDF α x ≤ 1 := by
  unfold weibullCDF
  rw [Real.exp_le_one_iff]
  have := Real.rpow_nonneg (show (0 : ℝ) ≤ -x by linarith) α
  linarith

theorem weibullCDF_zero {α : ℝ} (hα : 0 < α) : weibullCDF α 0 = 1 := by
  unfold weibullCDF
  rw [neg_zero, Real.zero_rpow hα.ne', neg_zero, Real.exp_zero]

theorem weibullCDF_strictMonoOn {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (weibullCDF α) (Set.Iic 0) := by
  intro x _ y hy hxy
  unfold weibullCDF
  rw [Real.exp_lt_exp, neg_lt_neg_iff]
  have hy' : (0 : ℝ) ≤ -y := by simp only [Set.mem_Iic] at hy; linarith
  exact Real.rpow_lt_rpow hy' (by linarith) hα

/-- Exact reversed-Weibull max-stability. -/
theorem weibull_max_stable {α x : ℝ} {n : ℕ} (hn : 0 < n) (hα : 0 < α) (hx : x ≤ 0) :
    (weibullCDF α ((n : ℝ) ^ (-(1 / α)) * x)) ^ n = weibullCDF α x := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold weibullCDF
  have e1 : -((n : ℝ) ^ (-(1 / α)) * x) = (n : ℝ) ^ (-(1 / α)) * (-x) := by ring
  rw [← Real.exp_nat_mul, e1, Real.mul_rpow (Real.rpow_nonneg hn'.le _) (by linarith),
    ← Real.rpow_mul hn'.le]
  have e : -(1 / α) * α = -1 := by field_simp
  rw [e, Real.rpow_neg_one]
  congr 1
  field_simp

/-! ## Peaks over threshold: exponential excesses -/

/-- Exponential survival function with rate `lam`. -/
noncomputable def expSurv (lam x : ℝ) : ℝ := Real.exp (-lam * x)

theorem expSurv_pos (lam x : ℝ) : 0 < expSurv lam x := Real.exp_pos _

theorem expSurv_le_one {lam x : ℝ} (hl : 0 < lam) (hx : 0 ≤ x) : expSurv lam x ≤ 1 := by
  unfold expSurv
  rw [Real.exp_le_one_iff]
  nlinarith

theorem expSurv_strictAnti {lam : ℝ} (hl : 0 < lam) : StrictAnti (expSurv lam) := by
  intro x y hxy
  unfold expSurv
  rw [Real.exp_lt_exp]
  nlinarith

/-- Exact memorylessness of the exponential law. -/
theorem expSurv_memoryless (lam u y : ℝ) :
    expSurv lam (u + y) / expSurv lam u = expSurv lam y := by
  unfold expSurv
  rw [← Real.exp_sub]
  congr 1
  ring

/-! ## Generalized Pareto distribution (heavy-tailed branch `ξ > 0`) -/

/-- GPD survival function with shape `ξ > 0` and scale `β > 0`. -/
noncomputable def gpdSurv (ξ β y : ℝ) : ℝ := (1 + ξ * y / β) ^ (-(1 / ξ))

theorem gpd_base_pos {ξ β y : ℝ} (hξ : 0 < ξ) (hβ : 0 < β) (hy : 0 ≤ y) : 0 < 1 + ξ * y / β := by
  have : 0 ≤ ξ * y / β := div_nonneg (mul_nonneg hξ.le hy) hβ.le
  linarith

theorem gpdSurv_pos {ξ β y : ℝ} (hξ : 0 < ξ) (hβ : 0 < β) (hy : 0 ≤ y) : 0 < gpdSurv ξ β y :=
  Real.rpow_pos_of_pos (gpd_base_pos hξ hβ hy) _

theorem gpdSurv_le_one {ξ β y : ℝ} (hξ : 0 < ξ) (hβ : 0 < β) (hy : 0 ≤ y) : gpdSurv ξ β y ≤ 1 := by
  unfold gpdSurv
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · have : 0 ≤ ξ * y / β := div_nonneg (mul_nonneg hξ.le hy) hβ.le
    linarith
  · have : 0 < 1 / ξ := one_div_pos.mpr hξ
    linarith

theorem gpdSurv_zero (ξ β : ℝ) : gpdSurv ξ β 0 = 1 := by
  simp [gpdSurv]

theorem gpdSurv_strictAntiOn {ξ β : ℝ} (hξ : 0 < ξ) (hβ : 0 < β) :
    StrictAntiOn (gpdSurv ξ β) (Set.Ici 0) := by
  intro x hx y _ hxy
  unfold gpdSurv
  apply rpow_neg_lt_rpow_neg (gpd_base_pos hξ hβ hx) _ (one_div_pos.mpr hξ)
  have : ξ * x / β < ξ * y / β :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hξ) hβ
  linarith

/-- Exact Pickands / Balkema-de Haan threshold stability of the GPD: excesses over a higher
threshold `u` are again GPD with the same shape and scale `β + ξ u`. -/
theorem gpdSurv_threshold_stable {ξ β u y : ℝ} (hξ : 0 < ξ) (hβ : 0 < β) (hu : 0 ≤ u)
    (hy : 0 ≤ y) : gpdSurv ξ β (u + y) / gpdSurv ξ β u = gpdSurv ξ (β + ξ * u) y := by
  unfold gpdSurv
  have hb1 := gpd_base_pos hξ hβ (add_nonneg hu hy)
  have hb2 := gpd_base_pos hξ hβ hu
  have hβu : 0 < β + ξ * u := by nlinarith
  rw [← Real.div_rpow hb1.le hb2.le]
  congr 1
  field_simp
  ring

/-- Pareto (type I) survival function `(xm / x) ^ α`. -/
noncomputable def paretoSurv (α xm x : ℝ) : ℝ := (xm / x) ^ α

/-- Exact Pareto-to-GPD excess equivalence: excesses of a Pareto law over `u ≥ xm` are exactly
GPD with shape `1 / α` and scale `u / α`. -/
theorem paretoSurv_excess_eq_gpd {α xm u y : ℝ} (hα : 0 < α) (hxm : 0 < xm) (hxu : xm ≤ u)
    (hy : 0 ≤ y) : paretoSurv α xm (u + y) / paretoSurv α xm u = gpdSurv (1 / α) (u / α) y := by
  have hu : 0 < u := lt_of_lt_of_le hxm hxu
  have huy : 0 < u + y := by linarith
  have lhs : paretoSurv α xm (u + y) / paretoSurv α xm u = (u / (u + y)) ^ α := by
    unfold paretoSurv
    rw [← Real.div_rpow (div_pos hxm huy).le (div_pos hxm hu).le]
    congr 1
    field_simp
  have h1 : 1 + 1 / α * y / (u / α) = (u / (u + y))⁻¹ := by
    field_simp
  have h2 : -(1 / (1 / α)) = -α := by rw [one_div_one_div]
  rw [lhs]
  unfold gpdSurv
  rw [h1, h2, Real.rpow_neg (inv_nonneg.mpr (div_pos hu huy).le),
    Real.inv_rpow (div_pos hu huy).le, inv_inv]

/-- GPD mean excess function `e(u) = (β + ξ u) / (1 - ξ)` (finite mean branch `0 < ξ < 1`). -/
noncomputable def gpdMeanExcess (ξ β u : ℝ) : ℝ := (β + ξ * u) / (1 - ξ)

theorem gpdMeanExcess_pos {ξ β u : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 1) (hβ : 0 < β) (hu : 0 ≤ u) :
    0 < gpdMeanExcess ξ β u := by
  unfold gpdMeanExcess
  apply div_pos _ (by linarith)
  nlinarith

/-- Exact constant slope `ξ / (1 - ξ)` of the GPD mean excess function. -/
theorem gpdMeanExcess_slope (ξ β u h : ℝ) :
    gpdMeanExcess ξ β (u + h) - gpdMeanExcess ξ β u = (ξ / (1 - ξ)) * h := by
  unfold gpdMeanExcess
  ring

theorem gpdMeanExcess_strictMono {ξ β : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    StrictMono (gpdMeanExcess ξ β) := by
  intro u v huv
  have hs := gpdMeanExcess_slope ξ β u (v - u)
  rw [add_sub_cancel] at hs
  have : 0 < (ξ / (1 - ξ)) * (v - u) :=
    mul_pos (div_pos hξ (by linarith)) (by linarith)
  linarith

/-! ## Hill estimator and the Pareto MLE -/

variable {k : ℕ}

/-- Hill tail-index estimator over threshold `u` from the `k` exceedances `x`. -/
noncomputable def hillEst (u : ℝ) (x : Fin k → ℝ) : ℝ := (∑ i, Real.log (x i / u)) / (k : ℝ)

theorem log_ratio_pos {u : ℝ} (hu : 0 < u) {x : ℝ} (hx : u < x) : 0 < Real.log (x / u) :=
  Real.log_pos ((one_lt_div hu).mpr hx)

theorem hillEst_pos (hk : 0 < k) {u : ℝ} (hu : 0 < u) {x : Fin k → ℝ} (hx : ∀ i, u < x i) :
    0 < hillEst u x := by
  unfold hillEst
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact div_pos (Finset.sum_pos (fun i _ => log_ratio_pos hu (hx i)) hne) (Nat.cast_pos.mpr hk)

/-- Exact scale invariance of the Hill estimator. -/
theorem hillEst_scale_invariant {c : ℝ} (hc : 0 < c) (u : ℝ) (x : Fin k → ℝ) :
    hillEst (c * u) (fun i => c * x i) = hillEst u x := by
  unfold hillEst
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_div_mul_left _ _ hc.ne']

/-- Pareto log-likelihood of tail index `α` for exceedances `x` over threshold `u`
(up to the additive constant `-k log u`, written in terms of `log (x i / u)`). -/
noncomputable def paretoLogLik (u : ℝ) (x : Fin k → ℝ) (α : ℝ) : ℝ :=
  (k : ℝ) * Real.log α - (α + 1) * ∑ i, Real.log (x i / u)

/-- Pareto MLE of the tail index: the reciprocal Hill estimator. -/
noncomputable def paretoMLE (u : ℝ) (x : Fin k → ℝ) : ℝ := 1 / hillEst u x

theorem paretoMLE_pos (hk : 0 < k) {u : ℝ} (hu : 0 < u) {x : Fin k → ℝ} (hx : ∀ i, u < x i) :
    0 < paretoMLE u x :=
  one_div_pos.mpr (hillEst_pos hk hu hx)

/-- Exact log-likelihood gap: `L(α̂) - L(α) = k (α H - 1 - log (α H))` with `H = hill`. -/
theorem paretoLogLik_gap (hk : 0 < k) {u : ℝ} (hu : 0 < u) {x : Fin k → ℝ} (hx : ∀ i, u < x i)
    {α : ℝ} (hα : 0 < α) :
    paretoLogLik u x (paretoMLE u x) - paretoLogLik u x α
      = (k : ℝ) * (α * hillEst u x - 1 - Real.log (α * hillEst u x)) := by
  have hH := hillEst_pos hk hu hx
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hS : ∑ i, Real.log (x i / u) = (k : ℝ) * hillEst u x := by
    unfold hillEst
    field_simp
  unfold paretoLogLik paretoMLE
  rw [hS, Real.log_mul hα.ne' hH.ne', one_div, Real.log_inv]
  field_simp
  ring

/-- The Pareto MLE `1 / hill` maximises the Pareto log-likelihood. -/
theorem paretoLogLik_le_mle (hk : 0 < k) {u : ℝ} (hu : 0 < u) {x : Fin k → ℝ}
    (hx : ∀ i, u < x i) {α : ℝ} (hα : 0 < α) :
    paretoLogLik u x α ≤ paretoLogLik u x (paretoMLE u x) := by
  have hH := hillEst_pos hk hu hx
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hg := paretoLogLik_gap hk hu hx hα
  have hl := Real.log_le_sub_one_of_pos (mul_pos hα hH)
  have : 0 ≤ (k : ℝ) * (α * hillEst u x - 1 - Real.log (α * hillEst u x)) :=
    mul_nonneg hk'.le (by linarith)
  linarith

/-- The Pareto MLE is the unique maximiser: strict inequality away from `1 / hill`. -/
theorem paretoLogLik_lt_mle (hk : 0 < k) {u : ℝ} (hu : 0 < u) {x : Fin k → ℝ}
    (hx : ∀ i, u < x i) {α : ℝ} (hα : 0 < α) (hne : α ≠ paretoMLE u x) :
    paretoLogLik u x α < paretoLogLik u x (paretoMLE u x) := by
  have hH := hillEst_pos hk hu hx
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hg := paretoLogLik_gap hk hu hx hα
  have h1 : α * hillEst u x ≠ 1 := by
    intro h
    apply hne
    unfold paretoMLE
    field_simp
    linarith
  have hl := Real.log_lt_sub_one_of_pos (mul_pos hα hH) h1
  have : 0 < (k : ℝ) * (α * hillEst u x - 1 - Real.log (α * hillEst u x)) :=
    mul_pos hk' (by linarith)
  linarith

/-! ## Concrete examples -/

/-- Gumbel max-stability at `n = 2`, `x = 0`. -/
theorem gumbel_ex : (gumbelCDF (Real.log 2)) ^ 2 = Real.exp (-1) ∧
    (gumbelCDF (Real.log 2)) ^ 2 = gumbelCDF 0 := by
  have h := gumbel_max_stable 0 (n := 2) (by norm_num)
  rw [zero_add, Nat.cast_ofNat] at h
  exact ⟨h.trans gumbelCDF_zero, h⟩

theorem rpow_neg_two_eq (a : ℝ) (ha : 0 < a) : a ^ (-2 : ℝ) = 1 / a ^ 2 := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast,
    one_div]

theorem gpdSurv_half_one_six : gpdSurv (1 / 2) 1 6 = 1 / 16 := by
  unfold gpdSurv
  rw [show (1 : ℝ) + 1 / 2 * 6 / 1 = 4 by norm_num, show -(1 / (1 / 2 : ℝ)) = -2 by norm_num,
    rpow_neg_two_eq 4 (by norm_num)]
  norm_num

theorem gpdSurv_half_one_two : gpdSurv (1 / 2) 1 2 = 1 / 4 := by
  unfold gpdSurv
  rw [show (1 : ℝ) + 1 / 2 * 2 / 1 = 2 by norm_num, show -(1 / (1 / 2 : ℝ)) = -2 by norm_num,
    rpow_neg_two_eq 2 (by norm_num)]
  norm_num

theorem gpdSurv_half_two_four : gpdSurv (1 / 2) 2 4 = 1 / 4 := by
  unfold gpdSurv
  rw [show (1 : ℝ) + 1 / 2 * 4 / 2 = 2 by norm_num, show -(1 / (1 / 2 : ℝ)) = -2 by norm_num,
    rpow_neg_two_eq 2 (by norm_num)]
  norm_num

theorem gpdSurv_half_one_four : gpdSurv (1 / 2) 1 4 = 1 / 9 := by
  unfold gpdSurv
  rw [show (1 : ℝ) + 1 / 2 * 4 / 1 = 3 by norm_num, show -(1 / (1 / 2 : ℝ)) = -2 by norm_num,
    rpow_neg_two_eq 3 (by norm_num)]
  norm_num

/-- GPD threshold stability at `ξ = 1/2, β = 1, u = 2, y = 4`. -/
theorem gpd_threshold_ex : gpdSurv (1 / 2) 1 6 / gpdSurv (1 / 2) 1 2 = 1 / 4 ∧
    gpdSurv (1 / 2) 1 6 / gpdSurv (1 / 2) 1 2 = gpdSurv (1 / 2) 2 4 := by
  rw [gpdSurv_half_one_six, gpdSurv_half_one_two, gpdSurv_half_two_four]
  norm_num

/-- The same example via the general threshold-stability theorem. -/
theorem gpd_threshold_ex_general :
    gpdSurv (1 / 2) 1 (2 + 4) / gpdSurv (1 / 2) 1 2 = gpdSurv (1 / 2) (1 + 1 / 2 * 2) 4 :=
  gpdSurv_threshold_stable (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Hill estimator on `u = 1`, `x = (2, 4, 8)`: `(log 2 + log 4 + log 8) / 3 = 2 log 2`. -/
theorem hillEst_ex : hillEst 1 ![(2 : ℝ), 4, 8] = 2 * Real.log 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have e : hillEst 1 ![(2 : ℝ), 4, 8] = (Real.log 2 + Real.log 4 + Real.log 8) / 3 := by
    unfold hillEst
    rw [Fin.sum_univ_three]
    simp
  rw [e, h4, h8]
  ring

/-- Scale invariance on the example: `hill(2, (4, 8, 16)) = hill(1, (2, 4, 8))`. -/
theorem hillEst_ex_scaled : hillEst 2 ![(4 : ℝ), 8, 16] = hillEst 1 ![(2 : ℝ), 4, 8] := by
  have h := hillEst_scale_invariant (c := 2) (by norm_num) 1 ![(2 : ℝ), 4, 8]
  rw [← h]
  congr 1
  · norm_num
  · funext i
    fin_cases i <;> norm_num

/-- The Pareto MLE on the example is `1 / (2 log 2)`. -/
theorem paretoMLE_ex : paretoMLE 1 ![(2 : ℝ), 4, 8] = 1 / (2 * Real.log 2) := by
  rw [paretoMLE, hillEst_ex]

theorem ex_pos : ∀ i, (1 : ℝ) < ![(2 : ℝ), 4, 8] i := by
  intro i
  fin_cases i <;> simp

/-- On the example, `α = 1 / log 2` is strictly worse than the MLE `1 / (2 log 2)`. -/
theorem paretoLogLik_ex_lt :
    paretoLogLik 1 ![(2 : ℝ), 4, 8] (1 / Real.log 2)
      < paretoLogLik 1 ![(2 : ℝ), 4, 8] (1 / (2 * Real.log 2)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← paretoMLE_ex]
  apply paretoLogLik_lt_mle (by norm_num) (by norm_num) ex_pos (one_div_pos.mpr hl)
  rw [paretoMLE_ex]
  intro h
  rw [div_eq_div_iff hl.ne' (by positivity)] at h
  linarith

/-- Union and Bonferroni bounds at `p = 1/2`, `n = 2`: `1/2 ≤ 3/4 ≤ 1`. -/
theorem union_bonferroni_ex :
    (2 : ℝ) * (1 / 2) - ((2 : ℝ) * ((2 : ℝ) - 1) / 2) * (1 / 2) ^ 2 ≤ 1 - (1 - (1 / 2 : ℝ)) ^ 2 ∧
    1 - (1 - (1 / 2 : ℝ)) ^ 2 ≤ 2 * (1 / 2) := by
  norm_num

end StatKit.ExtremeValues
