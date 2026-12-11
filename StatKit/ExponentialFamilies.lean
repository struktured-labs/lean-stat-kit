import Mathlib
import StatKit.InformationTheory

/-!
# StatKit.ExponentialFamilies: canonical one-parameter exponential families on finite support

For a finite support `ι`, base measure `h ≥ 0` (not identically zero), sufficient statistic `T`
and natural parameter `θ`:

* partition function `partFn h T θ = ∑ x, h x * exp (θ * T x)` (strictly positive), log-partition
  `logPart = log partFn`, and the PMF `expFamPMF h T θ x = h x * exp (θ * T x - logPart h T θ)`
  (an `IsPMF` in the sense of `StatKit.InformationTheory`, positive exactly where `h` is);
* exact cumulant identities: `partFn' = ∑ h e T`, `logPart' = expMean`, `expMean' = expVar`;
  score `T - expMean` has mean zero and second moment `expVar` (Fisher information identity);
  `expVar ≥ 0`, strictly positive on non-degenerate support; `expMean` monotone / strictly
  monotone and `logPart` convex / strictly convex;
* exact KL divergence between family members equals the Bregman divergence of `logPart`
  (`kl_expFam`, `klDiv_expFam`), which is nonnegative and vanishes iff `θ₁ = θ₂` on
  non-degenerate support;
* maximum likelihood: the moment-matching equation `expMean θ̂ = avgStat` gives a global maximiser
  of the normalised log-likelihood, with exact gap `bregmanLogPart θ̂ θ`; strict uniqueness on
  non-degenerate support;
* conjugate prior kernel `exp (θ χ - ν logPart)` updates additively `(χ, ν) ↦ (χ + ∑ T, ν + n)`;
* Bernoulli specialisation on `Bool` with exact values at `θ = 0` and `θ = log 3`, and the exact
  KL asymmetry `KL(0 ‖ log 3) = log 2 - (1/2) log 3 ≠ (3/4) log 3 - log 2 = KL(log 3 ‖ 0)`.
-/

namespace StatKit.ExponentialFamilies
open Finset Real

variable {ι : Type*} [Fintype ι]

/-- Admissible base measure: nonnegative and not identically zero. -/
def IsBase (h : ι → ℝ) : Prop := (∀ x, 0 ≤ h x) ∧ ∃ x, 0 < h x

/-- Non-degenerate support: two charged points with different sufficient statistic. -/
def NonDegen (h T : ι → ℝ) : Prop := ∃ x y, 0 < h x ∧ 0 < h y ∧ T x ≠ T y

/-- Partition function. -/
noncomputable def partFn (h T : ι → ℝ) (θ : ℝ) : ℝ := ∑ x, h x * Real.exp (θ * T x)

/-- Log-partition (cumulant) function. -/
noncomputable def logPart (h T : ι → ℝ) (θ : ℝ) : ℝ := Real.log (partFn h T θ)

/-- Exponential-family PMF. -/
noncomputable def expFamPMF (h T : ι → ℝ) (θ : ℝ) (x : ι) : ℝ :=
  h x * Real.exp (θ * T x - logPart h T θ)

/-- Mean of the sufficient statistic. -/
noncomputable def expMean (h T : ι → ℝ) (θ : ℝ) : ℝ := ∑ x, expFamPMF h T θ x * T x

/-- Second moment of the sufficient statistic. -/
noncomputable def expMom2 (h T : ι → ℝ) (θ : ℝ) : ℝ := ∑ x, expFamPMF h T θ x * T x ^ 2

/-- Variance of the sufficient statistic. -/
noncomputable def expVar (h T : ι → ℝ) (θ : ℝ) : ℝ :=
  ∑ x, expFamPMF h T θ x * (T x - expMean h T θ) ^ 2

/-- Score function `d/dθ log p_θ(x)`. -/
noncomputable def score (h T : ι → ℝ) (θ : ℝ) (x : ι) : ℝ := T x - expMean h T θ

/-- Bregman divergence of the log-partition function. -/
noncomputable def bregmanLogPart (h T : ι → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  logPart h T θ₂ - logPart h T θ₁ - expMean h T θ₁ * (θ₂ - θ₁)

variable {h T : ι → ℝ}

/-! ## Partition function and PMF -/

theorem partFn_pos (hb : IsBase h) (θ : ℝ) : 0 < partFn h T θ := by
  obtain ⟨x0, hx0⟩ := hb.2
  exact Finset.sum_pos' (fun x _ => mul_nonneg (hb.1 x) (Real.exp_pos _).le)
    ⟨x0, Finset.mem_univ _, mul_pos hx0 (Real.exp_pos _)⟩

theorem exp_logPart (hb : IsBase h) (θ : ℝ) : Real.exp (logPart h T θ) = partFn h T θ :=
  Real.exp_log (partFn_pos hb θ)

theorem expFamPMF_eq (hb : IsBase h) (θ : ℝ) (x : ι) :
    expFamPMF h T θ x = h x * Real.exp (θ * T x) / partFn h T θ := by
  rw [expFamPMF, Real.exp_sub, exp_logPart hb, mul_div_assoc]

theorem expFamPMF_nonneg (hb : IsBase h) (θ : ℝ) (x : ι) : 0 ≤ expFamPMF h T θ x :=
  mul_nonneg (hb.1 x) (Real.exp_pos _).le

theorem expFamPMF_pos_iff (θ : ℝ) (x : ι) : 0 < expFamPMF h T θ x ↔ 0 < h x :=
  mul_pos_iff_of_pos_right (Real.exp_pos _)

theorem expFamPMF_sum (hb : IsBase h) (θ : ℝ) : ∑ x, expFamPMF h T θ x = 1 := by
  simp_rw [expFamPMF_eq hb]
  rw [← Finset.sum_div]
  exact div_self (partFn_pos hb θ).ne'

theorem expFamPMF_isPMF (hb : IsBase h) (θ : ℝ) :
    StatKit.InformationTheory.IsPMF (expFamPMF h T θ) :=
  ⟨expFamPMF_nonneg hb θ, expFamPMF_sum hb θ⟩

/-- Generic weighted expectation as a ratio of tilted sums. -/
theorem wsum_eq (hb : IsBase h) (θ : ℝ) (g : ι → ℝ) :
    ∑ x, expFamPMF h T θ x * g x = (∑ x, h x * Real.exp (θ * T x) * g x) / partFn h T θ := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [expFamPMF_eq hb]
  ring

theorem expMean_eq (hb : IsBase h) (θ : ℝ) :
    expMean h T θ = (∑ x, h x * Real.exp (θ * T x) * T x) / partFn h T θ :=
  wsum_eq hb θ T

theorem expMom2_eq (hb : IsBase h) (θ : ℝ) :
    expMom2 h T θ = (∑ x, h x * Real.exp (θ * T x) * T x ^ 2) / partFn h T θ :=
  wsum_eq hb θ (fun x => T x ^ 2)

/-- Centred second moment of a PMF. -/
theorem centred_sq_sum (p g : ι → ℝ) (hp : ∑ x, p x = 1) (m : ℝ) :
    ∑ x, p x * (g x - m) ^ 2 = ∑ x, p x * g x ^ 2 - 2 * m * ∑ x, p x * g x + m ^ 2 := by
  have e : ∀ x, p x * (g x - m) ^ 2 = p x * g x ^ 2 - 2 * m * (p x * g x) + m ^ 2 * p x := by
    intro x; ring
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hp, mul_one]

theorem expVar_eq (hb : IsBase h) (θ : ℝ) :
    expVar h T θ = expMom2 h T θ - expMean h T θ ^ 2 := by
  rw [expVar, centred_sq_sum _ _ (expFamPMF_sum hb θ), expMom2, ← expMean]
  ring

/-! ## Derivatives (cumulant identities) -/

/-- Derivative of a tilted sum `θ ↦ ∑ h e^{θT} g`. -/
theorem hasDerivAt_tilt (g : ι → ℝ) (θ : ℝ) :
    HasDerivAt (fun t => ∑ x, h x * Real.exp (t * T x) * g x)
      (∑ x, h x * Real.exp (θ * T x) * T x * g x) θ := by
  apply HasDerivAt.fun_sum
  intro x _
  have := (((hasDerivAt_id θ).mul_const (T x)).exp.const_mul (h x)).mul_const (g x)
  have e : h x * Real.exp (θ * T x) * T x * g x =
      h x * (Real.exp (id θ * T x) * (1 * T x)) * g x := by rw [id]; ring
  rw [e]
  exact this

theorem hasDerivAt_partFn (θ : ℝ) :
    HasDerivAt (partFn h T) (∑ x, h x * Real.exp (θ * T x) * T x) θ := by
  have := hasDerivAt_tilt (h := h) (T := T) (fun _ => (1 : ℝ)) θ
  simp only [mul_one] at this
  exact this

theorem hasDerivAt_logPart (hb : IsBase h) (θ : ℝ) :
    HasDerivAt (logPart h T) (expMean h T θ) θ := by
  have := (hasDerivAt_partFn (h := h) (T := T) θ).log (partFn_pos hb θ).ne'
  rw [expMean_eq hb]
  exact this

theorem expMean_fun_eq (hb : IsBase h) :
    expMean h T = fun t => (∑ x, h x * Real.exp (t * T x) * T x) / partFn h T t :=
  funext fun t => expMean_eq hb t

theorem hasDerivAt_expMean (hb : IsBase h) (θ : ℝ) :
    HasDerivAt (expMean h T) (expVar h T θ) θ := by
  rw [expMean_fun_eq hb]
  have hN := hasDerivAt_tilt (h := h) (T := T) T θ
  have hZ := hasDerivAt_partFn (h := h) (T := T) θ
  have hq := hN.div hZ (partFn_pos hb θ).ne'
  convert hq using 1
  have hZp := (partFn_pos (T := T) hb θ).ne'
  rw [expVar_eq hb, expMom2_eq hb, expMean_eq hb]
  have e : (∑ x, h x * Real.exp (θ * T x) * T x * T x) =
      ∑ x, h x * Real.exp (θ * T x) * T x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  field_simp

theorem differentiable_logPart (hb : IsBase h) : Differentiable ℝ (logPart h T) :=
  fun θ => (hasDerivAt_logPart hb θ).differentiableAt

theorem continuous_logPart (hb : IsBase h) : Continuous (logPart h T) :=
  (differentiable_logPart hb).continuous

theorem differentiable_expMean (hb : IsBase h) : Differentiable ℝ (expMean h T) :=
  fun θ => (hasDerivAt_expMean hb θ).differentiableAt

theorem deriv_logPart (hb : IsBase h) : deriv (logPart h T) = expMean h T :=
  funext fun θ => (hasDerivAt_logPart hb θ).deriv

theorem deriv_expMean (hb : IsBase h) : deriv (expMean h T) = expVar h T :=
  funext fun θ => (hasDerivAt_expMean hb θ).deriv

/-! ## Score and Fisher information -/

theorem score_mean_zero (hb : IsBase h) (θ : ℝ) :
    ∑ x, expFamPMF h T θ x * score h T θ x = 0 := by
  simp only [score, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, expFamPMF_sum hb θ]
  rw [← expMean]
  ring

theorem fisher_eq_expVar (θ : ℝ) :
    ∑ x, expFamPMF h T θ x * (score h T θ x) ^ 2 = expVar h T θ := rfl

theorem expVar_nonneg (hb : IsBase h) (θ : ℝ) : 0 ≤ expVar h T θ :=
  Finset.sum_nonneg fun x _ => mul_nonneg (expFamPMF_nonneg hb θ x) (sq_nonneg _)

theorem expVar_pos (hb : IsBase h) (hnd : NonDegen h T) (θ : ℝ) : 0 < expVar h T θ := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hnd
  have key : ∃ z, 0 < h z ∧ T z ≠ expMean h T θ := by
    by_cases hX : T x = expMean h T θ
    · exact ⟨y, hy, fun hY => hxy (hX.trans hY.symm)⟩
    · exact ⟨x, hx, hX⟩
  obtain ⟨z, hz, hTz⟩ := key
  refine Finset.sum_pos' (fun w _ => mul_nonneg (expFamPMF_nonneg hb θ w) (sq_nonneg _))
    ⟨z, Finset.mem_univ _, mul_pos ((expFamPMF_pos_iff θ z).2 hz) ?_⟩
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hTz)))

theorem expMean_monotone (hb : IsBase h) : Monotone (expMean h T) :=
  monotone_of_deriv_nonneg (differentiable_expMean hb)
    (fun θ => by rw [deriv_expMean hb]; exact expVar_nonneg hb θ)

theorem expMean_strictMono (hb : IsBase h) (hnd : NonDegen h T) : StrictMono (expMean h T) :=
  strictMono_of_deriv_pos (fun θ => by rw [deriv_expMean hb]; exact expVar_pos hb hnd θ)

theorem logPart_convex (hb : IsBase h) : ConvexOn ℝ Set.univ (logPart h T) := by
  refine MonotoneOn.convexOn_of_deriv convex_univ (continuous_logPart hb).continuousOn
    (differentiable_logPart hb).differentiableOn ?_
  rw [deriv_logPart hb]
  exact (expMean_monotone hb).monotoneOn _

theorem logPart_strictConvex (hb : IsBase h) (hnd : NonDegen h T) :
    StrictConvexOn ℝ Set.univ (logPart h T) := by
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ (continuous_logPart hb).continuousOn ?_
  rw [deriv_logPart hb]
  exact (expMean_strictMono hb hnd).strictMonoOn _

/-! ## KL divergence = Bregman divergence of `logPart` -/

theorem kl_term (hb : IsBase h) (θ₁ θ₂ : ℝ) (x : ι) :
    expFamPMF h T θ₁ x * Real.log (expFamPMF h T θ₁ x / expFamPMF h T θ₂ x) =
      (θ₁ - θ₂) * (expFamPMF h T θ₁ x * T x) +
        (logPart h T θ₂ - logPart h T θ₁) * expFamPMF h T θ₁ x := by
  rcases (hb.1 x).lt_or_eq with hx | hx
  · have hq : expFamPMF h T θ₁ x / expFamPMF h T θ₂ x =
        Real.exp ((θ₁ * T x - logPart h T θ₁) - (θ₂ * T x - logPart h T θ₂)) := by
      rw [expFamPMF, expFamPMF, mul_div_mul_left _ _ hx.ne', ← Real.exp_sub]
    rw [hq, Real.log_exp]
    ring
  · simp [expFamPMF, ← hx]

theorem kl_expFam (hb : IsBase h) (θ₁ θ₂ : ℝ) :
    ∑ x, expFamPMF h T θ₁ x * Real.log (expFamPMF h T θ₁ x / expFamPMF h T θ₂ x) =
      logPart h T θ₂ - logPart h T θ₁ - expMean h T θ₁ * (θ₂ - θ₁) := by
  rw [Finset.sum_congr rfl fun x _ => kl_term hb θ₁ θ₂ x, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, expFamPMF_sum hb θ₁, ← expMean]
  ring

theorem klDiv_expFam (hb : IsBase h) (θ₁ θ₂ : ℝ) :
    StatKit.InformationTheory.klDiv (expFamPMF h T θ₁) (expFamPMF h T θ₂) =
      bregmanLogPart h T θ₁ θ₂ :=
  kl_expFam hb θ₁ θ₂

theorem bregmanLogPart_self (θ : ℝ) : bregmanLogPart h T θ θ = 0 := by
  simp [bregmanLogPart]

/-- Mean-value form of the Bregman divergence. -/
theorem bregman_mvt (hb : IsBase h) {θ₁ θ₂ : ℝ} (hne : θ₁ ≠ θ₂) :
    ∃ c, (θ₁ < c ∧ c < θ₂ ∨ θ₂ < c ∧ c < θ₁) ∧
      bregmanLogPart h T θ₁ θ₂ = (expMean h T c - expMean h T θ₁) * (θ₂ - θ₁) := by
  have hcont := continuous_logPart (h := h) (T := T) hb
  rcases hne.lt_or_gt with hlt | hlt
  · obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := exists_hasDerivAt_eq_slope (logPart h T) (expMean h T) hlt
      hcont.continuousOn (fun t _ => hasDerivAt_logPart hb t)
    rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hc
    exact ⟨c, Or.inl ⟨hc1, hc2⟩, by rw [bregmanLogPart, ← hc]; ring⟩
  · obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := exists_hasDerivAt_eq_slope (logPart h T) (expMean h T) hlt
      hcont.continuousOn (fun t _ => hasDerivAt_logPart hb t)
    rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hc
    refine ⟨c, Or.inr ⟨hc1, hc2⟩, ?_⟩
    have : logPart h T θ₂ - logPart h T θ₁ = expMean h T c * (θ₂ - θ₁) := by linarith
    rw [bregmanLogPart, this]
    ring

theorem bregmanLogPart_nonneg (hb : IsBase h) (θ₁ θ₂ : ℝ) : 0 ≤ bregmanLogPart h T θ₁ θ₂ := by
  rcases eq_or_ne θ₁ θ₂ with he | hne
  · rw [he, bregmanLogPart_self]
  obtain ⟨c, hc, he⟩ := bregman_mvt hb hne
  rw [he]
  rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact mul_nonneg (sub_nonneg.2 (expMean_monotone hb h1.le)) (by linarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (expMean_monotone hb h2.le)) (by linarith)

theorem bregmanLogPart_pos (hb : IsBase h) (hnd : NonDegen h T) {θ₁ θ₂ : ℝ} (hne : θ₁ ≠ θ₂) :
    0 < bregmanLogPart h T θ₁ θ₂ := by
  obtain ⟨c, hc, he⟩ := bregman_mvt hb hne
  rw [he]
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos (sub_pos.2 (expMean_strictMono hb hnd h1)) (by linarith)
  · exact mul_pos_of_neg_of_neg (sub_neg.2 (expMean_strictMono hb hnd h2)) (by linarith)

theorem bregmanLogPart_eq_zero_iff (hb : IsBase h) (hnd : NonDegen h T) (θ₁ θ₂ : ℝ) :
    bregmanLogPart h T θ₁ θ₂ = 0 ↔ θ₁ = θ₂ := by
  constructor
  · intro h0
    by_contra hne
    exact (bregmanLogPart_pos hb hnd hne).ne' h0
  · rintro rfl
    exact bregmanLogPart_self θ₁

theorem klDiv_expFam_nonneg (hb : IsBase h) (θ₁ θ₂ : ℝ) :
    0 ≤ StatKit.InformationTheory.klDiv (expFamPMF h T θ₁) (expFamPMF h T θ₂) := by
  rw [klDiv_expFam hb]; exact bregmanLogPart_nonneg hb θ₁ θ₂

/-! ## Maximum likelihood -/

/-- Average sufficient statistic of a sample. -/
noncomputable def avgStat {n : ℕ} (T : ι → ℝ) (x : Fin n → ι) : ℝ := (∑ i, T (x i)) / n

/-- Normalised log-likelihood (up to the `θ`-free base-measure term). -/
noncomputable def avgLogLik {n : ℕ} (h T : ι → ℝ) (x : Fin n → ι) (θ : ℝ) : ℝ :=
  θ * avgStat T x - logPart h T θ

theorem sum_log_pmf {n : ℕ} (hn : 0 < n) (x : Fin n → ι) (hx : ∀ i, 0 < h (x i)) (θ : ℝ) :
    ∑ i, Real.log (expFamPMF h T θ (x i)) =
      ∑ i, Real.log (h (x i)) + (n : ℝ) * avgLogLik h T x θ := by
  have e : ∀ i, Real.log (expFamPMF h T θ (x i)) =
      Real.log (h (x i)) + (θ * T (x i) - logPart h T θ) := by
    intro i
    rw [expFamPMF, Real.log_mul (hx i).ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    avgLogLik, avgStat]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem mle_gap {n : ℕ} (x : Fin n → ι) {θh : ℝ} (hm : expMean h T θh = avgStat T x) (θ : ℝ) :
    avgLogLik h T x θh - avgLogLik h T x θ = bregmanLogPart h T θh θ := by
  rw [avgLogLik, avgLogLik, bregmanLogPart, ← hm]
  ring

theorem mle_global (hb : IsBase h) {n : ℕ} (x : Fin n → ι) {θh : ℝ}
    (hm : expMean h T θh = avgStat T x) (θ : ℝ) : avgLogLik h T x θ ≤ avgLogLik h T x θh := by
  have := mle_gap x hm θ
  have := bregmanLogPart_nonneg hb θh θ (T := T)
  linarith

theorem mle_unique (hb : IsBase h) (hnd : NonDegen h T) {n : ℕ} (x : Fin n → ι) {θh : ℝ}
    (hm : expMean h T θh = avgStat T x) {θ : ℝ} (hne : θ ≠ θh) :
    avgLogLik h T x θ < avgLogLik h T x θh := by
  have := mle_gap x hm θ
  have := bregmanLogPart_pos hb hnd (Ne.symm hne)
  linarith

theorem mle_root_unique (hnd : NonDegen h T) (hb : IsBase h) {θ₁ θ₂ s : ℝ}
    (h1 : expMean h T θ₁ = s) (h2 : expMean h T θ₂ = s) : θ₁ = θ₂ :=
  (expMean_strictMono hb hnd).injective (h1.trans h2.symm)

/-! ## Conjugate prior -/

/-- Unnormalised conjugate prior kernel. -/
noncomputable def conjKernel (h T : ι → ℝ) (χ ν θ : ℝ) : ℝ :=
  Real.exp (θ * χ - ν * logPart h T θ)

theorem lik_prod {n : ℕ} (x : Fin n → ι) (θ : ℝ) :
    ∏ i, Real.exp (θ * T (x i) - logPart h T θ) =
      Real.exp (θ * (∑ i, T (x i)) - (n : ℝ) * logPart h T θ) := by
  rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem conj_update {n : ℕ} (x : Fin n → ι) (χ ν θ : ℝ) :
    conjKernel h T χ ν θ * (∏ i, Real.exp (θ * T (x i) - logPart h T θ)) =
      conjKernel h T (χ + ∑ i, T (x i)) (ν + n) θ := by
  rw [lik_prod, conjKernel, conjKernel, ← Real.exp_add]
  congr 1
  ring

theorem conjKernel_pos (χ ν θ : ℝ) : 0 < conjKernel h T χ ν θ := Real.exp_pos _

/-! ## Bernoulli on `Bool` -/

/-- Bernoulli base measure. -/
def bernH : Bool → ℝ := fun _ => 1

/-- Bernoulli sufficient statistic. -/
def bernT : Bool → ℝ := fun b => if b then 1 else 0

theorem bern_isBase : IsBase bernH := ⟨fun _ => zero_le_one, ⟨true, one_pos⟩⟩

theorem bern_nonDegen : NonDegen bernH bernT :=
  ⟨true, false, one_pos, one_pos, by norm_num [bernT]⟩

theorem bern_partFn (θ : ℝ) : partFn bernH bernT θ = 1 + Real.exp θ := by
  simp [partFn, bernH, bernT]
  ring

theorem bern_logPart (θ : ℝ) : logPart bernH bernT θ = Real.log (1 + Real.exp θ) := by
  rw [logPart, bern_partFn]

theorem bern_expMean (θ : ℝ) : expMean bernH bernT θ = Real.exp θ / (1 + Real.exp θ) := by
  rw [expMean_eq bern_isBase, bern_partFn]
  simp [bernH, bernT]

theorem bern_expMom2 (θ : ℝ) : expMom2 bernH bernT θ = Real.exp θ / (1 + Real.exp θ) := by
  rw [expMom2_eq bern_isBase, bern_partFn]
  simp [bernH, bernT]

theorem bern_expVar (θ : ℝ) : expVar bernH bernT θ = Real.exp θ / (1 + Real.exp θ) ^ 2 := by
  rw [expVar_eq bern_isBase, bern_expMom2, bern_expMean]
  have : (1 + Real.exp θ) ≠ 0 := by positivity
  field_simp
  ring

theorem bern_expVar_eq_pq (θ : ℝ) :
    expVar bernH bernT θ = expMean bernH bernT θ * (1 - expMean bernH bernT θ) := by
  rw [bern_expVar, bern_expMean]
  have : (1 + Real.exp θ) ≠ 0 := by positivity
  field_simp
  ring

theorem bern_partFn_zero : partFn bernH bernT 0 = 2 := by
  rw [bern_partFn, Real.exp_zero]; norm_num

theorem bern_logPart_zero : logPart bernH bernT 0 = Real.log 2 := by
  rw [logPart, bern_partFn_zero]

theorem bern_expMean_zero : expMean bernH bernT 0 = 1 / 2 := by
  rw [bern_expMean, Real.exp_zero]; norm_num

theorem bern_expVar_zero : expVar bernH bernT 0 = 1 / 4 := by
  rw [bern_expVar, Real.exp_zero]; norm_num

theorem exp_log3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)

theorem bern_logPart_log3 : logPart bernH bernT (Real.log 3) = 2 * Real.log 2 := by
  rw [bern_logPart, exp_log3, show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

theorem bern_expMean_log3 : expMean bernH bernT (Real.log 3) = 3 / 4 := by
  rw [bern_expMean, exp_log3]; norm_num

theorem bern_expVar_log3 : expVar bernH bernT (Real.log 3) = 3 / 16 := by
  rw [bern_expVar, exp_log3]; norm_num

theorem bern_bregman_0_log3 :
    bregmanLogPart bernH bernT 0 (Real.log 3) = Real.log 2 - (1 / 2) * Real.log 3 := by
  rw [bregmanLogPart, bern_logPart_log3, bern_logPart_zero, bern_expMean_zero]
  ring

theorem bern_bregman_log3_0 :
    bregmanLogPart bernH bernT (Real.log 3) 0 = (3 / 4) * Real.log 3 - Real.log 2 := by
  rw [bregmanLogPart, bern_logPart_log3, bern_logPart_zero, bern_expMean_log3]
  ring

theorem bern_bregman_0_log3_pos : 0 < bregmanLogPart bernH bernT 0 (Real.log 3) := by
  rw [bern_bregman_0_log3]
  have h43 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

theorem bern_bregman_log3_0_pos : 0 < bregmanLogPart bernH bernT (Real.log 3) 0 :=
  bregmanLogPart_pos bern_isBase bern_nonDegen (Real.log_pos (by norm_num)).ne'

/-- Exact KL asymmetry: `KL(log 3 ‖ 0) < KL(0 ‖ log 3)` (since `3^5 = 243 < 256 = 2^8`). -/
theorem bern_bregman_asymm :
    bregmanLogPart bernH bernT (Real.log 3) 0 < bregmanLogPart bernH bernT 0 (Real.log 3) := by
  rw [bern_bregman_0_log3, bern_bregman_log3_0]
  have hl : Real.log 243 < Real.log 256 := Real.log_lt_log (by norm_num) (by norm_num)
  have h3 : Real.log 243 = 5 * Real.log 3 := by
    rw [show (243 : ℝ) = 3 ^ 5 by norm_num, Real.log_pow]; norm_num
  have h2 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
  linarith

theorem bern_bregman_ne :
    bregmanLogPart bernH bernT 0 (Real.log 3) ≠ bregmanLogPart bernH bernT (Real.log 3) 0 :=
  (bern_bregman_asymm).ne'

theorem bern_klDiv_0_log3 :
    StatKit.InformationTheory.klDiv (expFamPMF bernH bernT 0) (expFamPMF bernH bernT (Real.log 3)) =
      Real.log 2 - (1 / 2) * Real.log 3 := by
  rw [klDiv_expFam bern_isBase, bern_bregman_0_log3]

theorem bern_klDiv_log3_0 :
    StatKit.InformationTheory.klDiv (expFamPMF bernH bernT (Real.log 3)) (expFamPMF bernH bernT 0) =
      (3 / 4) * Real.log 3 - Real.log 2 := by
  rw [klDiv_expFam bern_isBase, bern_bregman_log3_0]

end StatKit.ExponentialFamilies
