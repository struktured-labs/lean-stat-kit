import StatKit.SurveySampling
import StatKit.SurvivalAnalysis

/-!
# StatKit.ReliabilityAndLifeTesting: statistical reliability theory and engineering life testing

Section 1: series and parallel systems: bounds seriesRel ≤ p_i ≤ parallelRel, monotonicity,
parallel-series duality 1 - parallelRel p = seriesRel (1 - p), exponential competing risks
(prod exp(-lambda_i t) = exp(-(sum lambda_i) t), hazard additivity) and the exact improper-integral
MTTFs 1 / (sum lambda_i) for series and (1 / lambda) H_n for n identical parallel units.
Section 2: k-out-of-n systems: endpoints (k = 0, 1 = parallel, n = series, p = 0, p = 1),
antitonicity in k, exact duality R(n, k, 1 - p) = 1 - R(n, n - k + 1, p), the telescoping
derivative n C(n - 1, k - 1) p^(k - 1) (1 - p)^(n - k) and strict monotonicity in p
(Moore-Shannon), and the triple-modular-redundancy S-curve 3p^2 - 2p^3 with its crossover at 1/2.
Section 3: Barlow-Proschan: component-level redundancy dominates system-level redundancy,
prod_i (1 - prod_j (1 - p_ij)) ≥ 1 - prod_j (1 - prod_i p_ij), for all m, r, with strict
inequality for m, r ≥ 2 and interior reliabilities.
Section 4: coherent structure functions: the multilinear reliability polynomial, exact pivotal
decomposition, independence of the conditional reliabilities from p_i, Birnbaum importance as the
partial derivative (HasDerivAt) and its nonnegativity for monotone structures, series ≤ coherent ≤
parallel bounds, explicit series / parallel Birnbaum formulas and orderings (weakest link /
strongest unit most important), and the 2-out-of-3 majority structure.
Section 5: aging classes IFR ⊆ IFRA ⊆ NBU and duals DFR ⊆ DFRA ⊆ NWU, NBU / NWU as super- /
subadditivity of the cumulative hazard, closure of IFR / IFRA / NBU (and duals) under series
systems (two and n components), and the exponential boundary lying in all six classes.
Section 6: Weibull (hazard via HasDerivAt, IFR for k ≥ 1, DFR for k ≤ 1, strict hazard
monotonicity, quantile round trip), Rayleigh (linear hazard, MTTF lambda sqrt(pi) / 2 via the
Gaussian integral) and Gompertz-Makeham (hazard derivative, strictly increasing hazard, IFR).
Section 7: censored exponential life testing: unique MLE r / T via log x ≤ x - 1, score, Fisher
information r / lambda^2, Cramer-Rao bound lambda^2 / r, the MTTF parametrisation (MLE T / r,
information r / theta^2), and total time on test with its normalised-spacings form and bounds.
Section 8: steady-state availability MTTF / (MTTF + MTTR): bounds, downtime, rate form
mu / (lambda + mu), strict monotonicity, series / parallel availability and redundancy gain.
Section 9: exact numerical examples.
-/

namespace StatKit.ReliabilityAndLifeTesting

open Finset Real MeasureTheory

noncomputable section

/-! ## 1. Series and parallel systems -/

/-- Series system reliability: all components must work. -/
def seriesRel {n : ℕ} (p : Fin n → ℝ) : ℝ := ∏ i, p i

/-- Parallel system reliability: at least one component works. -/
def parallelRel {n : ℕ} (p : Fin n → ℝ) : ℝ := 1 - ∏ i, (1 - p i)

theorem seriesRel_nonneg {n : ℕ} {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) : 0 ≤ seriesRel p :=
  prod_nonneg fun i _ => h0 i

theorem seriesRel_pos {n : ℕ} {p : Fin n → ℝ} (h0 : ∀ i, 0 < p i) : 0 < seriesRel p :=
  prod_pos fun i _ => h0 i

theorem seriesRel_le_one {n : ℕ} {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) :
    seriesRel p ≤ 1 :=
  prod_le_one₀ (fun i _ => h0 i) (fun i _ => h1 i)

theorem seriesRel_eq_mul_erase {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    seriesRel p = p i * ∏ j ∈ univ.erase i, p j :=
  (mul_prod_erase univ p (mem_univ i)).symm

/-- A series system is no more reliable than its weakest component. -/
theorem seriesRel_le {n : ℕ} {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (i : Fin n) : seriesRel p ≤ p i := by
  rw [seriesRel_eq_mul_erase p i]
  have := prod_le_one₀ (s := univ.erase i) (fun j _ => h0 j) (fun j _ => h1 j)
  nlinarith [h0 i]

theorem seriesRel_mono {n : ℕ} {p q : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (hpq : ∀ i, p i ≤ q i) :
    seriesRel p ≤ seriesRel q :=
  prod_le_prod₀ (fun i _ => h0 i) (fun i _ => hpq i)

theorem seriesRel_const (n : ℕ) (a : ℝ) : seriesRel (fun _ : Fin n => a) = a ^ n := by
  simp [seriesRel]

/-- Parallel-series duality: the parallel unreliability is the series reliability of failures. -/
theorem one_sub_parallelRel {n : ℕ} (p : Fin n → ℝ) :
    1 - parallelRel p = seriesRel (fun i => 1 - p i) := by
  unfold parallelRel seriesRel; ring

theorem parallelRel_eq {n : ℕ} (p : Fin n → ℝ) :
    parallelRel p = 1 - seriesRel (fun i => 1 - p i) := rfl

theorem parallelRel_le_one {n : ℕ} {p : Fin n → ℝ} (h1 : ∀ i, p i ≤ 1) : parallelRel p ≤ 1 := by
  have := seriesRel_nonneg (p := fun i => 1 - p i) (fun i => by linarith [h1 i])
  rw [parallelRel_eq]; linarith

theorem parallelRel_nonneg {n : ℕ} {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) :
    0 ≤ parallelRel p := by
  have := seriesRel_le_one (p := fun i => 1 - p i) (fun i => by linarith [h1 i])
    (fun i => by linarith [h0 i])
  rw [parallelRel_eq]; linarith

/-- A parallel system is at least as reliable as its best component. -/
theorem le_parallelRel {n : ℕ} {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (i : Fin n) : p i ≤ parallelRel p := by
  have := seriesRel_le (p := fun i => 1 - p i) (fun i => by linarith [h1 i])
    (fun i => by linarith [h0 i]) i
  rw [parallelRel_eq]; linarith

theorem parallelRel_mono {n : ℕ} {p q : Fin n → ℝ} (hq1 : ∀ i, q i ≤ 1) (hpq : ∀ i, p i ≤ q i) :
    parallelRel p ≤ parallelRel q := by
  have := seriesRel_mono (p := fun i => 1 - q i) (q := fun i => 1 - p i)
    (fun i => by linarith [hq1 i]) (fun i => by linarith [hpq i])
  rw [parallelRel_eq, parallelRel_eq]; linarith

theorem parallelRel_const (n : ℕ) (a : ℝ) :
    parallelRel (fun _ : Fin n => a) = 1 - (1 - a) ^ n := by
  simp [parallelRel]

theorem seriesRel_le_parallelRel {n : ℕ} {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ i, p i ≤ 1) (i : Fin n) : seriesRel p ≤ parallelRel p :=
  (seriesRel_le h0 h1 i).trans (le_parallelRel h0 h1 i)

/-! ### Exponential components: hazard additivity and mean time to failure -/

/-- Competing risks: a series of exponential components is exponential with summed rate. -/
theorem series_exp_surv {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) :
    seriesRel (fun i => exp (-(lam i * t))) = exp (-((∑ i, lam i) * t)) := by
  unfold seriesRel
  rw [← Real.exp_sum, sum_mul, ← sum_neg_distrib]

theorem series_exp_cumHaz {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) :
    -Real.log (seriesRel (fun i => exp (-(lam i * t)))) = (∑ i, lam i) * t := by
  rw [series_exp_surv, Real.log_exp, neg_neg]

/-- Hazard additivity: the series hazard rate is the sum of component rates. -/
theorem series_exp_hazard {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => -Real.log (seriesRel (fun i => exp (-(lam i * s))))) (∑ i, lam i) t := by
  have h : (fun s => -Real.log (seriesRel (fun i => exp (-(lam i * s))))) =
      fun s => (∑ i, lam i) * s := funext fun s => series_exp_cumHaz lam s
  rw [h]
  simpa using (hasDerivAt_id t).const_mul (∑ i, lam i)

theorem integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), exp (-(c * t)) = 1 / c := by
  have hc' := hc.ne'
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t => -exp (-(c * t)) / c) (exp (-(c * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t => -(c * t)) (-(c * 1)) x := ((hasDerivAt_id x).const_mul c).neg
    have h2 := (h1.exp.neg).div_const c
    convert h2 using 1
    field_simp
  have hint : IntegrableOn (fun t => exp (-(c * t))) (Set.Ioi 0) := by
    simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hc
  have hexp : Filter.Tendsto (fun t => exp (-(c * t))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hc)
  have hlim : Filter.Tendsto (fun t => -exp (-(c * t)) / c) Filter.atTop (nhds (-0 / c)) :=
    hexp.neg.div_const c
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp
  ring

/-- Series MTTF: the improper integral of the series survival is 1 / (sum of rates). -/
theorem series_exp_mttf {n : ℕ} (lam : Fin n → ℝ) (hpos : 0 < ∑ i, lam i) :
    ∫ t in Set.Ioi (0 : ℝ), seriesRel (fun i => exp (-(lam i * t))) = 1 / ∑ i, lam i := by
  simp_rw [series_exp_surv]
  exact integral_exp_neg_mul_Ioi hpos

/-- Single exponential component: MTTF = 1 / lambda. -/
theorem exp_mttf {lam : ℝ} (hl : 0 < lam) : ∫ t in Set.Ioi (0 : ℝ), exp (-(lam * t)) = 1 / lam :=
  integral_exp_neg_mul_Ioi hl

theorem parallel_exp_surv (n : ℕ) (lam t : ℝ) :
    parallelRel (fun _ : Fin n => exp (-(lam * t))) = 1 - (1 - exp (-(lam * t))) ^ n :=
  parallelRel_const n _

theorem parallel_term_integral {lam : ℝ} (hl : 0 < lam) (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), exp (-(lam * t)) * (1 - exp (-(lam * t))) ^ k = 1 / (lam * (k + 1)) := by
  have hl' := hl.ne'
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt
      (fun t => (1 - exp (-(lam * t))) ^ (k + 1) / (lam * (k + 1)))
      (exp (-(lam * x)) * (1 - exp (-(lam * x))) ^ k) x := by
    intro x _
    have h1 : HasDerivAt (fun t => -(lam * t)) (-(lam * 1)) x :=
      ((hasDerivAt_id x).const_mul lam).neg
    have h2 := ((h1.exp.const_sub 1).pow (k + 1)).div_const (lam * (k + 1))
    convert h2 using 1
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  have hint : IntegrableOn (fun t => exp (-(lam * t)) * (1 - exp (-(lam * t))) ^ k) (Set.Ioi 0) := by
    have hg : IntegrableOn (fun t => exp (-(lam * t))) (Set.Ioi 0) := by
      simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hl
    refine hg.mono' ((by fun_prop : Continuous fun t =>
      exp (-(lam * t)) * (1 - exp (-(lam * t))) ^ k).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht' : (0 : ℝ) < t := ht
    have he1 : exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have he0 : 0 < exp (-(lam * t)) := Real.exp_pos _
    have hp0 : 0 ≤ 1 - exp (-(lam * t)) := by linarith
    have hp1 : (1 - exp (-(lam * t))) ^ k ≤ 1 := pow_le_one₀ hp0 (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [pow_nonneg hp0 k]
  have hexp : Filter.Tendsto (fun t => exp (-(lam * t))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hl)
  have hlim : Filter.Tendsto (fun t => (1 - exp (-(lam * t))) ^ (k + 1) / (lam * (k + 1)))
      Filter.atTop (nhds ((1 - 0) ^ (k + 1) / (lam * (k + 1)))) :=
    ((tendsto_const_nhds.sub hexp).pow (k + 1)).div_const _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp

/-- Parallel MTTF with identical exponential components: (1 / lambda) H_n (harmonic growth). -/
theorem parallel_exp_mttf {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), parallelRel (fun _ : Fin n => exp (-(lam * t))) =
      (1 / lam) * ∑ k ∈ range n, 1 / ((k : ℝ) + 1) := by
  have hpt : ∀ t : ℝ, parallelRel (fun _ : Fin n => exp (-(lam * t))) =
      ∑ k ∈ range n, exp (-(lam * t)) * (1 - exp (-(lam * t))) ^ k := by
    intro t
    rw [parallelRel_const, ← mul_sum]
    have := geom_sum_mul (1 - exp (-(lam * t))) n
    linear_combination this
  simp_rw [hpt]
  have hint : ∀ k ∈ range n, Integrable (fun t => exp (-(lam * t)) * (1 - exp (-(lam * t))) ^ k)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro k _
    by_contra hcon
    have := parallel_term_integral hl k
    rw [integral_undef hcon] at this
    have : (0 : ℝ) < 1 / (lam * (k + 1)) := by positivity
    linarith
  rw [integral_finsetSum _ hint, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [parallel_term_integral hl k]
  field_simp

theorem parallel_exp_mttf_harmonic {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), parallelRel (fun _ : Fin n => exp (-(lam * t))) =
      (1 / lam) * (harmonic n : ℝ) := by
  rw [parallel_exp_mttf hl, harmonic]
  push_cast
  simp [one_div]

/-! ## 2. k-out-of-n systems -/

/-- Binomial term C(n, j) p^j (1 - p)^(n - j). -/
def binTerm (n j : ℕ) (p : ℝ) : ℝ := (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- k-out-of-n reliability with identical components of reliability p. -/
def kOfNRel (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Icc k n, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

theorem kOfNRel_eq (n k : ℕ) (p : ℝ) : kOfNRel n k p = ∑ j ∈ Icc k n, binTerm n j p := rfl

theorem binTerm_nonneg {n j : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ binTerm n j p := by
  unfold binTerm
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem sum_binTerm (n : ℕ) (p : ℝ) : ∑ j ∈ range (n + 1), binTerm n j p = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact sum_congr rfl fun j _ => by unfold binTerm; ring

theorem Icc_eq_Ico_succ (k n : ℕ) : Icc k n = Ico k (n + 1) := by
  ext j; simp only [mem_Icc, mem_Ico]; omega

theorem lower_add_kOfNRel {n k : ℕ} (hk : k ≤ n + 1) (p : ℝ) :
    ∑ j ∈ range k, binTerm n j p + kOfNRel n k p = 1 := by
  rw [← sum_binTerm n p, ← sum_range_add_sum_Ico _ hk, kOfNRel_eq, Icc_eq_Ico_succ]

theorem kOfNRel_eq_one_sub {n k : ℕ} (hk : k ≤ n + 1) (p : ℝ) :
    kOfNRel n k p = 1 - ∑ j ∈ range k, binTerm n j p := by
  have := lower_add_kOfNRel hk p; linarith

theorem kOfNRel_nonneg (n k : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ kOfNRel n k p :=
  sum_nonneg fun _ _ => binTerm_nonneg h0 h1

theorem kOfNRel_le_one (n k : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : kOfNRel n k p ≤ 1 := by
  by_cases hk : k ≤ n + 1
  · rw [kOfNRel_eq_one_sub hk]
    have := sum_nonneg (s := range k) fun j _ => binTerm_nonneg (n := n) (j := j) h0 h1
    linarith
  · rw [kOfNRel, Icc_eq_empty (by omega)]; simp

/-- 0-out-of-n: always works. -/
theorem kOfNRel_zero (n : ℕ) (p : ℝ) : kOfNRel n 0 p = 1 := by
  rw [kOfNRel_eq_one_sub (Nat.zero_le _)]; simp

/-- 1-out-of-n is the parallel system. -/
theorem kOfNRel_one (n : ℕ) (p : ℝ) : kOfNRel n 1 p = 1 - (1 - p) ^ n := by
  rw [kOfNRel_eq_one_sub (by omega)]; simp [binTerm]

theorem kOfNRel_one_eq_parallel (n : ℕ) (p : ℝ) :
    kOfNRel n 1 p = parallelRel (fun _ : Fin n => p) := by
  rw [kOfNRel_one, parallelRel_const]

/-- n-out-of-n is the series system. -/
theorem kOfNRel_self (n : ℕ) (p : ℝ) : kOfNRel n n p = p ^ n := by
  simp [kOfNRel]

theorem kOfNRel_self_eq_series (n : ℕ) (p : ℝ) :
    kOfNRel n n p = seriesRel (fun _ : Fin n => p) := by
  rw [kOfNRel_self, seriesRel_const]

theorem kOfNRel_at_zero {n k : ℕ} (hk : 1 ≤ k) : kOfNRel n k 0 = 0 := by
  refine sum_eq_zero fun j hj => ?_
  simp only [mem_Icc] at hj
  simp [zero_pow (show j ≠ 0 by omega)]

theorem kOfNRel_at_one {n k : ℕ} (hk : k ≤ n) : kOfNRel n k 1 = 1 := by
  rw [kOfNRel_eq_one_sub (by omega)]
  rw [sum_eq_zero fun j hj => ?_]
  · simp
  · simp only [mem_range] at hj
    simp [binTerm, zero_pow (show n - j ≠ 0 by omega)]

theorem kOfNRel_empty {n k : ℕ} (hk : n < k) (p : ℝ) : kOfNRel n k p = 0 := by
  rw [kOfNRel, Icc_eq_empty (by omega)]; simp

theorem kOfNRel_succ {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    kOfNRel n k p = binTerm n k p + kOfNRel n (k + 1) p := by
  rw [kOfNRel_eq, kOfNRel_eq, ← insert_Icc_add_one_left_eq_Icc hk, sum_insert (by simp)]

/-- Raising the threshold k can only lower k-out-of-n reliability. -/
theorem kOfNRel_succ_le (n k : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    kOfNRel n (k + 1) p ≤ kOfNRel n k p := by
  by_cases hk : k ≤ n
  · rw [kOfNRel_succ hk p]; linarith [binTerm_nonneg (n := n) (j := k) h0 h1]
  · rw [kOfNRel_empty (by omega), kOfNRel_empty (by omega)]

theorem kOfNRel_antitone_k (n : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Antitone fun k => kOfNRel n k p :=
  antitone_nat_of_succ_le fun k => kOfNRel_succ_le n k h0 h1

/-- Exact duality kOfN(n, k, 1 - p) = 1 - kOfN(n, n - k + 1, p). -/
theorem kOfNRel_dual {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (p : ℝ) :
    kOfNRel n k (1 - p) = 1 - kOfNRel n (n - k + 1) p := by
  have hlow := lower_add_kOfNRel (n := n) (k := n - k + 1) (by omega) p
  have hrefl : kOfNRel n k (1 - p) = ∑ j ∈ range (n - k + 1), binTerm n j p := by
    rw [kOfNRel_eq, Icc_eq_Ico_succ]
    have := sum_Ico_reflect (fun j => binTerm n j p) k (m := n + 1) (n := n) le_rfl
    rw [show n + 1 - (n + 1) = 0 by omega, show n + 1 - k = n - k + 1 by omega,
      ← range_eq_Ico] at this
    rw [← this]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_Ico] at hj
    unfold binTerm
    rw [Nat.choose_symm (by omega), show n - (n - j) = j by omega, sub_sub_cancel]
    ring
  linarith

/-- Derivative of k-out-of-n reliability: n C(n - 1, k - 1) p^(k - 1) (1 - p)^(n - k). -/
def kOfNDeriv (n k : ℕ) (p : ℝ) : ℝ :=
  n * (Nat.choose (n - 1) (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k)

theorem hasDerivAt_binTerm_succ (a b : ℕ) (p : ℝ) :
    HasDerivAt (fun q => binTerm (a + b + 2) (a + 1) q)
      (kOfNDeriv (a + b + 2) (a + 1) p - kOfNDeriv (a + b + 2) (a + 2) p) p := by
  have hfun : (fun q => binTerm (a + b + 2) (a + 1) q) =
      fun q => ((a + b + 2).choose (a + 1) : ℝ) * (q ^ (a + 1) * (1 - q) ^ (b + 1)) := by
    funext q; unfold binTerm; rw [show a + b + 2 - (a + 1) = b + 1 by omega]; ring
  rw [hfun]
  have h := ((hasDerivAt_pow (a + 1) p).mul
    (((hasDerivAt_id' p).const_sub 1).pow (b + 1))).const_mul ((a + b + 2).choose (a + 1) : ℝ)
  have c1 : ((a + b + 2).choose (a + 1) : ℝ) * (a + 1) = (a + b + 2) * ((a + b + 1).choose a) := by
    have := Nat.add_one_mul_choose_eq (a + b + 1) a
    rw [show a + b + 1 + 1 = a + b + 2 by omega] at this
    exact_mod_cast this.symm
  have c2 : ((a + b + 2).choose (a + 1) : ℝ) * (b + 1) =
      (a + b + 2) * ((a + b + 1).choose (a + 1)) := by
    have := Nat.choose_mul_succ_eq (a + b + 1) (a + 1)
    rw [show a + b + 1 + 1 - (a + 1) = b + 1 by omega,
      show a + b + 1 + 1 = a + b + 2 by omega] at this
    exact_mod_cast this.symm.trans (mul_comm _ _)
  simp only [Pi.pow_apply, Pi.mul_apply] at h
  convert h using 1
  unfold kOfNDeriv
  simp only [show a + b + 2 - 1 = a + b + 1 by omega, show a + 1 - 1 = a by omega,
    show a + b + 2 - (a + 1) = b + 1 by omega, show a + 2 - 1 = a + 1 by omega,
    show a + b + 2 - (a + 2) = b by omega, show b + 1 - 1 = b by omega]
  push_cast
  linear_combination (-(p ^ a * (1 - p) ^ (b + 1))) * c1 + (p ^ (a + 1) * (1 - p) ^ b) * c2

theorem hasDerivAt_kOfNRel_aux (p : ℝ) :
    ∀ b k n : ℕ, 1 ≤ k → n = k + b → HasDerivAt (kOfNRel n k) (kOfNDeriv n k p) p := by
  intro b
  induction b with
  | zero =>
    intro k n hk hn
    simp only [hn, Nat.add_zero]
    have hfun : kOfNRel k k = fun q => q ^ k := funext fun q => kOfNRel_self k q
    rw [hfun]
    convert hasDerivAt_pow k p using 1
    unfold kOfNDeriv; simp
  | succ b ih =>
    intro k n hk hn
    obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
    obtain rfl : n = a + b + 2 := by omega
    have hfun : kOfNRel (a + b + 2) (a + 1) =
        fun q => binTerm (a + b + 2) (a + 1) q + kOfNRel (a + b + 2) (a + 2) q :=
      funext fun q => kOfNRel_succ (by omega) q
    rw [hfun]
    have h2 := ih (a + 2) (a + b + 2) (by omega) (by omega)
    convert (hasDerivAt_binTerm_succ a b p).add h2 using 1
    ring

/-- Telescoping derivative of k-out-of-n reliability. -/
theorem hasDerivAt_kOfNRel {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (p : ℝ) :
    HasDerivAt (kOfNRel n k) (kOfNDeriv n k p) p :=
  hasDerivAt_kOfNRel_aux p (n - k) k n hk1 (by omega)

theorem kOfNDeriv_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    0 < kOfNDeriv n k p := by
  unfold kOfNDeriv
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (0 : ℝ) < (Nat.choose (n - 1) (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have : 0 < 1 - p := by linarith
  positivity

/-- Moore-Shannon: k-out-of-n reliability is strictly increasing in p on [0, 1]. -/
theorem kOfNRel_strictMonoOn {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    StrictMonoOn (kOfNRel n k) (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · exact fun x _ => (hasDerivAt_kOfNRel hk1 hkn x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_kOfNRel hk1 hkn x).deriv]
    exact kOfNDeriv_pos hk1 hkn hx.1 hx.2

theorem kOfNRel_lt_of_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {p q : ℝ} (hp : 0 ≤ p)
    (hq : q ≤ 1) (hpq : p < q) : kOfNRel n k p < kOfNRel n k q :=
  kOfNRel_strictMonoOn hk1 hkn ⟨hp, by linarith⟩ ⟨by linarith, hq⟩ hpq

theorem kOfNRel_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) :
    0 < kOfNRel n k p := by
  have := kOfNRel_lt_of_lt hk1 hkn le_rfl h1 h0
  rwa [kOfNRel_at_zero hk1] at this

theorem kOfNRel_lt_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) :
    kOfNRel n k p < 1 := by
  have := kOfNRel_lt_of_lt hk1 hkn h0 le_rfl h1
  rwa [kOfNRel_at_one hkn] at this

/-! ### Triple modular redundancy (2-out-of-3) -/

theorem tmr_eq (p : ℝ) : kOfNRel 3 2 p = 3 * p ^ 2 - 2 * p ^ 3 := by
  rw [kOfNRel_succ (by norm_num), show (2 : ℕ) + 1 = 3 from rfl, kOfNRel_self]
  unfold binTerm
  norm_num [Nat.choose]
  ring

theorem tmr_sub (p : ℝ) : kOfNRel 3 2 p - p = p * (2 * p - 1) * (1 - p) := by
  rw [tmr_eq]; ring

/-- TMR pivotal decomposition on the first unit: works -> parallel pair, fails -> series pair. -/
theorem tmr_pivotal (p : ℝ) :
    kOfNRel 3 2 p = p * parallelRel (fun _ : Fin 2 => p) + (1 - p) * seriesRel (fun _ : Fin 2 => p) := by
  rw [tmr_eq, parallelRel_const, seriesRel_const]; ring

/-- TMR S-curve: redundancy helps exactly when p is in (1/2, 1). -/
theorem tmr_gt_iff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : p < kOfNRel 3 2 p ↔ 1 / 2 < p ∧ p < 1 := by
  rw [← sub_pos, tmr_sub]
  constructor
  · intro h
    by_contra hc
    rcases not_and_or.mp hc with h' | h'
    · push Not at h'
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
    · push Not at h'
      have : p = 1 := le_antisymm h1 h'
      subst this; norm_num at h
  · rintro ⟨ha, hb⟩
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem tmr_eq_iff (p : ℝ) : kOfNRel 3 2 p = p ↔ p = 0 ∨ p = 1 / 2 ∨ p = 1 := by
  rw [← sub_eq_zero, tmr_sub]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h | h | h) <;> subst h <;> norm_num

/-- TMR hurts exactly when p is in (0, 1/2). -/
theorem tmr_lt_iff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : kOfNRel 3 2 p < p ↔ 0 < p ∧ p < 1 / 2 := by
  rw [← sub_neg, tmr_sub]
  constructor
  · intro h
    by_contra hc
    rcases not_and_or.mp hc with h' | h'
    · push Not at h'
      have : p = 0 := le_antisymm h' h0
      subst this; norm_num at h
    · push Not at h'
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  · rintro ⟨ha, hb⟩
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (by linarith)) (by linarith)

/-! ## 3. Barlow-Proschan: component redundancy beats system redundancy -/

theorem bp_step {X Y Z a b : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hZ : X + Y - X * Y ≤ Z) :
    X * (1 - a) + Y * (1 - b) - X * (1 - a) * (Y * (1 - b)) ≤ Z * (1 - a * b) := by
  have hab : 0 ≤ 1 - a * b := by nlinarith
  have key : (X + Y - X * Y) * (1 - a * b) - (X * (1 - a) + Y * (1 - b) - X * (1 - a) * (Y * (1 - b)))
      = X * (1 - Y) * a * (1 - b) + Y * (1 - X) * b * (1 - a) := by ring
  have e1 := mul_nonneg (mul_nonneg (mul_nonneg hX0 (sub_nonneg.2 hY1)) ha0) (sub_nonneg.2 hb1)
  have e2 := mul_nonneg (mul_nonneg (mul_nonneg hY0 (sub_nonneg.2 hX1)) hb0) (sub_nonneg.2 ha1)
  have := mul_le_mul_of_nonneg_right hZ hab
  linarith

theorem bp_step_strict {X Y Z a b : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hY0 : 0 < Y) (hY1 : Y < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hZ : X + Y - X * Y ≤ Z) :
    X * (1 - a) + Y * (1 - b) - X * (1 - a) * (Y * (1 - b)) < Z * (1 - a * b) := by
  have hab : 0 ≤ 1 - a * b := by nlinarith
  have key : (X + Y - X * Y) * (1 - a * b) - (X * (1 - a) + Y * (1 - b) - X * (1 - a) * (Y * (1 - b)))
      = X * (1 - Y) * a * (1 - b) + Y * (1 - X) * b * (1 - a) := by ring
  have e1 := mul_pos (mul_pos (mul_pos hX0 (sub_pos.2 hY1)) ha0) (sub_pos.2 hb1)
  have e2 := mul_pos (mul_pos (mul_pos hY0 (sub_pos.2 hX1)) hb0) (sub_pos.2 ha1)
  have := mul_le_mul_of_nonneg_right hZ hab
  linarith

theorem prod_one_sub_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h0 : ∀ j ∈ s, 0 ≤ f j)
    (h1 : ∀ j ∈ s, f j ≤ 1) : 0 ≤ ∏ j ∈ s, (1 - f j) ∧ ∏ j ∈ s, (1 - f j) ≤ 1 :=
  ⟨prod_nonneg fun j hj => by linarith [h1 j hj],
    prod_le_one₀ (fun j hj => by linarith [h1 j hj]) (fun j hj => by linarith [h0 j hj])⟩

theorem prod_lt_one_of_mem {ι : Type*} {s : Finset ι} {u : ι → ℝ} (h0 : ∀ j ∈ s, 0 ≤ u j)
    (h1 : ∀ j ∈ s, u j ≤ 1) {b : ι} (hb : b ∈ s) (hlt : u b < 1) : ∏ j ∈ s, u j < 1 := by
  classical
  rw [← mul_prod_erase s u hb]
  have := prod_le_one₀ (s := s.erase b) (fun j hj => h0 j (mem_of_mem_erase hj))
    (fun j hj => h1 j (mem_of_mem_erase hj))
  nlinarith [h0 b hb]

/-- Key two-level inequality: (1 - prod(1 - f)) (1 - prod(1 - g)) ≥ 1 - prod(1 - f g). -/
theorem bp_key {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (hf0 : ∀ j ∈ s, 0 ≤ f j)
    (hf1 : ∀ j ∈ s, f j ≤ 1) (hg0 : ∀ j ∈ s, 0 ≤ g j) (hg1 : ∀ j ∈ s, g j ≤ 1) :
    1 - ∏ j ∈ s, (1 - f j * g j) ≤ (1 - ∏ j ∈ s, (1 - f j)) * (1 - ∏ j ∈ s, (1 - g j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, prod_insert ha]
    have ih' := ih (fun j hj => hf0 j (mem_insert_of_mem hj)) (fun j hj => hf1 j (mem_insert_of_mem hj))
      (fun j hj => hg0 j (mem_insert_of_mem hj)) (fun j hj => hg1 j (mem_insert_of_mem hj))
    obtain ⟨hX0, hX1⟩ := prod_one_sub_mem s f (fun j hj => hf0 j (mem_insert_of_mem hj))
      (fun j hj => hf1 j (mem_insert_of_mem hj))
    obtain ⟨hY0, hY1⟩ := prod_one_sub_mem s g (fun j hj => hg0 j (mem_insert_of_mem hj))
      (fun j hj => hg1 j (mem_insert_of_mem hj))
    have := bp_step hX0 hX1 hY0 hY1 (hf0 a (mem_insert_self a s)) (hf1 a (mem_insert_self a s))
      (hg0 a (mem_insert_self a s)) (hg1 a (mem_insert_self a s)) (Z := ∏ j ∈ s, (1 - f j * g j))
      (by nlinarith [ih'])
    nlinarith [this]

theorem bp_key_strict {ι : Type*} (s : Finset ι) (hs : 1 < s.card) (f g : ι → ℝ)
    (hf0 : ∀ j ∈ s, 0 < f j) (hf1 : ∀ j ∈ s, f j < 1) (hg0 : ∀ j ∈ s, 0 < g j)
    (hg1 : ∀ j ∈ s, g j < 1) :
    1 - ∏ j ∈ s, (1 - f j * g j) < (1 - ∏ j ∈ s, (1 - f j)) * (1 - ∏ j ∈ s, (1 - g j)) := by
  classical
  obtain ⟨a, ha⟩ : s.Nonempty := card_pos.1 (by omega)
  have hne : (s.erase a).Nonempty := by
    rw [← card_pos, card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := hne
  rw [← insert_erase ha]
  rw [prod_insert (by simp), prod_insert (by simp), prod_insert (by simp)]
  set t := s.erase a
  have ht : ∀ j ∈ t, j ∈ s := fun j hj => mem_of_mem_erase hj
  have ih := bp_key t f g (fun j hj => (hf0 j (ht j hj)).le) (fun j hj => (hf1 j (ht j hj)).le)
    (fun j hj => (hg0 j (ht j hj)).le) (fun j hj => (hg1 j (ht j hj)).le)
  have hX0 : 0 < ∏ j ∈ t, (1 - f j) := prod_pos fun j hj => by linarith [hf1 j (ht j hj)]
  have hY0 : 0 < ∏ j ∈ t, (1 - g j) := prod_pos fun j hj => by linarith [hg1 j (ht j hj)]
  have hX1 : ∏ j ∈ t, (1 - f j) < 1 := prod_lt_one_of_mem (fun j hj => by linarith [hf1 j (ht j hj)])
    (fun j hj => by linarith [hf0 j (ht j hj)]) hb (by linarith [hf0 b (ht b hb)])
  have hY1 : ∏ j ∈ t, (1 - g j) < 1 := prod_lt_one_of_mem (fun j hj => by linarith [hg1 j (ht j hj)])
    (fun j hj => by linarith [hg0 j (ht j hj)]) hb (by linarith [hg0 b (ht b hb)])
  have := bp_step_strict hX0 hX1 hY0 hY1 (hf0 a ha) (hf1 a ha) (hg0 a ha) (hg1 a ha)
    (Z := ∏ j ∈ t, (1 - f j * g j)) (by nlinarith [ih])
  nlinarith [this]

/-- Barlow-Proschan over finite index sets: series-of-parallels dominates parallel-of-series. -/
theorem bp_main {ι κ : Type*} (s : Finset ι) (t : Finset κ) (p : ι → κ → ℝ)
    (h0 : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ p i j) (h1 : ∀ i ∈ s, ∀ j ∈ t, p i j ≤ 1) :
    1 - ∏ j ∈ t, (1 - ∏ i ∈ s, p i j) ≤ ∏ i ∈ s, (1 - ∏ j ∈ t, (1 - p i j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sub_self]
    have : 0 ≤ ∏ j ∈ t, (0 : ℝ) := prod_nonneg fun _ _ => le_rfl
    linarith
  | insert a s ha ih =>
    rw [prod_insert ha]
    simp_rw [prod_insert ha]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hP0 : 0 ≤ 1 - ∏ j ∈ t, (1 - p a j) := by
      have := (prod_one_sub_mem t (p a) (h0 a (mem_insert_self a s)) (h1 a (mem_insert_self a s))).2
      linarith
    have hkey := bp_key t (p a) (fun j => ∏ i ∈ s, p i j) (h0 a (mem_insert_self a s))
      (h1 a (mem_insert_self a s))
      (fun j hj => prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi) j hj)
      (fun j hj => prod_le_one₀ (fun i hi => h0 i (mem_insert_of_mem hi) j hj)
        (fun i hi => h1 i (mem_insert_of_mem hi) j hj))
    exact hkey.trans (mul_le_mul_of_nonneg_left ih' hP0)

theorem bp_main_strict {ι κ : Type*} (s : Finset ι) (t : Finset κ) (hs : 1 < s.card)
    (ht : 1 < t.card) (p : ι → κ → ℝ) (h0 : ∀ i ∈ s, ∀ j ∈ t, 0 < p i j)
    (h1 : ∀ i ∈ s, ∀ j ∈ t, p i j < 1) :
    1 - ∏ j ∈ t, (1 - ∏ i ∈ s, p i j) < ∏ i ∈ s, (1 - ∏ j ∈ t, (1 - p i j)) := by
  classical
  obtain ⟨a, ha⟩ : s.Nonempty := card_pos.1 (by omega)
  have hne : (s.erase a).Nonempty := by
    rw [← card_pos, card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := hne
  rw [← insert_erase ha]
  rw [prod_insert (by simp)]
  simp_rw [prod_insert (show a ∉ s.erase a by simp)]
  set u := s.erase a
  have hu : ∀ i ∈ u, i ∈ s := fun i hi => mem_of_mem_erase hi
  have ih := bp_main u t p (fun i hi j hj => (h0 i (hu i hi) j hj).le)
    (fun i hi j hj => (h1 i (hu i hi) j hj).le)
  have hP0 : 0 ≤ 1 - ∏ j ∈ t, (1 - p a j) := by
    have := (prod_one_sub_mem t (p a) (fun j hj => (h0 a ha j hj).le)
      (fun j hj => (h1 a ha j hj).le)).2
    linarith
  have hkey := bp_key_strict t ht (p a) (fun j => ∏ i ∈ u, p i j) (h0 a ha) (h1 a ha)
    (fun j hj => prod_pos fun i hi => h0 i (hu i hi) j hj)
    (fun j hj => prod_lt_one_of_mem (fun i hi => (h0 i (hu i hi) j hj).le)
      (fun i hi => (h1 i (hu i hi) j hj).le) hb (h1 b (hu b hb) j hj))
  exact hkey.trans_le (mul_le_mul_of_nonneg_left ih hP0)

/-- Barlow-Proschan for m subsystems in series, each with r redundant copies. -/
theorem barlow_proschan {m r : ℕ} (p : Fin m → Fin r → ℝ) (h0 : ∀ i j, 0 ≤ p i j)
    (h1 : ∀ i j, p i j ≤ 1) :
    1 - ∏ j, (1 - ∏ i, p i j) ≤ ∏ i, (1 - ∏ j, (1 - p i j)) :=
  bp_main univ univ p (fun i _ j _ => h0 i j) (fun i _ j _ => h1 i j)

/-- The same statement phrased with the series / parallel reliability functions. -/
theorem barlow_proschan_rel {m r : ℕ} (p : Fin m → Fin r → ℝ) (h0 : ∀ i j, 0 ≤ p i j)
    (h1 : ∀ i j, p i j ≤ 1) :
    parallelRel (fun j => seriesRel (fun i => p i j)) ≤ seriesRel (fun i => parallelRel (p i)) :=
  barlow_proschan p h0 h1

theorem barlow_proschan_strict {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) (p : Fin m → Fin r → ℝ)
    (h0 : ∀ i j, 0 < p i j) (h1 : ∀ i j, p i j < 1) :
    1 - ∏ j, (1 - ∏ i, p i j) < ∏ i, (1 - ∏ j, (1 - p i j)) :=
  bp_main_strict univ univ (by simp; omega) (by simp; omega) p (fun i _ j _ => h0 i j)
    (fun i _ j _ => h1 i j)

/-- Identical components: (1 - (1 - p)^r)^m > 1 - (1 - p^m)^r for m, r ≥ 2 and p in (0, 1). -/
theorem barlow_proschan_identical_strict {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : 1 - (1 - p ^ m) ^ r < (1 - (1 - p) ^ r) ^ m := by
  have := barlow_proschan_strict hm hr (fun (_ : Fin m) (_ : Fin r) => p) (fun _ _ => hp0)
    (fun _ _ => hp1)
  simpa [prod_const, card_univ, Fintype.card_fin] using this

theorem barlow_proschan_identical {m r : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (1 - p ^ m) ^ r ≤ (1 - (1 - p) ^ r) ^ m := by
  have := barlow_proschan (fun (_ : Fin m) (_ : Fin r) => p) (fun _ _ => hp0) (fun _ _ => hp1)
  simpa [prod_const, card_univ, Fintype.card_fin] using this

/-! ## 4. Coherent systems: pivotal decomposition and Birnbaum importance -/

theorem bool_eq_true_of_le {a b : Bool} (h : a ≤ b) (ha : a = true) : b = true := by
  subst ha
  cases b
  · exact absurd h (by decide)
  · rfl

/-- Probability of the component state vector x under independence. -/
def stateWeight {n : ℕ} (p : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, (if x i then p i else 1 - p i)

/-- Weight of the state vector with component i removed. -/
def restWeight {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (x : Fin n → Bool) : ℝ :=
  ∏ k ∈ univ.erase i, (if x k then p k else 1 - p k)

/-- Multilinear reliability polynomial of the structure function phi. -/
def sysRel {n : ℕ} (φ : (Fin n → Bool) → Bool) (p : Fin n → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, (if φ x then 1 else 0) * ∏ i, (if x i then p i else 1 - p i)

/-- Structure function with component i forced to work. -/
def fixTrue {n : ℕ} (φ : (Fin n → Bool) → Bool) (i : Fin n) : (Fin n → Bool) → Bool :=
  fun x => φ (Function.update x i true)

/-- Structure function with component i forced to fail. -/
def fixFalse {n : ℕ} (φ : (Fin n → Bool) → Bool) (i : Fin n) : (Fin n → Bool) → Bool :=
  fun x => φ (Function.update x i false)

/-- Coherent structure: monotone, failing when all fail, working when all work. -/
def IsCoherent {n : ℕ} (φ : (Fin n → Bool) → Bool) : Prop :=
  Monotone φ ∧ φ (fun _ => false) = false ∧ φ (fun _ => true) = true

/-- Birnbaum importance of component i. -/
def birnbaum {n : ℕ} (φ : (Fin n → Bool) → Bool) (p : Fin n → ℝ) (i : Fin n) : ℝ :=
  sysRel (fixTrue φ i) p - sysRel (fixFalse φ i) p

/-- Flip component i of a state vector. -/
def flipAt {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool := Function.update x i (!x i)

theorem sysRel_eq {n : ℕ} (φ : (Fin n → Bool) → Bool) (p : Fin n → ℝ) :
    sysRel φ p = ∑ x, (if φ x then (1 : ℝ) else 0) * stateWeight p x := rfl

theorem stateWeight_split {n : ℕ} (p : Fin n → ℝ) (x : Fin n → Bool) (i : Fin n) :
    stateWeight p x = (if x i then p i else 1 - p i) * restWeight p i x :=
  (mul_prod_erase univ (fun k => if x k then p k else 1 - p k) (mem_univ i)).symm

theorem restWeight_update {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (x : Fin n → Bool) (b : Bool) :
    restWeight p i (Function.update x i b) = restWeight p i x := by
  unfold restWeight
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]

theorem restWeight_update_p {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (t : ℝ) (x : Fin n → Bool) :
    restWeight (Function.update p i t) i x = restWeight p i x := by
  unfold restWeight
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]

theorem stateWeight_nonneg {n : ℕ} {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (x : Fin n → Bool) : 0 ≤ stateWeight p x :=
  prod_nonneg fun i _ => by split_ifs <;> linarith [h0 i, h1 i]

/-- The state probabilities sum to one. -/
theorem sum_stateWeight {n : ℕ} (p : Fin n → ℝ) : ∑ x, stateWeight p x = 1 := by
  unfold stateWeight
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then p i else 1 - p i)]
  simp

theorem flipAt_flipAt {n : ℕ} (i : Fin n) (x : Fin n → Bool) : flipAt i (flipAt i x) = x := by
  unfold flipAt
  rw [Function.update_self, Function.update_idem, Bool.not_not, Function.update_eq_self]

theorem flipAt_apply_self {n : ℕ} (i : Fin n) (x : Fin n → Bool) : flipAt i x i = !x i := by
  simp [flipAt]

theorem sum_split_flip {n : ℕ} (i : Fin n) (F : (Fin n → Bool) → ℝ) :
    ∑ x, F x = ∑ x, (if x i then F x + F (flipAt i x) else 0) := by
  have hinv : Function.Involutive (flipAt i) := flipAt_flipAt i
  have h1 : ∑ x, (if x i then (0 : ℝ) else F x) = ∑ x, (if x i then F (flipAt i x) else 0) := by
    rw [← Equiv.sum_comp hinv.toPerm (fun x => if x i then (0 : ℝ) else F x)]
    refine sum_congr rfl fun x _ => ?_
    simp only [Function.Involutive.coe_toPerm, flipAt_apply_self]
    cases x i <;> simp
  have h2 : ∑ x, (if x i then F x + F (flipAt i x) else 0) =
      ∑ x, (if x i then F x else 0) + ∑ x, (if x i then F (flipAt i x) else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [h2, ← h1, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split_ifs <;> simp

theorem sum_weight_split {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (g : (Fin n → Bool) → ℝ) :
    ∑ x, g x * stateWeight p x = ∑ x, (if x i then (p i * g (Function.update x i true) +
      (1 - p i) * g (Function.update x i false)) * restWeight p i x else 0) := by
  rw [sum_split_flip i]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x i
  · simp only [hx, ↓reduceIte]
    have hf : flipAt i x = Function.update x i false := by simp [flipAt, hx]
    have hxt : Function.update x i true = x := Function.update_eq_self_iff.2 hx.symm
    rw [hf, stateWeight_split p x i, stateWeight_split p (Function.update x i false) i,
      restWeight_update, Function.update_self, hxt]
    simp only [hx, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [hx, Bool.false_eq_true, ↓reduceIte]

theorem sum_fix_split {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (b : Bool) (g : (Fin n → Bool) → ℝ) :
    ∑ x, g (Function.update x i b) * stateWeight p x =
      ∑ x, (if x i then g (Function.update x i b) * restWeight p i x else 0) := by
  rw [sum_weight_split p i (fun y => g (Function.update y i b))]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · simp only [Function.update_idem]; ring
  · rfl

theorem sysRel_fixTrue_eq {n : ℕ} (φ : (Fin n → Bool) → Bool) (p : Fin n → ℝ) (i : Fin n) :
    sysRel (fixTrue φ i) p = ∑ x, (if x i then
      (if φ (Function.update x i true) then (1 : ℝ) else 0) * restWeight p i x else 0) :=
  sum_fix_split p i true (fun y => if φ y then (1 : ℝ) else 0)

theorem sysRel_fixFalse_eq {n : ℕ} (φ : (Fin n → Bool) → Bool) (p : Fin n → ℝ) (i : Fin n) :
    sysRel (fixFalse φ i) p = ∑ x, (if x i then
      (if φ (Function.update x i false) then (1 : ℝ) else 0) * restWeight p i x else 0) :=
  sum_fix_split p i false (fun y => if φ y then (1 : ℝ) else 0)

/-- Pivotal decomposition: R = p_i R(1_i) + (1 - p_i) R(0_i). -/
theorem pivotal_decomposition {n : ℕ} (φ : (Fin n → Bool) → Bool) (p : Fin n → ℝ) (i : Fin n) :
    sysRel φ p = p i * sysRel (fixTrue φ i) p + (1 - p i) * sysRel (fixFalse φ i) p := by
  rw [sysRel_eq, sum_weight_split p i, sysRel_fixTrue_eq, sysRel_fixFalse_eq, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

/-- The conditional reliabilities do not depend on p_i. -/
theorem sysRel_fixTrue_update {n : ℕ} (φ : (Fin n → Bool) → Bool) (p : Fin n → ℝ) (i : Fin n)
    (t : ℝ) : sysRel (fixTrue φ i) (Function.update p i t) = sysRel (fixTrue φ i) p := by
  rw [sysRel_fixTrue_eq, sysRel_fixTrue_eq]; simp only [restWeight_update_p]

theorem sysRel_fixFalse_update {n : ℕ} (φ : (Fin n → Bool) → Bool) (p : Fin n → ℝ) (i : Fin n)
    (t : ℝ) : sysRel (fixFalse φ i) (Function.update p i t) = sysRel (fixFalse φ i) p := by
  rw [sysRel_fixFalse_eq, sysRel_fixFalse_eq]; simp only [restWeight_update_p]

/-- Reliability is affine in each p_i. -/
theorem sysRel_update_affine {n : ℕ} (φ : (Fin n → Bool) → Bool) (p : Fin n → ℝ) (i : Fin n)
    (t : ℝ) : sysRel φ (Function.update p i t) =
      t * sysRel (fixTrue φ i) p + (1 - t) * sysRel (fixFalse φ i) p := by
  rw [pivotal_decomposition φ _ i, Function.update_self, sysRel_fixTrue_update,
    sysRel_fixFalse_update]

/-- Birnbaum importance is the partial derivative of system reliability in p_i. -/
theorem hasDerivAt_sysRel {n : ℕ} (φ : (Fin n → Bool) → Bool) (p : Fin n → ℝ) (i : Fin n)
    (t : ℝ) : HasDerivAt (fun s => sysRel φ (Function.update p i s)) (birnbaum φ p i) t := by
  have h : (fun s => sysRel φ (Function.update p i s)) =
      fun s => s * sysRel (fixTrue φ i) p + (1 - s) * sysRel (fixFalse φ i) p :=
    funext fun s => sysRel_update_affine φ p i s
  rw [h]
  have := ((hasDerivAt_id' t).mul_const (sysRel (fixTrue φ i) p)).add
    (((hasDerivAt_id' t).const_sub 1).mul_const (sysRel (fixFalse φ i) p))
  convert this using 1
  unfold birnbaum; ring

/-- Birnbaum importance as the reliability difference R(1_i, p) - R(0_i, p). -/
theorem birnbaum_eq_update {n : ℕ} (φ : (Fin n → Bool) → Bool) (p : Fin n → ℝ) (i : Fin n) :
    birnbaum φ p i = sysRel φ (Function.update p i 1) - sysRel φ (Function.update p i 0) := by
  rw [sysRel_update_affine, sysRel_update_affine, birnbaum]; ring

theorem sysRel_nonneg {n : ℕ} (φ : (Fin n → Bool) → Bool) {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ i, p i ≤ 1) : 0 ≤ sysRel φ p :=
  sum_nonneg fun x _ => mul_nonneg (by split_ifs <;> norm_num) (stateWeight_nonneg h0 h1 x)

theorem sysRel_le_one {n : ℕ} (φ : (Fin n → Bool) → Bool) {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ i, p i ≤ 1) : sysRel φ p ≤ 1 := by
  rw [← sum_stateWeight p, sysRel_eq]
  exact sum_le_sum fun x _ => by
    have := stateWeight_nonneg h0 h1 x
    split_ifs <;> linarith

theorem sysRel_mono_struct {n : ℕ} {φ ψ : (Fin n → Bool) → Bool} (hφψ : ∀ x, φ x = true → ψ x = true)
    {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) : sysRel φ p ≤ sysRel ψ p := by
  rw [sysRel_eq, sysRel_eq]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (stateWeight_nonneg h0 h1 x)
  by_cases hx : φ x = true
  · simp [hx, hφψ x hx]
  · simp only [hx, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num

/-- For monotone phi the Birnbaum importance is nonnegative. -/
theorem birnbaum_nonneg {n : ℕ} {φ : (Fin n → Bool) → Bool} (hφ : Monotone φ) {p : Fin n → ℝ}
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (i : Fin n) : 0 ≤ birnbaum φ p i := by
  have := sysRel_mono_struct (φ := fixFalse φ i) (ψ := fixTrue φ i) (fun x hx => by
    have hle : Function.update x i false ≤ Function.update x i true := by
      intro k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    have := hφ hle
    exact bool_eq_true_of_le this hx) h0 h1
  unfold birnbaum; linarith

/-- Series structure: works iff all components work. -/
def seriesStruct (n : ℕ) : (Fin n → Bool) → Bool := fun x => decide (∀ i, x i = true)

/-- Parallel structure: works iff some component works. -/
def parallelStruct (n : ℕ) : (Fin n → Bool) → Bool := fun x => decide (∃ i, x i = true)

theorem sysRel_series {n : ℕ} (p : Fin n → ℝ) : sysRel (seriesStruct n) p = seriesRel p := by
  rw [sysRel_eq, Fintype.sum_eq_single (fun _ => true)]
  · simp [seriesStruct, stateWeight, seriesRel]
  · intro x hx
    have : ¬ ∀ i, x i = true := fun h => hx (funext h)
    simp [seriesStruct, this]

theorem sysRel_parallel {n : ℕ} (p : Fin n → ℝ) : sysRel (parallelStruct n) p = parallelRel p := by
  have hpt : ∀ x : Fin n → Bool, (if parallelStruct n x then (1 : ℝ) else 0) * stateWeight p x =
      stateWeight p x - (if x = (fun _ => false) then stateWeight p x else 0) := by
    intro x
    by_cases hx : x = fun _ => false
    · subst hx; simp [parallelStruct]
    · have : ∃ i, x i = true := by
        by_contra h
        push Not at h
        exact hx (funext fun i => by simpa using h i)
      simp [parallelStruct, this, hx]
  rw [sysRel_eq]
  simp_rw [hpt]
  rw [sum_sub_distrib, sum_stateWeight]
  simp [stateWeight, parallelRel]

theorem seriesStruct_coherent (n : ℕ) (hn : 0 < n) : IsCoherent (seriesStruct n) := by
  refine ⟨fun x y hxy => ?_, ?_, ?_⟩
  · by_cases h : ∀ i, x i = true
    · have : ∀ i, y i = true := fun i => bool_eq_true_of_le (hxy i) (h i)
      have hy : seriesStruct n y = true := by simp [seriesStruct, this]
      rw [hy]; exact Bool.le_true _
    · simp [seriesStruct, h]
  · simp only [seriesStruct, decide_eq_false_iff_not]
    exact fun h => by simpa using h ⟨0, hn⟩
  · simp [seriesStruct]

theorem parallelStruct_coherent (n : ℕ) (hn : 0 < n) : IsCoherent (parallelStruct n) := by
  refine ⟨fun x y hxy => ?_, ?_, ?_⟩
  · by_cases h : ∃ i, x i = true
    · obtain ⟨i, hi⟩ := h
      have : y i = true := bool_eq_true_of_le (hxy i) hi
      have hy : parallelStruct n y = true := decide_eq_true ⟨i, this⟩
      rw [hy]; exact Bool.le_true _
    · simp [parallelStruct, h]
  · simp [parallelStruct]
  · show decide (∃ i : Fin n, (fun _ : Fin n => true) i = true) = true
    exact decide_eq_true ⟨⟨0, hn⟩, rfl⟩

/-- Coherent bounds: series ≤ any system with phi(0) = 0, phi(1) = 1 ≤ parallel. -/
theorem series_le_sysRel {n : ℕ} {φ : (Fin n → Bool) → Bool} (h1φ : φ (fun _ => true) = true)
    {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) : seriesRel p ≤ sysRel φ p := by
  rw [← sysRel_series]
  refine sysRel_mono_struct (fun x hx => ?_) h0 h1
  have : x = fun _ => true := funext fun i => by simpa [seriesStruct] using (by simpa [seriesStruct] using hx : ∀ i, x i = true) i
  rw [this]; exact h1φ

theorem sysRel_le_parallel {n : ℕ} {φ : (Fin n → Bool) → Bool} (h0φ : φ (fun _ => false) = false)
    {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) : sysRel φ p ≤ parallelRel p := by
  rw [← sysRel_parallel]
  refine sysRel_mono_struct (fun x hx => ?_) h0 h1
  by_contra hc
  simp only [parallelStruct, decide_eq_true_eq, not_exists, Bool.not_eq_true] at hc
  have : x = fun _ => false := funext hc
  rw [this, h0φ] at hx
  exact Bool.false_ne_true hx

theorem update_mul_prod_erase {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (t : ℝ) (u : ℝ → ℝ) :
    ∏ j, u (Function.update p i t j) = u t * ∏ j ∈ univ.erase i, u (p j) := by
  rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- Series Birnbaum importance: product of the other reliabilities. -/
theorem birnbaum_series {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    birnbaum (seriesStruct n) p i = ∏ j ∈ univ.erase i, p j := by
  refine (hasDerivAt_sysRel (seriesStruct n) p i 0).unique ?_
  have hf : (fun t => sysRel (seriesStruct n) (Function.update p i t)) =
      fun t => t * ∏ j ∈ univ.erase i, p j := by
    funext t
    rw [sysRel_series, seriesRel]
    exact update_mul_prod_erase p i t id
  rw [hf]
  simpa using (hasDerivAt_id (0 : ℝ)).mul_const (∏ j ∈ univ.erase i, p j)

/-- Parallel Birnbaum importance: product of the other unreliabilities. -/
theorem birnbaum_parallel {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    birnbaum (parallelStruct n) p i = ∏ j ∈ univ.erase i, (1 - p j) := by
  refine (hasDerivAt_sysRel (parallelStruct n) p i 0).unique ?_
  have hf : (fun t => sysRel (parallelStruct n) (Function.update p i t)) =
      fun t => 1 - (1 - t) * ∏ j ∈ univ.erase i, (1 - p j) := by
    funext t
    rw [sysRel_parallel, parallelRel]
    rw [update_mul_prod_erase p i t (fun s => 1 - s)]
  rw [hf]
  have := (((hasDerivAt_id' (0 : ℝ)).const_sub 1).mul_const (∏ j ∈ univ.erase i, (1 - p j))).const_sub 1
  convert this using 1; ring

/-- Weakest link is most important in a series system. -/
theorem birnbaum_series_lt {n : ℕ} {p : Fin n → ℝ} (h0 : ∀ k, 0 < p k) {i j : Fin n}
    (hij : p i < p j) : birnbaum (seriesStruct n) p j < birnbaum (seriesStruct n) p i := by
  rw [birnbaum_series, birnbaum_series]
  have hi := seriesRel_eq_mul_erase p i
  have hj := seriesRel_eq_mul_erase p j
  have hIj : 0 < ∏ k ∈ univ.erase j, p k := prod_pos fun k _ => h0 k
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 hij) hIj, mul_le_mul_of_nonneg_left hc (h0 i).le]

/-- Strongest component is most important in a parallel system. -/
theorem birnbaum_parallel_lt {n : ℕ} {p : Fin n → ℝ} (h1 : ∀ k, p k < 1) {i j : Fin n}
    (hij : p j < p i) : birnbaum (parallelStruct n) p j < birnbaum (parallelStruct n) p i := by
  rw [birnbaum_parallel, birnbaum_parallel]
  have hi := seriesRel_eq_mul_erase (fun k => 1 - p k) i
  have hj := seriesRel_eq_mul_erase (fun k => 1 - p k) j
  have hIj : 0 < ∏ k ∈ univ.erase j, (1 - p k) := prod_pos fun k _ => by linarith [h1 k]
  simp only at hi hj
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 hij) hIj, mul_le_mul_of_nonneg_left hc (by linarith [h1 i] : 0 ≤ 1 - p i)]

/-- 2-out-of-3 majority structure. -/
def majority3 : (Fin 3 → Bool) → Bool := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

theorem sysRel_congr {n : ℕ} {φ ψ : (Fin n → Bool) → Bool} (h : ∀ x, φ x = ψ x) (p : Fin n → ℝ) :
    sysRel φ p = sysRel ψ p := by
  rw [show φ = ψ from funext h]

theorem sysRel_true {n : ℕ} (p : Fin n → ℝ) : sysRel (fun _ => true) p = 1 := by
  rw [sysRel_eq]; simp [sum_stateWeight]

theorem sysRel_false {n : ℕ} (p : Fin n → ℝ) : sysRel (fun _ => false) p = 0 := by
  simp [sysRel]

/-- A single-component structure has reliability p_i. -/
theorem sysRel_coord {n : ℕ} (p : Fin n → ℝ) (i : Fin n) : sysRel (fun x => x i) p = p i := by
  rw [pivotal_decomposition _ p i,
    sysRel_congr (φ := fixTrue (fun x => x i) i) (ψ := fun _ => true) (fun x => by simp [fixTrue]),
    sysRel_congr (φ := fixFalse (fun x => x i) i) (ψ := fun _ => false) (fun x => by simp [fixFalse]),
    sysRel_true, sysRel_false]
  ring

/-- 2-out-of-3 bridge: the majority structure has reliability p0p1 + p0p2 + p1p2 - 2p0p1p2
(pivotal decomposition on units 0 and 1). -/
theorem sysRel_majority3 (p : Fin 3 → ℝ) :
    sysRel majority3 p = p 0 * p 1 + p 0 * p 2 + p 1 * p 2 - 2 * (p 0 * p 1 * p 2) := by
  rw [pivotal_decomposition majority3 p 0, pivotal_decomposition (fixTrue majority3 0) p 1,
    pivotal_decomposition (fixFalse majority3 0) p 1,
    sysRel_congr (φ := fixTrue (fixTrue majority3 0) 1) (ψ := fun _ => true)
      (fun x => by simp +decide [fixTrue, majority3]),
    sysRel_congr (φ := fixFalse (fixTrue majority3 0) 1) (ψ := fun x => x 2)
      (fun x => by simp +decide [fixTrue, fixFalse, majority3]),
    sysRel_congr (φ := fixTrue (fixFalse majority3 0) 1) (ψ := fun x => x 2)
      (fun x => by simp +decide [fixTrue, fixFalse, majority3]),
    sysRel_congr (φ := fixFalse (fixFalse majority3 0) 1) (ψ := fun _ => false)
      (fun x => by simp +decide [fixFalse, majority3]),
    sysRel_true, sysRel_false, sysRel_coord]
  ring

theorem sysRel_majority3_const (p : ℝ) : sysRel majority3 (fun _ => p) = kOfNRel 3 2 p := by
  rw [sysRel_majority3, tmr_eq]; ring

theorem majority3_coherent : IsCoherent majority3 := by
  refine ⟨fun x y hxy => ?_, by decide, by decide⟩
  have h0 := hxy 0; have h1 := hxy 1; have h2 := hxy 2
  unfold majority3
  revert h0 h1 h2
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> decide

/-- Majority Birnbaum importance of unit 0: p1 + p2 - 2 p1 p2. -/
theorem birnbaum_majority3 (p : Fin 3 → ℝ) : birnbaum majority3 p 0 = p 1 + p 2 - 2 * (p 1 * p 2) := by
  rw [birnbaum_eq_update, sysRel_majority3, sysRel_majority3]
  simp +decide
  ring

/-! ## 5. Aging classes: IFR / IFRA / NBU and duals -/

/-- Cumulative hazard H(t) = -log S(t). -/
def cumHaz (S : ℝ → ℝ) (t : ℝ) : ℝ := -Real.log (S t)

/-- Survival function on [0, ∞): S(0) = 1 and S(t) > 0. -/
def IsSurv (S : ℝ → ℝ) : Prop := S 0 = 1 ∧ ∀ t, 0 ≤ t → 0 < S t

/-- Increasing failure rate: convex cumulative hazard on [0, ∞). -/
def IsIFR (S : ℝ → ℝ) : Prop := ConvexOn ℝ (Set.Ici 0) (cumHaz S)

/-- Decreasing failure rate: concave cumulative hazard on [0, ∞). -/
def IsDFR (S : ℝ → ℝ) : Prop := ConcaveOn ℝ (Set.Ici 0) (cumHaz S)

/-- Increasing failure rate average: H(t) / t nondecreasing on (0, ∞). -/
def IsIFRA (S : ℝ → ℝ) : Prop := ∀ s t, 0 < s → s ≤ t → cumHaz S s / s ≤ cumHaz S t / t

/-- Decreasing failure rate average: H(t) / t nonincreasing on (0, ∞). -/
def IsDFRA (S : ℝ → ℝ) : Prop := ∀ s t, 0 < s → s ≤ t → cumHaz S t / t ≤ cumHaz S s / s

/-- New better than used. -/
def IsNBU (S : ℝ → ℝ) : Prop := ∀ s t, 0 ≤ s → 0 ≤ t → S (s + t) ≤ S s * S t

/-- New worse than used. -/
def IsNWU (S : ℝ → ℝ) : Prop := ∀ s t, 0 ≤ s → 0 ≤ t → S s * S t ≤ S (s + t)

theorem cumHaz_zero {S : ℝ → ℝ} (hS : IsSurv S) : cumHaz S 0 = 0 := by
  simp [cumHaz, hS.1]

theorem surv_eq_exp {S : ℝ → ℝ} (hS : IsSurv S) {t : ℝ} (ht : 0 ≤ t) : S t = exp (-cumHaz S t) := by
  rw [cumHaz, neg_neg, exp_log (hS.2 t ht)]

theorem cumHaz_nonneg_of_le_one {S : ℝ → ℝ} (hS : IsSurv S) {t : ℝ} (ht : 0 ≤ t) (h1 : S t ≤ 1) :
    0 ≤ cumHaz S t := by
  unfold cumHaz
  have := Real.log_nonpos (hS.2 t ht).le h1
  linarith

/-- NBU is superadditivity of the cumulative hazard. -/
theorem nbu_iff_superadditive {S : ℝ → ℝ} (hS : IsSurv S) :
    IsNBU S ↔ ∀ s t, 0 ≤ s → 0 ≤ t → cumHaz S s + cumHaz S t ≤ cumHaz S (s + t) := by
  constructor
  · intro h s t hs ht
    have := h s t hs ht
    rw [surv_eq_exp hS (add_nonneg hs ht), surv_eq_exp hS hs, surv_eq_exp hS ht, ← exp_add,
      exp_le_exp] at this
    linarith
  · intro h s t hs ht
    have := h s t hs ht
    rw [surv_eq_exp hS (add_nonneg hs ht), surv_eq_exp hS hs, surv_eq_exp hS ht, ← exp_add,
      exp_le_exp]
    linarith

/-- NWU is subadditivity of the cumulative hazard. -/
theorem nwu_iff_subadditive {S : ℝ → ℝ} (hS : IsSurv S) :
    IsNWU S ↔ ∀ s t, 0 ≤ s → 0 ≤ t → cumHaz S (s + t) ≤ cumHaz S s + cumHaz S t := by
  constructor
  · intro h s t hs ht
    have := h s t hs ht
    rw [surv_eq_exp hS (add_nonneg hs ht), surv_eq_exp hS hs, surv_eq_exp hS ht, ← exp_add,
      exp_le_exp] at this
    linarith
  · intro h s t hs ht
    have := h s t hs ht
    rw [surv_eq_exp hS (add_nonneg hs ht), surv_eq_exp hS hs, surv_eq_exp hS ht, ← exp_add,
      exp_le_exp]
    linarith

/-- IFR implies IFRA: the slope from the origin of a convex H with H(0) = 0 is nondecreasing. -/
theorem ifr_imp_ifra {S : ℝ → ℝ} (hS : IsSurv S) (h : IsIFR S) : IsIFRA S := by
  intro s t hs hst
  have := h.secant_mono (a := 0) (x := s) (y := t) (Set.mem_Ici.2 le_rfl) (show (0 : ℝ) ≤ s from hs.le)
    (show (0 : ℝ) ≤ t by linarith) hs.ne' (by linarith) hst
  simpa [cumHaz_zero hS] using this

/-- IFRA implies NBU: star-shaped H is superadditive. -/
theorem ifra_imp_nbu {S : ℝ → ℝ} (hS : IsSurv S) (h : IsIFRA S) : IsNBU S := by
  rw [nbu_iff_superadditive hS]
  intro s t hs ht
  rcases hs.eq_or_lt with rfl | hs'
  · simp [cumHaz_zero hS]
  rcases ht.eq_or_lt with rfl | ht'
  · simp [cumHaz_zero hS]
  have h1 := h s (s + t) hs' (by linarith)
  have h2 := h t (s + t) ht' (by linarith)
  rw [div_le_div_iff₀ hs' (by linarith)] at h1
  rw [div_le_div_iff₀ ht' (by linarith)] at h2
  have : (cumHaz S s + cumHaz S t) * (s + t) ≤ cumHaz S (s + t) * (s + t) := by nlinarith
  exact le_of_mul_le_mul_right this (by linarith)

theorem ifr_imp_nbu {S : ℝ → ℝ} (hS : IsSurv S) (h : IsIFR S) : IsNBU S :=
  ifra_imp_nbu hS (ifr_imp_ifra hS h)

/-- DFR implies DFRA. -/
theorem dfr_imp_dfra {S : ℝ → ℝ} (hS : IsSurv S) (h : IsDFR S) : IsDFRA S := by
  intro s t hs hst
  have := h.neg.secant_mono (a := 0) (x := s) (y := t) (Set.mem_Ici.2 le_rfl)
    (show (0 : ℝ) ≤ s from hs.le) (show (0 : ℝ) ≤ t by linarith) hs.ne' (by linarith) hst
  simp only [Pi.neg_apply, cumHaz_zero hS, neg_zero, sub_zero, neg_div] at this
  linarith

/-- DFRA implies NWU: anti-star-shaped H is subadditive. -/
theorem dfra_imp_nwu {S : ℝ → ℝ} (hS : IsSurv S) (h : IsDFRA S) : IsNWU S := by
  rw [nwu_iff_subadditive hS]
  intro s t hs ht
  rcases hs.eq_or_lt with rfl | hs'
  · simp [cumHaz_zero hS]
  rcases ht.eq_or_lt with rfl | ht'
  · simp [cumHaz_zero hS]
  have h1 := h s (s + t) hs' (by linarith)
  have h2 := h t (s + t) ht' (by linarith)
  rw [div_le_div_iff₀ (by linarith) hs'] at h1
  rw [div_le_div_iff₀ (by linarith) ht'] at h2
  have : cumHaz S (s + t) * (s + t) ≤ (cumHaz S s + cumHaz S t) * (s + t) := by nlinarith
  exact le_of_mul_le_mul_right this (by linarith)

theorem dfr_imp_nwu {S : ℝ → ℝ} (hS : IsSurv S) (h : IsDFR S) : IsNWU S :=
  dfra_imp_nwu hS (dfr_imp_dfra hS h)

/-- Under NBU the survival is submultiplicative over n equal steps: S(n t) ≤ S(t)^n. -/
theorem nbu_pow {S : ℝ → ℝ} (h : IsNBU S) (hS : IsSurv S) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    S (n * t) ≤ S t ^ n := by
  induction n with
  | zero => simp [hS.1]
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n * t := by positivity
    have := h (n * t) t hn ht
    rw [show ((n + 1 : ℕ) : ℝ) * t = n * t + t by push_cast; ring, pow_succ]
    exact this.trans (mul_le_mul_of_nonneg_right ih (hS.2 t ht).le)

/-! ### Series systems preserve IFR / IFRA / NBU (and the duals) -/

theorem isSurv_mul {S₁ S₂ : ℝ → ℝ} (h₁ : IsSurv S₁) (h₂ : IsSurv S₂) :
    IsSurv (fun t => S₁ t * S₂ t) :=
  ⟨by simp [h₁.1, h₂.1], fun t ht => mul_pos (h₁.2 t ht) (h₂.2 t ht)⟩

theorem cumHaz_mul {S₁ S₂ : ℝ → ℝ} (h₁ : IsSurv S₁) (h₂ : IsSurv S₂) {t : ℝ} (ht : 0 ≤ t) :
    cumHaz (fun t => S₁ t * S₂ t) t = cumHaz S₁ t + cumHaz S₂ t := by
  simp only [cumHaz]
  rw [Real.log_mul (h₁.2 t ht).ne' (h₂.2 t ht).ne']
  ring

theorem ifr_series {S₁ S₂ : ℝ → ℝ} (h₁ : IsSurv S₁) (h₂ : IsSurv S₂) (i₁ : IsIFR S₁)
    (i₂ : IsIFR S₂) : IsIFR (fun t => S₁ t * S₂ t) :=
  (i₁.add i₂).congr fun _ ht => (cumHaz_mul h₁ h₂ ht).symm

theorem dfr_series {S₁ S₂ : ℝ → ℝ} (h₁ : IsSurv S₁) (h₂ : IsSurv S₂) (i₁ : IsDFR S₁)
    (i₂ : IsDFR S₂) : IsDFR (fun t => S₁ t * S₂ t) :=
  (i₁.add i₂).congr fun _ ht => (cumHaz_mul h₁ h₂ ht).symm

theorem ifra_series {S₁ S₂ : ℝ → ℝ} (h₁ : IsSurv S₁) (h₂ : IsSurv S₂) (i₁ : IsIFRA S₁)
    (i₂ : IsIFRA S₂) : IsIFRA (fun t => S₁ t * S₂ t) := by
  intro s t hs hst
  rw [cumHaz_mul h₁ h₂ hs.le, cumHaz_mul h₁ h₂ (by linarith), add_div, add_div]
  exact add_le_add (i₁ s t hs hst) (i₂ s t hs hst)

theorem dfra_series {S₁ S₂ : ℝ → ℝ} (h₁ : IsSurv S₁) (h₂ : IsSurv S₂) (i₁ : IsDFRA S₁)
    (i₂ : IsDFRA S₂) : IsDFRA (fun t => S₁ t * S₂ t) := by
  intro s t hs hst
  rw [cumHaz_mul h₁ h₂ hs.le, cumHaz_mul h₁ h₂ (by linarith), add_div, add_div]
  exact add_le_add (i₁ s t hs hst) (i₂ s t hs hst)

theorem nbu_series {S₁ S₂ : ℝ → ℝ} (h₁ : IsSurv S₁) (h₂ : IsSurv S₂) (i₁ : IsNBU S₁)
    (i₂ : IsNBU S₂) : IsNBU (fun t => S₁ t * S₂ t) := by
  intro s t hs ht
  have := mul_le_mul (i₁ s t hs ht) (i₂ s t hs ht) (h₂.2 _ (add_nonneg hs ht)).le
    (mul_pos (h₁.2 s hs) (h₁.2 t ht)).le
  calc S₁ (s + t) * S₂ (s + t) ≤ S₁ s * S₁ t * (S₂ s * S₂ t) := this
    _ = S₁ s * S₂ s * (S₁ t * S₂ t) := by ring

theorem nwu_series {S₁ S₂ : ℝ → ℝ} (h₁ : IsSurv S₁) (h₂ : IsSurv S₂) (i₁ : IsNWU S₁)
    (i₂ : IsNWU S₂) : IsNWU (fun t => S₁ t * S₂ t) := by
  intro s t hs ht
  have := mul_le_mul (i₁ s t hs ht) (i₂ s t hs ht) (mul_pos (h₂.2 s hs) (h₂.2 t ht)).le
    (h₁.2 _ (add_nonneg hs ht)).le
  calc S₁ s * S₂ s * (S₁ t * S₂ t) = S₁ s * S₁ t * (S₂ s * S₂ t) := by ring
    _ ≤ S₁ (s + t) * S₂ (s + t) := this

theorem isSurv_prod {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (h : ∀ i ∈ s, IsSurv (F i)) :
    IsSurv (fun t => ∏ i ∈ s, F i t) :=
  ⟨by simp [prod_congr rfl (fun i hi => (h i hi).1)],
    fun t ht => prod_pos fun i hi => (h i hi).2 t ht⟩

/-- An n-component series system of independent IFR components is IFR. -/
theorem ifr_series_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ℝ → ℝ)
    (hs : ∀ i ∈ s, IsSurv (F i)) (hi : ∀ i ∈ s, IsIFR (F i)) : IsIFR (fun t => ∏ i ∈ s, F i t) := by
  induction s using Finset.induction_on with
  | empty =>
    refine (convexOn_const 0 (convex_Ici 0)).congr fun t _ => ?_
    simp [cumHaz]
  | insert a s ha ih =>
    have hfun : (fun t => ∏ i ∈ insert a s, F i t) = fun t => F a t * ∏ i ∈ s, F i t :=
      funext fun t => prod_insert ha
    rw [hfun]
    exact ifr_series (hs a (mem_insert_self a s))
      (isSurv_prod s F fun i h => hs i (mem_insert_of_mem h)) (hi a (mem_insert_self a s))
      (ih (fun i h => hs i (mem_insert_of_mem h)) (fun i h => hi i (mem_insert_of_mem h)))

/-- An n-component series system of independent NBU components is NBU. -/
theorem nbu_series_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ℝ → ℝ)
    (hs : ∀ i ∈ s, IsSurv (F i)) (hi : ∀ i ∈ s, IsNBU (F i)) : IsNBU (fun t => ∏ i ∈ s, F i t) := by
  induction s using Finset.induction_on with
  | empty => intro s t _ _; simp
  | insert a s ha ih =>
    have hfun : (fun t => ∏ i ∈ insert a s, F i t) = fun t => F a t * ∏ i ∈ s, F i t :=
      funext fun t => prod_insert ha
    rw [hfun]
    exact nbu_series (hs a (mem_insert_self a s))
      (isSurv_prod s F fun i h => hs i (mem_insert_of_mem h)) (hi a (mem_insert_self a s))
      (ih (fun i h => hs i (mem_insert_of_mem h)) (fun i h => hi i (mem_insert_of_mem h)))

/-- An n-component series system of independent IFRA components is IFRA. -/
theorem ifra_series_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ℝ → ℝ)
    (hs : ∀ i ∈ s, IsSurv (F i)) (hi : ∀ i ∈ s, IsIFRA (F i)) :
    IsIFRA (fun t => ∏ i ∈ s, F i t) := by
  induction s using Finset.induction_on with
  | empty => intro s t _ _; simp [cumHaz]
  | insert a s ha ih =>
    have hfun : (fun t => ∏ i ∈ insert a s, F i t) = fun t => F a t * ∏ i ∈ s, F i t :=
      funext fun t => prod_insert ha
    rw [hfun]
    exact ifra_series (hs a (mem_insert_self a s))
      (isSurv_prod s F fun i h => hs i (mem_insert_of_mem h)) (hi a (mem_insert_self a s))
      (ih (fun i h => hs i (mem_insert_of_mem h)) (fun i h => hi i (mem_insert_of_mem h)))

/-! ### The exponential boundary -/

/-- Exponential survival exp(-lambda t). -/
def expSurv (lam : ℝ) (t : ℝ) : ℝ := exp (-(lam * t))

theorem cumHaz_expSurv (lam t : ℝ) : cumHaz (expSurv lam) t = lam * t := by
  simp [cumHaz, expSurv]

theorem expSurv_isSurv (lam : ℝ) : IsSurv (expSurv lam) :=
  ⟨by simp [expSurv], fun t _ => exp_pos _⟩

theorem convexOn_linear (c : ℝ) : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => c * t) :=
  ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩

theorem concaveOn_linear (c : ℝ) : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ => c * t) :=
  ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩

theorem expSurv_ifr (lam : ℝ) : IsIFR (expSurv lam) :=
  (convexOn_linear lam).congr fun t _ => (cumHaz_expSurv lam t).symm

theorem expSurv_dfr (lam : ℝ) : IsDFR (expSurv lam) :=
  (concaveOn_linear lam).congr fun t _ => (cumHaz_expSurv lam t).symm

theorem expSurv_ifra (lam : ℝ) : IsIFRA (expSurv lam) :=
  ifr_imp_ifra (expSurv_isSurv lam) (expSurv_ifr lam)

theorem expSurv_dfra (lam : ℝ) : IsDFRA (expSurv lam) :=
  dfr_imp_dfra (expSurv_isSurv lam) (expSurv_dfr lam)

/-- Memoryless boundary: S(s + t) = S(s) S(t) exactly. -/
theorem expSurv_add (lam s t : ℝ) : expSurv lam (s + t) = expSurv lam s * expSurv lam t := by
  unfold expSurv; rw [← exp_add]; ring_nf

theorem expSurv_nbu (lam : ℝ) : IsNBU (expSurv lam) := fun s t _ _ => (expSurv_add lam s t).le

theorem expSurv_nwu (lam : ℝ) : IsNWU (expSurv lam) := fun s t _ _ => (expSurv_add lam s t).ge

/-- The exponential law is in all six aging classes simultaneously. -/
theorem expSurv_all_classes (lam : ℝ) :
    IsIFR (expSurv lam) ∧ IsDFR (expSurv lam) ∧ IsIFRA (expSurv lam) ∧ IsDFRA (expSurv lam) ∧
      IsNBU (expSurv lam) ∧ IsNWU (expSurv lam) :=
  ⟨expSurv_ifr lam, expSurv_dfr lam, expSurv_ifra lam, expSurv_dfra lam, expSurv_nbu lam,
    expSurv_nwu lam⟩

/-- Series of two exponentials is exponential with the summed rate. -/
theorem expSurv_series (l₁ l₂ t : ℝ) : expSurv l₁ t * expSurv l₂ t = expSurv (l₁ + l₂) t := by
  unfold expSurv; rw [← exp_add]; ring_nf

/-! ## 6. Weibull, Rayleigh and Gompertz-Makeham life distributions -/

/-- Weibull(k, lambda) survival exp(-(t / lambda)^k). -/
def weibullSurv (k lam t : ℝ) : ℝ := exp (-(t / lam) ^ k)

/-- Weibull hazard rate (k / lambda) (t / lambda)^(k - 1). -/
def weibullHaz (k lam t : ℝ) : ℝ := (k / lam) * (t / lam) ^ (k - 1)

/-- Weibull quantile lambda (-log(1 - p))^(1 / k). -/
def weibullQuantile (k lam p : ℝ) : ℝ := lam * (-Real.log (1 - p)) ^ (1 / k)

theorem cumHaz_weibull (k lam t : ℝ) : cumHaz (weibullSurv k lam) t = (t / lam) ^ k := by
  simp [cumHaz, weibullSurv]

theorem weibull_isSurv {k : ℝ} (hk : 0 < k) (lam : ℝ) : IsSurv (weibullSurv k lam) :=
  ⟨by simp [weibullSurv, Real.zero_rpow hk.ne'], fun t _ => exp_pos _⟩

/-- Weibull hazard as the derivative of the cumulative hazard. -/
theorem hasDerivAt_weibull_cumHaz (k : ℝ) {lam t : ℝ} (hl : 0 < lam) (ht : 0 < t) :
    HasDerivAt (cumHaz (weibullSurv k lam)) (weibullHaz k lam t) t := by
  have hfun : cumHaz (weibullSurv k lam) = fun s => (s / lam) ^ k :=
    funext fun s => cumHaz_weibull k lam s
  rw [hfun]
  have h := ((hasDerivAt_id' t).div_const lam).rpow_const (p := k)
    (Or.inl (div_pos ht hl).ne')
  convert h using 1
  unfold weibullHaz; ring

theorem weibull_one (lam t : ℝ) : weibullSurv 1 lam t = exp (-(t / lam)) := by
  simp [weibullSurv]

/-- Shape k = 1: constant hazard 1 / lambda. -/
theorem weibullHaz_one (lam t : ℝ) : weibullHaz 1 lam t = 1 / lam := by
  simp [weibullHaz]

/-- k ≥ 1: Weibull is IFR. -/
theorem weibull_ifr {k lam : ℝ} (hk : 1 ≤ k) (hl : 0 < lam) : IsIFR (weibullSurv k lam) := by
  have h := (convexOn_rpow hk).smul (show (0 : ℝ) ≤ 1 / lam ^ k by positivity)
  refine h.congr fun t ht => ?_
  simp only [smul_eq_mul, cumHaz_weibull]
  rw [Real.div_rpow ht hl.le]
  ring

/-- 0 < k ≤ 1: Weibull is DFR. -/
theorem weibull_dfr {k lam : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hl : 0 < lam) :
    IsDFR (weibullSurv k lam) := by
  have h := (Real.concaveOn_rpow hk0 hk1).smul (show (0 : ℝ) ≤ 1 / lam ^ k by positivity)
  refine h.congr fun t ht => ?_
  simp only [smul_eq_mul, cumHaz_weibull]
  rw [Real.div_rpow ht hl.le]
  ring

theorem weibull_nbu {k lam : ℝ} (hk : 1 ≤ k) (hl : 0 < lam) : IsNBU (weibullSurv k lam) :=
  ifr_imp_nbu (weibull_isSurv (by linarith) lam) (weibull_ifr hk hl)

theorem weibull_nwu {k lam : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) (hl : 0 < lam) :
    IsNWU (weibullSurv k lam) :=
  dfr_imp_nwu (weibull_isSurv hk0 lam) (weibull_dfr hk0.le hk1 hl)

/-- k > 1: strictly increasing hazard on (0, ∞). -/
theorem weibullHaz_strictMonoOn {k lam : ℝ} (hk : 1 < k) (hl : 0 < lam) :
    StrictMonoOn (weibullHaz k lam) (Set.Ioi 0) := by
  intro x hx y _ hxy
  unfold weibullHaz
  have hx' : (0 : ℝ) < x := hx
  have h := Real.rpow_lt_rpow (div_pos hx' hl).le (div_lt_div_of_pos_right hxy hl)
    (show 0 < k - 1 by linarith)
  exact mul_lt_mul_of_pos_left h (div_pos (by linarith) hl)

/-- 0 < k < 1: strictly decreasing hazard on (0, ∞). -/
theorem weibullHaz_strictAntiOn {k lam : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hl : 0 < lam) :
    StrictAntiOn (weibullHaz k lam) (Set.Ioi 0) := by
  intro x hx y _ hxy
  unfold weibullHaz
  have hx' : (0 : ℝ) < x := hx
  have h := Real.rpow_lt_rpow_of_neg (div_pos hx' hl) (div_lt_div_of_pos_right hxy hl)
    (show k - 1 < 0 by linarith)
  exact mul_lt_mul_of_pos_left h (div_pos hk0 hl)

/-- Quantile round trip: F(t_p) = p. -/
theorem weibull_quantile_cdf {k lam p : ℝ} (hk : 0 < k) (hl : 0 < lam) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    1 - weibullSurv k lam (weibullQuantile k lam p) = p := by
  have hy : 0 ≤ -Real.log (1 - p) := by
    have := Real.log_nonpos (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith); linarith
  unfold weibullSurv weibullQuantile
  rw [mul_div_cancel_left₀ _ hl.ne', ← Real.rpow_mul hy, one_div_mul_cancel hk.ne', Real.rpow_one,
    neg_neg, exp_log (by linarith)]
  ring

theorem weibull_quantile_nonneg {k lam p : ℝ} (hl : 0 < lam) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 ≤ weibullQuantile k lam p := by
  have hy : 0 ≤ -Real.log (1 - p) := by
    have := Real.log_nonpos (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith); linarith
  unfold weibullQuantile; positivity

/-- Characteristic life: S(lambda) = exp(-1) for every shape. -/
theorem weibull_char_life {k lam : ℝ} (hl : 0 < lam) : weibullSurv k lam lam = exp (-1) := by
  simp [weibullSurv, div_self hl.ne']

/-- Rayleigh survival exp(-t^2 / lambda^2). -/
def rayleighSurv (lam t : ℝ) : ℝ := exp (-t ^ 2 / lam ^ 2)

theorem rayleigh_eq_weibull (lam t : ℝ) : rayleighSurv lam t = weibullSurv 2 lam t := by
  unfold rayleighSurv weibullSurv
  rw [Real.rpow_two]
  congr 1; ring

theorem cumHaz_rayleigh (lam t : ℝ) : cumHaz (rayleighSurv lam) t = t ^ 2 / lam ^ 2 := by
  simp only [cumHaz, rayleighSurv, Real.log_exp]; ring

/-- Rayleigh has linear hazard 2 t / lambda^2. -/
theorem hasDerivAt_rayleigh_cumHaz (lam t : ℝ) :
    HasDerivAt (cumHaz (rayleighSurv lam)) (2 * t / lam ^ 2) t := by
  have hfun : cumHaz (rayleighSurv lam) = fun s => s ^ 2 / lam ^ 2 :=
    funext fun s => cumHaz_rayleigh lam s
  rw [hfun]
  convert (hasDerivAt_pow 2 t).div_const (lam ^ 2) using 1
  push_cast; ring

theorem rayleigh_ifr {lam : ℝ} (hl : 0 < lam) : IsIFR (rayleighSurv lam) := by
  have : rayleighSurv lam = weibullSurv 2 lam := funext fun t => rayleigh_eq_weibull lam t
  rw [this]; exact weibull_ifr (by norm_num) hl

/-- Rayleigh MTTF: the improper integral of exp(-t^2 / lambda^2) is lambda sqrt(pi) / 2. -/
theorem rayleigh_mttf {lam : ℝ} (hl : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), rayleighSurv lam t = lam * √π / 2 := by
  have hl' := hl.ne'
  have h : ∀ t, rayleighSurv lam t = exp (-(1 / lam ^ 2) * t ^ 2) := fun t => by
    unfold rayleighSurv; congr 1; ring
  simp_rw [h]
  rw [integral_gaussian_Ioi, show π / (1 / lam ^ 2) = lam ^ 2 * π by field_simp,
    Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hl.le]

/-- Gompertz-Makeham hazard a + b exp(c t). -/
def gmHaz (a b c t : ℝ) : ℝ := a + b * exp (c * t)

/-- Gompertz-Makeham cumulative hazard a t + (b / c)(exp(c t) - 1). -/
def gmCumHaz (a b c t : ℝ) : ℝ := a * t + (b / c) * (exp (c * t) - 1)

/-- Gompertz-Makeham survival. -/
def gmSurv (a b c t : ℝ) : ℝ := exp (-gmCumHaz a b c t)

theorem cumHaz_gm (a b c t : ℝ) : cumHaz (gmSurv a b c) t = gmCumHaz a b c t := by
  simp [cumHaz, gmSurv]

theorem gm_isSurv (a b c : ℝ) : IsSurv (gmSurv a b c) :=
  ⟨by simp [gmSurv, gmCumHaz], fun t _ => exp_pos _⟩

theorem hasDerivAt_gmCumHaz (a b : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (gmCumHaz a b c) (gmHaz a b c t) t := by
  show HasDerivAt (fun y => a * y + (b / c) * (exp (c * y) - 1)) _ t
  have h : HasDerivAt (fun y => a * y + (b / c) * (exp (c * y) - 1))
      (a * 1 + (b / c) * (exp (c * t) * (c * 1))) t :=
    ((hasDerivAt_id' t).const_mul a).add
      ((((hasDerivAt_id' t).const_mul c).exp.sub_const 1).const_mul (b / c))
  convert h using 1
  unfold gmHaz; field_simp

theorem gmHaz_strictMono (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : StrictMono (gmHaz a b c) := by
  intro x y hxy
  unfold gmHaz
  have := exp_lt_exp.2 (mul_lt_mul_of_pos_left hxy hc)
  nlinarith

theorem gmHaz_monotone (a : ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) : Monotone (gmHaz a b c) := by
  intro x y hxy
  unfold gmHaz
  have := exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hc.le)
  nlinarith

/-- Gompertz-Makeham with b ≥ 0, c > 0 is IFR. -/
theorem gm_ifr (a : ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) : IsIFR (gmSurv a b c) := by
  have hfun : cumHaz (gmSurv a b c) = gmCumHaz a b c := funext fun t => cumHaz_gm a b c t
  unfold IsIFR; rw [hfun]
  have hd := hasDerivAt_gmCumHaz a b hc.ne'
  have hderiv : deriv (gmCumHaz a b c) = gmHaz a b c := funext fun t => (hd t).deriv
  apply MonotoneOn.convexOn_of_deriv (convex_Ici 0)
  · exact fun t _ => (hd t).continuousAt.continuousWithinAt
  · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
  · rw [hderiv]; exact (gmHaz_monotone a hb hc).monotoneOn _

theorem gm_nbu (a : ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) : IsNBU (gmSurv a b c) :=
  ifr_imp_nbu (gm_isSurv a b c) (gm_ifr a hb hc)

/-- With b = 0 Gompertz-Makeham reduces to the exponential law with rate a. -/
theorem gm_zero_b (a c t : ℝ) : gmSurv a 0 c t = expSurv a t := by
  simp [gmSurv, gmCumHaz, expSurv]

/-! ## 7. Censored exponential life testing -/

/-- Censored exponential log-likelihood with r failures and total time on test T. -/
def censExpLogLik (r T lam : ℝ) : ℝ := r * Real.log lam - lam * T

/-- Fisher information r / lambda^2 of the censored exponential model. -/
def fisherInfo (r lam : ℝ) : ℝ := r / lam ^ 2

/-- MTTF parametrisation theta = 1 / lambda of the log-likelihood. -/
def censExpLogLikTheta (r T θ : ℝ) : ℝ := -r * Real.log θ - T / θ

theorem censExpLogLik_mle_gap {r T lam : ℝ} (hr : 0 < r) (hT : 0 < T) (hl : 0 < lam) :
    censExpLogLik r T (r / T) - censExpLogLik r T lam =
      r * ((lam * T / r - 1) - Real.log (lam * T / r)) := by
  unfold censExpLogLik
  rw [Real.log_div hr.ne' hT.ne', Real.log_div (by positivity) hr.ne', Real.log_mul hl.ne' hT.ne']
  field_simp
  ring

/-- The MLE lambda_hat = r / T is a global maximiser. -/
theorem censExpLogLik_le {r T lam : ℝ} (hr : 0 < r) (hT : 0 < T) (hl : 0 < lam) :
    censExpLogLik r T lam ≤ censExpLogLik r T (r / T) := by
  have h := censExpLogLik_mle_gap hr hT hl
  have := Real.log_le_sub_one_of_pos (show 0 < lam * T / r by positivity)
  nlinarith

/-- Strict: every other rate has strictly smaller likelihood. -/
theorem censExpLogLik_lt {r T lam : ℝ} (hr : 0 < r) (hT : 0 < T) (hl : 0 < lam) (hne : lam ≠ r / T) :
    censExpLogLik r T lam < censExpLogLik r T (r / T) := by
  have h := censExpLogLik_mle_gap hr hT hl
  have hx : lam * T / r ≠ 1 := by
    intro h1
    apply hne
    field_simp at h1 ⊢
    linarith
  have := Real.log_lt_sub_one_of_pos (show 0 < lam * T / r by positivity) hx
  nlinarith

theorem censExpLogLik_eq_max_iff {r T lam : ℝ} (hr : 0 < r) (hT : 0 < T) (hl : 0 < lam) :
    censExpLogLik r T lam = censExpLogLik r T (r / T) ↔ lam = r / T := by
  constructor
  · intro h
    by_contra hne
    exact (censExpLogLik_lt hr hT hl hne).ne h
  · rintro rfl; rfl

/-- Score function r / lambda - T. -/
theorem hasDerivAt_censExpLogLik (r T : ℝ) {lam : ℝ} (hl : 0 < lam) :
    HasDerivAt (censExpLogLik r T) (r / lam - T) lam := by
  have h := ((Real.hasDerivAt_log hl.ne').const_mul r).sub ((hasDerivAt_id' lam).mul_const T)
  convert h using 1
  · funext y; simp only [Pi.sub_apply]; unfold censExpLogLik; ring
  · ring

theorem score_zero_at_mle {r : ℝ} (hr : 0 < r) (T : ℝ) : r / (r / T) - T = 0 := by
  field_simp; ring

/-- Second derivative of the log-likelihood: -r / lambda^2 (observed = Fisher information). -/
theorem hasDerivAt_score (r T : ℝ) {lam : ℝ} (hl : 0 < lam) :
    HasDerivAt (fun l => r / l - T) (-fisherInfo r lam) lam := by
  have h := ((hasDerivAt_inv hl.ne').const_mul r).sub_const T
  convert h using 1
  · funext l; ring
  · unfold fisherInfo; ring

theorem fisherInfo_pos {r lam : ℝ} (hr : 0 < r) (hl : 0 < lam) : 0 < fisherInfo r lam := by
  unfold fisherInfo; positivity

/-- Cramer-Rao variance bound lambda^2 / r. -/
theorem cramerRao_bound {r lam : ℝ} (hr : 0 < r) (hl : 0 < lam) : 1 / fisherInfo r lam = lam ^ 2 / r := by
  unfold fisherInfo; field_simp

/-- Observed information at the MLE: T^2 / r. -/
theorem fisherInfo_at_mle {r T : ℝ} (hr : 0 < r) (hT : 0 < T) : fisherInfo r (r / T) = T ^ 2 / r := by
  unfold fisherInfo; field_simp

/-- Invariance: the theta-likelihood is the lambda-likelihood at 1 / theta. -/
theorem censExpLogLikTheta_eq (r T θ : ℝ) :
    censExpLogLikTheta r T θ = censExpLogLik r T (1 / θ) := by
  unfold censExpLogLikTheta censExpLogLik
  rw [one_div, Real.log_inv]
  ring

/-- The MTTF MLE theta_hat = T / r maximises the theta-likelihood. -/
theorem censExpLogLikTheta_le {r T θ : ℝ} (hr : 0 < r) (hT : 0 < T) (hθ : 0 < θ) :
    censExpLogLikTheta r T θ ≤ censExpLogLikTheta r T (T / r) := by
  rw [censExpLogLikTheta_eq r T θ, censExpLogLikTheta_eq r T (T / r), one_div_div]
  exact censExpLogLik_le hr hT (by positivity)

/-- theta-score -r / theta + T / theta^2. -/
theorem hasDerivAt_censExpLogLikTheta (r T : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (censExpLogLikTheta r T) (-r / θ + T / θ ^ 2) θ := by
  have h := ((Real.hasDerivAt_log hθ.ne').const_mul (-r)).sub ((hasDerivAt_inv hθ.ne').const_mul T)
  convert h using 1
  · funext x
    show -r * Real.log x - T / x = -r * Real.log x - T * x⁻¹
    ring
  · field_simp; ring

/-- theta-Fisher information: expected curvature at T = r theta equals r / theta^2. -/
theorem fisherInfo_theta {r θ : ℝ} (hθ : 0 < θ) :
    -(r / θ ^ 2 - 2 * (r * θ) / θ ^ 3) = r / θ ^ 2 := by
  have := hθ.ne'
  field_simp; ring

theorem hasDerivAt_theta_score (r T : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (fun x => -r / x + T / x ^ 2) (r / θ ^ 2 - 2 * T / θ ^ 3) θ := by
  have h1 := (hasDerivAt_inv hθ.ne').const_mul (-r)
  have h2 := ((hasDerivAt_pow 2 θ).inv (by positivity)).const_mul T
  convert h1.add h2 using 1
  · funext x; simp only [Pi.add_apply, Pi.inv_apply, div_eq_mul_inv]
  · field_simp; ring

/-- Total time on test with r observed failures among n units (Type-II censoring). -/
def ttt (n r : ℕ) (t : ℕ → ℝ) : ℝ := ∑ i ∈ Icc 1 r, t i + ((n : ℝ) - r) * t r

/-- TTT as the normalised spacings sum: sum (n - i)(t_(i+1) - t_i). -/
theorem ttt_spacings (n r : ℕ) (t : ℕ → ℝ) (h0 : t 0 = 0) :
    ttt n r t = ∑ i ∈ range r, ((n : ℝ) - i) * (t (i + 1) - t i) := by
  induction r with
  | zero => simp [ttt, h0]
  | succ r ih =>
    rw [sum_range_succ, ← ih]
    unfold ttt
    rw [sum_Icc_succ_top (by omega)]
    push_cast; ring

theorem ttt_ge {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {t : ℕ → ℝ} (ht : Monotone t) :
    (n : ℝ) * t 1 ≤ ttt n r t := by
  unfold ttt
  have h1 : ∑ i ∈ Icc 1 r, t 1 ≤ ∑ i ∈ Icc 1 r, t i :=
    sum_le_sum fun i hi => ht (mem_Icc.1 hi).1
  have hc : ∑ i ∈ Icc 1 r, t 1 = (r : ℝ) * t 1 := by
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hnr : (0 : ℝ) ≤ (n : ℝ) - r := by
    have : (r : ℝ) ≤ n := by exact_mod_cast hrn
    linarith
  have h2 := mul_le_mul_of_nonneg_left (ht hr1) hnr
  nlinarith

theorem ttt_le {n r : ℕ} {t : ℕ → ℝ} (ht : Monotone t) : ttt n r t ≤ (n : ℝ) * t r := by
  unfold ttt
  have h1 : ∑ i ∈ Icc 1 r, t i ≤ ∑ i ∈ Icc 1 r, t r :=
    sum_le_sum fun i hi => ht (mem_Icc.1 hi).2
  have hc : ∑ i ∈ Icc 1 r, t r = (r : ℝ) * t r := by
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  nlinarith

theorem ttt_nonneg {n r : ℕ} (hrn : r ≤ n) {t : ℕ → ℝ} (h0 : ∀ i, 0 ≤ t i) : 0 ≤ ttt n r t := by
  unfold ttt
  have hnr : (0 : ℝ) ≤ (n : ℝ) - r := by
    have : (r : ℝ) ≤ n := by exact_mod_cast hrn
    linarith
  have := sum_nonneg fun i (_ : i ∈ Icc 1 r) => h0 i
  have := mul_nonneg hnr (h0 r)
  linarith

/-- Complete sample (r = n): TTT is the plain sum of failure times. -/
theorem ttt_complete (n : ℕ) (t : ℕ → ℝ) : ttt n n t = ∑ i ∈ Icc 1 n, t i := by
  simp [ttt]

/-! ## 8. Steady-state availability -/

/-- Steady-state availability MTTF / (MTTF + MTTR). -/
def avail (mttf mttr : ℝ) : ℝ := mttf / (mttf + mttr)

theorem avail_pos {f r : ℝ} (hf : 0 < f) (hr : 0 < r) : 0 < avail f r := by
  unfold avail; positivity

theorem avail_lt_one {f r : ℝ} (hf : 0 < f) (hr : 0 < r) : avail f r < 1 := by
  unfold avail; rw [div_lt_one (by linarith)]; linarith

theorem avail_le_one {f r : ℝ} (hf : 0 < f) (hr : 0 ≤ r) : avail f r ≤ 1 := by
  unfold avail; rw [div_le_one (by linarith)]; linarith

/-- Unavailability (downtime fraction) MTTR / (MTTF + MTTR). -/
theorem one_sub_avail {f r : ℝ} (h : 0 < f + r) : 1 - avail f r = r / (f + r) := by
  unfold avail; field_simp; ring

/-- Rate form: failure rate lambda, repair rate mu gives A = mu / (lambda + mu). -/
theorem avail_rate {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) : avail (1 / lam) (1 / mu) = mu / (lam + mu) := by
  unfold avail; field_simp; ring

theorem avail_no_repair_time {f : ℝ} (hf : 0 < f) : avail f 0 = 1 := by
  unfold avail; simp [hf.ne']

/-- Availability strictly increases with MTTF. -/
theorem avail_strictMono_mttf {r : ℝ} (hr : 0 < r) : StrictMonoOn (fun f => avail f r) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  simp only [avail]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Availability strictly decreases with MTTR. -/
theorem avail_strictAnti_mttr {f : ℝ} (hf : 0 < f) : StrictAntiOn (fun r => avail f r) (Set.Ici 0) := by
  intro a ha b _ hab
  have ha' : (0 : ℝ) ≤ a := ha
  simp only [avail]
  exact div_lt_div_of_pos_left hf (by linarith) (by linarith)

/-- Series availability is bounded by every unit's availability. -/
theorem series_avail_le {n : ℕ} {A : Fin n → ℝ} (h0 : ∀ i, 0 ≤ A i) (h1 : ∀ i, A i ≤ 1)
    (i : Fin n) : seriesRel A ≤ A i :=
  seriesRel_le h0 h1 i

/-- Parallel availability dominates every unit's availability. -/
theorem parallel_avail_ge {n : ℕ} {A : Fin n → ℝ} (h0 : ∀ i, 0 ≤ A i) (h1 : ∀ i, A i ≤ 1)
    (i : Fin n) : A i ≤ parallelRel A :=
  le_parallelRel h0 h1 i

/-- Series of two repairable units: A1 A2 with the rate form. -/
theorem series_avail_two {l₁ m₁ l₂ m₂ : ℝ} (h₁ : 0 < l₁) (h₁' : 0 < m₁) (h₂ : 0 < l₂) (h₂' : 0 < m₂) :
    seriesRel ![avail (1 / l₁) (1 / m₁), avail (1 / l₂) (1 / m₂)] =
      m₁ * m₂ / ((l₁ + m₁) * (l₂ + m₂)) := by
  rw [seriesRel, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [avail_rate h₁ h₁', avail_rate h₂ h₂']
  field_simp

/-- Redundancy gain: a duplicated unit gains exactly A (1 - A) availability. -/
theorem redundancy_gain (A : ℝ) : parallelRel (fun _ : Fin 2 => A) - A = A * (1 - A) := by
  rw [parallelRel_const]; ring

theorem redundancy_gain_pos {A : ℝ} (h0 : 0 < A) (h1 : A < 1) : A < parallelRel (fun _ : Fin 2 => A) := by
  have := redundancy_gain A
  have : 0 < A * (1 - A) := mul_pos h0 (by linarith)
  linarith

/-- Parallel unavailability is the product of the unit unavailabilities. -/
theorem parallel_unavail {n : ℕ} (A : Fin n → ℝ) : 1 - parallelRel A = ∏ i, (1 - A i) := by
  rw [one_sub_parallelRel, seriesRel]

/-- n identical redundant units: unavailability (MTTR / (MTTF + MTTR))^n. -/
theorem parallel_identical_unavail {f r : ℝ} (h : 0 < f + r) (n : ℕ) :
    1 - parallelRel (fun _ : Fin n => avail f r) = (r / (f + r)) ^ n := by
  rw [parallelRel_const, one_sub_avail h]; ring

/-! ## 9. Exact numerical examples -/

/-- TMR at p = 3/4: 27/32 > 3/4. -/
theorem ex_tmr_three_quarters : kOfNRel 3 2 (3 / 4) = 27 / 32 := by
  rw [tmr_eq]; norm_num

theorem ex_tmr_helps : (3 / 4 : ℝ) < kOfNRel 3 2 (3 / 4) :=
  (tmr_gt_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩

/-- TMR at p = 1/4: 5/32 < 1/4. -/
theorem ex_tmr_quarter : kOfNRel 3 2 (1 / 4) = 5 / 32 := by
  rw [tmr_eq]; norm_num

theorem ex_tmr_hurts : kOfNRel 3 2 (1 / 4) < 1 / 4 :=
  (tmr_lt_iff (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩

/-- TMR is self-dual: R(1 - p) = 1 - R(p). -/
theorem ex_tmr_self_dual (p : ℝ) : kOfNRel 3 2 (1 - p) = 1 - kOfNRel 3 2 p :=
  kOfNRel_dual (by norm_num) (by norm_num) p

/-- Component-level redundancy, 2 x 2 at p = 1/2: 9/16. -/
theorem ex_component_redundancy :
    seriesRel (fun _ : Fin 2 => parallelRel (fun _ : Fin 2 => (1 / 2 : ℝ))) = 9 / 16 := by
  simp only [parallelRel_const, seriesRel_const]; norm_num

/-- System-level redundancy, 2 x 2 at p = 1/2: 7/16. -/
theorem ex_system_redundancy :
    parallelRel (fun _ : Fin 2 => seriesRel (fun _ : Fin 2 => (1 / 2 : ℝ))) = 7 / 16 := by
  simp only [seriesRel_const, parallelRel_const]; norm_num

theorem ex_bp_strict : 1 - (1 - (1 / 2 : ℝ) ^ 2) ^ 2 < (1 - (1 - 1 / 2) ^ 2) ^ 2 :=
  barlow_proschan_identical_strict le_rfl le_rfl (by norm_num) (by norm_num)

/-- Three identical exponential units in parallel: MTTF = 11 / (6 lambda). -/
theorem ex_parallel3_mttf {lam : ℝ} (hl : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), parallelRel (fun _ : Fin 3 => exp (-(lam * t))) = 11 / (6 * lam) := by
  rw [parallel_exp_mttf hl]
  simp [sum_range_succ]
  field_simp
  ring

/-- Series of rates 1 and 2: MTTF = 1/3. -/
theorem ex_series_mttf :
    ∫ t in Set.Ioi (0 : ℝ), seriesRel (fun i : Fin 2 => exp (-((![1, 2] : Fin 2 → ℝ) i * t))) =
      1 / 3 := by
  rw [series_exp_mttf _ (by simp [Fin.sum_univ_two]; norm_num)]
  simp [Fin.sum_univ_two]; norm_num

theorem ex_birnbaum_series_zero : birnbaum (seriesStruct 2) ![1 / 2, 3 / 4] 0 = 3 / 4 := by
  rw [birnbaum_series, show (univ.erase (0 : Fin 2)) = {1} by decide]; simp

theorem ex_birnbaum_series_one : birnbaum (seriesStruct 2) ![1 / 2, 3 / 4] 1 = 1 / 2 := by
  rw [birnbaum_series, show (univ.erase (1 : Fin 2)) = {0} by decide]; simp

theorem ex_birnbaum_parallel_zero : birnbaum (parallelStruct 2) ![1 / 2, 3 / 4] 0 = 1 / 4 := by
  rw [birnbaum_parallel, show (univ.erase (0 : Fin 2)) = {1} by decide]; norm_num

theorem ex_birnbaum_parallel_one : birnbaum (parallelStruct 2) ![1 / 2, 3 / 4] 1 = 1 / 2 := by
  rw [birnbaum_parallel, show (univ.erase (1 : Fin 2)) = {0} by decide]; norm_num

/-- Majority vote at p = 1/2: each unit has Birnbaum importance 1/2. -/
theorem ex_birnbaum_majority : birnbaum majority3 (fun _ => 1 / 2) 0 = 1 / 2 := by
  rw [birnbaum_majority3]; norm_num

/-- Complete sample of 4 failures at 2, 4, 6, 8: TTT = 20. -/
theorem ex_ttt : ttt 4 4 (fun i => 2 * (i : ℝ)) = 20 := by
  rw [ttt_spacings _ _ _ (by simp)]
  simp [sum_range_succ]
  norm_num

/-- r = 4, T = 20: lambda_hat = 1/5 maximises the likelihood. -/
theorem ex_mle {lam : ℝ} (hl : 0 < lam) : censExpLogLik 4 20 lam ≤ censExpLogLik 4 20 (1 / 5) := by
  have := censExpLogLik_le (r := 4) (T := 20) (by norm_num) (by norm_num) hl
  norm_num at this ⊢
  exact this

theorem ex_mle_fisher : fisherInfo 4 (1 / 5) = 100 ∧ 1 / fisherInfo 4 (1 / 5) = 1 / 100 := by
  constructor <;> norm_num [fisherInfo]

/-- MTTF MLE theta_hat = T / r = 5. -/
theorem ex_mttf_mle {θ : ℝ} (hθ : 0 < θ) : censExpLogLikTheta 4 20 θ ≤ censExpLogLikTheta 4 20 5 := by
  have := censExpLogLikTheta_le (r := 4) (T := 20) (by norm_num) (by norm_num) hθ
  norm_num at this
  exact this

/-- MTTF = 9, MTTR = 1: A = 9/10. -/
theorem ex_avail : avail 9 1 = 9 / 10 := by norm_num [avail]

theorem ex_unavail : 1 - avail 9 1 = 1 / 10 := by norm_num [avail]

/-- Duplicating the A = 9/10 unit: 99/100. -/
theorem ex_avail_redundant : parallelRel (fun _ : Fin 2 => avail 9 1) = 99 / 100 := by
  rw [parallelRel_const]; norm_num [avail]

/-- Rayleigh MTTF at lambda = 2: sqrt(pi). -/
theorem ex_rayleigh_mttf : ∫ t in Set.Ioi (0 : ℝ), rayleighSurv 2 t = √π := by
  rw [rayleigh_mttf (by norm_num)]; ring

/-- Exponential (k = 1) median: lambda log 2. -/
theorem ex_weibull_median (lam : ℝ) : weibullQuantile 1 lam (1 / 2) = lam * Real.log 2 := by
  unfold weibullQuantile
  rw [div_one, Real.rpow_one, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]

theorem ex_gompertz (t : ℝ) : gmCumHaz 0 1 1 t = exp t - 1 := by
  simp [gmCumHaz]

end

end StatKit.ReliabilityAndLifeTesting
