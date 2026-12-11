import Mathlib

/-!
# StatKit.SurvivalAnalysis: Kaplan-Meier, Nelson-Aalen, Greenwood, two-group log-rank

Event table indexed by ordered event times `i : ℕ` (only `i < k` is used): `n i` at risk
(`0 < n i`), `d i` events (`0 ≤ d i ≤ n i`), optional censoring `c i ≥ 0` with risk-set recursion
`n (i + 1) = n i - d i - c i` (`RiskSet`).

* Kaplan-Meier product-limit estimator `kmSurv n d k = ∏_{i<k} (1 - d i / n i)`:
  `kmSurv_zero`, `kmSurv_succ`, bounds `kmSurv_nonneg` / `kmSurv_le_one`, monotonicity
  `kmSurv_succ_le` / `kmSurv_antitone`, `kmSurv_eq_one_of_no_events`,
  `kmSurv_eq_zero_of_full`, `kmSurv_pos`, exact zero-censoring telescoping
  `kmSurv_uncensored` (`= n k / n 0`) and `kmSurv_uncensored_sum` (`= 1 - (∑ d)/n 0`, the
  empirical survival function), `kmSurv_anti_events` (more events, lower curve),
  `kmSurv_mono_risk` (larger risk sets, higher curve).
* Nelson-Aalen `naCumHaz n d k = ∑_{i<k} d i / n i`, Fleming-Harrington
  `fhSurv = exp (-naCumHaz)`: nonnegativity, monotonicity, `0 < fhSurv ≤ 1`, and the exact
  ordering `kmSurv_le_fhSurv`, strict `kmSurv_lt_fhSurv` as soon as one event occurs.
* Greenwood `greenwoodVar n d k = kmSurv² · ∑_{i<k} d i / (n i (n i - d i))`: nonnegativity,
  `greenwoodVar_zero`, exact zero-censoring telescoping `greenwoodSum_uncensored`
  (`= 1/n k - 1/n 0`) and binomial reduction `greenwoodVar_uncensored`
  (`= S (1 - S) / n 0`).
* Two-group (Mantel-Haenszel hypergeometric) log-rank: `lrExpected`, `lrDiff`, `lrVar`,
  `lrStat`; group symmetry (`lrExpected_add_swap`, `lrDiff_add_swap`, `lrScore_swap`,
  `lrVar_swap`, `lrStat_swap`), `lrStat_nonneg`, `lrVar_nonneg`, vanishing cases,
  `lrVar_le_quarter` (`lrVar ≤ d/4`).
* Examples: uncensored cohort `n = (10, 8, 5, 4)`, `d = (2, 3, 1)`: `kmSurv = 2/5`,
  `naCumHaz = 31/40`, `greenwoodVar = 3/125`, `kmSurv < fhSurv`; two-step log-rank table with
  expected counts `1, 8/7`, variances `4/9, 20/49`, `lrStat = 72/47` (both group orders).

Not covered: asymptotic normality of KM / log-rank, ties corrections beyond the hypergeometric
variance, Cox proportional hazards, interval censoring.
-/

namespace StatKit.SurvivalAnalysis
open Finset

/-! ## Risk-set model -/

/-- Valid event table over the first `k` event times with censoring `c`. -/
structure RiskSet (n d c : ℕ → ℝ) (k : ℕ) : Prop where
  pos : ∀ i < k, 0 < n i
  ev_nonneg : ∀ i < k, 0 ≤ d i
  ev_le : ∀ i < k, d i ≤ n i
  cens_nonneg : ∀ i < k, 0 ≤ c i
  recur : ∀ i < k, n (i + 1) = n i - d i - c i

theorem RiskSet.next_nonneg {n d c : ℕ → ℝ} {k : ℕ} (h : RiskSet n d c k) {i : ℕ} (hi : i < k) :
    n (i + 1) ≤ n i - d i := by
  have := h.recur i hi; have := h.cens_nonneg i hi; linarith

/-- Uncensored tables satisfy the zero-censoring recursion. -/
theorem RiskSet.uncensored {n d : ℕ → ℝ} {k : ℕ} (h : RiskSet n d (fun _ => 0) k) :
    ∀ i < k, n (i + 1) = n i - d i := by
  intro i hi; have := h.recur i hi; simpa using this

/-! ## Kaplan-Meier product-limit estimator -/

/-- Kaplan-Meier survival after the first `k` event times. -/
noncomputable def kmSurv (n d : ℕ → ℝ) (k : ℕ) : ℝ := ∏ i ∈ range k, (1 - d i / n i)

theorem kmSurv_zero (n d : ℕ → ℝ) : kmSurv n d 0 = 1 := by simp [kmSurv]

theorem kmSurv_succ (n d : ℕ → ℝ) (k : ℕ) :
    kmSurv n d (k + 1) = kmSurv n d k * (1 - d k / n k) := by
  simp [kmSurv, prod_range_succ]

theorem factor_nonneg {n d : ℝ} (hn : 0 < n) (hdn : d ≤ n) : 0 ≤ 1 - d / n := by
  have := (div_le_one hn).2 hdn; linarith

theorem factor_le_one {n d : ℝ} (hn : 0 < n) (hd : 0 ≤ d) : 1 - d / n ≤ 1 := by
  have := div_nonneg hd hn.le; linarith

theorem factor_pos {n d : ℝ} (hn : 0 < n) (hdn : d < n) : 0 < 1 - d / n := by
  have := (div_lt_one hn).2 hdn; linarith

theorem kmSurv_nonneg {n d : ℕ → ℝ} {k : ℕ} (hn : ∀ i < k, 0 < n i)
    (hdn : ∀ i < k, d i ≤ n i) : 0 ≤ kmSurv n d k :=
  prod_nonneg fun i hi => factor_nonneg (hn i (mem_range.1 hi)) (hdn i (mem_range.1 hi))

theorem kmSurv_le_one {n d : ℕ → ℝ} {k : ℕ} (hn : ∀ i < k, 0 < n i)
    (hd : ∀ i < k, 0 ≤ d i) (hdn : ∀ i < k, d i ≤ n i) : kmSurv n d k ≤ 1 :=
  prod_le_one₀ (fun i hi => factor_nonneg (hn i (mem_range.1 hi)) (hdn i (mem_range.1 hi)))
    fun i hi => factor_le_one (hn i (mem_range.1 hi)) (hd i (mem_range.1 hi))

theorem kmSurv_succ_le {n d : ℕ → ℝ} {k : ℕ} (hn : ∀ i < k + 1, 0 < n i)
    (hd : ∀ i < k + 1, 0 ≤ d i) (hdn : ∀ i < k + 1, d i ≤ n i) :
    kmSurv n d (k + 1) ≤ kmSurv n d k := by
  rw [kmSurv_succ]
  exact mul_le_of_le_one_right
    (kmSurv_nonneg (fun i hi => hn i (by omega)) (fun i hi => hdn i (by omega)))
    (factor_le_one (hn k (by omega)) (hd k (by omega)))

theorem kmSurv_antitone {n d : ℕ → ℝ} {j k : ℕ} (hjk : j ≤ k) (hn : ∀ i < k, 0 < n i)
    (hd : ∀ i < k, 0 ≤ d i) (hdn : ∀ i < k, d i ≤ n i) : kmSurv n d k ≤ kmSurv n d j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hjm ih =>
    exact (kmSurv_succ_le hn hd hdn).trans
      (ih (fun i hi => hn i (by omega)) (fun i hi => hd i (by omega))
        (fun i hi => hdn i (by omega)))

/-- Zero-hazard invariance: no events, no drop. -/
theorem kmSurv_eq_one_of_no_events {n d : ℕ → ℝ} {k : ℕ} (h : ∀ i < k, d i = 0) :
    kmSurv n d k = 1 :=
  prod_eq_one fun i hi => by simp [h i (mem_range.1 hi)]

/-- Full-event absorption: once every subject at risk fails, the curve is `0` forever. -/
theorem kmSurv_eq_zero_of_full {n d : ℕ → ℝ} {k : ℕ} (hn : ∀ i < k, 0 < n i)
    (h : ∃ i < k, d i = n i) : kmSurv n d k = 0 := by
  obtain ⟨i, hi, hdi⟩ := h
  exact prod_eq_zero (mem_range.2 hi) (by rw [hdi, div_self (hn i hi).ne']; ring)

theorem kmSurv_pos {n d : ℕ → ℝ} {k : ℕ} (hn : ∀ i < k, 0 < n i)
    (hdn : ∀ i < k, d i < n i) : 0 < kmSurv n d k :=
  prod_pos fun i hi => factor_pos (hn i (mem_range.1 hi)) (hdn i (mem_range.1 hi))

/-- Exact zero-censoring telescoping: KM equals the surviving fraction `n k / n 0`. -/
theorem kmSurv_uncensored {n d : ℕ → ℝ} {k : ℕ} (h0 : 0 < n 0)
    (hrec : ∀ i < k, n (i + 1) = n i - d i) (hn : ∀ i < k, 0 < n i) :
    kmSurv n d k = n k / n 0 := by
  induction k with
  | zero => rw [kmSurv_zero, div_self h0.ne']
  | succ m ih =>
    rw [kmSurv_succ, ih (fun i hi => hrec i (by omega)) (fun i hi => hn i (by omega)),
      hrec m (by omega)]
    have := (hn m (by omega)).ne'
    field_simp

/-- Risk set under zero censoring: `n k = n 0 - ∑_{i<k} d i`. -/
theorem risk_uncensored {n d : ℕ → ℝ} {k : ℕ} (hrec : ∀ i < k, n (i + 1) = n i - d i) :
    n k = n 0 - ∑ i ∈ range k, d i := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, hrec m (by omega), ih (fun i hi => hrec i (by omega))]; ring

/-- Zero-censoring KM is the empirical survival function `1 - (∑ d)/n 0`. -/
theorem kmSurv_uncensored_sum {n d : ℕ → ℝ} {k : ℕ} (h0 : 0 < n 0)
    (hrec : ∀ i < k, n (i + 1) = n i - d i) (hn : ∀ i < k, 0 < n i) :
    kmSurv n d k = 1 - (∑ i ∈ range k, d i) / n 0 := by
  rw [kmSurv_uncensored h0 hrec hn, risk_uncensored hrec]
  field_simp

/-- More events at each time give a lower KM curve. -/
theorem kmSurv_anti_events {n d₁ d₂ : ℕ → ℝ} {k : ℕ} (hn : ∀ i < k, 0 < n i)
    (hle : ∀ i < k, d₁ i ≤ d₂ i) (hdn : ∀ i < k, d₂ i ≤ n i) :
    kmSurv n d₂ k ≤ kmSurv n d₁ k := by
  refine prod_le_prod₀ (fun i hi => factor_nonneg (hn i (mem_range.1 hi)) (hdn i (mem_range.1 hi)))
    fun i hi => ?_
  have hi' := mem_range.1 hi
  have := div_le_div_of_nonneg_right (hle i hi') (hn i hi').le
  linarith

/-- Larger risk sets give a higher KM curve. -/
theorem kmSurv_mono_risk {n₁ n₂ d : ℕ → ℝ} {k : ℕ} (hn : ∀ i < k, 0 < n₁ i)
    (hle : ∀ i < k, n₁ i ≤ n₂ i) (hd : ∀ i < k, 0 ≤ d i) (hdn : ∀ i < k, d i ≤ n₁ i) :
    kmSurv n₁ d k ≤ kmSurv n₂ d k := by
  refine prod_le_prod₀ (fun i hi => factor_nonneg (hn i (mem_range.1 hi)) (hdn i (mem_range.1 hi)))
    fun i hi => ?_
  have hi' := mem_range.1 hi
  have := div_le_div_of_nonneg_left (hd i hi') (hn i hi') (hle i hi')
  linarith

/-! ## Nelson-Aalen cumulative hazard and Fleming-Harrington survival -/

/-- Nelson-Aalen cumulative hazard after `k` event times. -/
noncomputable def naCumHaz (n d : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, d i / n i

/-- Fleming-Harrington (Breslow) survival `exp (-Λ̂)`. -/
noncomputable def fhSurv (n d : ℕ → ℝ) (k : ℕ) : ℝ := Real.exp (-naCumHaz n d k)

theorem naCumHaz_zero (n d : ℕ → ℝ) : naCumHaz n d 0 = 0 := by simp [naCumHaz]

theorem naCumHaz_succ (n d : ℕ → ℝ) (k : ℕ) :
    naCumHaz n d (k + 1) = naCumHaz n d k + d k / n k := by
  simp [naCumHaz, sum_range_succ]

theorem naCumHaz_nonneg {n d : ℕ → ℝ} {k : ℕ} (hn : ∀ i < k, 0 < n i)
    (hd : ∀ i < k, 0 ≤ d i) : 0 ≤ naCumHaz n d k :=
  sum_nonneg fun i hi => div_nonneg (hd i (mem_range.1 hi)) (hn i (mem_range.1 hi)).le

theorem naCumHaz_le_succ {n d : ℕ → ℝ} {k : ℕ} (hn : 0 < n k) (hd : 0 ≤ d k) :
    naCumHaz n d k ≤ naCumHaz n d (k + 1) := by
  rw [naCumHaz_succ]; have := div_nonneg hd hn.le; linarith

theorem naCumHaz_mono {n d : ℕ → ℝ} {j k : ℕ} (hjk : j ≤ k) (hn : ∀ i < k, 0 < n i)
    (hd : ∀ i < k, 0 ≤ d i) : naCumHaz n d j ≤ naCumHaz n d k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hjm ih =>
    exact (ih (fun i hi => hn i (by omega)) (fun i hi => hd i (by omega))).trans
      (naCumHaz_le_succ (hn m (by omega)) (hd m (by omega)))

theorem fhSurv_pos (n d : ℕ → ℝ) (k : ℕ) : 0 < fhSurv n d k := Real.exp_pos _

theorem fhSurv_le_one {n d : ℕ → ℝ} {k : ℕ} (hn : ∀ i < k, 0 < n i)
    (hd : ∀ i < k, 0 ≤ d i) : fhSurv n d k ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (naCumHaz_nonneg hn hd))

theorem fhSurv_antitone {n d : ℕ → ℝ} {j k : ℕ} (hjk : j ≤ k) (hn : ∀ i < k, 0 < n i)
    (hd : ∀ i < k, 0 ≤ d i) : fhSurv n d k ≤ fhSurv n d j :=
  Real.exp_le_exp.2 (neg_le_neg (naCumHaz_mono hjk hn hd))

theorem fhSurv_eq_prod (n d : ℕ → ℝ) (k : ℕ) :
    fhSurv n d k = ∏ i ∈ range k, Real.exp (-(d i / n i)) := by
  rw [fhSurv, naCumHaz, ← sum_neg_distrib, Real.exp_sum]

/-- Kaplan-Meier never exceeds Fleming-Harrington (`1 - x ≤ exp (-x)` factorwise). -/
theorem kmSurv_le_fhSurv {n d : ℕ → ℝ} {k : ℕ} (hn : ∀ i < k, 0 < n i)
    (hdn : ∀ i < k, d i ≤ n i) : kmSurv n d k ≤ fhSurv n d k := by
  rw [fhSurv_eq_prod]
  refine prod_le_prod₀ (fun i hi => factor_nonneg (hn i (mem_range.1 hi)) (hdn i (mem_range.1 hi)))
    fun i _ => ?_
  have := Real.add_one_le_exp (-(d i / n i)); linarith

/-- Strict ordering as soon as one event occurs before time `k`. -/
theorem kmSurv_lt_fhSurv {n d : ℕ → ℝ} {k : ℕ} (hn : ∀ i < k, 0 < n i)
    (hdn : ∀ i < k, d i ≤ n i) (hev : ∃ i < k, 0 < d i) : kmSurv n d k < fhSurv n d k := by
  by_cases hex : ∃ i < k, n i ≤ d i
  · obtain ⟨i, hi, hni⟩ := hex
    rw [kmSurv_eq_zero_of_full hn ⟨i, hi, le_antisymm (hdn i hi) hni⟩]
    exact fhSurv_pos n d k
  · have hall : ∀ i < k, d i < n i := fun i hi => lt_of_not_ge fun h => hex ⟨i, hi, h⟩
    rw [fhSurv_eq_prod]
    obtain ⟨j, hj, hdj⟩ := hev
    refine prod_lt_prod₀ (fun i hi => factor_pos (hn i (mem_range.1 hi)) (hall i (mem_range.1 hi)))
      (fun i _ => ?_) ⟨j, mem_range.2 hj, ?_⟩
    · have := Real.add_one_le_exp (-(d i / n i)); linarith
    · have hx : -(d j / n j) ≠ 0 := by
        have := div_pos hdj (hn j hj); linarith
      have := Real.add_one_lt_exp hx; linarith

/-! ## Greenwood's variance formula -/

/-- Greenwood sum `∑_{i<k} d i / (n i (n i - d i))`. -/
noncomputable def greenwoodSum (n d : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, d i / (n i * (n i - d i))

/-- Greenwood variance estimate of the KM curve. -/
noncomputable def greenwoodVar (n d : ℕ → ℝ) (k : ℕ) : ℝ := (kmSurv n d k) ^ 2 * greenwoodSum n d k

theorem greenwoodVar_zero (n d : ℕ → ℝ) : greenwoodVar n d 0 = 0 := by
  simp [greenwoodVar, greenwoodSum]

theorem greenwoodSum_nonneg {n d : ℕ → ℝ} {k : ℕ} (hd : ∀ i < k, 0 ≤ d i)
    (hdn : ∀ i < k, d i < n i) : 0 ≤ greenwoodSum n d k := by
  refine sum_nonneg fun i hi => ?_
  have hi' := mem_range.1 hi
  have h1 : 0 < n i := lt_of_le_of_lt (hd i hi') (hdn i hi')
  have h2 : 0 < n i - d i := sub_pos.2 (hdn i hi')
  exact div_nonneg (hd i hi') (mul_pos h1 h2).le

theorem greenwoodVar_nonneg {n d : ℕ → ℝ} {k : ℕ} (hd : ∀ i < k, 0 ≤ d i)
    (hdn : ∀ i < k, d i < n i) : 0 ≤ greenwoodVar n d k :=
  mul_nonneg (sq_nonneg _) (greenwoodSum_nonneg hd hdn)

theorem pos_of_uncensored {n : ℕ → ℝ} {k : ℕ} (hn : ∀ i < k, 0 < n i) (hnk : 0 < n k) :
    ∀ i ≤ k, 0 < n i := by
  intro i hi
  rcases lt_or_eq_of_le hi with h | h
  · exact hn i h
  · exact h ▸ hnk

/-- Exact zero-censoring telescoping of the Greenwood sum: `1/n k - 1/n 0`. -/
theorem greenwoodSum_uncensored {n d : ℕ → ℝ} {k : ℕ}
    (hrec : ∀ i < k, n (i + 1) = n i - d i) (hn : ∀ i < k, 0 < n i) (hnk : 0 < n k) :
    greenwoodSum n d k = 1 / n k - 1 / n 0 := by
  have hpos := pos_of_uncensored hn hnk
  rw [greenwoodSum, ← sum_range_sub (fun i => 1 / n i)]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have ha := (hpos i hi'.le).ne'
  have hb := (hpos (i + 1) hi').ne'
  have hr := hrec i hi'
  have hd : d i = n i - n (i + 1) := by linarith
  rw [← hr, hd]
  field_simp

/-- Exact zero-censoring binomial reduction: Greenwood gives `S (1 - S) / n 0`. -/
theorem greenwoodVar_uncensored {n d : ℕ → ℝ} {k : ℕ}
    (hrec : ∀ i < k, n (i + 1) = n i - d i) (hn : ∀ i < k, 0 < n i) (hnk : 0 < n k) :
    greenwoodVar n d k = kmSurv n d k * (1 - kmSurv n d k) / n 0 := by
  have h0 : 0 < n 0 := pos_of_uncensored hn hnk 0 (Nat.zero_le _)
  rw [greenwoodVar, greenwoodSum_uncensored hrec hn hnk, kmSurv_uncensored h0 hrec hn]
  have := h0.ne'; have := hnk.ne'
  field_simp

/-! ## Two-group log-rank (Mantel-Haenszel) -/

/-- Expected group-1 events under the null: `n1 d / (n1 + n2)`. -/
noncomputable def lrExpected (n1 n2 d : ℕ → ℝ) (i : ℕ) : ℝ := n1 i * d i / (n1 i + n2 i)

/-- Observed minus expected group-1 events at time `i`. -/
noncomputable def lrDiff (n1 n2 o1 o2 : ℕ → ℝ) (i : ℕ) : ℝ :=
  o1 i - lrExpected n1 n2 (fun j => o1 j + o2 j) i

/-- Hypergeometric variance of group-1 events at time `i`. -/
noncomputable def lrVar (n1 n2 d : ℕ → ℝ) (i : ℕ) : ℝ :=
  n1 i * n2 i * d i * (n1 i + n2 i - d i) / ((n1 i + n2 i) ^ 2 * (n1 i + n2 i - 1))

/-- Log-rank score `U = ∑_{i<k} (O₁ - E₁)`. -/
noncomputable def lrScore (n1 n2 o1 o2 : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, lrDiff n1 n2 o1 o2 i

/-- Total log-rank variance `V = ∑_{i<k} Var`. -/
noncomputable def lrTotVar (n1 n2 o1 o2 : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, lrVar n1 n2 (fun j => o1 j + o2 j) i

/-- Log-rank chi-square statistic `U² / V`. -/
noncomputable def lrStat (n1 n2 o1 o2 : ℕ → ℝ) (k : ℕ) : ℝ :=
  (lrScore n1 n2 o1 o2 k) ^ 2 / lrTotVar n1 n2 o1 o2 k

theorem lrExpected_add_swap {n1 n2 d : ℕ → ℝ} {i : ℕ} (hN : n1 i + n2 i ≠ 0) :
    lrExpected n1 n2 d i + lrExpected n2 n1 d i = d i := by
  unfold lrExpected
  rw [add_comm (n2 i) (n1 i)]
  field_simp

theorem lrDiff_add_swap {n1 n2 o1 o2 : ℕ → ℝ} {i : ℕ} (hN : n1 i + n2 i ≠ 0) :
    lrDiff n1 n2 o1 o2 i + lrDiff n2 n1 o2 o1 i = 0 := by
  unfold lrDiff
  have h := lrExpected_add_swap (d := fun j => o1 j + o2 j) hN
  have e : (fun j => o2 j + o1 j) = (fun j => o1 j + o2 j) := by
    funext j; ring
  rw [e]
  linarith

theorem lrScore_swap {n1 n2 o1 o2 : ℕ → ℝ} {k : ℕ} (hN : ∀ i < k, n1 i + n2 i ≠ 0) :
    lrScore n2 n1 o2 o1 k = -lrScore n1 n2 o1 o2 k := by
  unfold lrScore
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have := lrDiff_add_swap (o1 := o1) (o2 := o2) (hN i (mem_range.1 hi))
  linarith

theorem lrVar_swap (n1 n2 d : ℕ → ℝ) (i : ℕ) : lrVar n1 n2 d i = lrVar n2 n1 d i := by
  unfold lrVar
  rw [add_comm (n2 i) (n1 i), mul_comm (n2 i) (n1 i)]

theorem lrTotVar_swap (n1 n2 o1 o2 : ℕ → ℝ) (k : ℕ) :
    lrTotVar n2 n1 o2 o1 k = lrTotVar n1 n2 o1 o2 k := by
  unfold lrTotVar
  have e : (fun j => o2 j + o1 j) = (fun j => o1 j + o2 j) := by
    funext j; ring
  rw [e]
  exact sum_congr rfl fun i _ => (lrVar_swap n1 n2 _ i).symm

/-- Swapping the two groups leaves the log-rank statistic unchanged. -/
theorem lrStat_swap {n1 n2 o1 o2 : ℕ → ℝ} {k : ℕ} (hN : ∀ i < k, n1 i + n2 i ≠ 0) :
    lrStat n1 n2 o1 o2 k = lrStat n2 n1 o2 o1 k := by
  unfold lrStat
  rw [lrScore_swap hN, lrTotVar_swap, neg_sq]

theorem lrVar_nonneg {n1 n2 d : ℕ → ℝ} {i : ℕ} (h1 : 0 ≤ n1 i) (h2 : 0 ≤ n2 i) (hd : 0 ≤ d i)
    (hdN : d i ≤ n1 i + n2 i) (hN : 1 < n1 i + n2 i) : 0 ≤ lrVar n1 n2 d i := by
  unfold lrVar
  refine div_nonneg ?_ (mul_nonneg (sq_nonneg _) (by linarith))
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) hd) (by linarith)

theorem lrVar_of_no_events {n1 n2 d : ℕ → ℝ} {i : ℕ} (h : d i = 0) : lrVar n1 n2 d i = 0 := by
  simp [lrVar, h]

theorem lrVar_of_all_events {n1 n2 d : ℕ → ℝ} {i : ℕ} (h : d i = n1 i + n2 i) :
    lrVar n1 n2 d i = 0 := by
  simp [lrVar, h]

theorem lrVar_of_left_empty {n1 n2 d : ℕ → ℝ} {i : ℕ} (h : n1 i = 0) : lrVar n1 n2 d i = 0 := by
  simp [lrVar, h]

theorem lrVar_of_right_empty {n1 n2 d : ℕ → ℝ} {i : ℕ} (h : n2 i = 0) :
    lrVar n1 n2 d i = 0 := by
  simp [lrVar, h]

/-- Hypergeometric variance bound `Var ≤ d/4` (at least one event). -/
theorem lrVar_le_quarter {n1 n2 d : ℕ → ℝ} {i : ℕ}
    (hN : 1 < n1 i + n2 i) (hd : 1 ≤ d i) (hdN : d i ≤ n1 i + n2 i) :
    lrVar n1 n2 d i ≤ d i / 4 := by
  unfold lrVar
  set N := n1 i + n2 i with hNdef
  have hden : 0 < N ^ 2 * (N - 1) := mul_pos (by positivity) (by linarith)
  rw [div_le_div_iff₀ hden (by norm_num)]
  have hq : 4 * (n1 i * n2 i) ≤ N ^ 2 := by nlinarith [sq_nonneg (n1 i - n2 i)]
  have hA : 0 ≤ d i * (N - d i) := mul_nonneg (by linarith) (by linarith)
  have hB : d i * (N - d i) ≤ d i * (N - 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  calc n1 i * n2 i * d i * (N - d i) * 4 = (4 * (n1 i * n2 i)) * (d i * (N - d i)) := by ring
    _ ≤ N ^ 2 * (d i * (N - d i)) := mul_le_mul_of_nonneg_right hq hA
    _ ≤ N ^ 2 * (d i * (N - 1)) := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
    _ = d i * (N ^ 2 * (N - 1)) := by ring

/-- `Var ≤ d/4` for integer-like event counts (`d = 0` or `d ≥ 1`). -/
theorem lrVar_le_quarter_of_cases {n1 n2 d : ℕ → ℝ} {i : ℕ}
    (hN : 1 < n1 i + n2 i) (hd : d i = 0 ∨ 1 ≤ d i) (hdN : d i ≤ n1 i + n2 i) :
    lrVar n1 n2 d i ≤ d i / 4 := by
  rcases hd with h | h
  · rw [lrVar_of_no_events h, h]; norm_num
  · exact lrVar_le_quarter hN h hdN

theorem lrStat_nonneg {n1 n2 o1 o2 : ℕ → ℝ} {k : ℕ}
    (hv : ∀ i < k, 0 ≤ lrVar n1 n2 (fun j => o1 j + o2 j) i) : 0 ≤ lrStat n1 n2 o1 o2 k :=
  div_nonneg (sq_nonneg _) (sum_nonneg fun i hi => hv i (mem_range.1 hi))

/-! ## Example: uncensored three-step cohort -/

/-- At risk `(10, 8, 5, 4)`. -/
def exN : ℕ → ℝ
  | 0 => 10
  | 1 => 8
  | 2 => 5
  | _ => 4

/-- Events `(2, 3, 1)`. -/
def exD : ℕ → ℝ
  | 0 => 2
  | 1 => 3
  | 2 => 1
  | _ => 0

theorem ex_rec : ∀ i < 3, exN (i + 1) = exN i - exD i := by
  intro i hi; interval_cases i <;> norm_num [exN, exD]

theorem ex_pos : ∀ i < 3, 0 < exN i := by
  intro i hi; interval_cases i <;> norm_num [exN]

theorem ex_ev_le : ∀ i < 3, exD i ≤ exN i := by
  intro i hi; interval_cases i <;> norm_num [exN, exD]

theorem ex_riskSet : RiskSet exN exD (fun _ => 0) 3 where
  pos := ex_pos
  ev_nonneg := by intro i hi; interval_cases i <;> norm_num [exD]
  ev_le := ex_ev_le
  cens_nonneg := fun _ _ => le_rfl
  recur := by intro i hi; rw [ex_rec i hi]; ring

theorem ex_kmSurv : kmSurv exN exD 3 = 2 / 5 := by
  rw [kmSurv_uncensored (by norm_num [exN]) ex_rec ex_pos]; norm_num [exN]

theorem ex_kmSurv_direct : kmSurv exN exD 3 = 2 / 5 := by
  simp only [kmSurv, prod_range_succ, prod_range_zero]; norm_num [exN, exD]

theorem ex_naCumHaz : naCumHaz exN exD 3 = 31 / 40 := by
  simp only [naCumHaz, sum_range_succ, sum_range_zero]; norm_num [exN, exD]

theorem ex_greenwoodSum : greenwoodSum exN exD 3 = 3 / 20 := by
  rw [greenwoodSum_uncensored ex_rec ex_pos (by norm_num [exN])]; norm_num [exN]

theorem ex_greenwoodVar : greenwoodVar exN exD 3 = 3 / 125 := by
  rw [greenwoodVar, ex_kmSurv, ex_greenwoodSum]; norm_num

theorem ex_greenwoodVar_binomial :
    greenwoodVar exN exD 3 = (2 / 5) * (3 / 5) / 10 := by
  rw [ex_greenwoodVar]; norm_num

theorem ex_km_lt_fh : kmSurv exN exD 3 < fhSurv exN exD 3 :=
  kmSurv_lt_fhSurv ex_pos ex_ev_le ⟨0, by norm_num, by norm_num [exD]⟩

/-! ## Example: two-step two-group log-rank table -/

/-- Group 1 at risk `(5, 4)`. -/
def lrN1 : ℕ → ℝ
  | 0 => 5
  | _ => 4

/-- Group 2 at risk `(5, 3)` (one censored after time 0). -/
def lrN2 : ℕ → ℝ
  | 0 => 5
  | _ => 3

/-- Group 1 events `(1, 0)`. -/
def lrO1 : ℕ → ℝ
  | 0 => 1
  | _ => 0

/-- Group 2 events `(1, 2)`. -/
def lrO2 : ℕ → ℝ
  | 0 => 1
  | _ => 2

theorem ex_lrExpected0 : lrExpected lrN1 lrN2 (fun j => lrO1 j + lrO2 j) 0 = 1 := by
  norm_num [lrExpected, lrN1, lrN2, lrO1, lrO2]

theorem ex_lrExpected1 : lrExpected lrN1 lrN2 (fun j => lrO1 j + lrO2 j) 1 = 8 / 7 := by
  norm_num [lrExpected, lrN1, lrN2, lrO1, lrO2]

theorem ex_lrVar0 : lrVar lrN1 lrN2 (fun j => lrO1 j + lrO2 j) 0 = 4 / 9 := by
  norm_num [lrVar, lrN1, lrN2, lrO1, lrO2]

theorem ex_lrVar1 : lrVar lrN1 lrN2 (fun j => lrO1 j + lrO2 j) 1 = 20 / 49 := by
  norm_num [lrVar, lrN1, lrN2, lrO1, lrO2]

theorem ex_lrScore : lrScore lrN1 lrN2 lrO1 lrO2 2 = -8 / 7 := by
  simp only [lrScore, lrDiff, sum_range_succ, sum_range_zero]
  norm_num [lrExpected, lrN1, lrN2, lrO1, lrO2]

theorem ex_lrTotVar : lrTotVar lrN1 lrN2 lrO1 lrO2 2 = 376 / 441 := by
  simp only [lrTotVar, sum_range_succ, sum_range_zero]
  norm_num [lrVar, lrN1, lrN2, lrO1, lrO2]

theorem ex_lrStat : lrStat lrN1 lrN2 lrO1 lrO2 2 = 72 / 47 := by
  rw [lrStat, ex_lrScore, ex_lrTotVar]; norm_num

theorem ex_lrN_ne : ∀ i < 2, lrN1 i + lrN2 i ≠ 0 := by
  intro i hi; interval_cases i <;> norm_num [lrN1, lrN2]

theorem ex_lrStat_swap : lrStat lrN2 lrN1 lrO2 lrO1 2 = 72 / 47 := by
  rw [← lrStat_swap ex_lrN_ne, ex_lrStat]

theorem ex_lrScore_swap : lrScore lrN2 lrN1 lrO2 lrO1 2 = 8 / 7 := by
  rw [lrScore_swap ex_lrN_ne, ex_lrScore]; norm_num

theorem ex_lrVar_le_quarter : lrVar lrN1 lrN2 (fun j => lrO1 j + lrO2 j) 1 ≤ 2 / 4 := by
  rw [ex_lrVar1]; norm_num

end StatKit.SurvivalAnalysis
