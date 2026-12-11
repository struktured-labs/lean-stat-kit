import Mathlib

/-!
# StatKit.FinancialStats: Kelly betting, coherent risk (CVaR vs VaR), Sharpe diversification

* Kelly: `kellyGrowth p b f = p log(1 + b f) + (1-p) log(1 - f)`, `kellyFrac p b = (p b - (1-p))/b`.
  `kellyFrac_pos`, `kellyFrac_lt_one` (positive edge); exact closed forms
  `one_add_mul_kellyFrac` (`1 + b f* = p (1 + b)`), `one_sub_kellyFrac`; global optimality
  `kelly_le` and strict uniqueness `kelly_lt` on all of `(-1/b, 1)`, proved calculus-free from
  `log x ≤ x - 1` (strict for `x ≠ 1`); `kelly_growth_pos`; even money `kellyFrac_even`
  (`2p - 1`); no edge `kelly_no_edge` (every `f ∈ (0,1)` has negative growth).
* CVaR (Rockafellar-Uryasev): `ruObj μ α L t = t + (1/α) E[(L - t)⁺]`, `cvar = inf_t ruObj`.
  `integral_le_cvar` (`E L ≤ CVaR`) and the four Artzner-Delbaen-Eber-Heath coherence axioms:
  `cvar_subadd`, `cvar_smul` (+ `cvar_zero_smul`), `cvar_add_const`, `cvar_mono`; `cvar_const`.
* VaR: `valueAtRisk μ α L = inf {t | μ {L ≤ t} ≥ 1 - α}`. On the 3-state space
  `bondMeasure` (weights 4%, 4%, 92%) with single-default bonds `bondL1 = (1,0,0)`,
  `bondL2 = (0,1,0)` at `α = 5%`: `var_L1 = var_L2 = 0`, `var_L12 = 1`, hence
  `var_not_subadditive`; while `bond_cvar_subadd` holds on the same space.
* Sharpe: `sharpe mu rf σ = (mu - rf)/σ`; `sharpe_leverage`; inverse-volatility portfolios of
  `n` uncorrelated equal-Sharpe assets reach `√n · S` (`sharpe_diversified`), two assets
  `√2 · S` (`sharpe_two_assets`, `sqrt_two_mul_gt`). Uncorrelatedness enters through the
  portfolio variance formula `portSD w σ = √(Σ wᵢ² σᵢ²)` (no covariance terms).
* Examples: `p = 3/5, b = 1` gives `f* = 1/5` and overbetting `f = 2/5` is strictly worse;
  fair even-money coin never bets; 4 assets with Sharpe 1 give Sharpe 2.

Not covered: multi-period Kelly / ruin probabilities, CVaR as a tail expectation (quantile
representation), correlated portfolios / Markowitz optimisation.
-/

open MeasureTheory Real Finset

namespace StatKit.FinancialStats

/-! ## 1. Kelly criterion -/

/-- Expected log-growth of betting fraction `f` at win probability `p` and net odds `b`. -/
noncomputable def kellyGrowth (p b f : ℝ) : ℝ :=
  p * Real.log (1 + b * f) + (1 - p) * Real.log (1 - f)

/-- The Kelly fraction `(p b - (1 - p)) / b`. -/
noncomputable def kellyFrac (p b : ℝ) : ℝ := (p * b - (1 - p)) / b

theorem kellyFrac_pos {p b : ℝ} (hb : 0 < b) (hedge : 1 - p < p * b) : 0 < kellyFrac p b :=
  div_pos (by linarith) hb

theorem kellyFrac_lt_one {p b : ℝ} (hp1 : p < 1) (hb : 0 < b) : kellyFrac p b < 1 := by
  rw [kellyFrac, div_lt_one hb]; nlinarith

theorem one_add_mul_kellyFrac {p b : ℝ} (hb : b ≠ 0) : 1 + b * kellyFrac p b = p * (1 + b) := by
  rw [kellyFrac]; field_simp; ring

theorem one_sub_kellyFrac {p b : ℝ} (hb : b ≠ 0) :
    1 - kellyFrac p b = (1 - p) * (1 + b) / b := by
  rw [kellyFrac]; field_simp; ring

theorem kellyGrowth_zero (p b : ℝ) : kellyGrowth p b 0 = 0 := by simp [kellyGrowth]

theorem kellyFrac_even (p : ℝ) : kellyFrac p 1 = 2 * p - 1 := by simp [kellyFrac]; ring

/-- Core concavity identity: `G(f) - G(f*)` is bounded by `p (A - 1) + (1-p) (B - 1) = 0`. -/
theorem kelly_aux {p b f : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hf1 : -1 / b < f)
    (hf2 : f < 1) :
    0 < 1 + b * f ∧ 0 < 1 - f ∧
    p * ((1 + b * f) / (p * (1 + b)) - 1) + (1 - p) * ((1 - f) / ((1 - p) * (1 + b) / b) - 1) = 0 := by
  have hA : 0 < 1 + b * f := by
    rw [div_lt_iff₀ hb] at hf1; linarith
  refine ⟨hA, by linarith, ?_⟩
  have h1 : p ≠ 0 := hp0.ne'
  have h2 : 1 - p ≠ 0 := by linarith
  have h3 : 1 + b ≠ 0 := by linarith
  have h4 : b ≠ 0 := hb.ne'
  field_simp
  ring

/-- **Kelly optimality**: every admissible fraction has growth at most the Kelly growth. -/
theorem kelly_le {p b f : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hf1 : -1 / b < f)
    (hf2 : f < 1) : kellyGrowth p b f ≤ kellyGrowth p b (kellyFrac p b) := by
  obtain ⟨hA, hB, key⟩ := kelly_aux hp0 hp1 hb hf1 hf2
  have hPA : 0 < p * (1 + b) := by positivity
  have hPB : 0 < (1 - p) * (1 + b) / b := by
    have : 0 < 1 - p := by linarith
    positivity
  have l1 := Real.log_le_sub_one_of_pos (div_pos hA hPA)
  have l2 := Real.log_le_sub_one_of_pos (div_pos hB hPB)
  rw [Real.log_div hA.ne' hPA.ne'] at l1
  rw [Real.log_div hB.ne' hPB.ne'] at l2
  unfold kellyGrowth
  rw [one_add_mul_kellyFrac hb.ne', one_sub_kellyFrac hb.ne']
  have m1 := mul_le_mul_of_nonneg_left l1 hp0.le
  have m2 := mul_le_mul_of_nonneg_left l2 (by linarith : (0:ℝ) ≤ 1 - p)
  nlinarith

/-- **Uniqueness**: strictly smaller growth for every admissible `f ≠ f*`. -/
theorem kelly_lt {p b f : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hf1 : -1 / b < f)
    (hf2 : f < 1) (hne : f ≠ kellyFrac p b) :
    kellyGrowth p b f < kellyGrowth p b (kellyFrac p b) := by
  obtain ⟨hA, hB, key⟩ := kelly_aux hp0 hp1 hb hf1 hf2
  have hPA : 0 < p * (1 + b) := by positivity
  have hPB : 0 < (1 - p) * (1 + b) / b := by
    have : 0 < 1 - p := by linarith
    positivity
  have hne1 : (1 + b * f) / (p * (1 + b)) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hPA.ne', ← one_add_mul_kellyFrac hb.ne'] at h
    exact hne (mul_left_cancel₀ hb.ne' (by linarith))
  have l1 := Real.log_lt_sub_one_of_pos (div_pos hA hPA) hne1
  have l2 := Real.log_le_sub_one_of_pos (div_pos hB hPB)
  rw [Real.log_div hA.ne' hPA.ne'] at l1
  rw [Real.log_div hB.ne' hPB.ne'] at l2
  unfold kellyGrowth
  rw [one_add_mul_kellyFrac hb.ne', one_sub_kellyFrac hb.ne']
  have m1 := mul_lt_mul_of_pos_left l1 hp0
  have m2 := mul_le_mul_of_nonneg_left l2 (by linarith : (0:ℝ) ≤ 1 - p)
  nlinarith

/-- **Positive optimal growth** under a positive edge. -/
theorem kelly_growth_pos {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b)
    (hedge : 1 - p < p * b) : 0 < kellyGrowth p b (kellyFrac p b) := by
  have h0 : -1 / b < (0:ℝ) := by rw [neg_div]; exact neg_neg_of_pos (by positivity)
  have h := kelly_lt hp0 hp1 hb h0 one_pos (kellyFrac_pos hb hedge).ne
  rwa [kellyGrowth_zero] at h

/-- Kelly fraction lies in the admissible range `(-1/b, 1)`. -/
theorem kellyFrac_mem {p b : ℝ} (hp1 : p < 1) (hb : 0 < b) (hedge : 1 - p < p * b) :
    -1 / b < kellyFrac p b ∧ kellyFrac p b < 1 := by
  have h0 : -1 / b < (0:ℝ) := by rw [neg_div]; exact neg_neg_of_pos (by positivity)
  exact ⟨h0.trans (kellyFrac_pos hb hedge), kellyFrac_lt_one hp1 hb⟩

/-- **No edge, no bet**: with `p b ≤ 1 - p`, every `f ∈ (0,1)` has negative growth. -/
theorem kelly_no_edge {p b f : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hb : 0 < b)
    (hedge : p * b ≤ 1 - p) (hf0 : 0 < f) (hf1 : f < 1) :
    kellyGrowth p b f < 0 ∧ kellyGrowth p b 0 = 0 := by
  refine ⟨?_, kellyGrowth_zero p b⟩
  have hA : 0 < 1 + b * f := by positivity
  have hne : 1 + b * f ≠ 1 := by have : 0 < b * f := by positivity
                                 linarith
  have l1 := Real.log_lt_sub_one_of_pos hA hne
  have l2 := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 - f)
  have m1 := mul_lt_mul_of_pos_left l1 hp0
  have m2 := mul_le_mul_of_nonneg_left l2 (by linarith : (0:ℝ) ≤ 1 - p)
  unfold kellyGrowth
  nlinarith [mul_le_mul_of_nonneg_left hedge hf0.le]


/-! ## 2. Coherent risk: Rockafellar-Uryasev CVaR -/

section CVaR

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Rockafellar-Uryasev objective `t + (1/α) E[(L - t)⁺]`. -/
noncomputable def ruObj (μ : Measure Ω) (α : ℝ) (L : Ω → ℝ) (t : ℝ) : ℝ :=
  t + (1 / α) * ∫ ω, max (L ω - t) 0 ∂μ

/-- Conditional value-at-risk at tail level `α`: the infimum of the RU objective. -/
noncomputable def cvar (μ : Measure Ω) (α : ℝ) (L : Ω → ℝ) : ℝ := sInf (Set.range (ruObj μ α L))

variable (μ : Measure Ω) [IsProbabilityMeasure μ] {α : ℝ}

theorem integrable_excess {L : Ω → ℝ} (hL : Integrable L μ) (t : ℝ) :
    Integrable (fun ω => max (L ω - t) 0) μ :=
  (hL.sub (integrable_const t)).pos_part

theorem integral_le_ruObj (hα0 : 0 < α) (hα1 : α ≤ 1) {L : Ω → ℝ} (hL : Integrable L μ)
    (t : ℝ) : ∫ ω, L ω ∂μ ≤ ruObj μ α L t := by
  have h1 : ∫ ω, (L ω - t) ∂μ ≤ ∫ ω, max (L ω - t) 0 ∂μ :=
    integral_mono (hL.sub (integrable_const t)) (integrable_excess μ hL t)
      (fun ω => le_max_left _ _)
  rw [integral_sub hL (integrable_const t)] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  have h2 : 0 ≤ ∫ ω, max (L ω - t) 0 ∂μ := integral_nonneg (fun ω => le_max_right _ _)
  have h3 : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
  have h4 := le_mul_of_one_le_left h2 h3
  unfold ruObj; linarith

theorem ruObj_bddBelow (hα0 : 0 < α) (hα1 : α ≤ 1) {L : Ω → ℝ} (hL : Integrable L μ) :
    BddBelow (Set.range (ruObj μ α L)) :=
  ⟨∫ ω, L ω ∂μ, by rintro _ ⟨t, rfl⟩; exact integral_le_ruObj μ hα0 hα1 hL t⟩

theorem cvar_le_ruObj (hα0 : 0 < α) (hα1 : α ≤ 1) {L : Ω → ℝ} (hL : Integrable L μ) (t : ℝ) :
    cvar μ α L ≤ ruObj μ α L t :=
  csInf_le (ruObj_bddBelow μ hα0 hα1 hL) ⟨t, rfl⟩

omit [IsProbabilityMeasure μ] in
theorem le_cvar {L : Ω → ℝ} {a : ℝ} (h : ∀ t, a ≤ ruObj μ α L t) : a ≤ cvar μ α L :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h t)

/-- `E[L] ≤ CVaR_α(L)`. -/
theorem integral_le_cvar (hα0 : 0 < α) (hα1 : α ≤ 1) {L : Ω → ℝ} (hL : Integrable L μ) :
    ∫ ω, L ω ∂μ ≤ cvar μ α L :=
  le_cvar μ fun t => integral_le_ruObj μ hα0 hα1 hL t

theorem ruObj_add_le (hα0 : 0 < α) {L1 L2 : Ω → ℝ} (hL1 : Integrable L1 μ)
    (hL2 : Integrable L2 μ) (t1 t2 : ℝ) :
    ruObj μ α (L1 + L2) (t1 + t2) ≤ ruObj μ α L1 t1 + ruObj μ α L2 t2 := by
  have hi : ∫ ω, max ((L1 + L2) ω - (t1 + t2)) 0 ∂μ ≤
      ∫ ω, max (L1 ω - t1) 0 ∂μ + ∫ ω, max (L2 ω - t2) 0 ∂μ := by
    rw [← integral_add (integrable_excess μ hL1 t1) (integrable_excess μ hL2 t2)]
    refine integral_mono (integrable_excess μ (hL1.add hL2) _)
      ((integrable_excess μ hL1 t1).add (integrable_excess μ hL2 t2)) (fun ω => ?_)
    simp only [Pi.add_apply]
    exact max_le (by linarith [le_max_left (L1 ω - t1) 0, le_max_left (L2 ω - t2) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have := mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 1 / α)
  unfold ruObj; linarith

/-- **Subadditivity** (diversification never increases CVaR). -/
theorem cvar_subadd (hα0 : 0 < α) (hα1 : α ≤ 1) {L1 L2 : Ω → ℝ} (hL1 : Integrable L1 μ)
    (hL2 : Integrable L2 μ) : cvar μ α (L1 + L2) ≤ cvar μ α L1 + cvar μ α L2 := by
  have key : ∀ t1 t2, cvar μ α (L1 + L2) ≤ ruObj μ α L1 t1 + ruObj μ α L2 t2 := fun t1 t2 =>
    (cvar_le_ruObj μ hα0 hα1 (hL1.add hL2) (t1 + t2)).trans (ruObj_add_le μ hα0 hL1 hL2 t1 t2)
  have h1 : ∀ t2, cvar μ α (L1 + L2) - ruObj μ α L2 t2 ≤ cvar μ α L1 := fun t2 =>
    le_cvar μ fun t1 => by linarith [key t1 t2]
  have h2 : cvar μ α (L1 + L2) - cvar μ α L1 ≤ cvar μ α L2 :=
    le_cvar μ fun t2 => by linarith [h1 t2]
  linarith

omit [IsProbabilityMeasure μ] in
theorem ruObj_smul {c : ℝ} (hc : 0 < c) (L : Ω → ℝ) (t : ℝ) :
    ruObj μ α (fun ω => c * L ω) (c * t) = c * ruObj μ α L t := by
  have hp : ∀ ω, max (c * L ω - c * t) 0 = c * max (L ω - t) 0 := fun ω => by
    rw [mul_max_of_nonneg _ _ hc.le, mul_sub, mul_zero]
  unfold ruObj
  simp_rw [hp]
  rw [integral_const_mul]; ring

/-- **Positive homogeneity**. -/
theorem cvar_smul (hα0 : 0 < α) (hα1 : α ≤ 1) {c : ℝ} (hc : 0 < c) {L : Ω → ℝ}
    (hL : Integrable L μ) : cvar μ α (fun ω => c * L ω) = c * cvar μ α L := by
  have hcL : Integrable (fun ω => c * L ω) μ := hL.const_mul c
  apply le_antisymm
  · have h : ∀ t, cvar μ α (fun ω => c * L ω) / c ≤ ruObj μ α L t := fun t => by
      rw [div_le_iff₀ hc, mul_comm, ← ruObj_smul μ hc]
      exact cvar_le_ruObj μ hα0 hα1 hcL _
    have := le_cvar μ h
    rwa [div_le_iff₀ hc, mul_comm] at this
  · refine le_cvar μ fun s => ?_
    have e : s = c * (s / c) := by field_simp
    rw [e, ruObj_smul μ hc]
    exact mul_le_mul_of_nonneg_left (cvar_le_ruObj μ hα0 hα1 hL _) hc.le

omit [IsProbabilityMeasure μ] in
theorem ruObj_add_const (L : Ω → ℝ) (c t : ℝ) :
    ruObj μ α (fun ω => L ω + c) (t + c) = ruObj μ α L t + c := by
  have hp : ∀ ω, L ω + c - (t + c) = L ω - t := fun ω => by ring
  unfold ruObj
  simp_rw [hp]; ring

/-- **Translation equivariance** (cash invariance). -/
theorem cvar_add_const (hα0 : 0 < α) (hα1 : α ≤ 1) {L : Ω → ℝ} (hL : Integrable L μ) (c : ℝ) :
    cvar μ α (fun ω => L ω + c) = cvar μ α L + c := by
  have hLc : Integrable (fun ω => L ω + c) μ := hL.add (integrable_const c)
  apply le_antisymm
  · have h : ∀ t, cvar μ α (fun ω => L ω + c) - c ≤ ruObj μ α L t := fun t => by
      have := cvar_le_ruObj μ hα0 hα1 hLc (t + c)
      rw [ruObj_add_const] at this; linarith
    linarith [le_cvar μ h]
  · refine le_cvar μ fun s => ?_
    have e : s = (s - c) + c := by ring
    rw [e, ruObj_add_const]
    linarith [cvar_le_ruObj μ hα0 hα1 hL (s - c)]

/-- **Monotonicity**. -/
theorem cvar_mono (hα0 : 0 < α) (hα1 : α ≤ 1) {L1 L2 : Ω → ℝ} (hL1 : Integrable L1 μ)
    (hL2 : Integrable L2 μ) (hle : ∀ ω, L1 ω ≤ L2 ω) : cvar μ α L1 ≤ cvar μ α L2 := by
  refine le_cvar μ fun t => (cvar_le_ruObj μ hα0 hα1 hL1 t).trans ?_
  have hi : ∫ ω, max (L1 ω - t) 0 ∂μ ≤ ∫ ω, max (L2 ω - t) 0 ∂μ :=
    integral_mono (integrable_excess μ hL1 t) (integrable_excess μ hL2 t)
      (fun ω => max_le_max (by linarith [hle ω]) le_rfl)
  have := mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 1 / α)
  unfold ruObj; linarith

/-- CVaR of a constant loss is that constant. -/
theorem cvar_const (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℝ) : cvar μ α (fun _ => k) = k := by
  have hr : ∀ t, ruObj μ α (fun _ => k) t = t + (1 / α) * max (k - t) 0 := fun t => by
    simp [ruObj]
  apply le_antisymm
  · have := cvar_le_ruObj μ hα0 hα1 (integrable_const k) k
    rw [hr] at this; simpa using this
  · refine le_cvar μ fun t => ?_
    rw [hr]
    have h3 : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
    rcases le_total k t with h | h
    · have : 0 ≤ (1 / α) * max (k - t) 0 := by positivity
      linarith
    · rw [max_eq_left (by linarith)]
      nlinarith

/-- Zero position: `CVaR(0 · L) = 0`. -/
theorem cvar_zero_smul (hα0 : 0 < α) (hα1 : α ≤ 1) (L : Ω → ℝ) :
    cvar μ α (fun ω => 0 * L ω) = 0 := by
  simp only [zero_mul]; exact cvar_const μ hα0 hα1 0

end CVaR

/-! ## 2b. Value-at-risk is NOT subadditive (3-state bond example) -/

section VaR

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Value-at-risk at tail level `α`: smallest `t` with `μ {L ≤ t} ≥ 1 - α`. -/
noncomputable def valueAtRisk (μ : Measure Ω) (α : ℝ) (L : Ω → ℝ) : ℝ :=
  sInf {t : ℝ | ENNReal.ofReal (1 - α) ≤ μ {ω | L ω ≤ t}}

end VaR

/-- State weights `(4%, 4%, 92%)`. -/
noncomputable def bondW : Fin 3 → ℝ := ![1 / 25, 1 / 25, 23 / 25]

/-- The 3-state probability space. -/
noncomputable def bondMeasure : Measure (Fin 3) :=
  ∑ i, ENNReal.ofReal (bondW i) • Measure.dirac i

/-- Bond 1 defaults (loss 1) only in state 0. -/
def bondL1 : Fin 3 → ℝ := ![1, 0, 0]
/-- Bond 2 defaults (loss 1) only in state 1. -/
def bondL2 : Fin 3 → ℝ := ![0, 1, 0]

theorem bondMeasure_apply (s : Set (Fin 3)) :
    bondMeasure s = ∑ i, ENNReal.ofReal (bondW i) * s.indicator 1 i := by
  simp [bondMeasure, Finset.sum_apply]

theorem bondMeasure_univ : bondMeasure Set.univ = 1 := by
  rw [bondMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one, Fin.sum_univ_three, bondW]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

instance : IsProbabilityMeasure bondMeasure := ⟨bondMeasure_univ⟩

/-- Generic evaluation of the bond measure on the sublevel set of a loss. -/
theorem bondMeasure_le (L : Fin 3 → ℝ) (t : ℝ) :
    bondMeasure {ω | L ω ≤ t} =
      ENNReal.ofReal (1 / 25) * (if L 0 ≤ t then 1 else 0) +
      ENNReal.ofReal (1 / 25) * (if L 1 ≤ t then 1 else 0) +
      ENNReal.ofReal (23 / 25) * (if L 2 ≤ t then 1 else 0) := by
  rw [bondMeasure_apply, Fin.sum_univ_three]
  simp [Set.indicator, bondW]

theorem bondW_nonneg (i : Fin 3) : 0 ≤ bondW i := by
  fin_cases i <;> norm_num [bondW]

theorem bondMeasure_real (s : Set (Fin 3)) :
    bondMeasure.real s = ∑ i, bondW i * s.indicator 1 i := by
  have hind : ∀ i, s.indicator (1 : Fin 3 → ENNReal) i ≠ ⊤ := fun i => by
    unfold Set.indicator; split_ifs <;> simp
  rw [measureReal_def, bondMeasure_apply,
    ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hind i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (bondW_nonneg i)]
  unfold Set.indicator; split_ifs <;> simp

theorem var_mem_iff (s : Set (Fin 3)) :
    ENNReal.ofReal (1 - 1 / 20) ≤ bondMeasure s ↔ 19 / 20 ≤ bondMeasure.real s := by
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← measureReal_def]; norm_num

theorem var_set_L1 :
    {t : ℝ | ENNReal.ofReal (1 - 1 / 20) ≤ bondMeasure {ω | bondL1 ω ≤ t}} = Set.Ici 0 := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  rw [var_mem_iff, bondMeasure_real, Fin.sum_univ_three]
  by_cases h0 : (0 : ℝ) ≤ t <;> by_cases h1 : (1 : ℝ) ≤ t <;>
    simp [Set.indicator, bondW, bondL1, h0, h1] <;> norm_num


theorem var_set_L2 :
    {t : ℝ | ENNReal.ofReal (1 - 1 / 20) ≤ bondMeasure {ω | bondL2 ω ≤ t}} = Set.Ici 0 := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  rw [var_mem_iff, bondMeasure_real, Fin.sum_univ_three]
  by_cases h0 : (0 : ℝ) ≤ t <;> by_cases h1 : (1 : ℝ) ≤ t <;>
    simp [Set.indicator, bondW, bondL2, h0, h1] <;> norm_num

theorem var_set_L12 :
    {t : ℝ | ENNReal.ofReal (1 - 1 / 20) ≤ bondMeasure {ω | (bondL1 + bondL2) ω ≤ t}} =
      Set.Ici 1 := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  rw [var_mem_iff, bondMeasure_real, Fin.sum_univ_three]
  by_cases h0 : (0 : ℝ) ≤ t <;> by_cases h1 : (1 : ℝ) ≤ t <;>
    simp [Set.indicator, bondW, bondL1, bondL2, h0, h1] <;> norm_num <;> linarith

/-- `P(L1 ≤ 0) = 24/25 ≥ 95%`. -/
theorem bond_prob_L1 : bondMeasure.real {ω | bondL1 ω ≤ 0} = 24 / 25 := by
  rw [bondMeasure_real, Fin.sum_univ_three]; simp [Set.indicator, bondW, bondL1]; norm_num

/-- `P(L1 + L2 ≤ 0) = 23/25 < 95%`. -/
theorem bond_prob_L12_zero : bondMeasure.real {ω | (bondL1 + bondL2) ω ≤ 0} = 23 / 25 := by
  rw [bondMeasure_real, Fin.sum_univ_three]; simp [Set.indicator, bondW, bondL1, bondL2]

/-- `P(L1 + L2 ≤ 1) = 1`. -/
theorem bond_prob_L12_one : bondMeasure.real {ω | (bondL1 + bondL2) ω ≤ 1} = 1 := by
  rw [bondMeasure_real, Fin.sum_univ_three]; simp [Set.indicator, bondW, bondL1, bondL2]; norm_num

theorem var_L1 : valueAtRisk bondMeasure (1 / 20) bondL1 = 0 := by
  rw [valueAtRisk, var_set_L1, csInf_Ici]

theorem var_L2 : valueAtRisk bondMeasure (1 / 20) bondL2 = 0 := by
  rw [valueAtRisk, var_set_L2, csInf_Ici]

theorem var_L12 : valueAtRisk bondMeasure (1 / 20) (bondL1 + bondL2) = 1 := by
  rw [valueAtRisk, var_set_L12, csInf_Ici]

/-- **VaR is not subadditive**: `VaR₅%(L1 + L2) = 1 > 0 = VaR₅%(L1) + VaR₅%(L2)`. -/
theorem var_not_subadditive :
    valueAtRisk bondMeasure (1 / 20) bondL1 + valueAtRisk bondMeasure (1 / 20) bondL2 <
      valueAtRisk bondMeasure (1 / 20) (bondL1 + bondL2) := by
  rw [var_L1, var_L2, var_L12]; norm_num

/-- Contrast: CVaR on the same space IS subadditive (`cvar_subadd`). -/
theorem bond_cvar_subadd :
    cvar bondMeasure (1 / 20) (bondL1 + bondL2) ≤
      cvar bondMeasure (1 / 20) bondL1 + cvar bondMeasure (1 / 20) bondL2 :=
  cvar_subadd bondMeasure (by norm_num) (by norm_num) (Integrable.of_finite) (Integrable.of_finite)

/-! ## 3. Sharpe ratio and diversification -/

/-- Sharpe ratio `(μ - r_f) / σ`. -/
noncomputable def sharpe (mu rf sigma : ℝ) : ℝ := (mu - rf) / sigma

/-- **Leverage invariance**. -/
theorem sharpe_leverage {c : ℝ} (hc : 0 < c) (mu rf sigma : ℝ) :
    sharpe (rf + c * (mu - rf)) rf (c * sigma) = sharpe mu rf sigma := by
  unfold sharpe; rw [add_sub_cancel_left, mul_div_mul_left _ _ hc.ne']

/-- Portfolio mean `Σ wᵢ μᵢ`. -/
noncomputable def portMean {n : ℕ} (w mu : Fin n → ℝ) : ℝ := ∑ i, w i * mu i
/-- Portfolio volatility for uncorrelated assets `√(Σ wᵢ² σᵢ²)`. -/
noncomputable def portSD {n : ℕ} (w sigma : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, w i ^ 2 * sigma i ^ 2)
/-- Inverse-volatility (equal-risk) weights `(1/σᵢ) / Σⱼ 1/σⱼ`. -/
noncomputable def invVolWeight {n : ℕ} (sigma : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 / sigma i) / ∑ j, 1 / sigma j

theorem invVolWeight_sum {n : ℕ} (hn : 0 < n) {sigma : Fin n → ℝ} (hσ : ∀ i, 0 < sigma i) :
    ∑ i, invVolWeight sigma i = 1 := by
  have hH : 0 < ∑ j, 1 / sigma j := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun j _ => by have := hσ j; positivity) Finset.univ_nonempty
  unfold invVolWeight; rw [← Finset.sum_div, div_self hH.ne']

/-- **√n diversification**: `n` uncorrelated assets with equal Sharpe `S`, inverse-volatility
weighted, have portfolio Sharpe `√n · S`. -/
theorem sharpe_diversified {n : ℕ} (hn : 0 < n) {mu sigma : Fin n → ℝ} {rf S : ℝ}
    (hσ : ∀ i, 0 < sigma i) (hS : ∀ i, sharpe (mu i) rf (sigma i) = S) :
    sharpe (portMean (invVolWeight sigma) mu) rf (portSD (invVolWeight sigma) sigma) =
      Real.sqrt n * S := by
  set H := ∑ j, 1 / sigma j with hHdef
  have hH : 0 < H := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun j _ => by have := hσ j; positivity) Finset.univ_nonempty
  have hmu : ∀ i, mu i = rf + S * sigma i := fun i => by
    have h := hS i; unfold sharpe at h
    rw [div_eq_iff (hσ i).ne'] at h; linarith
  have hw : ∀ i, invVolWeight sigma i * sigma i = 1 / H := fun i => by
    unfold invVolWeight; rw [← hHdef]; have := (hσ i).ne'; field_simp
  have hsum := invVolWeight_sum hn hσ
  have hm : portMean (invVolWeight sigma) mu - rf = n * S / H := by
    have e : ∀ i, invVolWeight sigma i * mu i = invVolWeight sigma i * rf + S / H := fun i => by
      rw [hmu i, mul_add, mul_left_comm, hw i]; ring
    unfold portMean
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, ← Finset.sum_mul, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hv : ∑ i, invVolWeight sigma i ^ 2 * sigma i ^ 2 = n / H ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ => show invVolWeight sigma i ^ 2 * sigma i ^ 2 = (1 / H) ^ 2
      by rw [← hw i]; ring), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsd : portSD (invVolWeight sigma) sigma = Real.sqrt n / H := by
    unfold portSD; rw [hv, Real.sqrt_div (Nat.cast_nonneg n), Real.sqrt_sq hH.le]
  have hn' : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  unfold sharpe
  rw [hm, hsd]
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- **√2 diversification gain** for two uncorrelated equal-Sharpe assets. -/
theorem sharpe_two_assets {mu1 mu2 s1 s2 rf S : ℝ} (h1 : 0 < s1) (h2 : 0 < s2)
    (hS1 : sharpe mu1 rf s1 = S) (hS2 : sharpe mu2 rf s2 = S) :
    sharpe ((1 / s1) / (1 / s1 + 1 / s2) * mu1 + (1 / s2) / (1 / s1 + 1 / s2) * mu2) rf
      (Real.sqrt (((1 / s1) / (1 / s1 + 1 / s2)) ^ 2 * s1 ^ 2 +
        ((1 / s2) / (1 / s1 + 1 / s2)) ^ 2 * s2 ^ 2)) = Real.sqrt 2 * S := by
  have h := sharpe_diversified (n := 2) two_pos (mu := ![mu1, mu2]) (sigma := ![s1, s2]) (rf := rf)
    (S := S) (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simpa)
  simpa [portMean, portSD, invVolWeight, Fin.sum_univ_two] using h

theorem sqrt_two_mul_gt {S : ℝ} (hS : 0 < S) : S < Real.sqrt 2 * S := by
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-! ## 4. Examples -/

theorem ex_kellyFrac : kellyFrac (3 / 5) 1 = 1 / 5 := by norm_num [kellyFrac]

/-- Overbetting hurts: `f = 2/5` grows strictly slower than Kelly `f = 1/5`. -/
theorem ex_overbet : kellyGrowth (3 / 5) 1 (2 / 5) < kellyGrowth (3 / 5) 1 (1 / 5) := by
  have h := kelly_lt (p := 3 / 5) (b := 1) (f := 2 / 5) (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) (by rw [ex_kellyFrac]; norm_num)
  rwa [ex_kellyFrac] at h

theorem ex_kelly_positive : 0 < kellyGrowth (3 / 5) 1 (1 / 5) := by
  have h := kelly_growth_pos (p := 3 / 5) (b := 1) (by norm_num) (by norm_num) one_pos (by norm_num)
  rwa [ex_kellyFrac] at h

/-- Even money, fair coin: every positive bet has negative growth. -/
theorem ex_fair_coin {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) : kellyGrowth (1 / 2) 1 f < 0 :=
  (kelly_no_edge (by norm_num) (by norm_num) one_pos (by norm_num) hf0 hf1).1

/-- 4 uncorrelated assets with Sharpe 1: diversified Sharpe 2. -/
theorem ex_four_assets {mu sigma : Fin 4 → ℝ} {rf : ℝ} (hσ : ∀ i, 0 < sigma i)
    (hS : ∀ i, sharpe (mu i) rf (sigma i) = 1) :
    sharpe (portMean (invVolWeight sigma) mu) rf (portSD (invVolWeight sigma) sigma) = 2 := by
  rw [sharpe_diversified (by norm_num) hσ hS]
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

end StatKit.FinancialStats
