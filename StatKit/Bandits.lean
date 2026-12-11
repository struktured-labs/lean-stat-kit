import Mathlib
import StatKit.InformationTheory

/-!
# StatKit.Bandits: regret decomposition, Hedge, UCB1

Arms `Fin K`, means `μ`, comparator `aStar` with `∀ a, μ a ≤ μ aStar` (or `muStar μ = sup' μ`).
* Regret: `gap μ aStar a = μ aStar - μ a`, `regret_decomp`
  (`T μ* - ∑ N μ = ∑ N · gap` when `∑ N = T`), `regret_nonneg`, `muStar`, `exists_muStar`.
* Discrete Hoeffding lemma `hoeffding_mgf`: for a pmf `p` and `f ∈ [0,1]`,
  `log ∑ p exp(s f) ≤ s ∑ p f + s²/8` (via Mathlib's measure-theoretic Hoeffding lemma on the
  finite measure `pmfMeasure p = ∑ p a • δ_a`).
* Hedge / exponential weights on losses in `[0,1]`: `cumLoss`, `hedgeWeight`, `hedgeZ`,
  `hedgeProb` (`hedgeProb_isPMF`); per-step potential bound `hedge_step`
  (`log (Z_{t+1}/Z_t) ≤ -η ⟨p_t, ℓ_t⟩ + η²/8`), `hedge_potential_lower`
  (`≥ -η L_T(a*) - log K`), telescoped `hedge_potential_upper`, `hedge_regret`
  (`≤ log K / η + η T / 8`), `hedge_regret_opt` (`η = √(8 log K / T)` gives `≤ √(T log K / 2)`).
* UCB1: `ucbRadius c n = √(c/n)`, `ucb_pull_cap` (`n ≤ 4c/Δ²` on the good event),
  `ucb_regret_problem_dependent` (`∑ N Δ ≤ ∑_{Δ>0} (4c/Δ + Δ)`), `ucb_regret_gap_independent`
  (`≤ εT + 4cK/ε + ∑ Δ`), `ucb_regret_gap_independent_opt` (`≤ 2√(4cKT) + ∑ Δ`),
  `ucb_regret_gap_independent_unit` (`≤ √(16cKT) + K` for gaps in `[0,1]`).
* Examples: `ex_hedge_two_arms` (`K = 2, T = 4`: regret `≤ √(2 log 2) < 6/5`),
  `ex_ucb_cap_value` / `ex_ucb_two_arms` (`Δ = 1/2, c = 2`: `n ≤ 32`, `N ≤ 33`),
  `ex_ucb_two_arms_regret` (`≤ 33/2`).

Not covered: the probabilistic good-event bound for UCB1 (the cap is proved on the good event;
its probability follows from Hoeffding plus a union bound), stochastic bandit lower bounds,
Thompson sampling, EXP3 with bandit feedback.
-/

namespace StatKit.Bandits
open Finset Real MeasureTheory ProbabilityTheory
open StatKit.InformationTheory (IsPMF)

variable {K : ℕ}

/-- Finite pmf as a measure on `Fin K`. -/
noncomputable def pmfMeasure (p : Fin K → ℝ) : Measure (Fin K) :=
  ∑ a, ENNReal.ofReal (p a) • Measure.dirac a

theorem integral_pmfMeasure {p : Fin K → ℝ} (hp : ∀ a, 0 ≤ p a) (g : Fin K → ℝ) :
    ∫ a, g a ∂(pmfMeasure p) = ∑ a, p a * g a := by
  rw [pmfMeasure, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp a), smul_eq_mul]
  · intro a _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem pmfMeasure_isProb {p : Fin K → ℝ} (hp : IsPMF p) : IsProbabilityMeasure (pmfMeasure p) := by
  constructor
  rw [pmfMeasure, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp.1 a), hp.2, ENNReal.ofReal_one]

theorem sum_pmf_exp_pos {p : Fin K → ℝ} (hp : IsPMF p) (g : Fin K → ℝ) :
    0 < ∑ a, p a * Real.exp (g a) := by
  obtain ⟨a, ha⟩ : ∃ a, 0 < p a := by
    by_contra h
    push Not at h
    have : ∑ a, p a ≤ 0 := Finset.sum_nonpos fun a _ => h a
    linarith [hp.2]
  exact Finset.sum_pos' (fun b _ => mul_nonneg (hp.1 b) (Real.exp_pos _).le)
    ⟨a, mem_univ a, mul_pos ha (Real.exp_pos _)⟩

/-- **Hoeffding's lemma** (discrete form): for a pmf `p` and `f ∈ [0,1]`,
`log E_p[exp(s f)] ≤ s E_p[f] + s²/8`. -/
theorem hoeffding_mgf {p : Fin K → ℝ} (hp : IsPMF p) {f : Fin K → ℝ}
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (s : ℝ) :
    Real.log (∑ a, p a * Real.exp (s * f a)) ≤ s * (∑ a, p a * f a) + s ^ 2 / 8 := by
  have := pmfMeasure_isProb hp
  have hb : ∀ᵐ a ∂(pmfMeasure p), f a ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun a => ⟨(hf a).1, (hf a).2⟩
  have h := (hasSubgaussianMGF_of_mem_Icc (Measurable.of_discrete (f := f)).aemeasurable hb).mgf_le s
  have hmean : (pmfMeasure p)[f] = ∑ a, p a * f a := integral_pmfMeasure hp.1 f
  rw [mgf, integral_pmfMeasure hp.1, hmean] at h
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by
    push_cast; norm_num
  rw [hc] at h
  set m := ∑ a, p a * f a
  have hfac : ∑ a, p a * Real.exp (s * (f a - m)) = Real.exp (-(s * m)) * ∑ a, p a * Real.exp (s * f a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show s * (f a - m) = -(s * m) + s * f a by ring, Real.exp_add]; ring
  rw [hfac] at h
  rw [Real.log_le_iff_le_exp (sum_pmf_exp_pos hp _)]
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos (s * m)).le
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add] at this
  simp only [add_neg_cancel, Real.exp_zero, one_mul] at this
  calc _ ≤ _ := this
    _ = _ := by congr 1; ring


/-! ## Regret decomposition -/

/-- Suboptimality gap. -/
def gap (μ : Fin K → ℝ) (aStar a : Fin K) : ℝ := μ aStar - μ a

/-- Optimal mean. -/
noncomputable def muStar [NeZero K] (μ : Fin K → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty μ

theorem le_muStar [NeZero K] (μ : Fin K → ℝ) (a : Fin K) : μ a ≤ muStar μ :=
  Finset.le_sup' μ (mem_univ a)

theorem exists_muStar [NeZero K] (μ : Fin K → ℝ) : ∃ aStar, μ aStar = muStar μ ∧ ∀ a, μ a ≤ μ aStar := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin K)) μ
  exact ⟨a, ha.symm, fun b => ha ▸ le_muStar μ b⟩

theorem gap_nonneg {μ : Fin K → ℝ} {aStar : Fin K} (h : ∀ a, μ a ≤ μ aStar) (a : Fin K) :
    0 ≤ gap μ aStar a := sub_nonneg.2 (h a)

theorem regret_decomp (μ N : Fin K → ℝ) (aStar : Fin K) {T : ℝ} (hT : ∑ a, N a = T) :
    T * μ aStar - ∑ a, N a * μ a = ∑ a, N a * gap μ aStar a := by
  subst hT
  simp only [gap, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

theorem regret_nonneg {μ N : Fin K → ℝ} {aStar : Fin K} {T : ℝ} (hN : ∀ a, 0 ≤ N a)
    (hT : ∑ a, N a = T) (h : ∀ a, μ a ≤ μ aStar) : 0 ≤ T * μ aStar - ∑ a, N a * μ a := by
  rw [regret_decomp μ N aStar hT]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hN a) (gap_nonneg h a)

/-! ## Hedge / exponential weights -/

variable {T : ℕ}

/-- Cumulative loss of arm `a` over rounds `s < t`. -/
def cumLoss (ℓ : Fin T → Fin K → ℝ) (t : ℕ) (a : Fin K) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t), ℓ s a

noncomputable def hedgeWeight (ℓ : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) (a : Fin K) : ℝ :=
  Real.exp (-η * cumLoss ℓ t a)

noncomputable def hedgeZ (ℓ : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) : ℝ :=
  ∑ a, hedgeWeight ℓ η t a

noncomputable def hedgeProb (ℓ : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) (a : Fin K) : ℝ :=
  hedgeWeight ℓ η t a / hedgeZ ℓ η t

/-- Expected Hedge loss at round `t`. -/
noncomputable def hedgeLoss (ℓ : Fin T → Fin K → ℝ) (η : ℝ) (t : Fin T) : ℝ :=
  ∑ a, hedgeProb ℓ η t a * ℓ t a

theorem cumLoss_zero (ℓ : Fin T → Fin K → ℝ) (a : Fin K) : cumLoss ℓ 0 a = 0 := by
  simp [cumLoss]

theorem cumLoss_succ (ℓ : Fin T → Fin K → ℝ) (t : Fin T) (a : Fin K) :
    cumLoss ℓ (t.val + 1) a = cumLoss ℓ t.val a + ℓ t a := by
  have hs : Finset.univ.filter (fun s : Fin T => s.val < t.val + 1) =
      insert t (Finset.univ.filter (fun s : Fin T => s.val < t.val)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [cumLoss, hs, Finset.sum_insert (by simp), cumLoss, add_comm]

theorem cumLoss_T (ℓ : Fin T → Fin K → ℝ) (a : Fin K) : cumLoss ℓ T a = ∑ s, ℓ s a := by
  rw [cumLoss, Finset.filter_true_of_mem (fun s _ => s.isLt)]

theorem hedgeWeight_pos (ℓ : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) (a : Fin K) :
    0 < hedgeWeight ℓ η t a := Real.exp_pos _

theorem hedgeZ_pos [NeZero K] (ℓ : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) : 0 < hedgeZ ℓ η t :=
  Finset.sum_pos (fun a _ => hedgeWeight_pos ℓ η t a) Finset.univ_nonempty

theorem hedgeZ_zero (ℓ : Fin T → Fin K → ℝ) (η : ℝ) : hedgeZ ℓ η 0 = K := by
  simp [hedgeZ, hedgeWeight, cumLoss_zero]

theorem hedgeProb_isPMF [NeZero K] (ℓ : Fin T → Fin K → ℝ) (η : ℝ) (t : ℕ) :
    IsPMF (hedgeProb ℓ η t) := by
  refine ⟨fun a => div_nonneg (hedgeWeight_pos ℓ η t a).le (hedgeZ_pos ℓ η t).le, ?_⟩
  simp only [hedgeProb]
  rw [← Finset.sum_div]
  exact div_self (hedgeZ_pos ℓ η t).ne'

theorem hedgeZ_succ [NeZero K] (ℓ : Fin T → Fin K → ℝ) (η : ℝ) (t : Fin T) :
    hedgeZ ℓ η (t.val + 1) =
      hedgeZ ℓ η t * ∑ a, hedgeProb ℓ η t a * Real.exp (-η * ℓ t a) := by
  rw [Finset.mul_sum, hedgeZ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hedgeProb, hedgeWeight, cumLoss_succ, mul_add, Real.exp_add, hedgeWeight]
  field_simp [(hedgeZ_pos ℓ η t).ne']

/-- Per-step potential bound (Hoeffding's lemma at `s = -η`). -/
theorem hedge_step [NeZero K] {ℓ : Fin T → Fin K → ℝ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    (η : ℝ) (t : Fin T) :
    Real.log (hedgeZ ℓ η (t.val + 1) / hedgeZ ℓ η t) ≤ -η * hedgeLoss ℓ η t + η ^ 2 / 8 := by
  rw [hedgeZ_succ, mul_div_cancel_left₀ _ (hedgeZ_pos ℓ η t).ne']
  have := hoeffding_mgf (hedgeProb_isPMF ℓ η t) (hℓ t) (-η)
  rw [neg_sq] at this
  exact this

/-- Potential lower bound via any comparator arm. -/
theorem hedge_potential_lower [NeZero K] (ℓ : Fin T → Fin K → ℝ) (η : ℝ) (aStar : Fin K) :
    -η * cumLoss ℓ T aStar - Real.log K ≤ Real.log (hedgeZ ℓ η T / hedgeZ ℓ η 0) := by
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  rw [Real.log_div (hedgeZ_pos ℓ η T).ne' (hedgeZ_pos ℓ η 0).ne', hedgeZ_zero]
  have h1 : hedgeWeight ℓ η T aStar ≤ hedgeZ ℓ η T :=
    Finset.single_le_sum (fun a _ => (hedgeWeight_pos ℓ η T a).le) (mem_univ aStar)
  have h2 := Real.log_le_log (hedgeWeight_pos ℓ η T aStar) h1
  rw [hedgeWeight, Real.log_exp] at h2
  linarith

/-- Telescoped potential upper bound. -/
theorem hedge_potential_upper [NeZero K] {ℓ : Fin T → Fin K → ℝ}
    (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1) (η : ℝ) :
    Real.log (hedgeZ ℓ η T / hedgeZ ℓ η 0) ≤
      -η * ∑ t : Fin T, hedgeLoss ℓ η t + T * (η ^ 2 / 8) := by
  have htel : ∑ t : Fin T, (Real.log (hedgeZ ℓ η (t.val + 1)) - Real.log (hedgeZ ℓ η t)) =
      Real.log (hedgeZ ℓ η T) - Real.log (hedgeZ ℓ η 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun t => Real.log (hedgeZ ℓ η (t + 1)) - Real.log (hedgeZ ℓ η t)),
      Finset.sum_range_sub (fun t => Real.log (hedgeZ ℓ η t))]
  rw [Real.log_div (hedgeZ_pos ℓ η T).ne' (hedgeZ_pos ℓ η 0).ne', ← htel, Finset.mul_sum]
  have hcard : (T : ℝ) * (η ^ 2 / 8) = ∑ _t : Fin T, η ^ 2 / 8 := by simp
  rw [hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  have := hedge_step hℓ η t
  rwa [Real.log_div (hedgeZ_pos ℓ η _).ne' (hedgeZ_pos ℓ η _).ne'] at this

/-- **Hedge regret bound**: `∑ₜ ⟨pₜ, ℓₜ⟩ - ∑ₜ ℓₜ(a*) ≤ log K / η + η T / 8`. -/
theorem hedge_regret [NeZero K] {ℓ : Fin T → Fin K → ℝ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    {η : ℝ} (hη : 0 < η) (aStar : Fin K) :
    ∑ t : Fin T, (∑ a, hedgeProb ℓ η t a * ℓ t a) - ∑ t : Fin T, ℓ t aStar ≤
      Real.log K / η + η * T / 8 := by
  have hl := hedge_potential_lower ℓ η aStar
  have hu := hedge_potential_upper hℓ η
  rw [cumLoss_T] at hl
  have key : η * (∑ t : Fin T, hedgeLoss ℓ η t - ∑ t : Fin T, ℓ t aStar) ≤
      Real.log K + η * (η * T / 8) := by nlinarith
  have : ∑ t : Fin T, hedgeLoss ℓ η t - ∑ t : Fin T, ℓ t aStar ≤ Real.log K / η + η * T / 8 := by
    rw [div_add' _ _ _ hη.ne', le_div_iff₀ hη]
    linarith
  simpa [hedgeLoss] using this

/-- Tuned rate: `η = √(8 log K / T)` gives regret `≤ √(T log K / 2)`. -/
theorem hedge_regret_opt [NeZero K] (hK : 2 ≤ K) (hT : 1 ≤ T) {ℓ : Fin T → Fin K → ℝ}
    (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1) (aStar : Fin K) :
    ∑ t : Fin T, (∑ a, hedgeProb ℓ (Real.sqrt (8 * Real.log K / T)) t a * ℓ t a) -
      ∑ t : Fin T, ℓ t aStar ≤ Real.sqrt ((T : ℝ) * Real.log K / 2) := by
  have hL : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set η := Real.sqrt (8 * Real.log K / T) with hηdef
  have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
  have hη2 : η ^ 2 = 8 * Real.log K / T := Real.sq_sqrt (by positivity)
  refine (hedge_regret hℓ hη aStar).trans (le_of_eq ?_)
  have hLe : Real.log K = η ^ 2 * T / 8 := by rw [hη2]; field_simp
  have h1 : Real.log K / η + η * T / 8 = η * T / 4 := by
    rw [hLe]; field_simp; ring
  rw [h1, show (T : ℝ) * Real.log K / 2 = (η * T / 4) ^ 2 by rw [hLe]; ring,
    Real.sqrt_sq (by positivity)]


/-! ## UCB1 -/

/-- UCB confidence radius `√(c / n)`. -/
noncomputable def ucbRadius (c n : ℝ) : ℝ := Real.sqrt (c / n)

/-- **UCB1 pull-count cap**: if a suboptimal arm (gap `Δ > 0`) with `n > 0` pulls wins the UCB
comparison while both empirical means are inside their confidence radii, then `n ≤ 4c/Δ²`. -/
theorem ucb_pull_cap {c n nS muHat muHatS mu muS : ℝ} (hc : 0 ≤ c) (hn : 0 < n)
    (hgap : 0 < muS - mu)
    (hidx : muHatS + ucbRadius c nS ≤ muHat + ucbRadius c n)
    (ha : |muHat - mu| ≤ ucbRadius c n) (hs : |muHatS - muS| ≤ ucbRadius c nS) :
    n ≤ 4 * c / (muS - mu) ^ 2 := by
  have h1 := (abs_le.1 ha).2
  have h2 := (abs_le.1 hs).1
  have hD : muS - mu ≤ 2 * ucbRadius c n := by linarith
  have hsq : (muS - mu) ^ 2 ≤ 4 * (c / n) := by
    have h4 : (2 * ucbRadius c n) ^ 2 = 4 * (c / n) := by
      rw [mul_pow, ucbRadius, Real.sq_sqrt (div_nonneg hc hn.le)]; norm_num
    exact (pow_le_pow_left₀ hgap.le hD 2).trans_eq h4
  rw [le_div_iff₀ (by positivity)]
  have : n * (muS - mu) ^ 2 ≤ n * (4 * (c / n)) := mul_le_mul_of_nonneg_left hsq hn.le
  rwa [show n * (4 * (c / n)) = 4 * c by field_simp] at this

/-- **UCB1 problem-dependent regret**: if every suboptimal arm has `N a ≤ 4c/Δ² + 1`, then
`∑ N a Δ a ≤ ∑_{Δ a > 0} (4c/Δ a + Δ a)`. -/
theorem ucb_regret_problem_dependent {N Δ : Fin K → ℝ} {c : ℝ} (hΔ : ∀ a, 0 ≤ Δ a)
    (hcap : ∀ a, 0 < Δ a → N a ≤ 4 * c / Δ a ^ 2 + 1) :
    ∑ a, N a * Δ a ≤ ∑ a ∈ Finset.univ.filter (fun a => 0 < Δ a), (4 * c / Δ a + Δ a) := by
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with h
  · have := mul_le_mul_of_nonneg_right (hcap a h) h.le
    calc N a * Δ a ≤ (4 * c / Δ a ^ 2 + 1) * Δ a := this
      _ = 4 * c / Δ a + Δ a := by field_simp
  · have : Δ a = 0 := le_antisymm (not_lt.1 h) (hΔ a)
    simp [this]

/-- Per-arm split at threshold `ε`. -/
theorem ucb_arm_split {Na Δa c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (hN : 0 ≤ Na) (hΔ : 0 ≤ Δa)
    (hcap : 0 < Δa → Na ≤ 4 * c / Δa ^ 2 + 1) : Na * Δa ≤ ε * Na + 4 * c / ε + Δa := by
  have h4 : 0 ≤ 4 * c / ε := by positivity
  rcases le_or_gt Δa ε with h | h
  · nlinarith
  · have hΔp : 0 < Δa := hε.trans h
    have := mul_le_mul_of_nonneg_right (hcap hΔp) hΔp.le
    have e : (4 * c / Δa ^ 2 + 1) * Δa = 4 * c / Δa + Δa := by field_simp
    have h5 : 4 * c / Δa ≤ 4 * c / ε := div_le_div_of_nonneg_left (by positivity) hε h.le
    nlinarith

/-- **UCB1 gap-independent regret** at threshold `ε > 0`:
`∑ N a Δ a ≤ ε T + 4cK/ε + ∑ Δ a`. -/
theorem ucb_regret_gap_independent {N Δ : Fin K → ℝ} {c ε T : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (hN : ∀ a, 0 ≤ N a) (hT : ∑ a, N a = T) (hΔ : ∀ a, 0 ≤ Δ a)
    (hcap : ∀ a, 0 < Δ a → N a ≤ 4 * c / Δ a ^ 2 + 1) :
    ∑ a, N a * Δ a ≤ ε * T + 4 * c * K / ε + ∑ a, Δ a := by
  have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    ucb_arm_split hc hε (hN a) (hΔ a) (hcap a)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hT] at h
  simpa [mul_comm, mul_assoc, mul_div_assoc] using h

/-- Optimized threshold `ε = √(4cK/T)`: `∑ N a Δ a ≤ 2 √(4cKT) + ∑ Δ a`. -/
theorem ucb_regret_gap_independent_opt [NeZero K] {N Δ : Fin K → ℝ} {c T : ℝ} (hc : 0 < c)
    (hT0 : 0 < T) (hN : ∀ a, 0 ≤ N a) (hT : ∑ a, N a = T) (hΔ : ∀ a, 0 ≤ Δ a)
    (hcap : ∀ a, 0 < Δ a → N a ≤ 4 * c / Δ a ^ 2 + 1) :
    ∑ a, N a * Δ a ≤ 2 * Real.sqrt (4 * c * K * T) + ∑ a, Δ a := by
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  set ε := Real.sqrt (4 * c * K / T) with hεdef
  have hε : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hε2 : ε ^ 2 = 4 * c * K / T := Real.sq_sqrt (by positivity)
  refine (ucb_regret_gap_independent hc.le hε hN hT hΔ hcap).trans (le_of_eq ?_)
  have hA : 4 * c * K = ε ^ 2 * T := by rw [hε2]; field_simp
  have hs : Real.sqrt (4 * c * K * T) = ε * T := by
    rw [hA, show ε ^ 2 * T * T = (ε * T) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hs, hA]
  field_simp
  ring

/-- With `c = 2 log T` and gaps in `[0,1]`: `∑ N a Δ a ≤ √(16 c K T) + K`. -/
theorem ucb_regret_gap_independent_unit [NeZero K] {N Δ : Fin K → ℝ} {c T : ℝ} (hc : 0 < c)
    (hT0 : 0 < T) (hN : ∀ a, 0 ≤ N a) (hT : ∑ a, N a = T) (hΔ : ∀ a, 0 ≤ Δ a ∧ Δ a ≤ 1)
    (hcap : ∀ a, 0 < Δ a → N a ≤ 4 * c / Δ a ^ 2 + 1) :
    ∑ a, N a * Δ a ≤ Real.sqrt (16 * c * K * T) + K := by
  have h := ucb_regret_gap_independent_opt hc hT0 hN hT (fun a => (hΔ a).1) hcap
  have hs : 2 * Real.sqrt (4 * c * K * T) = Real.sqrt (16 * c * K * T) := by
    rw [show 16 * c * K * T = 2 ^ 2 * (4 * c * K * T) by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num) (4 * c * K * T),
      Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
  have hsum : ∑ a, Δ a ≤ K := by
    calc ∑ a, Δ a ≤ ∑ _a : Fin K, (1 : ℝ) := Finset.sum_le_sum fun a _ => (hΔ a).2
      _ = K := by simp
  linarith

/-- Total pulls of a suboptimal arm: `N ≤ 4c/Δ² + 1`, where the `+1` accounts for the last pull
(any earlier pull count `n` satisfies the cap). -/
theorem ucb_total_pulls {N c Δ : ℝ} (hlast : N - 1 ≤ 4 * c / Δ ^ 2) : N ≤ 4 * c / Δ ^ 2 + 1 := by
  linarith

/-! ## Concrete examples -/

/-- 2-arm Hedge, `T = 4`: tuned regret bound `√(4 log 2 / 2) = √(2 log 2)`. -/
theorem ex_hedge_two_arms {ℓ : Fin 4 → Fin 2 → ℝ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    (aStar : Fin 2) :
    ∑ t : Fin 4, (∑ a, hedgeProb ℓ (Real.sqrt (8 * Real.log 2 / 4)) t a * ℓ t a) -
      ∑ t : Fin 4, ℓ t aStar ≤ Real.sqrt (2 * Real.log 2) := by
  have h := hedge_regret_opt (K := 2) (T := 4) le_rfl (by norm_num) hℓ aStar
  simp only [Nat.cast_ofNat] at h
  calc _ ≤ _ := h
    _ = _ := by congr 1; ring

/-- The `K = 2, T = 4` Hedge bound is below `6/5` (`√(2 log 2) ≈ 1.1774`). -/
theorem ex_hedge_two_arms_numeric : Real.sqrt (2 * Real.log 2) < 6 / 5 := by
  rw [Real.sqrt_lt' (by norm_num)]
  have := Real.log_two_lt_d9
  linarith

/-- 2-arm UCB1 with `Δ = 1/2`, `c = 2`: the pull-count cap is `4·2/(1/2)² + 1 = 33`. -/
theorem ex_ucb_cap_value : 4 * 2 / (1 / 2 : ℝ) ^ 2 + 1 = 33 := by norm_num

theorem ex_ucb_two_arms {n nS muHat muHatS : ℝ} (hn : 0 < n)
    (hidx : muHatS + ucbRadius 2 nS ≤ muHat + ucbRadius 2 n)
    (ha : |muHat - 0| ≤ ucbRadius 2 n) (hs : |muHatS - 1 / 2| ≤ ucbRadius 2 nS) :
    n ≤ 32 := by
  have := ucb_pull_cap (mu := 0) (muS := 1 / 2) (by norm_num) hn (by norm_num) hidx ha hs
  norm_num at this
  exact this

/-- Two arms with gaps `(0, 1/2)` and `c = 2`: problem-dependent regret `≤ 16 + 1/2`. -/
theorem ex_ucb_two_arms_regret {N : Fin 2 → ℝ}
    (hcap : N 1 ≤ 4 * 2 / (1 / 2 : ℝ) ^ 2 + 1) :
    ∑ a, N a * (![0, 1 / 2] : Fin 2 → ℝ) a ≤ 33 / 2 := by
  have h := ucb_regret_problem_dependent (N := N) (Δ := ![0, 1 / 2]) (c := 2)
    (fun a => by fin_cases a <;> norm_num)
    (fun a ha => by fin_cases a
                    · norm_num at ha
                    · simpa using hcap)
  have e : ∑ a ∈ Finset.univ.filter (fun a : Fin 2 => 0 < (![0, 1 / 2] : Fin 2 → ℝ) a),
      (4 * 2 / (![0, 1 / 2] : Fin 2 → ℝ) a + (![0, 1 / 2] : Fin 2 → ℝ) a) = 33 / 2 := by
    rw [Finset.sum_filter, Fin.sum_univ_two]
    norm_num
  linarith

end StatKit.Bandits
