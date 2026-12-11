import Mathlib

/-!
# StatKit.Martingales: optional stopping, Ville's maximal inequality, Azuma-Hoeffding, gambler's ruin

Finite-horizon, filtration-free formulations (a probability space `(Ω, μ)` and explicit
predictable-increment conditions), chosen to stay general and fast to compile:

* exact pointwise indicator telescoping `M τ - M 0 = ∑_{k < N} 1{k < τ} (M (k+1) - M k)` for
  `τ ≤ N`, and the finite-horizon optional stopping theorem for super-, sub- and martingales
  under the predictable condition `E[1{τ > k} (M (k+1) - M k)] ≤ 0` (resp. `≥ 0`, `= 0`), plus the
  unstopped special cases;
* the first hitting time `firstHit` (defined by recursion on the horizon), its hitting
  characterisation, and Ville's / Doob's finite-horizon maximal inequality for nonnegative
  supermartingales `P(max_{k ≤ N} M k ≥ λ) ≤ E[M 0] / λ`;
* `cosh x ≤ exp (x² / 2)`, the exact convexity chord bound for `exp (s x)` on `[-c, c]` and the
  bounded zero-mean MGF bound (Hoeffding's lemma, symmetric form);
* the exponential supermartingale `exp (s (M n - M 0) - s² / 2 · V n)` and the Azuma-Hoeffding
  upper-tail, maximal and two-sided inequalities with the optimal `s = t / V N`;
* gambler's ruin: exact win / ruin probabilities `a / b`, `(b - a) / b` and the exact expected
  duration `a (b - a)` via the quadratic martingale `X² - τ`;
* concrete numerical examples.
-/

namespace StatKit.Martingales
open MeasureTheory Finset Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ## Exact indicator telescoping and optional stopping -/

/-- The stopped increment `1{k < τ} (X (k+1) - X k)`. -/
noncomputable def stopIncr (X : ℕ → Ω → ℝ) (τ : Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  if k < τ ω then X (k + 1) ω - X k ω else 0

/-- Predictable stopped-supermartingale condition up to horizon `N`:
every stopped increment is integrable with nonpositive mean. -/
def IsSupermartingaleStep (μ : Measure Ω) (X : ℕ → Ω → ℝ) (τ : Ω → ℕ) (N : ℕ) : Prop :=
  ∀ k < N, Integrable (stopIncr X τ k) μ ∧ ∫ ω, stopIncr X τ k ω ∂μ ≤ 0

/-- Predictable stopped-martingale condition up to horizon `N`. -/
def IsMartingaleStep (μ : Measure Ω) (X : ℕ → Ω → ℝ) (τ : Ω → ℕ) (N : ℕ) : Prop :=
  ∀ k < N, Integrable (stopIncr X τ k) μ ∧ ∫ ω, stopIncr X τ k ω ∂μ = 0

/-- Deterministic telescoping: for `t ≤ N`, `f t - f 0 = ∑_{k < N} 1{k < t} (f (k+1) - f k)`. -/
theorem telescope_indicator (f : ℕ → ℝ) {t N : ℕ} (ht : t ≤ N) :
    f t - f 0 = ∑ k ∈ range N, (if k < t then f (k + 1) - f k else 0) := by
  rw [← Finset.sum_filter]
  have hfil : (range N).filter (fun k => k < t) = range t := by
    ext k; simp only [mem_filter, mem_range]; omega
  rw [hfil, Finset.sum_range_sub]

omit [MeasurableSpace Ω] in
/-- Pointwise exact optional-stopping telescoping identity. -/
theorem stopped_sub_init_eq_sum (M : ℕ → Ω → ℝ) (τ : Ω → ℕ) (N : ℕ) (ω : Ω) (hτ : τ ω ≤ N) :
    M (τ ω) ω - M 0 ω =
      ∑ k ∈ range N, (if k < τ ω then M (k + 1) ω - M k ω else 0) :=
  telescope_indicator (fun n => M n ω) hτ

/-- The stopped process is integrable when `M 0` and all stopped increments are. -/
theorem integrable_stopped {M : ℕ → Ω → ℝ} {τ : Ω → ℕ} {N : ℕ} (hτN : ∀ ω, τ ω ≤ N)
    (hM0 : Integrable (M 0) μ)
    (hD : ∀ k < N, Integrable (fun ω => if k < τ ω then M (k + 1) ω - M k ω else 0) μ) :
    Integrable (fun ω => M (τ ω) ω) μ := by
  have hfun : (fun ω => M (τ ω) ω) =
      fun ω => M 0 ω + ∑ k ∈ range N, (if k < τ ω then M (k + 1) ω - M k ω else 0) := by
    funext ω; rw [← stopped_sub_init_eq_sum M τ N ω (hτN ω)]; ring
  rw [hfun]
  exact hM0.add (integrable_finsetSum _ fun k hk => hD k (mem_range.1 hk))

/-- Exact mean telescoping: `E[M τ] - E[M 0] = ∑_{k < N} E[1{k < τ} (M (k+1) - M k)]`. -/
theorem integral_stopped_sub_init {M : ℕ → Ω → ℝ} {τ : Ω → ℕ} {N : ℕ} (hτN : ∀ ω, τ ω ≤ N)
    (hM0 : Integrable (M 0) μ)
    (hD : ∀ k < N, Integrable (fun ω => if k < τ ω then M (k + 1) ω - M k ω else 0) μ) :
    ∫ ω, M (τ ω) ω ∂μ - ∫ ω, M 0 ω ∂μ =
      ∑ k ∈ range N, ∫ ω, (if k < τ ω then M (k + 1) ω - M k ω else 0) ∂μ := by
  have hfun : (fun ω => M (τ ω) ω) =
      fun ω => M 0 ω + ∑ k ∈ range N, (if k < τ ω then M (k + 1) ω - M k ω else 0) := by
    funext ω; rw [← stopped_sub_init_eq_sum M τ N ω (hτN ω)]; ring
  rw [hfun, integral_add hM0 (integrable_finsetSum _ fun k hk => hD k (mem_range.1 hk)),
    integral_finsetSum _ fun k hk => hD k (mem_range.1 hk)]
  ring

/-- **Optional stopping for supermartingales** (finite horizon). -/
theorem optional_stopping_supermartingale {M : ℕ → Ω → ℝ} {τ : Ω → ℕ} {N : ℕ}
    (hτN : ∀ ω, τ ω ≤ N) (hM0 : Integrable (M 0) μ)
    (hD : ∀ k < N, Integrable (fun ω => if k < τ ω then M (k + 1) ω - M k ω else 0) μ)
    (hstep : ∀ k < N, ∫ ω, (if k < τ ω then M (k + 1) ω - M k ω else 0) ∂μ ≤ 0) :
    ∫ ω, M (τ ω) ω ∂μ ≤ ∫ ω, M 0 ω ∂μ := by
  have h := integral_stopped_sub_init hτN hM0 hD
  have hs : ∑ k ∈ range N, ∫ ω, (if k < τ ω then M (k + 1) ω - M k ω else 0) ∂μ ≤ 0 :=
    Finset.sum_nonpos fun k hk => hstep k (mem_range.1 hk)
  linarith

/-- **Optional stopping for submartingales** (finite horizon). -/
theorem optional_stopping_submartingale {M : ℕ → Ω → ℝ} {τ : Ω → ℕ} {N : ℕ}
    (hτN : ∀ ω, τ ω ≤ N) (hM0 : Integrable (M 0) μ)
    (hD : ∀ k < N, Integrable (fun ω => if k < τ ω then M (k + 1) ω - M k ω else 0) μ)
    (hstep : ∀ k < N, 0 ≤ ∫ ω, (if k < τ ω then M (k + 1) ω - M k ω else 0) ∂μ) :
    ∫ ω, M 0 ω ∂μ ≤ ∫ ω, M (τ ω) ω ∂μ := by
  have h := integral_stopped_sub_init hτN hM0 hD
  have hs : 0 ≤ ∑ k ∈ range N, ∫ ω, (if k < τ ω then M (k + 1) ω - M k ω else 0) ∂μ :=
    Finset.sum_nonneg fun k hk => hstep k (mem_range.1 hk)
  linarith

/-- **Optional stopping for martingales** (finite horizon): exact equality of means. -/
theorem optional_stopping_martingale {M : ℕ → Ω → ℝ} {τ : Ω → ℕ} {N : ℕ}
    (hτN : ∀ ω, τ ω ≤ N) (hM0 : Integrable (M 0) μ)
    (hD : ∀ k < N, Integrable (fun ω => if k < τ ω then M (k + 1) ω - M k ω else 0) μ)
    (hstep : ∀ k < N, ∫ ω, (if k < τ ω then M (k + 1) ω - M k ω else 0) ∂μ = 0) :
    ∫ ω, M (τ ω) ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  have h := integral_stopped_sub_init hτN hM0 hD
  have hs : ∑ k ∈ range N, ∫ ω, (if k < τ ω then M (k + 1) ω - M k ω else 0) ∂μ = 0 :=
    Finset.sum_eq_zero fun k hk => hstep k (mem_range.1 hk)
  linarith

/-- Optional stopping, packaged with the `IsSupermartingaleStep` predicate. -/
theorem IsSupermartingaleStep.integral_le {M : ℕ → Ω → ℝ} {τ : Ω → ℕ} {N : ℕ}
    (h : IsSupermartingaleStep μ M τ N) (hτN : ∀ ω, τ ω ≤ N) (hM0 : Integrable (M 0) μ) :
    ∫ ω, M (τ ω) ω ∂μ ≤ ∫ ω, M 0 ω ∂μ :=
  optional_stopping_supermartingale hτN hM0 (fun k hk => (h k hk).1) (fun k hk => (h k hk).2)

/-- Optional stopping, packaged with the `IsMartingaleStep` predicate. -/
theorem IsMartingaleStep.integral_eq {M : ℕ → Ω → ℝ} {τ : Ω → ℕ} {N : ℕ}
    (h : IsMartingaleStep μ M τ N) (hτN : ∀ ω, τ ω ≤ N) (hM0 : Integrable (M 0) μ) :
    ∫ ω, M (τ ω) ω ∂μ = ∫ ω, M 0 ω ∂μ :=
  optional_stopping_martingale hτN hM0 (fun k hk => (h k hk).1) (fun k hk => (h k hk).2)

/-- A martingale step condition is in particular a supermartingale step condition. -/
theorem IsMartingaleStep.isSupermartingaleStep {M : ℕ → Ω → ℝ} {τ : Ω → ℕ} {N : ℕ}
    (h : IsMartingaleStep μ M τ N) : IsSupermartingaleStep μ M τ N :=
  fun k hk => ⟨(h k hk).1, (h k hk).2.le⟩

/-- Unstopped supermartingale (`τ = N`): `E[M N] ≤ E[M 0]`. -/
theorem integral_le_init_of_supermartingale {M : ℕ → Ω → ℝ} {N : ℕ}
    (hstep : ∀ k < N, ∫ ω, M (k + 1) ω ∂μ ≤ ∫ ω, M k ω ∂μ) :
    ∫ ω, M N ω ∂μ ≤ ∫ ω, M 0 ω ∂μ := by
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
    exact (hstep n (Nat.lt_succ_self n)).trans (ih fun k hk => hstep k (by omega))

/-- Unstopped martingale (`τ = N`): `E[M N] = E[M 0]`. -/
theorem integral_eq_init_of_martingale {M : ℕ → Ω → ℝ} {N : ℕ}
    (hstep : ∀ k < N, ∫ ω, M (k + 1) ω ∂μ = ∫ ω, M k ω ∂μ) :
    ∫ ω, M N ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  induction N with
  | zero => rfl
  | succ n ih =>
    exact (hstep n (Nat.lt_succ_self n)).trans (ih fun k hk => hstep k (by omega))

/-- The constant stopping time `τ = N` turns the stopped condition into the unstopped one. -/
theorem optional_stopping_const_supermartingale {M : ℕ → Ω → ℝ} {N : ℕ}
    (hM0 : Integrable (M 0) μ)
    (hD : ∀ k < N, Integrable (fun ω => if k < N then M (k + 1) ω - M k ω else 0) μ)
    (hstep : ∀ k < N, ∫ ω, (if k < N then M (k + 1) ω - M k ω else 0) ∂μ ≤ 0) :
    ∫ ω, M N ω ∂μ ≤ ∫ ω, M 0 ω ∂μ :=
  optional_stopping_supermartingale (τ := fun _ => N) (fun _ => le_rfl) hM0 hD hstep

/-! ## First hitting time and Ville's maximal inequality -/

/-- First time `k ≤ N` with `lam ≤ M k ω`, or `N` if there is none (recursion on `N`). -/
noncomputable def firstHit (M : ℕ → Ω → ℝ) : ℕ → ℝ → Ω → ℕ
  | 0, _, _ => 0
  | N + 1, lam, ω =>
    if lam ≤ M (firstHit M N lam ω) ω then firstHit M N lam ω else N + 1

omit [MeasurableSpace Ω] in
theorem firstHit_zero (M : ℕ → Ω → ℝ) (lam : ℝ) (ω : Ω) : firstHit M 0 lam ω = 0 := rfl

omit [MeasurableSpace Ω] in
theorem firstHit_le (M : ℕ → Ω → ℝ) (N : ℕ) (lam : ℝ) (ω : Ω) : firstHit M N lam ω ≤ N := by
  induction N with
  | zero => simp [firstHit]
  | succ n ih =>
    simp only [firstHit]
    split_ifs <;> omega

omit [MeasurableSpace Ω] in
/-- Hitting characterisation (both directions, unconditionally). -/
theorem exists_hit_iff_firstHit (M : ℕ → Ω → ℝ) (N : ℕ) (lam : ℝ) (ω : Ω) :
    (∃ k ≤ N, lam ≤ M k ω) ↔ lam ≤ M (firstHit M N lam ω) ω := by
  constructor
  · induction N with
    | zero =>
      rintro ⟨k, hk, h⟩
      have : k = 0 := by omega
      subst this; simpa [firstHit] using h
    | succ n ih =>
      rintro ⟨k, hk, h⟩
      simp only [firstHit]
      split_ifs with h1
      · exact h1
      · rcases Nat.lt_or_ge k (n + 1) with hlt | hge
        · exact absurd (ih ⟨k, by omega, h⟩) h1
        · have : k = n + 1 := by omega
          subst this; exact h
  · intro h
    exact ⟨_, firstHit_le M N lam ω, h⟩

omit [MeasurableSpace Ω] in
/-- The firstHit time is minimal: no earlier hit. -/
theorem not_hit_of_lt_firstHit (M : ℕ → Ω → ℝ) (N : ℕ) (lam : ℝ) (ω : Ω) :
    ∀ k < firstHit M N lam ω, M k ω < lam := by
  induction N with
  | zero => intro k hk; simp [firstHit] at hk
  | succ n ih =>
    intro k hk
    simp only [firstHit] at hk
    split_ifs at hk with h1
    · exact ih k hk
    · by_contra hc
      exact h1 ((exists_hit_iff_firstHit M n lam ω).1 ⟨k, by omega, not_lt.1 hc⟩)

/-- Indicator (Markov) bound at the hitting time for a nonnegative process. -/
theorem mul_measureReal_hit_le {M : ℕ → Ω → ℝ} {N : ℕ} {lam : ℝ}
    (hnn : ∀ k ≤ N, ∀ ω, 0 ≤ M k ω)
    (hint : Integrable (fun ω => M (firstHit M N lam ω) ω) μ) :
    lam * μ.real {ω | ∃ k ≤ N, lam ≤ M k ω} ≤ ∫ ω, M (firstHit M N lam ω) ω ∂μ := by
  have hset : {ω | ∃ k ≤ N, lam ≤ M k ω} = {ω | lam ≤ M (firstHit M N lam ω) ω} := by
    ext ω; exact exists_hit_iff_firstHit M N lam ω
  rw [hset]
  exact mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => hnn _ (firstHit_le M N lam ω) ω) hint lam

/-- **Ville's / Doob's finite-horizon maximal inequality** for nonnegative supermartingales:
`P(∃ k ≤ N, λ ≤ M k) ≤ E[M 0] / λ`. -/
theorem ville_maximal_ineq {M : ℕ → Ω → ℝ} {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hnn : ∀ k ≤ N, ∀ ω, 0 ≤ M k ω) (hM0 : Integrable (M 0) μ)
    (hsup : IsSupermartingaleStep μ M (firstHit M N lam) N) :
    μ.real {ω | ∃ k ≤ N, lam ≤ M k ω} ≤ (∫ ω, M 0 ω ∂μ) / lam := by
  have hτN := firstHit_le M N lam
  have hint := integrable_stopped (μ := μ) hτN hM0 (fun k hk => (hsup k hk).1)
  have h1 := mul_measureReal_hit_le (μ := μ) hnn hint
  have h2 := hsup.integral_le hτN hM0
  rw [le_div_iff₀ hlam]
  linarith

/-- Ville's inequality for a nonnegative supermartingale started at `1`: `P(sup ≥ λ) ≤ 1 / λ`. -/
theorem ville_maximal_ineq_one [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} {N : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (hnn : ∀ k ≤ N, ∀ ω, 0 ≤ M k ω) (hM0 : ∀ ω, M 0 ω = 1)
    (hsup : IsSupermartingaleStep μ M (firstHit M N lam) N) :
    μ.real {ω | ∃ k ≤ N, lam ≤ M k ω} ≤ 1 / lam := by
  have hfun : M 0 = fun _ => 1 := funext hM0
  have h := ville_maximal_ineq (μ := μ) hlam hnn (by rw [hfun]; exact integrable_const _) hsup
  simpa [hfun] using h

/-! ## Hoeffding's lemma: `cosh x ≤ exp (x² / 2)` and the bounded MGF bound -/

theorem cosh_le_exp_half_sq (x : ℝ) : (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  rw [← Real.cosh_eq]
  exact Real.cosh_le_exp_half_sq x

/-- Convexity chord bound for `exp (s x)` on `[-c, c]`. -/
theorem exp_le_convex_comb {c x : ℝ} (hc : 0 < c) (hx : |x| ≤ c) (s : ℝ) :
    Real.exp (s * x) ≤ ((c + x) / (2 * c)) * Real.exp (s * c)
      + ((c - x) / (2 * c)) * Real.exp (-s * c) := by
  have hx1 := neg_abs_le x
  have hx2 := le_abs_self x
  have ha : 0 ≤ (c + x) / (2 * c) := div_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ (c - x) / (2 * c) := div_nonneg (by linarith) (by linarith)
  have hab : (c + x) / (2 * c) + (c - x) / (2 * c) = 1 := by field_simp; ring
  have h := convexOn_exp.2 (Set.mem_univ (s * c)) (Set.mem_univ (-s * c)) ha hb hab
  have hpt : ((c + x) / (2 * c)) • (s * c) + ((c - x) / (2 * c)) • (-s * c) = s * x := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hpt] at h
  simpa [smul_eq_mul] using h

/-- **Bounded zero-mean MGF bound** (Hoeffding's lemma): `|X| ≤ c`, `E X = 0` gives
`E exp (s X) ≤ exp (s² c² / 2)`. -/
theorem mgf_le_exp_half_sq [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hX : Integrable X μ) (hbd : ∀ ω, |X ω| ≤ c) (hmean : ∫ ω, X ω ∂μ = 0) (s : ℝ) :
    ∫ ω, Real.exp (s * X ω) ∂μ ≤ Real.exp (s ^ 2 * c ^ 2 / 2) := by
  set A := Real.exp (s * c)
  set B := Real.exp (-s * c)
  have hg : (fun ω => ((c + X ω) / (2 * c)) * A + ((c - X ω) / (2 * c)) * B) =
      fun ω => (A + B) / 2 + X ω * ((A - B) / (2 * c)) := by
    funext ω; field_simp; ring
  have hgi : Integrable (fun ω => ((c + X ω) / (2 * c)) * A + ((c - X ω) / (2 * c)) * B) μ := by
    rw [hg]; exact (integrable_const _).add (hX.mul_const _)
  have h1 : ∫ ω, Real.exp (s * X ω) ∂μ ≤
      ∫ ω, (((c + X ω) / (2 * c)) * A + ((c - X ω) / (2 * c)) * B) ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le) hgi
      (Filter.Eventually.of_forall fun ω => exp_le_convex_comb hc (hbd ω) s)
  have h2 : ∫ ω, (((c + X ω) / (2 * c)) * A + ((c - X ω) / (2 * c)) * B) ∂μ = (A + B) / 2 := by
    rw [hg, integral_add (integrable_const _) (hX.mul_const _), integral_const, integral_mul_const,
      hmean]
    simp
  have h3 : (A + B) / 2 ≤ Real.exp (s ^ 2 * c ^ 2 / 2) := by
    have := cosh_le_exp_half_sq (s * c)
    have hB : B = Real.exp (-(s * c)) := by simp only [B, neg_mul]
    rw [hB]
    calc (A + Real.exp (-(s * c))) / 2 ≤ Real.exp ((s * c) ^ 2 / 2) := this
      _ = Real.exp (s ^ 2 * c ^ 2 / 2) := by ring_nf
  linarith

/-! ## Exponential supermartingale and Azuma-Hoeffding -/

/-- Cumulative variance proxy `V N = ∑_{k < N} c k ²`. -/
def V (c : ℕ → ℝ) (N : ℕ) : ℝ := ∑ k ∈ range N, (c k) ^ 2

theorem V_zero (c : ℕ → ℝ) : V c 0 = 0 := by simp [V]

theorem V_succ (c : ℕ → ℝ) (n : ℕ) : V c (n + 1) = V c n + (c n) ^ 2 := by
  simp [V, Finset.sum_range_succ]

theorem V_nonneg (c : ℕ → ℝ) (N : ℕ) : 0 ≤ V c N :=
  Finset.sum_nonneg fun k _ => sq_nonneg (c k)

theorem V_mono (c : ℕ → ℝ) {k N : ℕ} (hk : k ≤ N) : V c k ≤ V c N :=
  Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk)
    fun i _ _ => sq_nonneg (c i)

theorem V_const_one (N : ℕ) : V (fun _ => 1) N = N := by simp [V]

/-- The exponential (Azuma) process `exp (s (M n - M 0) - s² / 2 · V n)`. -/
noncomputable def expMart (M : ℕ → Ω → ℝ) (c : ℕ → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (s * (M n ω - M 0 ω) - (s ^ 2 / 2) * V c n)

omit [MeasurableSpace Ω] in
theorem expMart_pos (M : ℕ → Ω → ℝ) (c : ℕ → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) :
    0 < expMart M c s n ω := Real.exp_pos _

omit [MeasurableSpace Ω] in
theorem expMart_zero (M : ℕ → Ω → ℝ) (c : ℕ → ℝ) (s : ℝ) (ω : Ω) :
    expMart M c s 0 ω = 1 := by simp [expMart, V_zero]

omit [MeasurableSpace Ω] in
/-- Multiplicative step: `W (n+1) = W n · exp (s D n - s² c n² / 2)`. -/
theorem expMart_succ (M : ℕ → Ω → ℝ) (c : ℕ → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) :
    expMart M c s (n + 1) ω =
      expMart M c s n ω * Real.exp (s * (M (n + 1) ω - M n ω) - (s ^ 2 / 2) * (c n) ^ 2) := by
  rw [expMart, expMart, ← Real.exp_add, V_succ]; ring_nf

omit [MeasurableSpace Ω] in
/-- Reflection: the exponential process of `-M` at `s` is that of `M` at `-s`. -/
theorem expMart_neg (M : ℕ → Ω → ℝ) (c : ℕ → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) :
    expMart (fun k ω => -M k ω) c s n ω = expMart M c (-s) n ω := by
  simp only [expMart]; ring_nf

/-- Exponential Markov step: a nonnegative `f` with `E f ≤ 1` and `exp a ≤ f` on `E`
gives `P(E) ≤ exp (-a)`. -/
theorem measureReal_le_exp_neg [IsFiniteMeasure μ] {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω)
    (hfi : Integrable f μ) (hf1 : ∫ ω, f ω ∂μ ≤ 1) (a : ℝ) {E : Set Ω}
    (hE : ∀ ω ∈ E, Real.exp a ≤ f ω) : μ.real E ≤ Real.exp (-a) := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf0) hfi (Real.exp a)
  have h2 : μ.real E ≤ μ.real {ω | Real.exp a ≤ f ω} := measureReal_mono fun ω hω => hE ω hω
  have hm : Real.exp a * μ.real E ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos a).le]
  have he : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left hm (Real.exp_pos (-a)).le, measureReal_nonneg (μ := μ) (s := E)]

/-- Exponent identity at the optimal `s = t / V`: `s t - s² / 2 · V = t² / (2 V)`. -/
theorem azuma_exponent {t v : ℝ} (hv : 0 < v) :
    (t / v) * t - ((t / v) ^ 2 / 2) * v = t ^ 2 / (2 * v) := by
  field_simp; ring

/-- Expected exponential process at the horizon is at most `1`. -/
theorem integral_expMart_le_one [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} {c : ℕ → ℝ} {s : ℝ}
    {N : ℕ} (hstep : ∀ k < N, ∫ ω, expMart M c s (k + 1) ω ∂μ ≤ ∫ ω, expMart M c s k ω ∂μ) :
    ∫ ω, expMart M c s N ω ∂μ ≤ 1 := by
  have h := integral_le_init_of_supermartingale hstep
  simpa [expMart_zero] using h

/-- One-sided exponential tail at any `s ≥ 0`. -/
theorem tail_le_of_expMart [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} {c : ℕ → ℝ} {s : ℝ} {N : ℕ}
    (hs : 0 ≤ s) (t : ℝ)
    (hstep : ∀ k < N, ∫ ω, expMart M c s (k + 1) ω ∂μ ≤ ∫ ω, expMart M c s k ω ∂μ)
    (hint : Integrable (expMart M c s N) μ) :
    μ.real {ω | t ≤ M N ω - M 0 ω} ≤ Real.exp (-(s * t - (s ^ 2 / 2) * V c N)) := by
  refine measureReal_le_exp_neg (fun ω => (expMart_pos M c s N ω).le) hint
    (integral_expMart_le_one hstep) _ fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω
  unfold expMart
  apply Real.exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_left hω hs]

/-- **Azuma-Hoeffding upper tail**: `P(M N - M 0 ≥ t) ≤ exp (-t² / (2 V N))`. -/
theorem azuma_hoeffding_upper [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} {c : ℕ → ℝ} {N : ℕ}
    {t : ℝ} (hV : 0 < V c N) (ht : 0 ≤ t)
    (hstep : ∀ k < N, ∫ ω, expMart M c (t / V c N) (k + 1) ω ∂μ
      ≤ ∫ ω, expMart M c (t / V c N) k ω ∂μ)
    (hint : Integrable (expMart M c (t / V c N) N) μ) :
    μ.real {ω | t ≤ M N ω - M 0 ω} ≤ Real.exp (-(t ^ 2) / (2 * V c N)) := by
  have h := tail_le_of_expMart (div_nonneg ht hV.le) t hstep hint
  rw [azuma_exponent hV] at h
  rwa [neg_div]

/-- **Maximal Azuma-Hoeffding**: `P(∃ k ≤ N, M k - M 0 ≥ t) ≤ exp (-t² / (2 V N))`,
via Ville's inequality for the exponential supermartingale (using `V k ≤ V N`). -/
theorem azuma_hoeffding_maximal [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} {c : ℕ → ℝ} {N : ℕ}
    {t : ℝ} (hV : 0 < V c N) (ht : 0 ≤ t)
    (hsup : IsSupermartingaleStep μ (expMart M c (t / V c N))
      (firstHit (expMart M c (t / V c N)) N (Real.exp (t ^ 2 / (2 * V c N)))) N) :
    μ.real {ω | ∃ k ≤ N, t ≤ M k ω - M 0 ω} ≤ Real.exp (-(t ^ 2) / (2 * V c N)) := by
  set s := t / V c N with hs_def
  have hs : 0 ≤ s := div_nonneg ht hV.le
  have hlam := Real.exp_pos (t ^ 2 / (2 * V c N))
  have hville := ville_maximal_ineq_one (μ := μ) hlam
    (fun k _ ω => (expMart_pos M c s k ω).le) (expMart_zero M c s) hsup
  have hsub : {ω | ∃ k ≤ N, t ≤ M k ω - M 0 ω} ⊆
      {ω | ∃ k ≤ N, Real.exp (t ^ 2 / (2 * V c N)) ≤ expMart M c s k ω} := by
    rintro ω ⟨k, hk, hkt⟩
    refine ⟨k, hk, ?_⟩
    unfold expMart
    apply Real.exp_le_exp.2
    rw [← azuma_exponent hV, ← hs_def]
    have hVk := V_mono c hk
    have hs2 : 0 ≤ s ^ 2 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hkt hs, mul_le_mul_of_nonneg_left hVk hs2]
  calc μ.real {ω | ∃ k ≤ N, t ≤ M k ω - M 0 ω}
      ≤ μ.real {ω | ∃ k ≤ N, Real.exp (t ^ 2 / (2 * V c N)) ≤ expMart M c s k ω} :=
        measureReal_mono hsub
    _ ≤ 1 / Real.exp (t ^ 2 / (2 * V c N)) := hville
    _ = Real.exp (-(t ^ 2) / (2 * V c N)) := by rw [one_div, ← Real.exp_neg, neg_div]

/-- **Two-sided Azuma-Hoeffding**: `P(|M N - M 0| ≥ t) ≤ 2 exp (-t² / (2 V N))`. -/
theorem azuma_hoeffding_two_sided [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} {c : ℕ → ℝ} {N : ℕ}
    {t : ℝ} (hV : 0 < V c N) (ht : 0 ≤ t)
    (hstep : ∀ s : ℝ, ∀ k < N, ∫ ω, expMart M c s (k + 1) ω ∂μ ≤ ∫ ω, expMart M c s k ω ∂μ)
    (hint : ∀ s : ℝ, Integrable (expMart M c s N) μ) :
    μ.real {ω | t ≤ |M N ω - M 0 ω|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * V c N)) := by
  have hup := azuma_hoeffding_upper (μ := μ) hV ht (hstep _) (hint _)
  have hneg : ∀ k < N, ∫ ω, expMart (fun k ω => -M k ω) c (t / V c N) (k + 1) ω ∂μ
      ≤ ∫ ω, expMart (fun k ω => -M k ω) c (t / V c N) k ω ∂μ := by
    intro k hk
    simp only [expMart_neg]
    exact hstep _ k hk
  have hinti : Integrable (expMart (fun k ω => -M k ω) c (t / V c N) N) μ := by
    have : expMart (fun k ω => -M k ω) c (t / V c N) N = expMart M c (-(t / V c N)) N := by
      funext ω; exact expMart_neg M c _ N ω
    rw [this]; exact hint _
  have hlo := azuma_hoeffding_upper (μ := μ) (M := fun k ω => -M k ω) hV ht hneg hinti
  have hset : {ω | t ≤ |M N ω - M 0 ω|} ⊆
      {ω | t ≤ M N ω - M 0 ω} ∪ {ω | t ≤ -M N ω - -M 0 ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs'.1 hω with h | h
    · right; linarith
    · left; exact h
  calc μ.real {ω | t ≤ |M N ω - M 0 ω|}
      ≤ μ.real ({ω | t ≤ M N ω - M 0 ω} ∪ {ω | t ≤ -M N ω - -M 0 ω}) := measureReal_mono hset
    _ ≤ μ.real {ω | t ≤ M N ω - M 0 ω} + μ.real {ω | t ≤ -M N ω - -M 0 ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(t ^ 2) / (2 * V c N)) := by linarith

/-! ## Gambler's ruin -/

/-- **Gambler's ruin, win probability**: a `{0, b}`-valued stopped value with mean `a`
hits `b` with probability exactly `a / b`. -/
theorem gamblers_ruin_prob_win [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b : ℝ} (hb : 0 < b)
    (hval : ∀ ω, X ω = 0 ∨ X ω = b) (hmeas : MeasurableSet {ω | X ω = b})
    (hmean : ∫ ω, X ω ∂μ = a) : μ.real {ω | X ω = b} = a / b := by
  have hX : X = Set.indicator {ω | X ω = b} (fun _ => b) := by
    funext ω
    by_cases h : X ω = b
    · simp [Set.indicator, h]
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ite_false]
      exact (hval ω).resolve_right h
  rw [hX, integral_indicator_const _ hmeas, smul_eq_mul] at hmean
  field_simp
  linarith

/-- **Gambler's ruin, ruin probability**: exactly `(b - a) / b`. -/
theorem gamblers_ruin_prob_ruin [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b : ℝ} (hb : 0 < b)
    (hval : ∀ ω, X ω = 0 ∨ X ω = b) (hmeas : MeasurableSet {ω | X ω = b})
    (hmean : ∫ ω, X ω ∂μ = a) : μ.real {ω | X ω = 0} = (b - a) / b := by
  have hc : {ω | X ω = 0} = {ω | X ω = b}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · intro h h'; rw [h] at h'; linarith
    · intro h; exact (hval ω).resolve_right h
  rw [hc, measureReal_compl hmeas, gamblers_ruin_prob_win hb hval hmeas hmean]
  simp
  field_simp

/-- **Gambler's ruin, exact expected duration** via the quadratic martingale `X² - τ`:
`E τ = a (b - a)`. -/
theorem gamblers_ruin_expected_time [IsProbabilityMeasure μ] {X : Ω → ℝ} {τ : Ω → ℕ} {a b : ℝ}
    (hval : ∀ ω, X ω = 0 ∨ X ω = b) (hX : Integrable X μ)
    (hτ : Integrable (fun ω => (τ ω : ℝ)) μ) (hmean : ∫ ω, X ω ∂μ = a)
    (hquad : ∫ ω, ((X ω) ^ 2 - (τ ω : ℝ)) ∂μ = a ^ 2) :
    ∫ ω, (τ ω : ℝ) ∂μ = a * (b - a) := by
  have hsq : (fun ω => (X ω) ^ 2 - (τ ω : ℝ)) = fun ω => b * X ω - (τ ω : ℝ) := by
    funext ω
    rcases hval ω with h | h <;> rw [h] <;> ring
  rw [hsq, integral_sub (hX.const_mul b) hτ, integral_const_mul, hmean] at hquad
  linarith

/-! ## Concrete numerical examples -/

/-- Gambler's ruin with `a = 3`, `b = 10`: win probability `3 / 10`. -/
theorem gamblers_ruin_ex_win [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hval : ∀ ω, X ω = 0 ∨ X ω = 10) (hmeas : MeasurableSet {ω | X ω = 10})
    (hmean : ∫ ω, X ω ∂μ = 3) : μ.real {ω | X ω = 10} = 3 / 10 :=
  gamblers_ruin_prob_win (by norm_num) hval hmeas hmean

/-- Gambler's ruin with `a = 3`, `b = 10`: ruin probability `7 / 10`. -/
theorem gamblers_ruin_ex_ruin [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hval : ∀ ω, X ω = 0 ∨ X ω = 10) (hmeas : MeasurableSet {ω | X ω = 10})
    (hmean : ∫ ω, X ω ∂μ = 3) : μ.real {ω | X ω = 0} = 7 / 10 := by
  rw [gamblers_ruin_prob_ruin (by norm_num) hval hmeas hmean]; norm_num

/-- Gambler's ruin with `a = 3`, `b = 10`: expected duration `21`. -/
theorem gamblers_ruin_ex_time [IsProbabilityMeasure μ] {X : Ω → ℝ} {τ : Ω → ℕ}
    (hval : ∀ ω, X ω = 0 ∨ X ω = 10) (hX : Integrable X μ)
    (hτ : Integrable (fun ω => (τ ω : ℝ)) μ) (hmean : ∫ ω, X ω ∂μ = 3)
    (hquad : ∫ ω, ((X ω) ^ 2 - (τ ω : ℝ)) ∂μ = 3 ^ 2) :
    ∫ ω, (τ ω : ℝ) ∂μ = 21 := by
  rw [gamblers_ruin_expected_time hval hX hτ hmean hquad]; norm_num

theorem gamblers_ruin_ex_values :
    (3 : ℝ) / 10 = 3 / 10 ∧ ((10 : ℝ) - 3) / 10 = 7 / 10 ∧ (3 : ℝ) * (10 - 3) = 21 := by
  norm_num

/-- `cosh 1 ≤ exp (1 / 2)`. -/
theorem cosh_one_le : Real.cosh 1 ≤ Real.exp (1 / 2) := by
  have := Real.cosh_le_exp_half_sq 1
  simpa using this

/-- Azuma exponent for `N = 10`, `c k = 1`, `t = 5`: `exp (-25 / 20) = exp (-5 / 4)`. -/
theorem azuma_ex_exponent :
    Real.exp (-((5 : ℝ) ^ 2) / (2 * V (fun _ => 1) 10)) = Real.exp (-5 / 4) := by
  rw [V_const_one]; norm_num

/-- `exp (-5 / 4) < 1 / 3` since `exp (5 / 4) ≥ 1 + 5/4 + 25/32 > 3`. -/
theorem exp_neg_five_fourths_lt : Real.exp (-5 / 4) < 1 / 3 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := (5 / 4 : ℝ)) (by norm_num)
  have h3 : (3 : ℝ) < Real.exp (5 / 4) := by linarith [show (1 : ℝ) + 5 / 4 + (5 / 4) ^ 2 / 2 = 97 / 32 by norm_num]
  have he : Real.exp (-5 / 4) = 1 / Real.exp (5 / 4) := by
    rw [one_div, ← Real.exp_neg]; norm_num
  rw [he]
  exact one_div_lt_one_div_of_lt (by norm_num) h3

/-- The Azuma bound for `N = 10`, `c k = 1`, `t = 5` is below `1 / 3`. -/
theorem azuma_ex_bound :
    Real.exp (-((5 : ℝ) ^ 2) / (2 * V (fun _ => 1) 10)) < 1 / 3 := by
  rw [azuma_ex_exponent]; exact exp_neg_five_fourths_lt

end StatKit.Martingales
