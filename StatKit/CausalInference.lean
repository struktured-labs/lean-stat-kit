import Mathlib

/-!
# StatKit.CausalInference: Neyman–Rubin potential outcomes, IPW and AIPW double robustness

**Finite population, completely randomized experiment (CRE).**  Units `Fin N`, potential
outcomes `Y0 Y1 : Fin N → ℝ`, unit effect `unitEffect i = Y1 i - Y0 i`, `ate = (1/N) ∑ τᵢ`.
The design draws the treated set uniformly from `creSet N m = powersetCard m univ`;
`creMean` / `creVar` are the exact design mean and variance (uniform average over all
`C(N, m)` assignments, no probability-space machinery needed).

* Inclusion counts: `inCnt_eq_choose` `#{s | i ∈ s} = C(N-1, m-1)` (ratio `m/N`),
  `pairCnt_eq_choose` `#{s | i, j ∈ s} = C(N-2, m-2)` for `i ≠ j` (ratio `m(m-1)/(N(N-1))`).
* Simple random sampling of a linear statistic: `srs_mean`, `srs_var`
  (`Var ∑_{i∈s} aᵢ = m(N-m)/(N(N-1)) (∑ aᵢ² - (∑ aᵢ)²/N)`).
* `neyman_unbiased` : `creMean (diffInMeans) = ate`.
* `neyman_variance` : `creVar (diffInMeans) = S1²/m + S0²/(N-m) - Sτ²/N` (exact).
* `neyman_conservative` : `creVar ≤ S1²/m + S0²/(N-m)`, with `neyman_conservative_eq_iff`:
  equality iff the treatment effect is constant.
* Example `N = 4, m = 2`, `Y0 = (0,2,4,6)`, `Y1 = (2,4,8,10)`: `ate = 3`, `S1² = 40/3`,
  `S0² = 20/3`, `Sτ² = 4/3`, `creVar = 29/3 < 10`.

**Superpopulation with discrete strata.**  `(Ω, μ)` a probability space, covariate stratum
`X : Ω → Fin K`, binary treatment `W`, potential outcomes `Y0 Y1`, true propensity `e`.
`StrataUnconfounded` states mean-unconfoundedness within every stratum
(`E[W·Y_t; X = x] = e x · E[Y_t; X = x]`, `E[W; X = x] = e x · P(X = x)`); it is implied by
conditional independence `W ⟂ Y_t` under `μ[|X = x]` with `P(W = 1 | X = x) = e x`
(`strataUnconfounded_of_condIndep`).

* `ipw_unbiased` : `E[W Y/e(X) - (1-W) Y/(1-e(X))] = E[Y1 - Y0]`.
* `aipw_bias` : `E[AIPW] - E[Y1 - Y0] = ∑ₓ P(X=x) ((e/ê - 1)(μ1 - m1) - ((1-e)/(1-ê) - 1)(μ0 - m0))`,
  with `μ_t = condMean` the true stratum means.
* `aipw_unbiased_of_propensity` (`ê = e`, any outcome models) and
  `aipw_unbiased_of_outcome` (`m_t = μ_t`, any `0 < ê < 1`): **double robustness**.
* `aipw_bias_both_wrong_example`: with both models wrong the bias term can be nonzero.

Not covered: estimation of `e`, `μ_t` from data (cross-fitting), asymptotic variance,
continuous covariates.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace StatKit.CausalInference

/-! ## 1. Completely randomized experiment (finite population) -/

section CRE

/-- All treated sets of size `m`. -/
def creSet (N m : ℕ) : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard m

theorem creSet_card (N m : ℕ) : (creSet N m).card = N.choose m := by
  simp [creSet, card_powersetCard]

/-- Design mean: uniform average over all assignments. -/
noncomputable def creMean (N m : ℕ) (f : Finset (Fin N) → ℝ) : ℝ :=
  (1 / ((creSet N m).card : ℝ)) * ∑ s ∈ creSet N m, f s

/-- Design variance. -/
noncomputable def creVar (N m : ℕ) (f : Finset (Fin N) → ℝ) : ℝ :=
  creMean N m (fun s => (f s - creMean N m f) ^ 2)

/-- Unit-level treatment effect `τᵢ = Y1ᵢ - Y0ᵢ`. -/
def unitEffect {N : ℕ} (Y0 Y1 : Fin N → ℝ) (i : Fin N) : ℝ := Y1 i - Y0 i

/-- Average treatment effect. -/
noncomputable def ate {N : ℕ} (Y0 Y1 : Fin N → ℝ) : ℝ := (1 / N) * ∑ i, unitEffect Y0 Y1 i

/-- Finite-population variance `S² = (1/(N-1)) ∑ (yᵢ - ȳ)²`. -/
noncomputable def popVar {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  (1 / ((N : ℝ) - 1)) * ∑ i, (y i - (1 / N) * ∑ j, y j) ^ 2

/-- Difference in means for treated set `s`. -/
noncomputable def diffInMeans {N : ℕ} (m : ℕ) (Y0 Y1 : Fin N → ℝ) (s : Finset (Fin N)) : ℝ :=
  (1 / (m : ℝ)) * ∑ i ∈ s, Y1 i - (1 / ((N : ℝ) - m)) * ∑ i ∈ sᶜ, Y0 i

/-- Number of assignments treating unit `i`. -/
def inCnt (N m : ℕ) (i : Fin N) : ℕ := ((creSet N m).filter (fun s => i ∈ s)).card

/-- Number of assignments treating both `i` and `j`. -/
def pairCnt (N m : ℕ) (i j : Fin N) : ℕ := ((creSet N m).filter (fun s => i ∈ s ∧ j ∈ s)).card

variable {N m : ℕ}

theorem filter_notMem (i : Fin N) :
    (creSet N m).filter (fun s => i ∉ s) = (Finset.univ.erase i).powersetCard m := by
  ext s
  simp only [creSet, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨-, hc⟩, hi⟩
    refine ⟨fun x hx => mem_erase.2 ⟨fun e => hi (e ▸ hx), mem_univ _⟩, hc⟩
  · rintro ⟨hs, hc⟩
    exact ⟨⟨subset_univ _, hc⟩, fun hi => (mem_erase.1 (hs hi)).1 rfl⟩

theorem card_filter_notMem (i : Fin N) :
    ((creSet N m).filter (fun s => i ∉ s)).card = (N - 1).choose m := by
  rw [filter_notMem, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]

theorem filter_notMem₂ (i j : Fin N) :
    (creSet N m).filter (fun s => i ∉ s ∧ j ∉ s) =
      ((Finset.univ.erase i).erase j).powersetCard m := by
  ext s
  simp only [creSet, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨-, hc⟩, hi, hj⟩
    refine ⟨fun x hx => mem_erase.2 ⟨fun e => hj (e ▸ hx),
      mem_erase.2 ⟨fun e => hi (e ▸ hx), mem_univ _⟩⟩, hc⟩
  · rintro ⟨hs, hc⟩
    refine ⟨⟨subset_univ _, hc⟩, fun hi => ?_, fun hj => (mem_erase.1 (hs hj)).1 rfl⟩
    exact (mem_erase.1 (mem_erase.1 (hs hi)).2).1 rfl

theorem card_filter_notMem₂ {i j : Fin N} (hij : i ≠ j) :
    ((creSet N m).filter (fun s => i ∉ s ∧ j ∉ s)).card = (N - 2).choose m := by
  rw [filter_notMem₂ i j, card_powersetCard,
    card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, mem_univ _⟩), card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]
  rfl

theorem inCnt_add (i : Fin N) : inCnt N m i + (N - 1).choose m = N.choose m := by
  rw [← card_filter_notMem i, inCnt, card_filter_add_card_filter_not, creSet_card]

/-- Four-cell bookkeeping for a pair of units. -/
theorem pairCnt_cells {i j : Fin N} (hij : i ≠ j) :
    pairCnt N m i j + ((creSet N m).filter (fun s => i ∈ s ∧ j ∉ s)).card = inCnt N m i ∧
      ((creSet N m).filter (fun s => i ∈ s ∧ j ∉ s)).card + (N - 2).choose m =
        (N - 1).choose m := by
  constructor
  · have := card_filter_add_card_filter_not (s := (creSet N m).filter (fun s => i ∈ s))
      (fun s => j ∈ s)
    rw [filter_filter, filter_filter] at this
    exact this
  · have := card_filter_add_card_filter_not (s := (creSet N m).filter (fun s => j ∉ s))
      (fun s => i ∈ s)
    rw [filter_filter, filter_filter, card_filter_notMem j] at this
    rw [← card_filter_notMem₂ hij, ← this]
    congr 1
    · congr 1; exact filter_congr fun s _ => and_comm
    · congr 1; exact filter_congr fun s _ => and_comm

/-- **Single inclusion count**: `#{s | i ∈ s} = C(N-1, m-1)`. -/
theorem inCnt_eq_choose (hm : 0 < m) (hN : 0 < N) (i : Fin N) :
    inCnt N m i = (N - 1).choose (m - 1) := by
  have h := inCnt_add (m := m) i
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  have p : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
  omega

/-- **Pair inclusion count**: for `i ≠ j`, `#{s | i, j ∈ s} = C(N-2, m-2)`. -/
theorem pairCnt_eq_choose (hm : 2 ≤ m) (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    pairCnt N m i j = (N - 2).choose (m - 2) := by
  obtain ⟨h1, h2⟩ := pairCnt_cells (m := m) hij
  have h3 := inCnt_eq_choose (m := m) (by omega) (by omega) i
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega,
    show k + 2 - 1 = k + 1 by omega] at h1 h2 h3 ⊢
  have p1 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
  have p2 : (n + 1).choose (k + 2) = n.choose (k + 1) + n.choose (k + 2) :=
    Nat.choose_succ_succ n (k + 1)
  omega

theorem pairCnt_self (i : Fin N) : pairCnt N m i i = inCnt N m i := by
  unfold pairCnt inCnt; congr 1; exact filter_congr fun s _ => and_self_iff

/-- Real form of the single count: `#{i ∈ s} = C(N,m) · m / N`. -/
theorem inCnt_real (hN : 0 < N) (hmN : m ≤ N) (i : Fin N) :
    (inCnt N m i : ℝ) = (N.choose m : ℝ) * m / N := by
  have h := inCnt_add (m := m) i
  have h2 := Nat.choose_mul_succ_eq (N - 1) m
  rw [Nat.sub_add_cancel hN] at h2
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2r : ((N - 1).choose m : ℝ) * N = (N.choose m : ℝ) * ((N : ℝ) - m) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h2
    push_cast [Nat.cast_sub hmN] at this; exact this
  have hr : (inCnt N m i : ℝ) + ((N - 1).choose m : ℝ) = N.choose m := by exact_mod_cast h
  field_simp
  nlinarith [h2r, hr]

/-- Real form of the pair count: `#{i, j ∈ s} = C(N,m) · m (m-1) / (N (N-1))` for `i ≠ j`. -/
theorem pairCnt_real (hN : 2 ≤ N) (hmN : m < N) {i j : Fin N} (hij : i ≠ j) :
    (pairCnt N m i j : ℝ) = (N.choose m : ℝ) * m * (m - 1) / (N * (N - 1)) := by
  obtain ⟨h1, h2⟩ := pairCnt_cells (m := m) hij
  have hin := inCnt_real (m := m) (by omega) hmN.le i
  have hA := Nat.choose_mul_succ_eq (N - 1) m
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hA
  have hB := Nat.choose_mul_succ_eq (N - 2) m
  rw [show N - 2 + 1 = N - 1 by omega] at hB
  have hNr : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact this.ne'
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hAr : ((N - 1).choose m : ℝ) * N = (N.choose m : ℝ) * ((N : ℝ) - m) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hA
    push_cast [Nat.cast_sub hmN.le] at this; exact this
  have hBr : ((N - 2).choose m : ℝ) * ((N : ℝ) - 1) =
      ((N - 1).choose m : ℝ) * ((N : ℝ) - 1 - m) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hB
    push_cast [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : m ≤ N - 1)] at this
    exact this
  have r1 : (pairCnt N m i j : ℝ) +
      (((creSet N m).filter (fun s => i ∈ s ∧ j ∉ s)).card : ℝ) = inCnt N m i := by
    exact_mod_cast h1
  have r2 : (((creSet N m).filter (fun s => i ∈ s ∧ j ∉ s)).card : ℝ) + ((N - 2).choose m : ℝ) =
      ((N - 1).choose m : ℝ) := by exact_mod_cast h2
  have e1 : ((N - 1).choose m : ℝ) = (N.choose m : ℝ) * ((N : ℝ) - m) / N := by
    field_simp; linarith
  have e2 : ((N - 2).choose m : ℝ) = ((N - 1).choose m : ℝ) * ((N : ℝ) - 1 - m) / (N - 1) := by
    field_simp; linarith
  have hP : (pairCnt N m i j : ℝ) =
      (inCnt N m i : ℝ) - ((N - 1).choose m : ℝ) + ((N - 2).choose m : ℝ) := by linarith
  rw [hP, hin, e2, e1]
  field_simp
  ring

/-- Inclusion probability `P(i ∈ s) = m / N`. -/
theorem inCnt_ratio (hN : 0 < N) (hmN : m ≤ N) (i : Fin N) :
    (inCnt N m i : ℝ) / (creSet N m).card = m / N := by
  have hK : (N.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmN).ne'
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [inCnt_real hN hmN, creSet_card]; field_simp

/-- Joint inclusion probability `P(i, j ∈ s) = m (m-1) / (N (N-1))` for `i ≠ j`. -/
theorem pairCnt_ratio (hN : 2 ≤ N) (hmN : m < N) {i j : Fin N} (hij : i ≠ j) :
    (pairCnt N m i j : ℝ) / (creSet N m).card = m * (m - 1) / (N * (N - 1)) := by
  have hK : (N.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmN.le).ne'
  have hNr : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact this.ne'
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [pairCnt_real hN hmN hij, creSet_card]; field_simp

/-- `0/1` membership indicator. -/
def chi (s : Finset (Fin N)) (i : Fin N) : ℝ := if i ∈ s then 1 else 0

theorem sum_mem_eq_chi (s : Finset (Fin N)) (a : Fin N → ℝ) :
    ∑ i ∈ s, a i = ∑ i, chi s i * a i := by
  simp only [chi, ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

/-- First design moment of a linear statistic. -/
theorem sum_design_lin (a : Fin N → ℝ) :
    ∑ s ∈ creSet N m, ∑ i ∈ s, a i = ∑ i, (inCnt N m i : ℝ) * a i := by
  rw [sum_congr rfl fun s _ => sum_mem_eq_chi s a]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul]; congr 1
  simp only [chi]; rw [sum_boole]; rfl

/-- Second design moment of a linear statistic. -/
theorem sum_design_sq (a : Fin N → ℝ) :
    ∑ s ∈ creSet N m, (∑ i ∈ s, a i) ^ 2 =
      ∑ i, ∑ j, (pairCnt N m i j : ℝ) * (a i * a j) := by
  have hsq : ∀ s : Finset (Fin N), (∑ i ∈ s, a i) ^ 2 =
      ∑ i, ∑ j, chi s i * a i * (chi s j * a j) := fun s => by
    rw [sum_mem_eq_chi, sq, sum_mul_sum]
  rw [sum_congr rfl fun s _ => hsq s]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have : ∀ s : Finset (Fin N), chi s i * a i * (chi s j * a j) =
      (if i ∈ s ∧ j ∈ s then 1 else 0) * (a i * a j) := by
    intro s; simp only [chi]; split_ifs <;> simp_all
  simp_rw [this]
  rw [← sum_mul]; congr 1
  rw [sum_boole]; rfl

variable {a : Fin N → ℝ}

theorem creSet_card_real_ne (hmN : m ≤ N) : ((creSet N m).card : ℝ) ≠ 0 := by
  rw [creSet_card]; exact_mod_cast (Nat.choose_pos hmN).ne'

/-- **SRS mean**: `E ∑_{i∈s} aᵢ - c = (m/N) ∑ aᵢ - c`. -/
theorem srs_mean (hN : 0 < N) (hmN : m ≤ N) (a : Fin N → ℝ) (c : ℝ) :
    creMean N m (fun s => ∑ i ∈ s, a i - c) = (m / N) * ∑ i, a i - c := by
  have hK := creSet_card_real_ne hmN
  unfold creMean
  rw [sum_sub_distrib, sum_design_lin, sum_const, nsmul_eq_mul]
  simp_rw [inCnt_real hN hmN]
  rw [← mul_sum]
  rw [creSet_card] at hK ⊢
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-- Kronecker double sum. -/
theorem double_sum_delta (a : Fin N → ℝ) (c1 c2 : ℝ) :
    ∑ i, ∑ j, (c2 + (c1 - c2) * (if i = j then 1 else 0)) * (a i * a j) =
      c2 * (∑ i, a i) ^ 2 + (c1 - c2) * ∑ i, a i ^ 2 := by
  have hi : ∀ i, ∑ j, (c2 + (c1 - c2) * (if i = j then 1 else 0)) * (a i * a j) =
      c2 * (a i * ∑ j, a j) + (c1 - c2) * a i ^ 2 := by
    intro i
    have hj : ∀ j, (c2 + (c1 - c2) * (if i = j then 1 else 0)) * (a i * a j) =
        c2 * (a i * a j) + (if i = j then (c1 - c2) * (a i * a j) else 0) := by
      intro j; split_ifs <;> ring
    rw [sum_congr rfl fun j _ => hj j, sum_add_distrib, sum_ite_eq]
    simp only [mem_univ, ↓reduceIte]
    rw [← mul_sum, ← mul_sum]
    ring
  rw [sum_congr rfl fun i _ => hi i, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, sq]

/-- Real form of the second design moment. -/
theorem sum_design_sq_real (hN : 2 ≤ N) (hmN : m < N) (a : Fin N → ℝ) :
    ∑ s ∈ creSet N m, (∑ i ∈ s, a i) ^ 2 =
      (N.choose m : ℝ) * m * (m - 1) / (N * (N - 1)) * (∑ i, a i) ^ 2 +
        ((N.choose m : ℝ) * m / N - (N.choose m : ℝ) * m * (m - 1) / (N * (N - 1))) *
          ∑ i, a i ^ 2 := by
  have hc : ∀ i j : Fin N, (pairCnt N m i j : ℝ) =
      (N.choose m : ℝ) * m * (m - 1) / (N * (N - 1)) +
        ((N.choose m : ℝ) * m / N - (N.choose m : ℝ) * m * (m - 1) / (N * (N - 1))) *
          (if i = j then 1 else 0) := by
    intro i j
    by_cases h : i = j
    · subst h; rw [pairCnt_self, inCnt_real (by omega) hmN.le]; simp only [↓reduceIte]; ring
    · rw [pairCnt_real hN hmN h]; simp only [h, ↓reduceIte]; ring
  rw [sum_design_sq, sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hc i j],
    double_sum_delta]

/-- **SRS variance**: `Var ∑_{i∈s} aᵢ = m(N-m)/(N(N-1)) (∑ aᵢ² - (∑ aᵢ)²/N)`. -/
theorem srs_var (hN : 2 ≤ N) (hmN : m < N) (a : Fin N → ℝ) (c : ℝ) :
    creVar N m (fun s => ∑ i ∈ s, a i - c) =
      m * (N - m) / (N * (N - 1)) * (∑ i, a i ^ 2 - (∑ i, a i) ^ 2 / N) := by
  have hK := creSet_card_real_ne hmN.le
  unfold creVar
  rw [srs_mean (by omega) hmN.le]
  unfold creMean
  have hpt : ∀ s : Finset (Fin N), (∑ i ∈ s, a i - c - ((m : ℝ) / N * ∑ i, a i - c)) ^ 2 =
      (∑ i ∈ s, a i) ^ 2 + (-2 * ((m : ℝ) / N * ∑ i, a i)) * ∑ i ∈ s, a i +
        ((m : ℝ) / N * ∑ i, a i) ^ 2 := by intro s; ring
  simp_rw [hpt]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_design_sq_real hN hmN, sum_design_lin,
    sum_const, nsmul_eq_mul]
  simp_rw [inCnt_real (by omega) hmN.le]
  rw [← mul_sum]
  rw [creSet_card] at hK ⊢
  have hNr : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact this.ne'
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  field_simp
  ring

/-- Centered sum of squares: `∑ (yᵢ - ȳ)² = ∑ yᵢ² - (∑ yᵢ)²/N`. -/
theorem sum_sq_sub_avg (hN : 0 < N) (y : Fin N → ℝ) :
    ∑ i, (y i - (1 / N) * ∑ j, y j) ^ 2 = ∑ i, y i ^ 2 - (∑ i, y i) ^ 2 / N := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : ∀ i, (y i - (1 / N) * ∑ j, y j) ^ 2 =
      y i ^ 2 + (-2 * ((1 / N) * ∑ j, y j)) * y i + ((1 / N) * ∑ j, y j) ^ 2 := by
    intro i; ring
  simp_rw [this]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp; ring

/-- The difference in means is a linear statistic of the treated set. -/
theorem diffInMeans_eq (Y0 Y1 : Fin N → ℝ) (s : Finset (Fin N)) :
    diffInMeans m Y0 Y1 s =
      ∑ i ∈ s, (Y1 i / m + Y0 i / ((N : ℝ) - m)) - (∑ i, Y0 i) / ((N : ℝ) - m) := by
  have h := sum_compl_add_sum s Y0
  unfold diffInMeans
  rw [show ∑ i ∈ sᶜ, Y0 i = ∑ i, Y0 i - ∑ i ∈ s, Y0 i by linarith, sum_add_distrib,
    ← sum_div, ← sum_div]
  ring

variable (Y0 Y1 : Fin N → ℝ)

/-- **Neyman unbiasedness**: the design mean of the difference in means is the ATE. -/
theorem neyman_unbiased (hm : 0 < m) (hmN : m < N) :
    creMean N m (diffInMeans m Y0 Y1) = ate Y0 Y1 := by
  have hfun : diffInMeans m Y0 Y1 = fun s =>
      ∑ i ∈ s, (Y1 i / m + Y0 i / ((N : ℝ) - m)) - (∑ i, Y0 i) / ((N : ℝ) - m) := by
    funext s; exact diffInMeans_eq Y0 Y1 s
  rw [hfun, srs_mean (by omega) hmN.le, sum_add_distrib, ← sum_div, ← sum_div]
  unfold ate unitEffect
  rw [sum_sub_distrib]
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hNm : (N : ℝ) - m ≠ 0 := by
    have : (m : ℝ) < N := by exact_mod_cast hmN
    linarith
  have hNr : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact this.ne'
  field_simp; ring

/-- **Exact Neyman variance**: `Var = S1²/m + S0²/(N-m) - Sτ²/N`. -/
theorem neyman_variance (hN : 2 ≤ N) (hm : 0 < m) (hmN : m < N) :
    creVar N m (diffInMeans m Y0 Y1) =
      popVar Y1 / m + popVar Y0 / ((N : ℝ) - m) - popVar (unitEffect Y0 Y1) / N := by
  have hfun : diffInMeans m Y0 Y1 = fun s =>
      ∑ i ∈ s, (Y1 i / m + Y0 i / ((N : ℝ) - m)) - (∑ i, Y0 i) / ((N : ℝ) - m) := by
    funext s; exact diffInMeans_eq Y0 Y1 s
  rw [hfun, srs_var hN hmN]
  unfold popVar
  rw [sum_sq_sub_avg (by omega), sum_sq_sub_avg (by omega), sum_sq_sub_avg (by omega)]
  have e1 : ∑ i, (Y1 i / m + Y0 i / ((N : ℝ) - m)) =
      (∑ i, Y1 i) / m + (∑ i, Y0 i) / ((N : ℝ) - m) := by
    rw [sum_add_distrib, ← sum_div, ← sum_div]
  have e3 : ∑ i, unitEffect Y0 Y1 i = ∑ i, Y1 i - ∑ i, Y0 i := by
    unfold unitEffect; rw [sum_sub_distrib]
  have e4 : ∑ i, unitEffect Y0 Y1 i ^ 2 = ∑ i, Y1 i ^ 2 - 2 * ∑ i, Y1 i * Y0 i + ∑ i, Y0 i ^ 2 := by
    unfold unitEffect
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hNm : (N : ℝ) - m ≠ 0 := by
    have : (m : ℝ) < N := by exact_mod_cast hmN
    linarith
  have hNr : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact this.ne'
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have e2 : ∑ i, (Y1 i / m + Y0 i / ((N : ℝ) - m)) ^ 2 =
      (∑ i, Y1 i ^ 2) / (m : ℝ) ^ 2 + 2 * (∑ i, Y1 i * Y0 i) / (m * ((N : ℝ) - m)) +
        (∑ i, Y0 i ^ 2) / ((N : ℝ) - m) ^ 2 := by
    rw [sum_div, sum_div, mul_sum, sum_div, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    field_simp
    ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

theorem popVar_nonneg (hN : 2 ≤ N) (y : Fin N → ℝ) : 0 ≤ popVar y := by
  unfold popVar
  have : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  exact mul_nonneg (by positivity) (sum_nonneg fun i _ => sq_nonneg _)

/-- **Neyman conservative bound**: `Var ≤ S1²/m + S0²/(N-m)`. -/
theorem neyman_conservative (hN : 2 ≤ N) (hm : 0 < m) (hmN : m < N) :
    creVar N m (diffInMeans m Y0 Y1) ≤ popVar Y1 / m + popVar Y0 / ((N : ℝ) - m) := by
  rw [neyman_variance Y0 Y1 hN hm hmN]
  have := popVar_nonneg hN (unitEffect Y0 Y1)
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have : 0 ≤ popVar (unitEffect Y0 Y1) / N := by positivity
  linarith

/-- Equality in the conservative bound **iff** the treatment effect is constant. -/
theorem neyman_conservative_eq_iff (hN : 2 ≤ N) (hm : 0 < m) (hmN : m < N) :
    creVar N m (diffInMeans m Y0 Y1) = popVar Y1 / m + popVar Y0 / ((N : ℝ) - m) ↔
      ∀ i, unitEffect Y0 Y1 i = ate Y0 Y1 := by
  rw [neyman_variance Y0 Y1 hN hm hmN]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have key : popVar (unitEffect Y0 Y1) = 0 ↔ ∀ i, unitEffect Y0 Y1 i = ate Y0 Y1 := by
    unfold popVar
    have hne : 1 / ((N : ℝ) - 1) ≠ 0 := one_div_ne_zero hN1.ne'
    rw [mul_eq_zero, sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
    simp only [hne, false_or, mem_univ, true_implies]
    refine forall_congr' fun i => ?_
    rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero]
    rfl
  rw [← key]
  constructor
  · intro h
    have : popVar (unitEffect Y0 Y1) / N = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h' | h'
    · exact h'
    · exact absurd h' hNpos.ne'
  · intro h; rw [h]; simp

end CRE

/-! ### Worked example: `N = 4`, `m = 2` -/

section CREExample

/-- Control outcomes. -/
def exY0 : Fin 4 → ℝ := ![0, 2, 4, 6]
/-- Treated outcomes. -/
def exY1 : Fin 4 → ℝ := ![2, 4, 8, 10]

theorem ex_ate : ate exY0 exY1 = 3 := by
  simp [ate, unitEffect, exY0, exY1, Fin.sum_univ_four]; norm_num

theorem ex_S1sq : popVar exY1 = 40 / 3 := by
  simp [popVar, exY1, Fin.sum_univ_four]; norm_num

theorem ex_S0sq : popVar exY0 = 20 / 3 := by
  simp [popVar, exY0, Fin.sum_univ_four]; norm_num

theorem ex_Stausq : popVar (unitEffect exY0 exY1) = 4 / 3 := by
  simp [popVar, unitEffect, exY0, exY1, Fin.sum_univ_four]; norm_num

/-- Exact design variance `20/3 + 10/3 - 1/3 = 29/3`. -/
theorem ex_creVar : creVar 4 2 (diffInMeans 2 exY0 exY1) = 29 / 3 := by
  rw [neyman_variance exY0 exY1 (by norm_num) (by norm_num) (by norm_num), ex_S1sq, ex_S0sq,
    ex_Stausq]
  norm_num

/-- ... strictly below the conservative Neyman bound `10`. -/
theorem ex_conservative_strict :
    creVar 4 2 (diffInMeans 2 exY0 exY1) < popVar exY1 / 2 + popVar exY0 / ((4 : ℝ) - 2) ∧
      popVar exY1 / 2 + popVar exY0 / ((4 : ℝ) - 2) = 10 := by
  rw [ex_creVar, ex_S1sq, ex_S0sq]; norm_num

theorem ex_unbiased : creMean 4 2 (diffInMeans 2 exY0 exY1) = 3 := by
  rw [neyman_unbiased exY0 exY1 (by norm_num) (by norm_num), ex_ate]

end CREExample

/-! ## 2. IPW and AIPW with discrete strata -/

section Strata

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}

/-- Stratum `{X = x}`. -/
def stratum (X : Ω → Fin K) (x : Fin K) : Set Ω := X ⁻¹' {x}

/-- True stratum mean `E[Y | X = x]` (`0` on null strata). -/
noncomputable def condMean (μ : Measure Ω) (X : Ω → Fin K) (Y : Ω → ℝ) (x : Fin K) : ℝ :=
  (∫ ω in stratum X x, Y ω ∂μ) / μ.real (stratum X x)

/-- Observed outcome `W Y1 + (1 - W) Y0`. -/
def yObs (W Y0 Y1 : Ω → ℝ) (ω : Ω) : ℝ := W ω * Y1 ω + (1 - W ω) * Y0 ω

/-- Mean-unconfoundedness within strata with propensity `e`. -/
structure StrataUnconfounded (μ : Measure Ω) (X : Ω → Fin K) (W Y0 Y1 : Ω → ℝ)
    (e : Fin K → ℝ) : Prop where
  treat : ∀ x, ∫ ω in stratum X x, W ω ∂μ = e x * μ.real (stratum X x)
  y1 : ∀ x, ∫ ω in stratum X x, W ω * Y1 ω ∂μ = e x * ∫ ω in stratum X x, Y1 ω ∂μ
  y0 : ∀ x, ∫ ω in stratum X x, W ω * Y0 ω ∂μ = e x * ∫ ω in stratum X x, Y0 ω ∂μ

/-- AIPW score (pointwise). -/
noncomputable def aipw (m0 m1 ehat w y : ℝ) : ℝ :=
  (m1 - m0) + w * (y - m1) / ehat - (1 - w) * (y - m0) / (1 - ehat)

/-- Stratum bias term of AIPW. -/
noncomputable def aipwBias (e ehat μ0 μ1 m0 m1 : ℝ) : ℝ :=
  (e / ehat - 1) * (μ1 - m1) - ((1 - e) / (1 - ehat) - 1) * (μ0 - m0)

theorem measurableSet_stratum {X : Ω → Fin K} (hX : Measurable X) (x : Fin K) :
    MeasurableSet (stratum X x) := hX (measurableSet_singleton x)

/-- **Stratification**: `E[F(X, ·)] = ∑ₓ E[F(x, ·); X = x]`. -/
theorem integral_stratify {X : Ω → Fin K} (hX : Measurable X) {F : Fin K → Ω → ℝ}
    (hF : ∀ x, Integrable (F x) μ) :
    ∫ ω, F (X ω) ω ∂μ = ∑ x, ∫ ω in stratum X x, F x ω ∂μ := by
  have hpt : (fun ω => F (X ω) ω) = fun ω => ∑ x, (stratum X x).indicator (F x) ω := by
    funext ω
    rw [sum_eq_single (X ω)]
    · simp [stratum, Set.indicator]
    · intro b _ hb; simp [stratum, Set.indicator, Ne.symm hb]
    · simp
  rw [hpt, integral_finsetSum _ fun x _ => (hF x).indicator (measurableSet_stratum hX x)]
  exact sum_congr rfl fun x _ => integral_indicator (measurableSet_stratum hX x)

theorem setIntegral_eq_condMean [IsFiniteMeasure μ] (X : Ω → Fin K) (Y : Ω → ℝ) (x : Fin K) :
    ∫ ω in stratum X x, Y ω ∂μ = μ.real (stratum X x) * condMean μ X Y x := by
  unfold condMean
  by_cases h : μ.real (stratum X x) = 0
  · have h0 : μ (stratum X x) = 0 := (measureReal_eq_zero_iff).1 h
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, h, zero_mul]
  · field_simp

variable {X : Ω → Fin K} {W Y0 Y1 : Ω → ℝ}

theorem integrable_bin_mul (hW : AEStronglyMeasurable W μ) (hbin : ∀ ω, W ω = 0 ∨ W ω = 1)
    {Y : Ω → ℝ} (hY : Integrable Y μ) : Integrable (fun ω => W ω * Y ω) μ := by
  refine hY.mono (hW.mul hY.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
  rcases hbin ω with h | h <;> simp [h]

theorem integrable_bin [IsFiniteMeasure μ] (hW : AEStronglyMeasurable W μ)
    (hbin : ∀ ω, W ω = 0 ∨ W ω = 1) : Integrable W μ := by
  simpa using integrable_bin_mul hW hbin (integrable_const (1 : ℝ))

omit [MeasurableSpace Ω] in
/-- Pointwise form of the AIPW score as a linear combination. -/
theorem aipw_lin (hbin : ∀ ω, W ω = 0 ∨ W ω = 1) {m0 m1 eh : ℝ} (ω : Ω) :
    aipw m0 m1 eh (W ω) (yObs W Y0 Y1 ω) =
      ((m1 - m0) + m0 / (1 - eh)) + (-(m1 / eh) - m0 / (1 - eh)) * W ω +
        (1 / eh) * (W ω * Y1 ω) + (-(1 / (1 - eh))) * Y0 ω +
          (1 / (1 - eh)) * (W ω * Y0 ω) := by
  unfold aipw yObs
  rcases hbin ω with h | h <;> rw [h] <;> ring

variable [IsProbabilityMeasure μ]

/-- Linearity of a set integral over the five basic terms. -/
theorem setIntegral_lin5 (hW : AEStronglyMeasurable W μ) (hbin : ∀ ω, W ω = 0 ∨ W ω = 1)
    (hY0 : Integrable Y0 μ) (hY1 : Integrable Y1 μ) (S : Set Ω) (a b c d f : ℝ) :
    ∫ ω in S, (a + b * W ω + c * (W ω * Y1 ω) + d * Y0 ω + f * (W ω * Y0 ω)) ∂μ =
      a * μ.real S + b * ∫ ω in S, W ω ∂μ + c * ∫ ω in S, W ω * Y1 ω ∂μ +
        d * ∫ ω in S, Y0 ω ∂μ + f * ∫ ω in S, W ω * Y0 ω ∂μ := by
  have iW := (integrable_bin hW hbin).restrict (s := S)
  have iWY1 := (integrable_bin_mul hW hbin hY1).restrict (s := S)
  have iWY0 := (integrable_bin_mul hW hbin hY0).restrict (s := S)
  have iY0 := hY0.restrict (s := S)
  rw [integral_add, integral_add, integral_add, integral_add, integral_const,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    measureReal_restrict_apply_univ, smul_eq_mul, mul_comm (μ.real S)]
  all_goals first
    | exact integrable_const _
    | exact iW.const_mul _
    | exact iWY1.const_mul _
    | exact iY0.const_mul _
    | exact iWY0.const_mul _
    | exact ((integrable_const _).add (iW.const_mul _))
    | exact (((integrable_const _).add (iW.const_mul _)).add (iWY1.const_mul _))
    | exact ((((integrable_const _).add (iW.const_mul _)).add (iWY1.const_mul _)).add
        (iY0.const_mul _))

theorem integrable_lin5 (hW : AEStronglyMeasurable W μ) (hbin : ∀ ω, W ω = 0 ∨ W ω = 1)
    (hY0 : Integrable Y0 μ) (hY1 : Integrable Y1 μ) (a b c d f : ℝ) :
    Integrable (fun ω => a + b * W ω + c * (W ω * Y1 ω) + d * Y0 ω + f * (W ω * Y0 ω)) μ :=
  ((((integrable_const a).add ((integrable_bin hW hbin).const_mul b)).add
    ((integrable_bin_mul hW hbin hY1).const_mul c)).add (hY0.const_mul d)).add
      ((integrable_bin_mul hW hbin hY0).const_mul f)

/-- **AIPW bias product identity** (the heart of double robustness). -/
theorem aipw_bias (hX : Measurable X) (hW : AEStronglyMeasurable W μ)
    (hbin : ∀ ω, W ω = 0 ∨ W ω = 1) (hY0 : Integrable Y0 μ) (hY1 : Integrable Y1 μ)
    {e : Fin K → ℝ} (hU : StrataUnconfounded μ X W Y0 Y1 e)
    (m0 m1 ehat : Fin K → ℝ) (heh : ∀ x, 0 < ehat x ∧ ehat x < 1) :
    ∫ ω, aipw (m0 (X ω)) (m1 (X ω)) (ehat (X ω)) (W ω) (yObs W Y0 Y1 ω) ∂μ -
        ∫ ω, (Y1 ω - Y0 ω) ∂μ =
      ∑ x, μ.real (stratum X x) * aipwBias (e x) (ehat x) (condMean μ X Y0 x)
        (condMean μ X Y1 x) (m0 x) (m1 x) := by
  set F : Fin K → Ω → ℝ := fun x ω => aipw (m0 x) (m1 x) (ehat x) (W ω) (yObs W Y0 Y1 ω)
  have hFlin : ∀ x, F x = fun ω =>
      ((m1 x - m0 x) + m0 x / (1 - ehat x)) + (-(m1 x / ehat x) - m0 x / (1 - ehat x)) * W ω +
        (1 / ehat x) * (W ω * Y1 ω) + (-(1 / (1 - ehat x))) * Y0 ω +
          (1 / (1 - ehat x)) * (W ω * Y0 ω) := fun x => funext fun ω => aipw_lin hbin ω
  have hF : ∀ x, Integrable (F x) μ := fun x => by
    rw [hFlin x]; exact integrable_lin5 hW hbin hY0 hY1 _ _ _ _ _
  have h1 : ∫ ω, aipw (m0 (X ω)) (m1 (X ω)) (ehat (X ω)) (W ω) (yObs W Y0 Y1 ω) ∂μ =
      ∑ x, ∫ ω in stratum X x, F x ω ∂μ := integral_stratify (F := F) hX hF
  have h2 : ∫ ω, (Y1 ω - Y0 ω) ∂μ = ∑ x, ∫ ω in stratum X x, (Y1 ω - Y0 ω) ∂μ :=
    integral_stratify (F := fun _ ω => Y1 ω - Y0 ω) hX fun _ => hY1.sub hY0
  rw [h1, h2, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [hFlin x, setIntegral_lin5 hW hbin hY0 hY1, hU.treat, hU.y1, hU.y0,
    integral_sub hY1.integrableOn hY0.integrableOn,
    setIntegral_eq_condMean X Y1 x, setIntegral_eq_condMean X Y0 x]
  obtain ⟨h0, h1⟩ := heh x
  have : 1 - ehat x ≠ 0 := by linarith
  have : ehat x ≠ 0 := h0.ne'
  unfold aipwBias
  field_simp
  ring

/-- **Double robustness I**: correct propensity (`ê = e`), ANY outcome models. -/
theorem aipw_unbiased_of_propensity (hX : Measurable X) (hW : AEStronglyMeasurable W μ)
    (hbin : ∀ ω, W ω = 0 ∨ W ω = 1) (hY0 : Integrable Y0 μ) (hY1 : Integrable Y1 μ)
    {e : Fin K → ℝ} (hU : StrataUnconfounded μ X W Y0 Y1 e)
    (he : ∀ x, 0 < e x ∧ e x < 1) (m0 m1 : Fin K → ℝ) :
    ∫ ω, aipw (m0 (X ω)) (m1 (X ω)) (e (X ω)) (W ω) (yObs W Y0 Y1 ω) ∂μ =
      ∫ ω, (Y1 ω - Y0 ω) ∂μ := by
  have h := aipw_bias hX hW hbin hY0 hY1 hU m0 m1 e he
  have hz : ∀ x, aipwBias (e x) (e x) (condMean μ X Y0 x) (condMean μ X Y1 x) (m0 x) (m1 x)
      = 0 := by
    intro x
    obtain ⟨h0, h1⟩ := he x
    have : 1 - e x ≠ 0 := by linarith
    unfold aipwBias; rw [div_self h0.ne', div_self this]; ring
  simp only [hz, mul_zero, sum_const_zero] at h
  linarith

/-- **Double robustness II**: correct outcome models (`m_t = μ_t`), ANY propensity model. -/
theorem aipw_unbiased_of_outcome (hX : Measurable X) (hW : AEStronglyMeasurable W μ)
    (hbin : ∀ ω, W ω = 0 ∨ W ω = 1) (hY0 : Integrable Y0 μ) (hY1 : Integrable Y1 μ)
    {e : Fin K → ℝ} (hU : StrataUnconfounded μ X W Y0 Y1 e)
    (ehat : Fin K → ℝ) (heh : ∀ x, 0 < ehat x ∧ ehat x < 1) :
    ∫ ω, aipw (condMean μ X Y0 (X ω)) (condMean μ X Y1 (X ω)) (ehat (X ω)) (W ω)
        (yObs W Y0 Y1 ω) ∂μ = ∫ ω, (Y1 ω - Y0 ω) ∂μ := by
  have h := aipw_bias hX hW hbin hY0 hY1 hU (condMean μ X Y0) (condMean μ X Y1) ehat heh
  simp only [aipwBias, sub_self, mul_zero, sum_const_zero] at h
  linarith

/-- **IPW (Horvitz–Thompson) unbiasedness**: `E[W Y/e(X) - (1-W) Y/(1-e(X))] = E[Y1 - Y0]`. -/
theorem ipw_unbiased (hX : Measurable X) (hW : AEStronglyMeasurable W μ)
    (hbin : ∀ ω, W ω = 0 ∨ W ω = 1) (hY0 : Integrable Y0 μ) (hY1 : Integrable Y1 μ)
    {e : Fin K → ℝ} (hU : StrataUnconfounded μ X W Y0 Y1 e)
    (he : ∀ x, 0 < e x ∧ e x < 1) :
    ∫ ω, (W ω * yObs W Y0 Y1 ω / e (X ω) - (1 - W ω) * yObs W Y0 Y1 ω / (1 - e (X ω))) ∂μ =
      ∫ ω, (Y1 ω - Y0 ω) ∂μ := by
  have h := aipw_unbiased_of_propensity hX hW hbin hY0 hY1 hU he 0 0
  simpa [aipw] using h

end Strata

/-! ### Bridge: conditional independence within strata implies `StrataUnconfounded` -/

section Bridge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {K : ℕ}

theorem setIntegral_eq_cond {s : Set Ω} (f : Ω → ℝ) :
    ∫ ω in s, f ω ∂μ = μ.real s * ∫ ω, f ω ∂(μ[|s]) := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.toReal_inv, measureReal_def]
  by_cases h : (μ s).toReal = 0
  · have : μ s = 0 := by
      rcases ENNReal.toReal_eq_zero_iff _ |>.1 h with h | h
      · exact h
      · exact absurd h (measure_ne_top μ s)
    rw [Measure.restrict_eq_zero.2 this, integral_zero_measure, h]; simp
  · rw [mul_inv_cancel₀ h, one_mul]

/-- If, within each stratum, `W` is independent of each potential outcome and
`P(W = 1 | X = x) = e x` (as `E[W | X = x] = e x`), then mean-unconfoundedness holds. -/
theorem strataUnconfounded_of_condIndep {X : Ω → Fin K} {W Y0 Y1 : Ω → ℝ} {e : Fin K → ℝ}
    (hWm : AEStronglyMeasurable W μ) (hY0m : AEStronglyMeasurable Y0 μ)
    (hY1m : AEStronglyMeasurable Y1 μ)
    (hi1 : ∀ x, IndepFun W Y1 (μ[|stratum X x]))
    (hi0 : ∀ x, IndepFun W Y0 (μ[|stratum X x]))
    (hp : ∀ x, μ (stratum X x) ≠ 0 → ∫ ω, W ω ∂(μ[|stratum X x]) = e x) :
    StrataUnconfounded μ X W Y0 Y1 e := by
  have hac : ∀ x, μ[|stratum X x] ≪ μ := fun x => cond_absolutelyContinuous
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · by_cases h : μ (stratum X x) = 0
    · rw [Measure.restrict_eq_zero.2 h, integral_zero_measure, measureReal_def, h]; simp
    · rw [setIntegral_eq_cond, hp x h]; ring
  · by_cases h : μ (stratum X x) = 0
    · rw [Measure.restrict_eq_zero.2 h]; simp
    · rw [setIntegral_eq_cond, setIntegral_eq_cond (f := Y1),
        (hi1 x).integral_fun_mul_eq_mul_integral (hWm.mono_ac (hac x)) (hY1m.mono_ac (hac x)),
        hp x h]
      ring
  · by_cases h : μ (stratum X x) = 0
    · rw [Measure.restrict_eq_zero.2 h]; simp
    · rw [setIntegral_eq_cond, setIntegral_eq_cond (f := Y0),
        (hi0 x).integral_fun_mul_eq_mul_integral (hWm.mono_ac (hac x)) (hY0m.mono_ac (hac x)),
        hp x h]
      ring

end Bridge

/-! ### Both models wrong: AIPW is biased -/

/-- With `e = 1/2`, `ê = 1/4` (wrong) and `m1 = μ1 - 1` (wrong), the stratum bias is `1 ≠ 0`. -/
theorem aipw_bias_both_wrong_example : aipwBias (1 / 2) (1 / 4) 0 1 0 0 = 1 := by
  unfold aipwBias; norm_num

/-- ... while fixing either model kills the bias. -/
theorem aipw_bias_one_right_example :
    aipwBias (1 / 2) (1 / 2) 0 1 0 0 = 0 ∧ aipwBias (1 / 2) (1 / 4) 0 1 0 1 = 0 := by
  unfold aipwBias; norm_num

end StatKit.CausalInference
