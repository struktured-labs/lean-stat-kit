import Mathlib

/-!
# StatKit.ContingencyTables: Pearson chi-squared, Cramer's V, G-test, 2 x 2 tables, Simpson

Exact, finite algebra of `r × c` contingency tables of real counts `O : Fin r → Fin c → ℝ`:

* row / column marginals, the grand total, expected cell counts under independence
  `expCell O i j = rowSum O i * colSum O j / total O`, exact marginal preservation and zero
  residual sums along every row and column;
* Pearson's statistic `pearsonChiSq`: non-negativity, the expansion `∑ O² / E - N`, zero iff
  exact independence, transpose / permutation invariance, linear scaling and the sharp upper
  bound `pearsonChiSq O ≤ N * (min r c - 1)`;
* Cramer's `V²`: `0 ≤ V² ≤ 1`, scale / transpose / permutation invariance, zero iff independence;
* the likelihood-ratio statistic `gTestStat` (`G²`): non-negativity via Gibbs' inequality
  `x log (x / y) ≥ x - y`, zero iff independence, linear scaling, transpose / permutation
  invariance;
* exact `2 × 2` tables: the closed form `χ² = N (ad - bc)² / ((a+b)(c+d)(a+c)(b+d))`, odds ratio,
  relative risk, risk difference, their common null `ad = bc`, Cornfield's case-control scaling
  invariance of the odds ratio and the exact ordering `1 ≤ RR ≤ OR` (or `OR ≤ RR ≤ 1`);
* Simpson's paradox: the kidney-stone example, existence, and immunity under balanced
  (randomized) stratum allocation;
* concrete numerical examples.
-/

namespace StatKit.ContingencyTables

open Finset

noncomputable section

section General

variable {r c : ℕ}

/-- Row marginal `∑ j, O i j`. -/
def rowSum (O : Fin r → Fin c → ℝ) (i : Fin r) : ℝ := ∑ j, O i j

/-- Column marginal `∑ i, O i j`. -/
def colSum (O : Fin r → Fin c → ℝ) (j : Fin c) : ℝ := ∑ i, O i j

/-- Grand total `∑ i, ∑ j, O i j`. -/
def total (O : Fin r → Fin c → ℝ) : ℝ := ∑ i, ∑ j, O i j

/-- Expected count under independence `rowSum O i * colSum O j / total O`. -/
def expCell (O : Fin r → Fin c → ℝ) (i : Fin r) (j : Fin c) : ℝ :=
  rowSum O i * colSum O j / total O

/-- Pearson's chi-squared statistic. -/
def pearsonChiSq (O : Fin r → Fin c → ℝ) : ℝ :=
  ∑ i, ∑ j, (O i j - expCell O i j) ^ 2 / expCell O i j

/-- Cramer's `V²`. -/
def cramersVSq (O : Fin r → Fin c → ℝ) : ℝ :=
  pearsonChiSq O / (total O * ((min r c : ℝ) - 1))

/-- One cell of the likelihood-ratio statistic (with `0 log 0 = 0`). -/
def gTerm (x y : ℝ) : ℝ := if 0 < x then x * Real.log (x / y) else 0

/-- The likelihood-ratio (`G²`) statistic. -/
def gTestStat (O : Fin r → Fin c → ℝ) : ℝ :=
  2 * ∑ i, ∑ j, if 0 < O i j then O i j * Real.log (O i j / expCell O i j) else 0

variable (O : Fin r → Fin c → ℝ)

theorem total_eq_sum_rowSum : total O = ∑ i, rowSum O i := rfl

theorem total_eq_sum_colSum : total O = ∑ j, colSum O j := by
  unfold total colSum; exact Finset.sum_comm

theorem gTestStat_eq_sum_gTerm :
    gTestStat O = 2 * ∑ i, ∑ j, gTerm (O i j) (expCell O i j) := rfl

/-- Sum over both indices permuted. -/
theorem sum_perm2 (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin c)) (g : Fin r → Fin c → ℝ) :
    ∑ i, ∑ j, g (σ i) (τ j) = ∑ i, ∑ j, g i j :=
  (Finset.sum_congr rfl fun i _ => Equiv.sum_comp τ (g (σ i))).trans
    (Equiv.sum_comp σ (fun i => ∑ j, g i j))

variable {O}

theorem rowSum_nonneg (hO : ∀ i j, 0 ≤ O i j) (i : Fin r) : 0 ≤ rowSum O i :=
  Finset.sum_nonneg fun j _ => hO i j

theorem colSum_nonneg (hO : ∀ i j, 0 ≤ O i j) (j : Fin c) : 0 ≤ colSum O j :=
  Finset.sum_nonneg fun i _ => hO i j

theorem total_nonneg (hO : ∀ i j, 0 ≤ O i j) : 0 ≤ total O :=
  Finset.sum_nonneg fun i _ => rowSum_nonneg hO i

theorem le_rowSum (hO : ∀ i j, 0 ≤ O i j) (i : Fin r) (j : Fin c) : O i j ≤ rowSum O i :=
  Finset.single_le_sum (f := fun j => O i j) (fun j _ => hO i j) (Finset.mem_univ j)

theorem le_colSum (hO : ∀ i j, 0 ≤ O i j) (i : Fin r) (j : Fin c) : O i j ≤ colSum O j :=
  Finset.single_le_sum (f := fun i => O i j) (fun i _ => hO i j) (Finset.mem_univ i)

theorem total_pos_of_row (hr : ∀ i, 0 < rowSum O i) (i : Fin r) : 0 < total O :=
  Finset.sum_pos (fun i _ => hr i) ⟨i, Finset.mem_univ i⟩

theorem total_pos_of_col (hc : ∀ j, 0 < colSum O j) (j : Fin c) : 0 < total O := by
  rw [total_eq_sum_colSum]; exact Finset.sum_pos (fun j _ => hc j) ⟨j, Finset.mem_univ j⟩

theorem expCell_pos (hr : ∀ i, 0 < rowSum O i) (hc : ∀ j, 0 < colSum O j) (i : Fin r)
    (j : Fin c) : 0 < expCell O i j :=
  div_pos (mul_pos (hr i) (hc j)) (total_pos_of_row hr i)

theorem expCell_nonneg (hO : ∀ i j, 0 ≤ O i j) (i : Fin r) (j : Fin c) : 0 ≤ expCell O i j :=
  div_nonneg (mul_nonneg (rowSum_nonneg hO i) (colSum_nonneg hO j)) (total_nonneg hO)

/-! ## Marginal preservation -/

theorem sum_expCell_row (ht : total O ≠ 0) (i : Fin r) : ∑ j, expCell O i j = rowSum O i := by
  unfold expCell
  rw [← Finset.sum_div, ← Finset.mul_sum, ← total_eq_sum_colSum O]
  field_simp

theorem sum_expCell_col (ht : total O ≠ 0) (j : Fin c) : ∑ i, expCell O i j = colSum O j := by
  unfold expCell
  rw [← Finset.sum_div, ← Finset.sum_mul, ← total_eq_sum_rowSum O]
  field_simp

theorem sum_expCell_total (ht : total O ≠ 0) : ∑ i, ∑ j, expCell O i j = total O := by
  rw [total_eq_sum_rowSum O]
  exact Finset.sum_congr rfl fun i _ => sum_expCell_row ht i

theorem sum_expCell_total_of_row (hr : ∀ i, 0 < rowSum O i) :
    ∑ i, ∑ j, expCell O i j = total O := by
  rw [total_eq_sum_rowSum O]
  exact Finset.sum_congr rfl fun i _ => sum_expCell_row (total_pos_of_row hr i).ne' i

theorem sum_resid_row (ht : total O ≠ 0) (i : Fin r) : ∑ j, (O i j - expCell O i j) = 0 := by
  rw [Finset.sum_sub_distrib, sum_expCell_row ht]; exact sub_self _

theorem sum_resid_col (ht : total O ≠ 0) (j : Fin c) : ∑ i, (O i j - expCell O i j) = 0 := by
  rw [Finset.sum_sub_distrib, sum_expCell_col ht]; exact sub_self _

theorem sum_resid_total_of_row (hr : ∀ i, 0 < rowSum O i) :
    ∑ i, ∑ j, (O i j - expCell O i j) = 0 :=
  Finset.sum_eq_zero fun i _ => sum_resid_row (total_pos_of_row hr i).ne' i

/-! ## Pearson's chi-squared -/

theorem pearsonChiSq_nonneg (hr : ∀ i, 0 < rowSum O i) (hc : ∀ j, 0 < colSum O j) :
    0 ≤ pearsonChiSq O :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (expCell_pos hr hc i j).le

theorem pearsonChiSq_eq_sum_sq_div_sub (hr : ∀ i, 0 < rowSum O i) (hc : ∀ j, 0 < colSum O j) :
    pearsonChiSq O = (∑ i, ∑ j, O i j ^ 2 / expCell O i j) - total O := by
  have key : ∀ i j, (O i j - expCell O i j) ^ 2 / expCell O i j
      = O i j ^ 2 / expCell O i j - 2 * O i j + expCell O i j := by
    intro i j
    have := (expCell_pos hr hc i j).ne'
    field_simp
    ring
  have hE := sum_expCell_total_of_row hr
  unfold pearsonChiSq
  simp_rw [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hE]; unfold total; ring

theorem pearsonChiSq_eq_zero_iff (hr : ∀ i, 0 < rowSum O i) (hc : ∀ j, 0 < colSum O j) :
    pearsonChiSq O = 0 ↔ ∀ i j, O i j = expCell O i j := by
  unfold pearsonChiSq
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (expCell_pos hr hc i j).le]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      div_nonneg (sq_nonneg _) (expCell_pos hr hc i j).le] at hi
    intro j
    have hj := hi j (Finset.mem_univ j)
    rw [div_eq_zero_iff, or_iff_left (expCell_pos hr hc i j).ne', pow_eq_zero_iff two_ne_zero,
      sub_eq_zero] at hj
    exact hj
  · exact Finset.sum_eq_zero fun j _ => by rw [h i j, sub_self]; simp

theorem rowSum_transpose (j : Fin c) : rowSum (fun j i => O i j) j = colSum O j := rfl

theorem colSum_transpose (i : Fin r) : colSum (fun j i => O i j) i = rowSum O i := rfl

theorem total_transpose : total (fun j i => O i j) = total O := by
  unfold total; exact Finset.sum_comm

theorem expCell_transpose (i : Fin r) (j : Fin c) :
    expCell (fun j i => O i j) j i = expCell O i j := by
  unfold expCell; rw [total_transpose]; exact congrArg (· / total O) (mul_comm _ _)

theorem pearsonChiSq_transpose : pearsonChiSq (fun j i => O i j) = pearsonChiSq O := by
  unfold pearsonChiSq; simp_rw [expCell_transpose]; exact Finset.sum_comm

theorem rowSum_perm (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin c)) (i : Fin r) :
    rowSum (fun i j => O (σ i) (τ j)) i = rowSum O (σ i) :=
  Equiv.sum_comp τ (fun j => O (σ i) j)

theorem colSum_perm (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin c)) (j : Fin c) :
    colSum (fun i j => O (σ i) (τ j)) j = colSum O (τ j) :=
  Equiv.sum_comp σ (fun i => O i (τ j))

theorem total_perm (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin c)) :
    total (fun i j => O (σ i) (τ j)) = total O :=
  sum_perm2 σ τ O

theorem expCell_perm (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin c)) (i : Fin r) (j : Fin c) :
    expCell (fun i j => O (σ i) (τ j)) i j = expCell O (σ i) (τ j) := by
  unfold expCell; rw [rowSum_perm, colSum_perm, total_perm]

theorem pearsonChiSq_perm (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin c)) :
    pearsonChiSq (fun i j => O (σ i) (τ j)) = pearsonChiSq O := by
  unfold pearsonChiSq; simp_rw [expCell_perm]
  exact sum_perm2 σ τ (fun i j => (O i j - expCell O i j) ^ 2 / expCell O i j)

theorem rowSum_smul (s : ℝ) (i : Fin r) : rowSum (fun i j => s * O i j) i = s * rowSum O i := by
  unfold rowSum; rw [Finset.mul_sum]

theorem colSum_smul (s : ℝ) (j : Fin c) : colSum (fun i j => s * O i j) j = s * colSum O j := by
  unfold colSum; rw [Finset.mul_sum]

theorem total_smul (s : ℝ) : total (fun i j => s * O i j) = s * total O := by
  simp only [total, Finset.mul_sum]

theorem expCell_smul {s : ℝ} (hs : s ≠ 0) (i : Fin r) (j : Fin c) :
    expCell (fun i j => s * O i j) i j = s * expCell O i j := by
  unfold expCell; rw [rowSum_smul, colSum_smul, total_smul]
  rw [show s * rowSum O i * (s * colSum O j) = s * (s * (rowSum O i * colSum O j)) by ring,
    mul_div_mul_left _ _ hs, mul_div_assoc]

theorem pearsonChiSq_smul {s : ℝ} (hs : 0 < s) :
    pearsonChiSq (fun i j => s * O i j) = s * pearsonChiSq O := by
  unfold pearsonChiSq; simp_rw [expCell_smul hs.ne']
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (s * O i j - s * expCell O i j) ^ 2 = s * (s * (O i j - expCell O i j) ^ 2) by ring,
    mul_div_mul_left _ _ hs.ne', mul_div_assoc]

/-! ## Sharp upper bound `χ² ≤ N (min r c - 1)` -/

theorem sum_sq_div_expCell_le_col (hO : ∀ i j, 0 ≤ O i j) (hr : ∀ i, 0 < rowSum O i)
    (hc : ∀ j, 0 < colSum O j) : ∑ i, ∑ j, O i j ^ 2 / expCell O i j ≤ total O * c := by
  calc ∑ i, ∑ j, O i j ^ 2 / expCell O i j
      ≤ ∑ i, ∑ j, total O * (O i j / colSum O j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hT := total_pos_of_row hr i
        have hR := hr i
        have hC := hc j
        unfold expCell
        rw [div_div_eq_mul_div, div_le_iff₀ (mul_pos hR hC)]
        rw [show total O * (O i j / colSum O j) * (rowSum O i * colSum O j)
            = total O * O i j * rowSum O i by field_simp]
        nlinarith [mul_nonneg (mul_nonneg hT.le (hO i j)) (sub_nonneg.2 (le_rowSum hO i j))]
    _ = ∑ j, total O * (colSum O j / colSum O j) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_div]; rfl
    _ = total O * c := by
        rw [Finset.sum_congr rfl fun j _ =>
          (by rw [div_self (hc j).ne', mul_one] : total O * (colSum O j / colSum O j) = total O)]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem sum_sq_div_expCell_le_row (hO : ∀ i j, 0 ≤ O i j) (hr : ∀ i, 0 < rowSum O i)
    (hc : ∀ j, 0 < colSum O j) : ∑ i, ∑ j, O i j ^ 2 / expCell O i j ≤ total O * r := by
  calc ∑ i, ∑ j, O i j ^ 2 / expCell O i j
      ≤ ∑ i, ∑ j, total O * (O i j / rowSum O i) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hT := total_pos_of_row hr i
        have hR := hr i
        have hC := hc j
        unfold expCell
        rw [div_div_eq_mul_div, div_le_iff₀ (mul_pos hR hC)]
        rw [show total O * (O i j / rowSum O i) * (rowSum O i * colSum O j)
            = total O * O i j * colSum O j by field_simp]
        nlinarith [mul_nonneg (mul_nonneg hT.le (hO i j)) (sub_nonneg.2 (le_colSum hO i j))]
    _ = ∑ i, total O * (rowSum O i / rowSum O i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_div]; rfl
    _ = total O * r := by
        rw [Finset.sum_congr rfl fun i _ =>
          (by rw [div_self (hr i).ne', mul_one] : total O * (rowSum O i / rowSum O i) = total O)]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem pearsonChiSq_le_total_mul_col (hO : ∀ i j, 0 ≤ O i j) (hr : ∀ i, 0 < rowSum O i)
    (hc : ∀ j, 0 < colSum O j) : pearsonChiSq O ≤ total O * ((c : ℝ) - 1) := by
  rw [pearsonChiSq_eq_sum_sq_div_sub hr hc, mul_sub, mul_one]
  linarith [sum_sq_div_expCell_le_col hO hr hc]

theorem pearsonChiSq_le_total_mul_row (hO : ∀ i j, 0 ≤ O i j) (hr : ∀ i, 0 < rowSum O i)
    (hc : ∀ j, 0 < colSum O j) : pearsonChiSq O ≤ total O * ((r : ℝ) - 1) := by
  rw [pearsonChiSq_eq_sum_sq_div_sub hr hc, mul_sub, mul_one]
  linarith [sum_sq_div_expCell_le_row hO hr hc]

theorem pearsonChiSq_le_total_mul_min (hO : ∀ i j, 0 ≤ O i j) (hr : ∀ i, 0 < rowSum O i)
    (hc : ∀ j, 0 < colSum O j) : pearsonChiSq O ≤ total O * ((min r c : ℝ) - 1) := by
  rcases le_total (r : ℝ) (c : ℝ) with h | h
  · rw [min_eq_left h]; exact pearsonChiSq_le_total_mul_row hO hr hc
  · rw [min_eq_right h]; exact pearsonChiSq_le_total_mul_col hO hr hc

/-! ## Cramer's `V²` -/

theorem cramers_denom_pos (hr : ∀ i, 0 < rowSum O i) (h2r : 2 ≤ r) (h2c : 2 ≤ c) :
    0 < total O * ((min r c : ℝ) - 1) := by
  have h1 : (2 : ℝ) ≤ r := by exact_mod_cast h2r
  have h2 : (2 : ℝ) ≤ c := by exact_mod_cast h2c
  have hm := le_min h1 h2
  exact mul_pos (total_pos_of_row hr ⟨0, by omega⟩) (by linarith)

theorem cramersVSq_nonneg (hr : ∀ i, 0 < rowSum O i) (hc : ∀ j, 0 < colSum O j) (h2r : 2 ≤ r)
    (h2c : 2 ≤ c) : 0 ≤ cramersVSq O :=
  div_nonneg (pearsonChiSq_nonneg hr hc) (cramers_denom_pos hr h2r h2c).le

theorem cramersVSq_le_one (hO : ∀ i j, 0 ≤ O i j) (hr : ∀ i, 0 < rowSum O i)
    (hc : ∀ j, 0 < colSum O j) (h2r : 2 ≤ r) (h2c : 2 ≤ c) : cramersVSq O ≤ 1 :=
  div_le_one_of_le₀ (pearsonChiSq_le_total_mul_min hO hr hc) (cramers_denom_pos hr h2r h2c).le

theorem cramersVSq_eq_zero_iff (hr : ∀ i, 0 < rowSum O i) (hc : ∀ j, 0 < colSum O j)
    (h2r : 2 ≤ r) (h2c : 2 ≤ c) : cramersVSq O = 0 ↔ ∀ i j, O i j = expCell O i j := by
  rw [cramersVSq, div_eq_zero_iff, or_iff_left (cramers_denom_pos hr h2r h2c).ne',
    pearsonChiSq_eq_zero_iff hr hc]

theorem pearsonChiSq_eq_mul_cramersVSq (hr : ∀ i, 0 < rowSum O i) (h2r : 2 ≤ r) (h2c : 2 ≤ c) :
    pearsonChiSq O = total O * ((min r c : ℝ) - 1) * cramersVSq O := by
  have := (cramers_denom_pos hr h2r h2c).ne'
  rw [cramersVSq, mul_div_assoc', eq_div_iff this]; ring

theorem cramersVSq_smul {s : ℝ} (hs : 0 < s) :
    cramersVSq (fun i j => s * O i j) = cramersVSq O := by
  rw [cramersVSq, cramersVSq, pearsonChiSq_smul hs, total_smul, mul_assoc,
    mul_div_mul_left _ _ hs.ne']

theorem cramersVSq_transpose : cramersVSq (fun j i => O i j) = cramersVSq O := by
  unfold cramersVSq; rw [pearsonChiSq_transpose, total_transpose, min_comm]

theorem cramersVSq_perm (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin c)) :
    cramersVSq (fun i j => O (σ i) (τ j)) = cramersVSq O := by
  unfold cramersVSq; rw [pearsonChiSq_perm, total_perm]

/-! ## Likelihood-ratio `G²` -/

/-- Gibbs' inequality, one cell: `x - y ≤ x log (x / y)`. -/
theorem gTerm_ge_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ gTerm x y := by
  unfold gTerm
  split_ifs with h
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos h hy)
    rw [inv_div] at h1
    have h2 : x * (1 - y / x) ≤ x * Real.log (x / y) := mul_le_mul_of_nonneg_left h1 h.le
    have e : x * (1 - y / x) = x - y := by field_simp
    linarith
  · have : x = 0 := le_antisymm (not_lt.1 h) hx
    linarith

/-- Strict Gibbs' inequality away from the diagonal. -/
theorem gTerm_gt_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) : x - y < gTerm x y := by
  unfold gTerm
  split_ifs with h
  · have hyx : 0 < y / x := div_pos hy h
    have hne1 : y / x ≠ 1 := by
      intro e; rw [div_eq_one_iff_eq h.ne'] at e; exact hne e.symm
    have h1 := Real.log_lt_sub_one_of_pos hyx hne1
    have hl : Real.log (x / y) = - Real.log (y / x) := by rw [← Real.log_inv, inv_div]
    have h2 := mul_lt_mul_of_pos_left h1 h
    have e : x * (y / x - 1) = y - x := by field_simp
    rw [e] at h2
    rw [hl, mul_neg]
    linarith
  · have : x = 0 := le_antisymm (not_lt.1 h) hx
    linarith

theorem gTerm_self (x : ℝ) : gTerm x x = 0 := by
  unfold gTerm
  split_ifs with h
  · rw [div_self h.ne', Real.log_one, mul_zero]
  · rfl

theorem gTerm_eq_sub_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : gTerm x y = x - y ↔ x = y := by
  refine ⟨fun h => by_contra fun hne => (gTerm_gt_sub hx hy hne).ne' h, ?_⟩
  rintro rfl; rw [gTerm_self, sub_self]

theorem gTerm_smul {s x y : ℝ} (hs : 0 < s) : gTerm (s * x) (s * y) = s * gTerm x y := by
  unfold gTerm
  rw [mul_div_mul_left _ _ hs.ne']
  by_cases h : 0 < x
  · simp only [mul_pos hs h, h, ↓reduceIte, mul_assoc]
  · have : s * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le (not_lt.1 h)
    simp only [not_lt.2 this, h, ↓reduceIte, mul_zero]

theorem gTestStat_nonneg (hO : ∀ i j, 0 ≤ O i j) (hr : ∀ i, 0 < rowSum O i)
    (hc : ∀ j, 0 < colSum O j) : 0 ≤ gTestStat O := by
  rw [gTestStat_eq_sum_gTerm]
  have h1 : ∑ i, ∑ j, (O i j - expCell O i j) ≤ ∑ i, ∑ j, gTerm (O i j) (expCell O i j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      gTerm_ge_sub (hO i j) (expCell_pos hr hc i j)
  rw [sum_resid_total_of_row hr] at h1
  linarith

theorem gTestStat_eq_zero_iff (hO : ∀ i j, 0 ≤ O i j) (hr : ∀ i, 0 < rowSum O i)
    (hc : ∀ j, 0 < colSum O j) : gTestStat O = 0 ↔ ∀ i j, O i j = expCell O i j := by
  have hsplit : ∑ i, ∑ j, gTerm (O i j) (expCell O i j)
      = ∑ i, ∑ j, (gTerm (O i j) (expCell O i j) - (O i j - expCell O i j))
        + ∑ i, ∑ j, (O i j - expCell O i j) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hnn : ∀ i j, 0 ≤ gTerm (O i j) (expCell O i j) - (O i j - expCell O i j) :=
    fun i j => sub_nonneg.2 (gTerm_ge_sub (hO i j) (expCell_pos hr hc i j))
  rw [gTestStat_eq_sum_gTerm, hsplit, sum_resid_total_of_row hr, add_zero, mul_eq_zero,
    or_iff_right two_ne_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j] at hi
    intro j
    exact (gTerm_eq_sub_iff (hO i j) (expCell_pos hr hc i j)).1
      (sub_eq_zero.1 (hi j (Finset.mem_univ j)))
  · exact Finset.sum_eq_zero fun j _ => by rw [h i j, gTerm_self, sub_self, sub_self]

theorem gTestStat_smul {s : ℝ} (hs : 0 < s) :
    gTestStat (fun i j => s * O i j) = s * gTestStat O := by
  rw [gTestStat_eq_sum_gTerm, gTestStat_eq_sum_gTerm]
  simp_rw [expCell_smul hs.ne', gTerm_smul hs, ← Finset.mul_sum]
  ring

theorem gTestStat_transpose : gTestStat (fun j i => O i j) = gTestStat O := by
  rw [gTestStat_eq_sum_gTerm, gTestStat_eq_sum_gTerm]
  simp_rw [expCell_transpose]
  rw [Finset.sum_comm]

theorem gTestStat_perm (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin c)) :
    gTestStat (fun i j => O (σ i) (τ j)) = gTestStat O := by
  rw [gTestStat_eq_sum_gTerm, gTestStat_eq_sum_gTerm]
  simp_rw [expCell_perm]
  rw [sum_perm2 σ τ (fun i j => gTerm (O i j) (expCell O i j))]

/-! ## Rank-one (independent) tables -/

theorem expCell_rank_one (u : Fin r → ℝ) (v : Fin c → ℝ) (hu : ∑ i, u i ≠ 0)
    (hv : ∑ j, v j ≠ 0) (i : Fin r) (j : Fin c) :
    expCell (fun i j => u i * v j) i j = u i * v j := by
  unfold expCell rowSum colSum total
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [div_eq_iff (mul_ne_zero hu hv)]
  ring

theorem pearsonChiSq_rank_one (u : Fin r → ℝ) (v : Fin c → ℝ) (hu : ∑ i, u i ≠ 0)
    (hv : ∑ j, v j ≠ 0) : pearsonChiSq (fun i j => u i * v j) = 0 := by
  unfold pearsonChiSq
  simp_rw [expCell_rank_one u v hu hv, sub_self]
  simp

theorem gTestStat_rank_one (u : Fin r → ℝ) (v : Fin c → ℝ) (hu : ∑ i, u i ≠ 0)
    (hv : ∑ j, v j ≠ 0) : gTestStat (fun i j => u i * v j) = 0 := by
  rw [gTestStat_eq_sum_gTerm]
  simp_rw [expCell_rank_one u v hu hv, gTerm_self]
  simp

end General

/-! ## Exact `2 × 2` tables -/

section TwoByTwo

variable (a b c d : ℝ)

/-- The `2 × 2` table `![![a, b], ![c, d]]`. -/
def table2x2 : Fin 2 → Fin 2 → ℝ := ![![a, b], ![c, d]]

/-- Odds ratio `(a d) / (b c)`. -/
def oddsRatio : ℝ := (a * d) / (b * c)

/-- Relative risk `(a / (a + b)) / (c / (c + d))`. -/
def relRisk : ℝ := (a / (a + b)) / (c / (c + d))

/-- Risk difference `a / (a + b) - c / (c + d)`. -/
def riskDiff : ℝ := a / (a + b) - c / (c + d)

theorem table2x2_zero_zero : table2x2 a b c d 0 0 = a := rfl
theorem table2x2_zero_one : table2x2 a b c d 0 1 = b := rfl
theorem table2x2_one_zero : table2x2 a b c d 1 0 = c := rfl
theorem table2x2_one_one : table2x2 a b c d 1 1 = d := rfl

theorem rowSum_table2x2_zero : rowSum (table2x2 a b c d) 0 = a + b := by
  simp only [rowSum, Fin.sum_univ_two, table2x2_zero_zero, table2x2_zero_one]

theorem rowSum_table2x2_one : rowSum (table2x2 a b c d) 1 = c + d := by
  simp only [rowSum, Fin.sum_univ_two, table2x2_one_zero, table2x2_one_one]

theorem colSum_table2x2_zero : colSum (table2x2 a b c d) 0 = a + c := by
  simp only [colSum, Fin.sum_univ_two, table2x2_zero_zero, table2x2_one_zero]

theorem colSum_table2x2_one : colSum (table2x2 a b c d) 1 = b + d := by
  simp only [colSum, Fin.sum_univ_two, table2x2_zero_one, table2x2_one_one]

theorem total_table2x2 : total (table2x2 a b c d) = a + b + c + d := by
  rw [total_eq_sum_rowSum, Fin.sum_univ_two, rowSum_table2x2_zero, rowSum_table2x2_one]; ring

theorem table2x2_transpose : (fun j i => table2x2 a b c d i j) = table2x2 a c b d := by
  funext j i; fin_cases i <;> fin_cases j <;> rfl

variable {a b c d}

/-- Exact closed form of Pearson's `χ²` on a `2 × 2` table. -/
theorem pearsonChiSq_table2x2 (h1 : 0 < a + b) (h2 : 0 < c + d) (h3 : 0 < a + c)
    (h4 : 0 < b + d) :
    pearsonChiSq (table2x2 a b c d)
      = (a + b + c + d) * (a * d - b * c) ^ 2 / ((a + b) * (c + d) * (a + c) * (b + d)) := by
  have hN : 0 < a + b + c + d := by linarith
  have e1 := h1.ne'
  have e2 := h2.ne'
  have e3 := h3.ne'
  have e4 := h4.ne'
  have eN := hN.ne'
  simp only [pearsonChiSq, expCell, Fin.sum_univ_two, rowSum_table2x2_zero, rowSum_table2x2_one,
    colSum_table2x2_zero, colSum_table2x2_one, total_table2x2, table2x2_zero_zero,
    table2x2_zero_one, table2x2_one_zero, table2x2_one_one]
  field_simp
  ring

theorem pearsonChiSq_table2x2_eq_zero_iff (h1 : 0 < a + b) (h2 : 0 < c + d) (h3 : 0 < a + c)
    (h4 : 0 < b + d) : pearsonChiSq (table2x2 a b c d) = 0 ↔ a * d = b * c := by
  have hN : 0 < a + b + c + d := by linarith
  have hD : 0 < (a + b) * (c + d) * (a + c) * (b + d) :=
    mul_pos (mul_pos (mul_pos h1 h2) h3) h4
  rw [pearsonChiSq_table2x2 h1 h2 h3 h4, div_eq_zero_iff, or_iff_left hD.ne', mul_eq_zero,
    or_iff_right hN.ne', pow_eq_zero_iff two_ne_zero, sub_eq_zero]

/-- Cramer's `V²` on a `2 × 2` table is the squared phi coefficient. -/
theorem cramersVSq_table2x2 (h1 : 0 < a + b) (h2 : 0 < c + d) (h3 : 0 < a + c)
    (h4 : 0 < b + d) :
    cramersVSq (table2x2 a b c d)
      = (a * d - b * c) ^ 2 / ((a + b) * (c + d) * (a + c) * (b + d)) := by
  have hN : 0 < a + b + c + d := by linarith
  have hD : 0 < (a + b) * (c + d) * (a + c) * (b + d) :=
    mul_pos (mul_pos (mul_pos h1 h2) h3) h4
  have hm : ((min (2 : ℕ) (2 : ℕ) : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [cramersVSq, pearsonChiSq_table2x2 h1 h2 h3 h4, total_table2x2, ← Nat.cast_min, hm,
    mul_one, mul_div_assoc, mul_div_cancel_left₀ _ hN.ne']

theorem oddsRatio_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < oddsRatio a b c d :=
  div_pos (mul_pos ha hd) (mul_pos hb hc)

theorem relRisk_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < relRisk a b c d :=
  div_pos (div_pos ha (by linarith)) (div_pos hc (by linarith))

theorem relRisk_eq : relRisk a b c d = a * (c + d) / ((a + b) * c) := div_div_div_eq _ _ _ _

theorem riskDiff_eq (hab : a + b ≠ 0) (hcd : c + d ≠ 0) :
    riskDiff a b c d = (a * d - b * c) / ((a + b) * (c + d)) := by
  rw [riskDiff, div_sub_div _ _ hab hcd]; congr 1; ring

theorem oddsRatio_eq_one_iff (hb : 0 < b) (hc : 0 < c) : oddsRatio a b c d = 1 ↔ a * d = b * c :=
  div_eq_one_iff_eq (mul_pos hb hc).ne'

theorem relRisk_eq_one_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    relRisk a b c d = 1 ↔ a * d = b * c := by
  rw [relRisk_eq, div_eq_one_iff_eq (mul_pos (by linarith) hc).ne']
  constructor <;> intro h <;> linear_combination h

theorem riskDiff_eq_zero_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    riskDiff a b c d = 0 ↔ a * d = b * c := by
  have hab : 0 < a + b := by linarith
  have hcd : 0 < c + d := by linarith
  rw [riskDiff_eq hab.ne' hcd.ne', div_eq_zero_iff, or_iff_left (mul_pos hab hcd).ne',
    sub_eq_zero]

theorem oddsRatio_eq_one_iff_relRisk_eq_one (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    oddsRatio a b c d = 1 ↔ relRisk a b c d = 1 := by
  rw [oddsRatio_eq_one_iff hb hc, relRisk_eq_one_iff ha hb hc hd]

theorem relRisk_eq_one_iff_riskDiff_eq_zero (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : relRisk a b c d = 1 ↔ riskDiff a b c d = 0 := by
  rw [relRisk_eq_one_iff ha hb hc hd, riskDiff_eq_zero_iff ha hb hc hd]

/-- The common null of the three effect measures: `OR = 1 ↔ RR = 1 ↔ RD = 0 ↔ ad = bc`. -/
theorem null_equivalence (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (oddsRatio a b c d = 1 ↔ relRisk a b c d = 1) ∧ (relRisk a b c d = 1 ↔ riskDiff a b c d = 0)
      ∧ (riskDiff a b c d = 0 ↔ a * d = b * c) :=
  ⟨oddsRatio_eq_one_iff_relRisk_eq_one ha hb hc hd,
    relRisk_eq_one_iff_riskDiff_eq_zero ha hb hc hd, riskDiff_eq_zero_iff ha hb hc hd⟩

/-- Cornfield: the odds ratio is invariant under separate row and column rescaling
(case-control sampling). -/
theorem oddsRatio_scale_rows_cols {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (ht₁ : 0 < t₁)
    (ht₂ : 0 < t₂) :
    oddsRatio (s₁ * t₁ * a) (s₁ * t₂ * b) (s₂ * t₁ * c) (s₂ * t₂ * d) = oddsRatio a b c d := by
  have hk : s₁ * s₂ * t₁ * t₂ ≠ 0 := by positivity
  unfold oddsRatio
  rw [show s₁ * t₁ * a * (s₂ * t₂ * d) = s₁ * s₂ * t₁ * t₂ * (a * d) by ring,
    show s₁ * t₂ * b * (s₂ * t₁ * c) = s₁ * s₂ * t₁ * t₂ * (b * c) by ring,
    mul_div_mul_left _ _ hk]

theorem oddsRatio_transpose : oddsRatio a c b d = oddsRatio a b c d := by
  unfold oddsRatio; rw [mul_comm c b]

theorem oddsRatio_swap_rows : oddsRatio c d a b = (oddsRatio a b c d)⁻¹ := by
  unfold oddsRatio; rw [inv_div, mul_comm c b, mul_comm d a]

theorem one_le_relRisk (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : b * c ≤ a * d) :
    1 ≤ relRisk a b c d := by
  rw [relRisk_eq, one_le_div (mul_pos (by linarith) hc)]; nlinarith

theorem one_lt_relRisk (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : b * c < a * d) :
    1 < relRisk a b c d := by
  rw [relRisk_eq, one_lt_div (mul_pos (by linarith) hc)]; nlinarith

/-- If exposure is harmful (`bc ≤ ad`), the relative risk is at most the odds ratio. -/
theorem relRisk_le_oddsRatio (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b * c ≤ a * d) : relRisk a b c d ≤ oddsRatio a b c d := by
  rw [relRisk_eq, oddsRatio, div_le_div_iff₀ (mul_pos (by linarith) hc) (mul_pos hb hc)]
  nlinarith [mul_nonneg (mul_pos ha hc).le (sub_nonneg.2 h)]

theorem relRisk_lt_oddsRatio (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b * c < a * d) : relRisk a b c d < oddsRatio a b c d := by
  rw [relRisk_eq, oddsRatio, div_lt_div_iff₀ (mul_pos (by linarith) hc) (mul_pos hb hc)]
  nlinarith [mul_pos (mul_pos ha hc) (sub_pos.2 h)]

/-- If exposure is protective (`ad ≤ bc`), the odds ratio is at most the relative risk. -/
theorem oddsRatio_le_relRisk (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * d ≤ b * c) : oddsRatio a b c d ≤ relRisk a b c d := by
  rw [relRisk_eq, oddsRatio, div_le_div_iff₀ (mul_pos hb hc) (mul_pos (by linarith) hc)]
  nlinarith [mul_nonneg (mul_pos ha hc).le (sub_nonneg.2 h)]

theorem relRisk_le_one (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : a * d ≤ b * c) :
    relRisk a b c d ≤ 1 := by
  rw [relRisk_eq, div_le_one (mul_pos (by linarith) hc)]; nlinarith

theorem riskDiff_pos_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < riskDiff a b c d ↔ b * c < a * d := by
  have hab : 0 < a + b := by linarith
  have hcd : 0 < c + d := by linarith
  rw [riskDiff_eq hab.ne' hcd.ne', div_pos_iff_of_pos_right (mul_pos hab hcd), sub_pos]

end TwoByTwo

/-! ## Simpson's paradox -/

section Simpson

theorem kidney_stratum1 : (81 : ℝ) / 87 > 234 / 270 := by norm_num

theorem kidney_stratum2 : (192 : ℝ) / 263 > 55 / 80 := by norm_num

theorem kidney_aggregate_A : ((81 : ℝ) + 192) / (87 + 263) = 273 / 350 := by norm_num

theorem kidney_aggregate_B : ((234 : ℝ) + 55) / (270 + 80) = 289 / 350 := by norm_num

theorem kidney_aggregate_reversal : ((81 : ℝ) + 192) / (87 + 263) < (234 + 55) / (270 + 80) := by
  norm_num

/-- The kidney-stone data: treatment A wins in both strata yet loses in aggregate. -/
theorem simpsons_paradox_kidney :
    (81 : ℝ) / 87 > 234 / 270 ∧ (192 : ℝ) / 263 > 55 / 80 ∧
      ((81 : ℝ) + 192) / (87 + 263) = 273 / 350 ∧ ((234 : ℝ) + 55) / (270 + 80) = 289 / 350 ∧
      (273 : ℝ) / 350 < 289 / 350 := by
  norm_num

/-- The kidney-stone allocation is unbalanced: A puts `87 / 350` of its patients in stratum 1,
B puts `270 / 350`. -/
theorem kidney_unbalanced : (87 : ℝ) / (87 + 263) ≠ 270 / (270 + 80) := by norm_num

theorem exists_simpsons_paradox :
    ∃ sA1 nA1 sA2 nA2 sB1 nB1 sB2 nB2 : ℝ, 0 < nA1 ∧ 0 < nA2 ∧ 0 < nB1 ∧ 0 < nB2 ∧
      sA1 / nA1 > sB1 / nB1 ∧ sA2 / nA2 > sB2 / nB2 ∧
      (sA1 + sA2) / (nA1 + nA2) < (sB1 + sB2) / (nB1 + nB2) :=
  ⟨81, 87, 192, 263, 234, 270, 55, 80, by norm_num⟩

/-- Aggregate rate as the allocation-weighted average of stratum rates. -/
theorem agg_rate_eq_weighted {s1 s2 n1 n2 : ℝ} (hn1 : 0 < n1) (hn2 : 0 < n2) :
    (s1 + s2) / (n1 + n2) = n1 / (n1 + n2) * (s1 / n1) + (1 - n1 / (n1 + n2)) * (s2 / n2) := by
  have h1 := hn1.ne'
  have h2 := hn2.ne'
  have h3 : n1 + n2 ≠ 0 := by linarith
  field_simp
  ring

/-- Randomized-design immunity: with equal stratum allocation weights, uniform stratum-wise
superiority survives aggregation. -/
theorem no_simpsons_paradox_balanced {sA1 nA1 sA2 nA2 sB1 nB1 sB2 nB2 : ℝ} (hA1 : 0 < nA1)
    (hA2 : 0 < nA2) (hB1 : 0 < nB1) (hB2 : 0 < nB2)
    (hw : nA1 / (nA1 + nA2) = nB1 / (nB1 + nB2)) (h1 : sA1 / nA1 > sB1 / nB1)
    (h2 : sA2 / nA2 > sB2 / nB2) : (sA1 + sA2) / (nA1 + nA2) > (sB1 + sB2) / (nB1 + nB2) := by
  rw [agg_rate_eq_weighted hA1 hA2, agg_rate_eq_weighted hB1 hB2, ← hw]
  have hw0 : 0 < nA1 / (nA1 + nA2) := div_pos hA1 (by linarith)
  have hw1 : nA1 / (nA1 + nA2) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  nlinarith [mul_pos hw0 (sub_pos.2 h1), mul_pos (sub_pos.2 hw1) (sub_pos.2 h2)]

/-- Equal group sizes in each stratum are a special balanced design. -/
theorem no_simpsons_paradox_equal_sizes {sA1 sA2 sB1 sB2 n1 n2 : ℝ} (hn1 : 0 < n1)
    (hn2 : 0 < n2) (h1 : sA1 / n1 > sB1 / n1) (h2 : sA2 / n2 > sB2 / n2) :
    (sA1 + sA2) / (n1 + n2) > (sB1 + sB2) / (n1 + n2) :=
  no_simpsons_paradox_balanced hn1 hn2 hn1 hn2 rfl h1 h2

end Simpson

/-! ## Concrete example: `table2x2 30 10 10 30` -/

section Example

theorem ex_rowSum (i : Fin 2) : rowSum (table2x2 30 10 10 30) i = 40 := by
  fin_cases i
  · show rowSum (table2x2 30 10 10 30) 0 = 40
    rw [rowSum_table2x2_zero]; norm_num
  · show rowSum (table2x2 30 10 10 30) 1 = 40
    rw [rowSum_table2x2_one]; norm_num

theorem ex_colSum (j : Fin 2) : colSum (table2x2 30 10 10 30) j = 40 := by
  fin_cases j
  · show colSum (table2x2 30 10 10 30) 0 = 40
    rw [colSum_table2x2_zero]; norm_num
  · show colSum (table2x2 30 10 10 30) 1 = 40
    rw [colSum_table2x2_one]; norm_num

theorem ex_total : total (table2x2 30 10 10 30) = 80 := by
  rw [total_table2x2]; norm_num

theorem ex_expCell (i j : Fin 2) : expCell (table2x2 30 10 10 30) i j = 20 := by
  rw [expCell, ex_rowSum, ex_colSum, ex_total]; norm_num

theorem ex_pearsonChiSq : pearsonChiSq (table2x2 30 10 10 30) = 20 := by
  rw [pearsonChiSq_table2x2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

theorem ex_cramersVSq : cramersVSq (table2x2 30 10 10 30) = 1 / 4 := by
  rw [cramersVSq_table2x2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

theorem ex_oddsRatio : oddsRatio 30 10 10 30 = 9 := by norm_num [oddsRatio]

theorem ex_relRisk : relRisk 30 10 10 30 = 3 := by norm_num [relRisk]

theorem ex_riskDiff : riskDiff 30 10 10 30 = 1 / 2 := by norm_num [riskDiff]

theorem ex_relRisk_between : 1 < relRisk 30 10 10 30 ∧ relRisk 30 10 10 30 < oddsRatio 30 10 10 30 := by
  rw [ex_relRisk, ex_oddsRatio]; norm_num

theorem ex_gTestStat_pos : 0 < gTestStat (table2x2 30 10 10 30) := by
  have hO : ∀ i j, 0 ≤ table2x2 (30 : ℝ) 10 10 30 i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [table2x2]
  have hr : ∀ i, 0 < rowSum (table2x2 (30 : ℝ) 10 10 30) i := fun i => by
    rw [ex_rowSum]; norm_num
  have hc : ∀ j, 0 < colSum (table2x2 (30 : ℝ) 10 10 30) j := fun j => by
    rw [ex_colSum]; norm_num
  refine lt_of_le_of_ne (gTestStat_nonneg hO hr hc) (fun h => ?_)
  have := (gTestStat_eq_zero_iff hO hr hc).1 h.symm 0 0
  rw [ex_expCell, table2x2_zero_zero] at this
  norm_num at this

theorem ex_cramersVSq_le_one : cramersVSq (table2x2 30 10 10 30) ≤ 1 := by
  rw [ex_cramersVSq]; norm_num

end Example

end

end StatKit.ContingencyTables
