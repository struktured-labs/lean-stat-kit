import Mathlib

/-!
# StatKit.ANOVA: one-way (unbalanced) and two-way (balanced) analysis of variance

Exact, finite sum-of-squares algebra over real-valued data:

* unbalanced one-way ANOVA with `k` groups of sizes `n g`: the weighted grand-mean identity,
  exact orthogonality of within- and between-group deviations, the decomposition
  `SST = SSB + SSW`, non-negativity, zero characterizations, shift / scale behaviour, mean
  squares, `η²`, the `F` statistic, its exact affine invariance, the identity
  `F = ((N - k) / (k - 1)) * (η² / (1 - η²))`, and the two-group equivalence `F = t²` with the
  pooled two-sample `t` statistic;
* balanced two-way ANOVA on an `a × b` table: the orthogonal decomposition
  `SST = SSRow + SSCol + SSInter`, non-negativity, shift / scale behaviour and the exact
  characterization `SSInter = 0 ↔ x i j = α i + β j` (purely additive table);
* concrete numerical examples.
-/

namespace StatKit.ANOVA

open Finset

noncomputable section

/-! ## One-way ANOVA (unbalanced) -/

variable {k : ℕ} {n : Fin k → ℕ}

/-- Total number of observations `N = ∑ g, n g`. -/
def totalN (n : Fin k → ℕ) : ℕ := ∑ g : Fin k, n g

/-- Mean of group `g`. -/
def groupMean (x : (g : Fin k) → Fin (n g) → ℝ) (g : Fin k) : ℝ :=
  (∑ i : Fin (n g), x g i) / (n g : ℝ)

/-- Grand mean of all `N` observations. -/
def grandMean (x : (g : Fin k) → Fin (n g) → ℝ) : ℝ :=
  (∑ g : Fin k, ∑ i : Fin (n g), x g i) / (totalN n : ℝ)

/-- Total sum of squares. -/
def ssTotal (x : (g : Fin k) → Fin (n g) → ℝ) : ℝ :=
  ∑ g : Fin k, ∑ i : Fin (n g), (x g i - grandMean x) ^ 2

/-- Between-group sum of squares. -/
def ssBetween (x : (g : Fin k) → Fin (n g) → ℝ) : ℝ :=
  ∑ g : Fin k, (n g : ℝ) * (groupMean x g - grandMean x) ^ 2

/-- Within-group sum of squares. -/
def ssWithin (x : (g : Fin k) → Fin (n g) → ℝ) : ℝ :=
  ∑ g : Fin k, ∑ i : Fin (n g), (x g i - groupMean x g) ^ 2

/-- Between-group mean square. -/
def msBetween (x : (g : Fin k) → Fin (n g) → ℝ) : ℝ := ssBetween x / ((k : ℝ) - 1)

/-- Within-group mean square. -/
def msWithin (x : (g : Fin k) → Fin (n g) → ℝ) : ℝ :=
  ssWithin x / ((totalN n : ℝ) - (k : ℝ))

/-- The one-way ANOVA `F` statistic. -/
def fStat (x : (g : Fin k) → Fin (n g) → ℝ) : ℝ := msBetween x / msWithin x

/-- `η² = SSB / SST` (the one-way `R²`). -/
def etaSq (x : (g : Fin k) → Fin (n g) → ℝ) : ℝ := ssBetween x / ssTotal x

theorem totalN_pos (hn : ∀ g, 0 < n g) (hk : 0 < k) : 0 < totalN n :=
  Finset.sum_pos (fun g _ => hn g) ⟨⟨0, hk⟩, mem_univ _⟩

theorem totalN_cast (n : Fin k → ℕ) : (totalN n : ℝ) = ∑ g : Fin k, (n g : ℝ) := by
  simp [totalN]

/-- Group sums are size times group mean (also for empty groups). -/
theorem sum_eq_mul_groupMean (x : (g : Fin k) → Fin (n g) → ℝ) (g : Fin k) :
    ∑ i : Fin (n g), x g i = (n g : ℝ) * groupMean x g := by
  by_cases h : n g = 0
  · have : IsEmpty (Fin (n g)) := by rw [h]; exact Fin.isEmpty'
    simp [h]
  · have hne : (n g : ℝ) ≠ 0 := by exact_mod_cast h
    unfold groupMean
    field_simp

/-- Deviations from the group mean sum to zero within each group. -/
theorem sum_sub_groupMean (x : (g : Fin k) → Fin (n g) → ℝ) (g : Fin k) :
    ∑ i : Fin (n g), (x g i - groupMean x g) = 0 := by
  rw [sum_sub_distrib, sum_eq_mul_groupMean, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sub_self]

/-- The grand mean is the size-weighted average of the group means. -/
theorem grandMean_eq_weighted (x : (g : Fin k) → Fin (n g) → ℝ) :
    grandMean x = (∑ g : Fin k, (n g : ℝ) * groupMean x g) / (totalN n : ℝ) := by
  unfold grandMean
  congr 1
  exact sum_congr rfl fun g _ => sum_eq_mul_groupMean x g

/-- Exact orthogonality of within-group and between-group deviations. -/
theorem anova_oneway_cross_zero (x : (g : Fin k) → Fin (n g) → ℝ) :
    ∑ g : Fin k, ∑ i : Fin (n g), (x g i - groupMean x g) * (groupMean x g - grandMean x)
      = 0 := by
  refine sum_eq_zero fun g _ => ?_
  rw [← sum_mul, sum_sub_groupMean, zero_mul]

/-- Exact one-way ANOVA decomposition `SST = SSB + SSW`. -/
theorem anova_oneway_decomp (x : (g : Fin k) → Fin (n g) → ℝ) :
    ssTotal x = ssBetween x + ssWithin x := by
  have key : ∀ g (i : Fin (n g)), (x g i - grandMean x) ^ 2 =
      (x g i - groupMean x g) ^ 2 + 2 * ((x g i - groupMean x g) * (groupMean x g - grandMean x))
        + (groupMean x g - grandMean x) ^ 2 := by
    intro g i; ring
  have hc := anova_oneway_cross_zero x
  calc ssTotal x = ∑ g : Fin k, ∑ i : Fin (n g), ((x g i - groupMean x g) ^ 2
        + 2 * ((x g i - groupMean x g) * (groupMean x g - grandMean x))
        + (groupMean x g - grandMean x) ^ 2) :=
          sum_congr rfl fun g _ => sum_congr rfl fun i _ => key g i
    _ = ssWithin x + 2 * (∑ g : Fin k, ∑ i : Fin (n g),
          (x g i - groupMean x g) * (groupMean x g - grandMean x)) + ssBetween x := by
          simp only [sum_add_distrib, mul_sum, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul, ssWithin, ssBetween]
    _ = ssBetween x + ssWithin x := by rw [hc]; ring

theorem ssBetween_nonneg (x : (g : Fin k) → Fin (n g) → ℝ) : 0 ≤ ssBetween x :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem ssWithin_nonneg (x : (g : Fin k) → Fin (n g) → ℝ) : 0 ≤ ssWithin x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem ssTotal_nonneg (x : (g : Fin k) → Fin (n g) → ℝ) : 0 ≤ ssTotal x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem ssBetween_le_ssTotal (x : (g : Fin k) → Fin (n g) → ℝ) : ssBetween x ≤ ssTotal x := by
  rw [anova_oneway_decomp]; linarith [ssWithin_nonneg x]

theorem ssWithin_le_ssTotal (x : (g : Fin k) → Fin (n g) → ℝ) : ssWithin x ≤ ssTotal x := by
  rw [anova_oneway_decomp]; linarith [ssBetween_nonneg x]

/-- `SSB = 0` iff every group mean equals the grand mean. -/
theorem ssBetween_eq_zero_iff (x : (g : Fin k) → Fin (n g) → ℝ) (hn : ∀ g, 0 < n g) :
    ssBetween x = 0 ↔ ∀ g, groupMean x g = grandMean x := by
  unfold ssBetween
  rw [sum_eq_zero_iff_of_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)]
  refine ⟨fun h g => ?_, fun h g _ => by rw [h g]; ring⟩
  rcases mul_eq_zero.1 (h g (mem_univ _)) with h1 | h1
  · exact absurd h1 (by exact_mod_cast (hn g).ne')
  · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

/-- `SSW = 0` iff every observation equals its group mean. -/
theorem ssWithin_eq_zero_iff (x : (g : Fin k) → Fin (n g) → ℝ) :
    ssWithin x = 0 ↔ ∀ g i, x g i = groupMean x g := by
  unfold ssWithin
  rw [sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _]
  constructor
  · intro h g i
    have h2 := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (h g (mem_univ _)) i
      (mem_univ _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  · intro h g _
    exact sum_eq_zero fun i _ => by rw [h g i]; ring

/-! ### Shift and scale -/

theorem groupMean_add_const (x : (g : Fin k) → Fin (n g) → ℝ) (c : ℝ) (hn : ∀ g, 0 < n g)
    (g : Fin k) : groupMean (fun g i => x g i + c) g = groupMean x g + c := by
  have hne : (n g : ℝ) ≠ 0 := by exact_mod_cast (hn g).ne'
  unfold groupMean
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem grandMean_add_const (x : (g : Fin k) → Fin (n g) → ℝ) (c : ℝ) (hn : ∀ g, 0 < n g)
    (hk : 0 < k) : grandMean (fun g i => x g i + c) = grandMean x + c := by
  have hne : (totalN n : ℝ) ≠ 0 := by exact_mod_cast (totalN_pos hn hk).ne'
  unfold grandMean
  have hs : ∑ g : Fin k, ∑ i : Fin (n g), (x g i + c)
      = ∑ g : Fin k, ∑ i : Fin (n g), x g i + (totalN n : ℝ) * c := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      totalN_cast, sum_mul]
  rw [hs]
  field_simp

theorem groupMean_mul_const (x : (g : Fin k) → Fin (n g) → ℝ) (a : ℝ) (g : Fin k) :
    groupMean (fun g i => a * x g i) g = a * groupMean x g := by
  unfold groupMean; rw [← mul_sum, mul_div_assoc]

theorem grandMean_mul_const (x : (g : Fin k) → Fin (n g) → ℝ) (a : ℝ) :
    grandMean (fun g i => a * x g i) = a * grandMean x := by
  unfold grandMean; simp only [← mul_sum]; rw [mul_div_assoc]

theorem ssTotal_add_const (x : (g : Fin k) → Fin (n g) → ℝ) (c : ℝ) (hn : ∀ g, 0 < n g)
    (hk : 0 < k) : ssTotal (fun g i => x g i + c) = ssTotal x := by
  unfold ssTotal; rw [grandMean_add_const x c hn hk]
  exact sum_congr rfl fun g _ => sum_congr rfl fun i _ => by ring

theorem ssBetween_add_const (x : (g : Fin k) → Fin (n g) → ℝ) (c : ℝ) (hn : ∀ g, 0 < n g)
    (hk : 0 < k) : ssBetween (fun g i => x g i + c) = ssBetween x := by
  unfold ssBetween; rw [grandMean_add_const x c hn hk]
  exact sum_congr rfl fun g _ => by rw [groupMean_add_const x c hn g]; ring

theorem ssWithin_add_const (x : (g : Fin k) → Fin (n g) → ℝ) (c : ℝ) (hn : ∀ g, 0 < n g) :
    ssWithin (fun g i => x g i + c) = ssWithin x := by
  unfold ssWithin
  exact sum_congr rfl fun g _ => by
    rw [groupMean_add_const x c hn g]; exact sum_congr rfl fun i _ => by ring

theorem ssTotal_mul_const (x : (g : Fin k) → Fin (n g) → ℝ) (a : ℝ) :
    ssTotal (fun g i => a * x g i) = a ^ 2 * ssTotal x := by
  unfold ssTotal; rw [grandMean_mul_const, mul_sum]
  exact sum_congr rfl fun g _ => by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

theorem ssBetween_mul_const (x : (g : Fin k) → Fin (n g) → ℝ) (a : ℝ) :
    ssBetween (fun g i => a * x g i) = a ^ 2 * ssBetween x := by
  unfold ssBetween; rw [grandMean_mul_const, mul_sum]
  exact sum_congr rfl fun g _ => by rw [groupMean_mul_const]; ring

theorem ssWithin_mul_const (x : (g : Fin k) → Fin (n g) → ℝ) (a : ℝ) :
    ssWithin (fun g i => a * x g i) = a ^ 2 * ssWithin x := by
  unfold ssWithin; rw [mul_sum]
  exact sum_congr rfl fun g _ => by
    rw [groupMean_mul_const, mul_sum]; exact sum_congr rfl fun i _ => by ring

theorem ssBetween_affine (x : (g : Fin k) → Fin (n g) → ℝ) (a c : ℝ) (hn : ∀ g, 0 < n g)
    (hk : 0 < k) : ssBetween (fun g i => a * x g i + c) = a ^ 2 * ssBetween x := by
  rw [ssBetween_add_const (fun g i => a * x g i) c hn hk, ssBetween_mul_const]

theorem ssWithin_affine (x : (g : Fin k) → Fin (n g) → ℝ) (a c : ℝ) (hn : ∀ g, 0 < n g) :
    ssWithin (fun g i => a * x g i + c) = a ^ 2 * ssWithin x := by
  rw [ssWithin_add_const (fun g i => a * x g i) c hn, ssWithin_mul_const]

theorem ssTotal_affine (x : (g : Fin k) → Fin (n g) → ℝ) (a c : ℝ) (hn : ∀ g, 0 < n g)
    (hk : 0 < k) : ssTotal (fun g i => a * x g i + c) = a ^ 2 * ssTotal x := by
  rw [ssTotal_add_const (fun g i => a * x g i) c hn hk, ssTotal_mul_const]

/-! ### Mean squares, `η²` and `F` -/

theorem msBetween_nonneg (x : (g : Fin k) → Fin (n g) → ℝ) (hk : 2 ≤ k) :
    0 ≤ msBetween x := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_nonneg (ssBetween_nonneg x) (by linarith)

theorem msWithin_nonneg (x : (g : Fin k) → Fin (n g) → ℝ) (hN : k < totalN n) :
    0 ≤ msWithin x := by
  have : (k : ℝ) < totalN n := by exact_mod_cast hN
  exact div_nonneg (ssWithin_nonneg x) (by linarith)

theorem fStat_nonneg (x : (g : Fin k) → Fin (n g) → ℝ) (hk : 2 ≤ k) (hN : k < totalN n) :
    0 ≤ fStat x :=
  div_nonneg (msBetween_nonneg x hk) (msWithin_nonneg x hN)

theorem etaSq_nonneg (x : (g : Fin k) → Fin (n g) → ℝ) : 0 ≤ etaSq x :=
  div_nonneg (ssBetween_nonneg x) (ssTotal_nonneg x)

theorem etaSq_le_one (x : (g : Fin k) → Fin (n g) → ℝ) : etaSq x ≤ 1 :=
  div_le_one_of_le₀ (ssBetween_le_ssTotal x) (ssTotal_nonneg x)

/-- Exact affine invariance of the `F` statistic. -/
theorem fStat_affine (x : (g : Fin k) → Fin (n g) → ℝ) (a c : ℝ) (ha : a ≠ 0)
    (hn : ∀ g, 0 < n g) (hk : 0 < k) : fStat (fun g i => a * x g i + c) = fStat x := by
  unfold fStat msBetween msWithin
  rw [ssBetween_affine x a c hn hk, ssWithin_affine x a c hn,
    show a ^ 2 * ssBetween x / ((k : ℝ) - 1) = a ^ 2 * (ssBetween x / ((k : ℝ) - 1)) from
      mul_div_assoc _ _ _,
    show a ^ 2 * ssWithin x / ((totalN n : ℝ) - (k : ℝ))
      = a ^ 2 * (ssWithin x / ((totalN n : ℝ) - (k : ℝ))) from mul_div_assoc _ _ _,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

/-- Exact affine invariance of `η²`. -/
theorem etaSq_affine (x : (g : Fin k) → Fin (n g) → ℝ) (a c : ℝ) (ha : a ≠ 0)
    (hn : ∀ g, 0 < n g) (hk : 0 < k) : etaSq (fun g i => a * x g i + c) = etaSq x := by
  unfold etaSq
  rw [ssBetween_affine x a c hn hk, ssTotal_affine x a c hn hk,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

/-- Exact identity `F = ((N - k) / (k - 1)) * (η² / (1 - η²))`. -/
theorem fStat_eq_etaSq (x : (g : Fin k) → Fin (n g) → ℝ) (hW : 0 < ssWithin x) (hk : 2 ≤ k)
    (hN : k < totalN n) :
    fStat x = (((totalN n : ℝ) - (k : ℝ)) / ((k : ℝ) - 1)) * (etaSq x / (1 - etaSq x)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hN' : (k : ℝ) < totalN n := by exact_mod_cast hN
  have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (totalN n : ℝ) - k ≠ 0 := by linarith
  have hB := ssBetween_nonneg x
  have hT : ssBetween x + ssWithin x ≠ 0 := by linarith
  have hW' : ssWithin x ≠ 0 := hW.ne'
  unfold fStat msBetween msWithin etaSq
  rw [anova_oneway_decomp]
  have h3 : 1 - ssBetween x / (ssBetween x + ssWithin x)
      = ssWithin x / (ssBetween x + ssWithin x) := by
    field_simp; ring
  rw [h3]
  field_simp

/-! ### Two groups: `F = t²` -/

section TwoGroups

variable {n : Fin 2 → ℕ}

/-- Pooled two-sample variance. -/
def sPoolSq (x : (g : Fin 2) → Fin (n g) → ℝ) : ℝ :=
  ssWithin x / ((n 0 : ℝ) + (n 1 : ℝ) - 2)

/-- Square of the pooled two-sample `t` statistic. -/
def tSq (x : (g : Fin 2) → Fin (n g) → ℝ) : ℝ :=
  (groupMean x 0 - groupMean x 1) ^ 2 / (sPoolSq x * (1 / (n 0 : ℝ) + 1 / (n 1 : ℝ)))

theorem totalN_two (n : Fin 2 → ℕ) : totalN n = n 0 + n 1 := by
  simp [totalN, Fin.sum_univ_two]

theorem ssBetween_two_groups (x : (g : Fin 2) → Fin (n g) → ℝ) (h0 : 0 < n 0) (h1 : 0 < n 1) :
    ssBetween x = ((n 0 : ℝ) * (n 1 : ℝ) / ((n 0 : ℝ) + (n 1 : ℝ)))
      * (groupMean x 0 - groupMean x 1) ^ 2 := by
  have h0' : (0 : ℝ) < n 0 := by exact_mod_cast h0
  have h1' : (0 : ℝ) < n 1 := by exact_mod_cast h1
  have hs : (n 0 : ℝ) + n 1 ≠ 0 := by linarith
  unfold ssBetween
  rw [grandMean_eq_weighted, totalN_two]
  simp only [Fin.sum_univ_two, Nat.cast_add]
  field_simp
  ring

/-- Exact two-group equivalence: the one-way `F` equals the squared pooled `t` statistic. -/
theorem fStat_two_groups_eq_tSq (x : (g : Fin 2) → Fin (n g) → ℝ) (h0 : 0 < n 0)
    (h1 : 0 < n 1) (h2 : 2 < n 0 + n 1) : fStat x = tSq x := by
  have h0' : (0 : ℝ) < n 0 := by exact_mod_cast h0
  have h1' : (0 : ℝ) < n 1 := by exact_mod_cast h1
  have h2' : (2 : ℝ) < n 0 + n 1 := by exact_mod_cast h2
  have hs : (n 0 : ℝ) + n 1 ≠ 0 := by linarith
  have hd : (n 0 : ℝ) + n 1 - 2 ≠ 0 := by linarith
  unfold fStat msBetween msWithin tSq sPoolSq
  rw [ssBetween_two_groups x h0 h1, totalN_two]
  push_cast
  by_cases hW : ssWithin x = 0
  · simp [hW]
  · field_simp
    ring

end TwoGroups

/-! ## Two-way ANOVA (balanced, one observation per cell) -/

section TwoWay

variable {a b : ℕ}

/-- Row mean. -/
def rowMean (x : Fin a → Fin b → ℝ) (i : Fin a) : ℝ := (∑ j : Fin b, x i j) / (b : ℝ)

/-- Column mean. -/
def colMean (x : Fin a → Fin b → ℝ) (j : Fin b) : ℝ := (∑ i : Fin a, x i j) / (a : ℝ)

/-- Grand mean of the table. -/
def grandMean2 (x : Fin a → Fin b → ℝ) : ℝ :=
  (∑ i : Fin a, ∑ j : Fin b, x i j) / ((a : ℝ) * (b : ℝ))

/-- Total sum of squares. -/
def ssTotal2 (x : Fin a → Fin b → ℝ) : ℝ := ∑ i : Fin a, ∑ j : Fin b, (x i j - grandMean2 x) ^ 2

/-- Row (factor A) sum of squares. -/
def ssRow (x : Fin a → Fin b → ℝ) : ℝ := (b : ℝ) * ∑ i : Fin a, (rowMean x i - grandMean2 x) ^ 2

/-- Column (factor B) sum of squares. -/
def ssCol (x : Fin a → Fin b → ℝ) : ℝ := (a : ℝ) * ∑ j : Fin b, (colMean x j - grandMean2 x) ^ 2

/-- Interaction (residual) sum of squares. -/
def ssInter (x : Fin a → Fin b → ℝ) : ℝ :=
  ∑ i : Fin a, ∑ j : Fin b, (x i j - rowMean x i - colMean x j + grandMean2 x) ^ 2

theorem sum_row_eq (x : Fin a → Fin b → ℝ) (hb : 0 < b) (i : Fin a) :
    ∑ j : Fin b, x i j = (b : ℝ) * rowMean x i := by
  have : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold rowMean; field_simp

theorem sum_col_eq (x : Fin a → Fin b → ℝ) (ha : 0 < a) (j : Fin b) :
    ∑ i : Fin a, x i j = (a : ℝ) * colMean x j := by
  have : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold colMean; field_simp

theorem sum_rowMean (x : Fin a → Fin b → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∑ i : Fin a, rowMean x i = (a : ℝ) * grandMean2 x := by
  have : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold rowMean grandMean2; rw [← sum_div]; field_simp

theorem sum_colMean (x : Fin a → Fin b → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∑ j : Fin b, colMean x j = (b : ℝ) * grandMean2 x := by
  have : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold colMean grandMean2; rw [← sum_div, sum_comm]; field_simp

theorem sum_rowDev (x : Fin a → Fin b → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∑ i : Fin a, (rowMean x i - grandMean2 x) = 0 := by
  rw [sum_sub_distrib, sum_rowMean x ha hb, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sub_self]

theorem sum_colDev (x : Fin a → Fin b → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∑ j : Fin b, (colMean x j - grandMean2 x) = 0 := by
  rw [sum_sub_distrib, sum_colMean x ha hb, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sub_self]

/-- Interaction residuals sum to zero along each row. -/
theorem sum_resid_row (x : Fin a → Fin b → ℝ) (ha : 0 < a) (hb : 0 < b) (i : Fin a) :
    ∑ j : Fin b, (x i j - rowMean x i - colMean x j + grandMean2 x) = 0 := by
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [sum_row_eq x hb i, sum_colMean x ha hb]; ring

/-- Interaction residuals sum to zero along each column. -/
theorem sum_resid_col (x : Fin a → Fin b → ℝ) (ha : 0 < a) (hb : 0 < b) (j : Fin b) :
    ∑ i : Fin a, (x i j - rowMean x i - colMean x j + grandMean2 x) = 0 := by
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [sum_col_eq x ha j, sum_rowMean x ha hb]; ring

/-- Exact two-way orthogonal decomposition `SST = SSRow + SSCol + SSInter`. -/
theorem anova_twoway_decomp (x : Fin a → Fin b → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ssTotal2 x = ssRow x + ssCol x + ssInter x := by
  have key : ∀ i j, (x i j - grandMean2 x) ^ 2 =
      (rowMean x i - grandMean2 x) ^ 2 + (colMean x j - grandMean2 x) ^ 2
      + (x i j - rowMean x i - colMean x j + grandMean2 x) ^ 2
      + 2 * ((rowMean x i - grandMean2 x) * (colMean x j - grandMean2 x))
      + 2 * ((rowMean x i - grandMean2 x) * (x i j - rowMean x i - colMean x j + grandMean2 x))
      + 2 * ((colMean x j - grandMean2 x) * (x i j - rowMean x i - colMean x j + grandMean2 x)) := by
    intro i j; ring
  have hRC : ∑ i : Fin a, ∑ j : Fin b,
      (rowMean x i - grandMean2 x) * (colMean x j - grandMean2 x) = 0 := by
    simp_rw [← mul_sum, sum_colDev x ha hb, mul_zero, sum_const_zero]
  have hRE : ∑ i : Fin a, ∑ j : Fin b,
      (rowMean x i - grandMean2 x) * (x i j - rowMean x i - colMean x j + grandMean2 x) = 0 := by
    simp_rw [← mul_sum, sum_resid_row x ha hb, mul_zero, sum_const_zero]
  have hCE : ∑ i : Fin a, ∑ j : Fin b,
      (colMean x j - grandMean2 x) * (x i j - rowMean x i - colMean x j + grandMean2 x) = 0 := by
    rw [sum_comm]
    simp_rw [← mul_sum, sum_resid_col x ha hb, mul_zero, sum_const_zero]
  have hRR : ∑ i : Fin a, ∑ j : Fin b, (rowMean x i - grandMean2 x) ^ 2 = ssRow x := by
    simp [ssRow, sum_const, mul_sum]
  have hCC : ∑ i : Fin a, ∑ j : Fin b, (colMean x j - grandMean2 x) ^ 2 = ssCol x := by
    rw [sum_comm]; simp [ssCol, sum_const, mul_sum]
  calc ssTotal2 x = ∑ i : Fin a, ∑ j : Fin b, ((rowMean x i - grandMean2 x) ^ 2
        + (colMean x j - grandMean2 x) ^ 2
        + (x i j - rowMean x i - colMean x j + grandMean2 x) ^ 2
        + 2 * ((rowMean x i - grandMean2 x) * (colMean x j - grandMean2 x))
        + 2 * ((rowMean x i - grandMean2 x) * (x i j - rowMean x i - colMean x j + grandMean2 x))
        + 2 * ((colMean x j - grandMean2 x)
            * (x i j - rowMean x i - colMean x j + grandMean2 x))) :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => key i j
    _ = (∑ i : Fin a, ∑ j : Fin b, (rowMean x i - grandMean2 x) ^ 2)
        + (∑ i : Fin a, ∑ j : Fin b, (colMean x j - grandMean2 x) ^ 2)
        + ssInter x
        + 2 * (∑ i : Fin a, ∑ j : Fin b,
            (rowMean x i - grandMean2 x) * (colMean x j - grandMean2 x))
        + 2 * (∑ i : Fin a, ∑ j : Fin b,
            (rowMean x i - grandMean2 x) * (x i j - rowMean x i - colMean x j + grandMean2 x))
        + 2 * (∑ i : Fin a, ∑ j : Fin b,
            (colMean x j - grandMean2 x) * (x i j - rowMean x i - colMean x j + grandMean2 x)) := by
          simp only [sum_add_distrib, mul_sum, ssInter]
    _ = ssRow x + ssCol x + ssInter x := by rw [hRC, hRE, hCE, hRR, hCC]; ring

theorem ssTotal2_nonneg (x : Fin a → Fin b → ℝ) : 0 ≤ ssTotal2 x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem ssRow_nonneg (x : Fin a → Fin b → ℝ) : 0 ≤ ssRow x :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem ssCol_nonneg (x : Fin a → Fin b → ℝ) : 0 ≤ ssCol x :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem ssInter_nonneg (x : Fin a → Fin b → ℝ) : 0 ≤ ssInter x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem ssRow_le_ssTotal2 (x : Fin a → Fin b → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ssRow x ≤ ssTotal2 x := by
  rw [anova_twoway_decomp x ha hb]; linarith [ssCol_nonneg x, ssInter_nonneg x]

theorem ssCol_le_ssTotal2 (x : Fin a → Fin b → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ssCol x ≤ ssTotal2 x := by
  rw [anova_twoway_decomp x ha hb]; linarith [ssRow_nonneg x, ssInter_nonneg x]

theorem ssInter_le_ssTotal2 (x : Fin a → Fin b → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ssInter x ≤ ssTotal2 x := by
  rw [anova_twoway_decomp x ha hb]; linarith [ssRow_nonneg x, ssCol_nonneg x]

theorem rowMean_add_const (x : Fin a → Fin b → ℝ) (c : ℝ) (hb : 0 < b) (i : Fin a) :
    rowMean (fun i j => x i j + c) i = rowMean x i + c := by
  have : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold rowMean
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem colMean_add_const (x : Fin a → Fin b → ℝ) (c : ℝ) (ha : 0 < a) (j : Fin b) :
    colMean (fun i j => x i j + c) j = colMean x j + c := by
  have : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold colMean
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem grandMean2_add_const (x : Fin a → Fin b → ℝ) (c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    grandMean2 (fun i j => x i j + c) = grandMean2 x + c := by
  have : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold grandMean2
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem rowMean_mul_const (x : Fin a → Fin b → ℝ) (t : ℝ) (i : Fin a) :
    rowMean (fun i j => t * x i j) i = t * rowMean x i := by
  unfold rowMean; rw [← mul_sum, mul_div_assoc]

theorem colMean_mul_const (x : Fin a → Fin b → ℝ) (t : ℝ) (j : Fin b) :
    colMean (fun i j => t * x i j) j = t * colMean x j := by
  unfold colMean; rw [← mul_sum, mul_div_assoc]

theorem grandMean2_mul_const (x : Fin a → Fin b → ℝ) (t : ℝ) :
    grandMean2 (fun i j => t * x i j) = t * grandMean2 x := by
  unfold grandMean2; simp only [← mul_sum]; rw [mul_div_assoc]

theorem ssTotal2_add_const (x : Fin a → Fin b → ℝ) (c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ssTotal2 (fun i j => x i j + c) = ssTotal2 x := by
  unfold ssTotal2; rw [grandMean2_add_const x c ha hb]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem ssRow_add_const (x : Fin a → Fin b → ℝ) (c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ssRow (fun i j => x i j + c) = ssRow x := by
  unfold ssRow; rw [grandMean2_add_const x c ha hb]
  congr 1
  exact sum_congr rfl fun i _ => by rw [rowMean_add_const x c hb]; ring

theorem ssCol_add_const (x : Fin a → Fin b → ℝ) (c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ssCol (fun i j => x i j + c) = ssCol x := by
  unfold ssCol; rw [grandMean2_add_const x c ha hb]
  congr 1
  exact sum_congr rfl fun j _ => by rw [colMean_add_const x c ha]; ring

theorem ssInter_add_const (x : Fin a → Fin b → ℝ) (c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ssInter (fun i j => x i j + c) = ssInter x := by
  unfold ssInter; rw [grandMean2_add_const x c ha hb]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [rowMean_add_const x c hb, colMean_add_const x c ha]; ring

theorem ssTotal2_mul_const (x : Fin a → Fin b → ℝ) (t : ℝ) :
    ssTotal2 (fun i j => t * x i j) = t ^ 2 * ssTotal2 x := by
  unfold ssTotal2; rw [grandMean2_mul_const, mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

theorem ssRow_mul_const (x : Fin a → Fin b → ℝ) (t : ℝ) :
    ssRow (fun i j => t * x i j) = t ^ 2 * ssRow x := by
  unfold ssRow; rw [grandMean2_mul_const]; simp only [mul_sum]
  exact sum_congr rfl fun i _ => by rw [rowMean_mul_const]; ring

theorem ssCol_mul_const (x : Fin a → Fin b → ℝ) (t : ℝ) :
    ssCol (fun i j => t * x i j) = t ^ 2 * ssCol x := by
  unfold ssCol; rw [grandMean2_mul_const]; simp only [mul_sum]
  exact sum_congr rfl fun j _ => by rw [colMean_mul_const]; ring

theorem ssInter_mul_const (x : Fin a → Fin b → ℝ) (t : ℝ) :
    ssInter (fun i j => t * x i j) = t ^ 2 * ssInter x := by
  unfold ssInter; rw [grandMean2_mul_const, mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [rowMean_mul_const, colMean_mul_const]; ring

/-- Zero interaction iff the table is purely additive `x i j = α i + β j`. -/
theorem ssInter_eq_zero_iff (x : Fin a → Fin b → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ssInter x = 0 ↔ ∃ (α : Fin a → ℝ) (β : Fin b → ℝ), ∀ i j, x i j = α i + β j := by
  constructor
  · intro h
    refine ⟨fun i => rowMean x i, fun j => colMean x j - grandMean2 x, fun i j => ?_⟩
    unfold ssInter at h
    rw [sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _] at h
    have h2 := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (h i (mem_univ _)) j
      (mem_univ _)
    have h3 := pow_eq_zero_iff two_ne_zero |>.1 h2
    linarith
  · rintro ⟨α, β, h⟩
    have hx : x = fun i j => α i + β j := funext fun i => funext fun j => h i j
    subst hx
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    unfold ssInter
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    have hz : α i + β j - rowMean (fun i j => α i + β j) i - colMean (fun i j => α i + β j) j
        + grandMean2 (fun i j => α i + β j) = 0 := by
      simp only [rowMean, colMean, grandMean2, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      field_simp
      ring
    rw [hz]; ring

end TwoWay

/-! ## Examples -/

/-- Group sizes `(2, 3)`. -/
def exN : Fin 2 → ℕ := ![2, 3]

/-- Group 0 = `(1, 3)`, group 1 = `(4, 6, 8)`: `x g i = 1 + 3 g + 2 i`. -/
def exX : (g : Fin 2) → Fin (exN g) → ℝ := fun g i => 1 + 3 * ((g : ℕ) : ℝ) + 2 * ((i : ℕ) : ℝ)

theorem exX_sum (g : Fin 2) (F : ℝ → ℝ) :
    ∑ i : Fin (exN g), F (exX g i)
      = ∑ j ∈ range (exN g), F (1 + 3 * ((g : ℕ) : ℝ) + 2 * (j : ℝ)) :=
  Fin.sum_univ_eq_sum_range (fun j : ℕ => F (1 + 3 * ((g : ℕ) : ℝ) + 2 * (j : ℝ))) _

theorem exX_group0 :
    exX 0 ⟨0, by simp [exN]⟩ = 1 ∧ exX 0 ⟨1, by simp [exN]⟩ = 3 := by
  simp [exX]; norm_num

theorem exX_group1 :
    exX 1 ⟨0, by simp [exN]⟩ = 4 ∧ exX 1 ⟨1, by simp [exN]⟩ = 6 ∧ exX 1 ⟨2, by simp [exN]⟩ = 8 := by
  simp [exX]; norm_num

theorem ex_totalN : totalN exN = 5 := by simp [totalN, exN, Fin.sum_univ_two]

theorem ex_sum0 : ∑ i : Fin (exN 0), exX 0 i = 4 := by
  have := exX_sum 0 id
  simp only [id] at this
  rw [this]; simp [exN, sum_range_succ]; norm_num

theorem ex_sum1 : ∑ i : Fin (exN 1), exX 1 i = 18 := by
  have := exX_sum 1 id
  simp only [id] at this
  rw [this]; simp [exN, sum_range_succ]; norm_num

theorem ex_groupMean0 : groupMean exX 0 = 2 := by
  rw [groupMean, ex_sum0]; simp [exN]; norm_num

theorem ex_groupMean1 : groupMean exX 1 = 6 := by
  rw [groupMean, ex_sum1]; simp [exN]; norm_num

theorem ex_grandMean : grandMean exX = 22 / 5 := by
  rw [grandMean, Fin.sum_univ_two, ex_sum0, ex_sum1, ex_totalN]; norm_num

theorem ex_ssBetween : ssBetween exX = 96 / 5 := by
  rw [ssBetween, Fin.sum_univ_two, ex_groupMean0, ex_groupMean1, ex_grandMean]
  simp [exN]; norm_num

theorem ex_ssWithin : ssWithin exX = 10 := by
  rw [ssWithin, Fin.sum_univ_two, ex_groupMean0, ex_groupMean1]
  have e0 := exX_sum 0 (fun v => (v - 2) ^ 2)
  have e1 := exX_sum 1 (fun v => (v - 6) ^ 2)
  rw [e0, e1]; simp [exN, sum_range_succ]; norm_num

theorem ex_ssTotal : ssTotal exX = 146 / 5 := by
  rw [anova_oneway_decomp, ex_ssBetween, ex_ssWithin]; norm_num

theorem ex_fStat : fStat exX = 144 / 25 := by
  rw [fStat, msBetween, msWithin, ex_ssBetween, ex_ssWithin, ex_totalN]; norm_num

theorem ex_etaSq : etaSq exX = 48 / 73 := by
  rw [etaSq, ex_ssBetween, ex_ssTotal]; norm_num

theorem ex_tSq : tSq exX = 144 / 25 := by
  rw [← fStat_two_groups_eq_tSq exX (by decide) (by decide) (by decide), ex_fStat]

/-- Additive `2 × 2` table. -/
def exAdd : Fin 2 → Fin 2 → ℝ := ![![1, 3], ![5, 7]]

/-- Pure-interaction `2 × 2` table. -/
def exInt : Fin 2 → Fin 2 → ℝ := ![![1, 3], ![3, 1]]

theorem exAdd_grandMean2 : grandMean2 exAdd = 4 := by
  simp [grandMean2, exAdd, Fin.sum_univ_two]; norm_num

theorem exAdd_ssRow : ssRow exAdd = 16 := by
  simp [ssRow, rowMean, grandMean2, exAdd, Fin.sum_univ_two]; norm_num

theorem exAdd_ssCol : ssCol exAdd = 4 := by
  simp [ssCol, colMean, grandMean2, exAdd, Fin.sum_univ_two]; norm_num

theorem exAdd_ssInter : ssInter exAdd = 0 := by
  simp [ssInter, rowMean, colMean, grandMean2, exAdd, Fin.sum_univ_two]; norm_num

theorem exAdd_ssTotal2 : ssTotal2 exAdd = 20 := by
  simp [ssTotal2, grandMean2, exAdd, Fin.sum_univ_two]; norm_num

theorem exInt_ssRow : ssRow exInt = 0 := by
  simp [ssRow, rowMean, grandMean2, exInt, Fin.sum_univ_two]; norm_num

theorem exInt_ssCol : ssCol exInt = 0 := by
  simp [ssCol, colMean, grandMean2, exInt, Fin.sum_univ_two]; norm_num

theorem exInt_ssInter : ssInter exInt = 4 := by
  simp [ssInter, rowMean, colMean, grandMean2, exInt, Fin.sum_univ_two]; norm_num

theorem exInt_ssTotal2 : ssTotal2 exInt = 4 := by
  simp [ssTotal2, grandMean2, exInt, Fin.sum_univ_two]; norm_num

theorem exAdd_additive : ∃ (α : Fin 2 → ℝ) (β : Fin 2 → ℝ), ∀ i j, exAdd i j = α i + β j :=
  (ssInter_eq_zero_iff exAdd two_pos two_pos).1 exAdd_ssInter

theorem exInt_not_additive :
    ¬ ∃ (α : Fin 2 → ℝ) (β : Fin 2 → ℝ), ∀ i j, exInt i j = α i + β j := by
  rw [← ssInter_eq_zero_iff exInt two_pos two_pos, exInt_ssInter]; norm_num

end

end StatKit.ANOVA
