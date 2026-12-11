import Mathlib

/-!
# StatKit.RankTests: Mann-Whitney U, Wilcoxon rank sum, Spearman's rho, Kendall's tau

Exact, finite, distribution-free rank statistics over real-valued samples:

* the Mann-Whitney statistic `mwU` (strict wins) and its tie-aware version `mwUTies` (ties count
  `1 / 2`), their bounds `0 ≤ U ≤ m n`, the exact complement identity `U(x, y) + U(y, x) = m n`
  (unconditional for `mwUTies`, untied for `mwU`), and invariance under strictly monotone maps;
* the exact Mann-Whitney / Wilcoxon equivalence `W = U + m (m + 1) / 2` for any combined strict
  ranking that agrees with the data order, the total rank sum `N (N + 1) / 2` and the range of `W`;
* Spearman's rho on permutation ranks: the exact sum of squared rank deviations
  `n (n² - 1) / 12`, the identity Pearson-on-ranks `=` `1 - 6 ∑ d² / (n (n² - 1))`, bounds,
  symmetry, relabelling invariance and exact reversal `-1`;
* Kendall's tau over the `n (n - 1) / 2` ordered pairs: bounds, symmetry, sign flip, strictly
  monotone invariance and the untied identities `C + D = n (n - 1) / 2`, `τ = 1 - 4 D / (n (n - 1))`.
-/

namespace StatKit.RankTests

open Finset

noncomputable section

/-! ## Mann-Whitney U -/

/-- Mann-Whitney `U`: number of pairs `(i, j)` with `y j < x i`. -/
def mwU {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, if y j < x i then (1 : ℝ) else 0

/-- Tie-aware Mann-Whitney `U`: ties contribute `1 / 2`. -/
def mwUTies {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n,
    if y j < x i then (1 : ℝ) else if y j = x i then (1 / 2 : ℝ) else 0

variable {m n : ℕ}

theorem mwU_nonneg (x : Fin m → ℝ) (y : Fin n → ℝ) : 0 ≤ mwU x y := by
  unfold mwU
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs <;> norm_num

theorem mwU_le (x : Fin m → ℝ) (y : Fin n → ℝ) : mwU x y ≤ (m : ℝ) * (n : ℝ) := by
  unfold mwU
  calc (∑ i : Fin m, ∑ j : Fin n, if y j < x i then (1 : ℝ) else 0)
      ≤ ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs <;> norm_num
    _ = (m : ℝ) * (n : ℝ) := by simp

theorem mwUTies_nonneg (x : Fin m → ℝ) (y : Fin n → ℝ) : 0 ≤ mwUTies x y := by
  unfold mwUTies
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs <;> norm_num

theorem mwUTies_le (x : Fin m → ℝ) (y : Fin n → ℝ) : mwUTies x y ≤ (m : ℝ) * (n : ℝ) := by
  unfold mwUTies
  calc (∑ i : Fin m, ∑ j : Fin n,
        if y j < x i then (1 : ℝ) else if y j = x i then (1 / 2 : ℝ) else 0)
      ≤ ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs <;> norm_num
    _ = (m : ℝ) * (n : ℝ) := by simp

theorem mwU_le_mwUTies (x : Fin m → ℝ) (y : Fin n → ℝ) : mwU x y ≤ mwUTies x y := by
  unfold mwU mwUTies
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs <;> norm_num

/-- Tie-aware complement identity: `U(x, y) + U(y, x) = m n`, ties or not. -/
theorem mwUTies_add_swap (x : Fin m → ℝ) (y : Fin n → ℝ) :
    mwUTies x y + mwUTies y x = (m : ℝ) * (n : ℝ) := by
  have h : mwUTies y x = ∑ i : Fin m, ∑ j : Fin n,
      (if x i < y j then (1 : ℝ) else if x i = y j then (1 / 2 : ℝ) else 0) := by
    unfold mwUTies; exact Finset.sum_comm
  rw [h, mwUTies, ← Finset.sum_add_distrib]
  calc _ = ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy (y j) (x i) with hlt | heq | hgt
        · rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le), ite_eq_right (ne_of_gt hlt)]; norm_num
        · rw [ite_eq_right (lt_irrefl _ |> fun h' => by rw [heq]; exact h'), ite_eq_left heq,
            ite_eq_right (by rw [heq]; exact lt_irrefl _), ite_eq_left heq.symm]; norm_num
        · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right (ne_of_gt hgt), ite_eq_left hgt]; norm_num
    _ = (m : ℝ) * (n : ℝ) := by simp

/-- Untied complement identity: `U(x, y) + U(y, x) = m n` when no `x i` equals any `y j`. -/
theorem mwU_add_swap (x : Fin m → ℝ) (y : Fin n → ℝ) (hne : ∀ i j, x i ≠ y j) :
    mwU x y + mwU y x = (m : ℝ) * (n : ℝ) := by
  have h : mwU y x = ∑ i : Fin m, ∑ j : Fin n, (if x i < y j then (1 : ℝ) else 0) := by
    unfold mwU; exact Finset.sum_comm
  rw [h, mwU, ← Finset.sum_add_distrib]
  calc _ = ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_or_gt_of_ne (hne i j) with hlt | hgt
        · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt]; norm_num
        · rw [ite_eq_left hgt, ite_eq_right (not_lt.mpr hgt.le)]; norm_num
    _ = (m : ℝ) * (n : ℝ) := by simp

theorem mwU_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    mwU (f ∘ x) (f ∘ y) = mwU x y := by
  simp only [mwU, Function.comp_apply, hf.lt_iff_lt]

theorem mwUTies_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (x : Fin m → ℝ)
    (y : Fin n → ℝ) : mwUTies (f ∘ x) (f ∘ y) = mwUTies x y := by
  simp only [mwUTies, Function.comp_apply, hf.lt_iff_lt, hf.injective.eq_iff]

/-- Within-sample strict-win count of an injective sample: `m (m - 1) / 2`. -/
theorem mwU_self_of_injective (x : Fin m → ℝ) (hx : Function.Injective x) :
    mwU x x = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have h2 := mwUTies_add_swap x x
  have h1 : mwUTies x x = mwU x x + (m : ℝ) / 2 := by
    unfold mwUTies mwU
    have : ∀ i j : Fin m,
        (if x j < x i then (1 : ℝ) else if x j = x i then (1 / 2 : ℝ) else 0)
          = (if x j < x i then (1 : ℝ) else 0) + (if i = j then (1 / 2 : ℝ) else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · have : x j ≠ x i := fun h => hij (hx h).symm
        rw [ite_eq_right hij, ite_eq_right this, add_zero]
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [div_eq_mul_inv]
  linarith

/-! ## Wilcoxon rank sum -/

/-- 1-indexed rank under a combined ranking bijection. -/
def rank1 (r : Fin m ⊕ Fin n ≃ Fin (m + n)) (z : Fin m ⊕ Fin n) : ℝ := ((r z : ℕ) : ℝ) + 1

/-- Wilcoxon rank sum of the first sample. -/
def wilcoxonSum (r : Fin m ⊕ Fin n ≃ Fin (m + n)) : ℝ := ∑ i : Fin m, rank1 r (Sum.inl i)

/-- Sum of the first `n` positive integers, indexed by `Fin n`. -/
theorem sum_fin_succ_cast (n : ℕ) :
    ∑ i : Fin n, ((i : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) + 1) n]
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Total rank sum: `N (N + 1) / 2` with `N = m + n`. -/
theorem sum_rank1 (r : Fin m ⊕ Fin n ≃ Fin (m + n)) :
    ∑ z : Fin m ⊕ Fin n, rank1 r z = ((m + n : ℝ) * ((m + n : ℝ) + 1)) / 2 := by
  unfold rank1
  rw [Equiv.sum_comp r (fun k : Fin (m + n) => ((k : ℕ) : ℝ) + 1), sum_fin_succ_cast]
  push_cast; ring

/-- A ranking bijection's value is the number of elements ranked strictly below. -/
theorem rank_val_eq_count {α : Type*} [Fintype α] {N : ℕ} (r : α ≃ Fin N) (z : α) :
    ((r z : ℕ) : ℝ) = ∑ w : α, if r w < r z then (1 : ℝ) else 0 := by
  rw [Equiv.sum_comp r (fun k : Fin N => if k < r z then (1 : ℝ) else 0)]
  rw [Finset.sum_boole]
  congr 1
  have : (Finset.univ.filter fun k : Fin N => k < r z) = Finset.Iio (r z) := by
    ext k; simp
  rw [this, Fin.card_Iio]

/-- Exact Mann-Whitney / Wilcoxon equivalence: `W = U + m (m + 1) / 2`. -/
theorem wilcoxon_eq_mwU_add (x : Fin m → ℝ) (y : Fin n → ℝ) (r : Fin m ⊕ Fin n ≃ Fin (m + n))
    (hr : ∀ a b, Sum.elim x y a < Sum.elim x y b ↔ r a < r b) :
    wilcoxonSum r = mwU x y + (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  have hx : Function.Injective x := by
    intro i i' h
    by_contra hne
    have hr' : r (Sum.inl i) ≠ r (Sum.inl i') := fun h' => hne (Sum.inl_injective (r.injective h'))
    rcases lt_or_gt_of_ne hr' with hlt | hgt
    · have := (hr (Sum.inl i) (Sum.inl i')).mpr hlt; simp [h] at this
    · have := (hr (Sum.inl i') (Sum.inl i)).mpr hgt; simp [h] at this
  have key : ∀ i : Fin m, ((r (Sum.inl i) : ℕ) : ℝ)
      = (∑ i' : Fin m, if x i' < x i then (1 : ℝ) else 0)
        + ∑ j : Fin n, if y j < x i then (1 : ℝ) else 0 := by
    intro i
    rw [rank_val_eq_count r, Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun i' _ => if_congr (hr _ _).symm rfl rfl
    · exact Finset.sum_congr rfl fun j _ => if_congr (hr _ _).symm rfl rfl
  unfold wilcoxonSum rank1
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA := mwU_self_of_injective x hx
  unfold mwU at hA ⊢
  rw [hA]
  simp
  ring

theorem wilcoxon_lower (x : Fin m → ℝ) (y : Fin n → ℝ) (r : Fin m ⊕ Fin n ≃ Fin (m + n))
    (hr : ∀ a b, Sum.elim x y a < Sum.elim x y b ↔ r a < r b) :
    (m : ℝ) * ((m : ℝ) + 1) / 2 ≤ wilcoxonSum r := by
  rw [wilcoxon_eq_mwU_add x y r hr]; linarith [mwU_nonneg x y]

theorem wilcoxon_upper (x : Fin m → ℝ) (y : Fin n → ℝ) (r : Fin m ⊕ Fin n ≃ Fin (m + n))
    (hr : ∀ a b, Sum.elim x y a < Sum.elim x y b ↔ r a < r b) :
    wilcoxonSum r ≤ (m : ℝ) * ((m : ℝ) + 1) / 2 + (m : ℝ) * (n : ℝ) := by
  rw [wilcoxon_eq_mwU_add x y r hr]; linarith [mwU_le x y]

/-! ## Spearman's rho -/

/-- 1-indexed rank given by a permutation. -/
def rankVal {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : ℝ := ((p i : ℕ) : ℝ) + 1

/-- Mean rank `(n + 1) / 2`. -/
def rankMean (n : ℕ) : ℝ := ((n : ℝ) + 1) / 2

theorem sum_sq_fin_succ_cast (n : ℕ) :
    ∑ i : Fin n, ((i : ℝ) + 1) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) ^ 2) n]
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Exact sum of squared rank deviations: `n (n² - 1) / 12`. -/
theorem sum_sq_dev_ranks (n : ℕ) :
    ∑ i : Fin n, ((i : ℝ) + 1 - rankMean n) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  have e : ∀ i : Fin n, ((i : ℝ) + 1 - rankMean n) ^ 2
      = ((i : ℝ) + 1) ^ 2 - 2 * rankMean n * ((i : ℝ) + 1) + rankMean n ^ 2 := by
    intro i; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sq_fin_succ_cast,
    sum_fin_succ_cast]
  simp [rankMean]
  ring

/-- Pearson correlation of the rank vectors. -/
def spearmanPearson {n : ℕ} (p q : Equiv.Perm (Fin n)) : ℝ :=
  (∑ i, (rankVal p i - rankMean n) * (rankVal q i - rankMean n))
    / ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12)

/-- Spearman's rho via squared rank differences. -/
def spearmanDiff {n : ℕ} (p q : Equiv.Perm (Fin n)) : ℝ :=
  1 - 6 * (∑ i, (rankVal p i - rankVal q i) ^ 2) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))

theorem sum_sq_dev_rankVal {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ∑ i, (rankVal p i - rankMean n) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  unfold rankVal
  rw [Equiv.sum_comp p (fun k : Fin n => (((k : ℕ) : ℝ) + 1 - rankMean n) ^ 2)]
  exact sum_sq_dev_ranks n

theorem denom_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  positivity

/-- Exact Spearman identity: Pearson-on-ranks equals `1 - 6 ∑ d² / (n (n² - 1))`. -/
theorem spearmanPearson_eq_spearmanDiff {n : ℕ} (hn : 2 ≤ n) (p q : Equiv.Perm (Fin n)) :
    spearmanPearson p q = spearmanDiff p q := by
  have hd := denom_pos hn
  have hS := sum_sq_dev_rankVal p
  have hT := sum_sq_dev_rankVal q
  have e : ∑ i, (rankVal p i - rankVal q i) ^ 2
      = ∑ i, (rankVal p i - rankMean n) ^ 2 + ∑ i, (rankVal q i - rankMean n) ^ 2
        - 2 * ∑ i, (rankVal p i - rankMean n) * (rankVal q i - rankMean n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hn0 : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                               positivity
  have h1 : (n : ℝ) ^ 2 - 1 ≠ 0 := fun h => by rw [h, mul_zero] at hd; exact lt_irrefl _ hd
  unfold spearmanPearson spearmanDiff
  rw [e, hS, hT]
  generalize ∑ i, (rankVal p i - rankMean n) * (rankVal q i - rankMean n) = C
  field_simp
  ring

theorem spearmanDiff_self {n : ℕ} (p : Equiv.Perm (Fin n)) : spearmanDiff p p = 1 := by
  simp [spearmanDiff]

theorem spearmanDiff_comm {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    spearmanDiff p q = spearmanDiff q p := by
  unfold spearmanDiff
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_; ring

theorem spearmanDiff_mul_right {n : ℕ} (p q σ : Equiv.Perm (Fin n)) :
    spearmanDiff (p * σ) (q * σ) = spearmanDiff p q := by
  unfold spearmanDiff rankVal
  simp only [Equiv.Perm.mul_apply]
  rw [Equiv.sum_comp σ (fun k => (((p k : ℕ) : ℝ) + 1 - (((q k : ℕ) : ℝ) + 1)) ^ 2)]

theorem spearmanDiff_le_one {n : ℕ} (hn : 2 ≤ n) (p q : Equiv.Perm (Fin n)) :
    spearmanDiff p q ≤ 1 := by
  have hd := denom_pos hn
  unfold spearmanDiff
  have : 0 ≤ ∑ i, (rankVal p i - rankVal q i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have : 0 ≤ 6 * (∑ i, (rankVal p i - rankVal q i) ^ 2) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
    positivity
  linarith

theorem neg_one_le_spearmanDiff {n : ℕ} (hn : 2 ≤ n) (p q : Equiv.Perm (Fin n)) :
    -1 ≤ spearmanDiff p q := by
  have hd := denom_pos hn
  have hS := sum_sq_dev_rankVal p
  have hT := sum_sq_dev_rankVal q
  have hle : ∑ i, (rankVal p i - rankVal q i) ^ 2
      ≤ 2 * ∑ i, (rankVal p i - rankMean n) ^ 2 + 2 * ∑ i, (rankVal q i - rankMean n) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (rankVal p i + rankVal q i - 2 * rankMean n)]
  rw [hS, hT] at hle
  unfold spearmanDiff
  have : 6 * (∑ i, (rankVal p i - rankVal q i) ^ 2) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) ≤ 2 := by
    rw [div_le_iff₀ hd]; nlinarith
  linarith

/-- Exact reversal: ranking against the reversed ranking gives `-1`. -/
theorem spearmanDiff_rev {n : ℕ} (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) :
    spearmanDiff p (Fin.revPerm * p) = -1 := by
  rw [← spearmanPearson_eq_spearmanDiff hn]
  have hd := denom_pos hn
  have hS := sum_sq_dev_rankVal p
  have e : ∀ i, rankVal (Fin.revPerm * p) i - rankMean n = -(rankVal p i - rankMean n) := by
    intro i
    unfold rankVal rankMean
    rw [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    have : (p i : ℕ) + 1 ≤ n := (p i).isLt
    rw [Nat.cast_sub this]; push_cast; ring
  unfold spearmanPearson
  simp_rw [e]
  have : ∑ i, (rankVal p i - rankMean n) * -(rankVal p i - rankMean n)
      = -∑ i, (rankVal p i - rankMean n) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [this, hS]
  have : (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 ≠ 0 := by positivity
  rw [neg_div, div_self this]

/-! ## Kendall's tau -/

/-- Ordered index pairs `i < j`. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

def concordant {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ p ∈ pairs n,
    if (x p.1 < x p.2 ∧ y p.1 < y p.2) ∨ (x p.2 < x p.1 ∧ y p.2 < y p.1) then (1 : ℝ) else 0

def discordant {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ p ∈ pairs n,
    if (x p.1 < x p.2 ∧ y p.2 < y p.1) ∨ (x p.2 < x p.1 ∧ y p.1 < y p.2) then (1 : ℝ) else 0

def kendallTau {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (concordant x y - discordant x y) / ((n : ℝ) * ((n : ℝ) - 1) / 2)

/-- Exact pair count `n (n - 1) / 2`. -/
theorem card_pairs (n : ℕ) : ((pairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hinj : Function.Injective (fun i : Fin n => ((i : ℕ) : ℝ)) := by
    intro a b h; exact Fin.ext (Nat.cast_injective h)
  rw [← mwU_self_of_injective _ hinj, mwU, pairs, Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Nat.cast_lt, Fin.val_fin_lt]

theorem pairs_card_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  positivity

theorem concordant_nonneg {n : ℕ} (x y : Fin n → ℝ) : 0 ≤ concordant x y :=
  Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num

theorem discordant_nonneg {n : ℕ} (x y : Fin n → ℝ) : 0 ≤ discordant x y :=
  Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num

theorem concordant_add_discordant_le {n : ℕ} (x y : Fin n → ℝ) :
    concordant x y + discordant x y ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [← card_pairs, concordant, discordant, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  push_cast
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with h1 h2 h2
  · exfalso
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩ <;> linarith
  all_goals norm_num

theorem kendallTau_le_one {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) : kendallTau x y ≤ 1 := by
  have hN := pairs_card_pos hn
  unfold kendallTau
  rw [div_le_one hN]
  linarith [concordant_add_discordant_le x y, discordant_nonneg x y]

theorem neg_one_le_kendallTau {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) : -1 ≤ kendallTau x y := by
  have hN := pairs_card_pos hn
  unfold kendallTau
  rw [le_div_iff₀ hN]
  linarith [concordant_add_discordant_le x y, concordant_nonneg x y]

theorem concordant_comm {n : ℕ} (x y : Fin n → ℝ) : concordant x y = concordant y x := by
  unfold concordant
  refine Finset.sum_congr rfl fun p _ => if_congr ?_ rfl rfl
  tauto

theorem discordant_comm {n : ℕ} (x y : Fin n → ℝ) : discordant x y = discordant y x := by
  unfold discordant
  refine Finset.sum_congr rfl fun p _ => if_congr ?_ rfl rfl
  tauto

theorem kendallTau_comm {n : ℕ} (x y : Fin n → ℝ) : kendallTau x y = kendallTau y x := by
  unfold kendallTau; rw [concordant_comm, discordant_comm]

theorem concordant_neg {n : ℕ} (x y : Fin n → ℝ) :
    concordant x (fun i => -y i) = discordant x y := by
  simp only [concordant, discordant, neg_lt_neg_iff]

theorem discordant_neg {n : ℕ} (x y : Fin n → ℝ) :
    discordant x (fun i => -y i) = concordant x y := by
  simp only [concordant, discordant, neg_lt_neg_iff]

theorem kendallTau_neg {n : ℕ} (x y : Fin n → ℝ) :
    kendallTau x (fun i => -y i) = -kendallTau x y := by
  unfold kendallTau; rw [concordant_neg, discordant_neg]; ring

theorem kendallTau_comp_strictMono {n : ℕ} {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (x y : Fin n → ℝ) : kendallTau (f ∘ x) (g ∘ y) = kendallTau x y := by
  simp only [kendallTau, concordant, discordant, Function.comp_apply, hf.lt_iff_lt,
    hg.lt_iff_lt]

/-- Untied identity: every pair is concordant or discordant. -/
theorem concordant_add_discordant_of_injective {n : ℕ} (x y : Fin n → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    concordant x y + discordant x y = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [← card_pairs, concordant, discordant, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  push_cast
  refine Finset.sum_congr rfl fun p hp => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hxne : x p.1 ≠ x p.2 := fun h => (ne_of_lt hlt) (hx h)
  have hyne : y p.1 ≠ y p.2 := fun h => (ne_of_lt hlt) (hy h)
  rcases lt_or_gt_of_ne hxne with ha | ha <;> rcases lt_or_gt_of_ne hyne with hb | hb
  · rw [ite_eq_left (Or.inl ⟨ha, hb⟩), ite_eq_right]; · norm_num
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
  · rw [ite_eq_right, ite_eq_left (Or.inl ⟨ha, hb⟩)]; · norm_num
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
  · rw [ite_eq_right, ite_eq_left (Or.inr ⟨ha, hb⟩)]; · norm_num
    rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith
  · rw [ite_eq_left (Or.inr ⟨ha, hb⟩), ite_eq_right]; · norm_num
    rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith

theorem kendallTau_eq_one_sub_of_injective {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    kendallTau x y = 1 - 4 * discordant x y / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hN := pairs_card_pos hn
  have hC := concordant_add_discordant_of_injective x y hx hy
  have hne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by intro h; linarith
  unfold kendallTau
  rw [show concordant x y = (n : ℝ) * ((n : ℝ) - 1) / 2 - discordant x y by linarith]
  field_simp
  ring

theorem discordant_self {n : ℕ} (x : Fin n → ℝ) : discordant x x = 0 := by
  unfold discordant
  refine Finset.sum_eq_zero fun p _ => ite_eq_right ?_
  rintro (⟨a, b⟩ | ⟨a, b⟩) <;> linarith

theorem kendallTau_self {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : Function.Injective x) :
    kendallTau x x = 1 := by
  rw [kendallTau_eq_one_sub_of_injective hn x x hx hx, discordant_self]; simp

theorem kendallTau_neg_self {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : Function.Injective x) :
    kendallTau x (fun i => -x i) = -1 := by
  rw [kendallTau_neg, kendallTau_self hn x hx]

/-! ## Concrete examples -/

theorem mwU_ex : mwU (![3, 5] : Fin 2 → ℝ) (![1, 2, 4] : Fin 3 → ℝ) = 5 := by
  rw [mwU]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num

theorem mwU_ex_swap : mwU (![1, 2, 4] : Fin 3 → ℝ) (![3, 5] : Fin 2 → ℝ) = 1 := by
  rw [mwU]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num

theorem mwU_ex_add : mwU (![3, 5] : Fin 2 → ℝ) (![1, 2, 4] : Fin 3 → ℝ)
    + mwU (![1, 2, 4] : Fin 3 → ℝ) (![3, 5] : Fin 2 → ℝ) = 6 := by
  rw [mwU_ex, mwU_ex_swap]; norm_num

theorem spearman_ex : spearmanDiff (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1) = 1 / 2 := by
  simp [spearmanDiff, rankVal, Fin.sum_univ_succ, Equiv.swap_apply_of_ne_of_ne]
  norm_num

theorem pairs_three : pairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide

theorem concordant_ex : concordant (![1, 2, 3] : Fin 3 → ℝ) ![2, 1, 3] = 2 := by
  rw [concordant, pairs_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]; norm_num

theorem discordant_ex : discordant (![1, 2, 3] : Fin 3 → ℝ) ![2, 1, 3] = 1 := by
  rw [discordant, pairs_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]; norm_num

theorem kendallTau_ex : kendallTau (![1, 2, 3] : Fin 3 → ℝ) ![2, 1, 3] = 1 / 3 := by
  rw [kendallTau, concordant_ex, discordant_ex]; norm_num

end

end StatKit.RankTests
