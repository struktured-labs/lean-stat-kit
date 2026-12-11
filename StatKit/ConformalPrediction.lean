import Mathlib

/-!
# StatKit.ConformalPrediction: distribution-free split conformal prediction

* **Order statistics** (`kthOrderStat w r = w (Tuple.sort w r)`, 0-based rank `r`), with the
  counting characterisation `le_kthOrderStat_iff`: `x ≤ w₍ᵣ₎ ↔ #{i | w i < x} ≤ r`;
  permutation invariance (`kthOrderStat_comp_perm`), measurability, rank counts
  (`succ_le_card_le_kthOrderStat`, exact for injective tuples).
* **Split conformal deterministic equivalence** (`test_le_cal_iff`): the test score is `≤` the
  `k`-th smallest calibration score iff it is `≤` the `k`-th smallest of all `n + 1` scores.
* **Exchangeability** (`IsExchangeable`) and the symmetry lemmas `measure_ge_of_card_ge`,
  `measure_le_of_card_le` for permutation-equivariant predicates.
* **Exact finite-sample coverage** (`conformal_coverage_card`, `conformal_coverage`): with
  `k = ⌈(1 - α)(n + 1)⌉₊`, `1 ≤ k ≤ n`, `P(test ≤ cal₍ₖ₎) ≥ k / (n + 1) ≥ 1 - α`; with a.s. no
  ties it is exactly `k / (n + 1) < 1 - α + 1 / (n + 1)` (`conformal_coverage_eq_of_noTies`,
  `conformal_coverage_lt_of_noTies`).
* **Floating-point safety** (`abs_kthOrderStat_sub_le`, `fp_conformal_coverage`): scores computed
  within `ε` move every order statistic by at most `ε`; inflating the computed threshold by
  `2ε` preserves `≥ 1 - α` coverage.
* Concrete example: `n = 19`, `α = 1/10` gives `k = 18`, coverage `≥ 9/10`, and `= 9/10 < 19/20`
  without ties.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace StatKit.ConformalPrediction

/-! ## 1. Order statistics -/

/-- The `r`-th smallest entry (0-based rank) of a finite tuple. -/
noncomputable def kthOrderStat {m : ℕ} (w : Fin m → ℝ) (r : Fin m) : ℝ := w (Tuple.sort w r)

/-- Number of entries strictly below `x`. -/
noncomputable def countLt {m : ℕ} (w : Fin m → ℝ) (x : ℝ) : ℕ :=
  (univ.filter fun i => w i < x).card

theorem kthOrderStat_monotone {m : ℕ} (w : Fin m → ℝ) : Monotone (kthOrderStat w) :=
  Tuple.monotone_sort w

theorem countLt_comp_perm {m : ℕ} (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (x : ℝ) :
    countLt (w ∘ σ) x = countLt w x := by
  unfold countLt
  exact Finset.card_equiv σ (by intro i; simp)

/-- **Counting characterisation** of the order statistic. -/
theorem le_kthOrderStat_iff {m : ℕ} (w : Fin m → ℝ) (r : Fin m) (x : ℝ) :
    x ≤ kthOrderStat w r ↔ countLt w x ≤ r := by
  have hs : Monotone (w ∘ Tuple.sort w) := Tuple.monotone_sort w
  rw [← countLt_comp_perm w (Tuple.sort w) x]
  unfold kthOrderStat countLt
  constructor
  · intro h
    calc (univ.filter fun i => (w ∘ Tuple.sort w) i < x).card ≤ (Finset.Iio r).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          rw [Finset.mem_Iio]
          by_contra hjr
          push Not at hjr
          have := hs hjr
          simp only [Function.comp] at this hj
          linarith
      _ = r := Fin.card_Iio r
  · intro h
    by_contra hlt
    push Not at hlt
    have : (Finset.Iic r).card ≤ (univ.filter fun i => (w ∘ Tuple.sort w) i < x).card := by
      apply Finset.card_le_card
      intro j hj
      rw [Finset.mem_Iic] at hj
      simp only [mem_filter, mem_univ, true_and]
      exact lt_of_le_of_lt (hs hj) hlt
    rw [Fin.card_Iic] at this
    omega

theorem countLt_kthOrderStat_le {m : ℕ} (w : Fin m → ℝ) (r : Fin m) :
    countLt w (kthOrderStat w r) ≤ r :=
  (le_kthOrderStat_iff w r _).1 le_rfl

/-- Order statistics are permutation invariant. -/
theorem kthOrderStat_comp_perm {m : ℕ} (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (r : Fin m) :
    kthOrderStat (w ∘ σ) r = kthOrderStat w r := by
  apply le_antisymm
  · have := countLt_kthOrderStat_le (w ∘ σ) r
    rw [countLt_comp_perm] at this
    exact (le_kthOrderStat_iff w r _).2 this
  · have := countLt_kthOrderStat_le w r
    rw [← countLt_comp_perm w σ] at this
    exact (le_kthOrderStat_iff (w ∘ σ) r _).2 this

/-- At least `r + 1` entries are `≤` the `r`-th order statistic. -/
theorem succ_le_card_le_kthOrderStat {m : ℕ} (w : Fin m → ℝ) (r : Fin m) :
    r.val + 1 ≤ (univ.filter fun i => w i ≤ kthOrderStat w r).card := by
  have hs := Tuple.monotone_sort w
  calc r.val + 1 = ((Finset.Iic r).map (Tuple.sort w).toEmbedding).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro i hi
      simp only [mem_map, mem_Iic, Equiv.toEmbedding_apply] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      simp only [mem_filter, mem_univ, true_and]
      exact hs hj

/-- Without ties, **exactly** `r + 1` entries are `≤` the `r`-th order statistic. -/
theorem card_le_kthOrderStat_of_injective {m : ℕ} (w : Fin m → ℝ) (hw : Function.Injective w)
    (r : Fin m) : (univ.filter fun i => w i ≤ kthOrderStat w r).card = r.val + 1 := by
  have hs : StrictMono (w ∘ Tuple.sort w) :=
    (Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Tuple.sort w).injective)
  have e : (univ.filter fun i => w i ≤ kthOrderStat w r) =
      (Finset.Iic r).map (Tuple.sort w).toEmbedding := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_Iic, Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨(Tuple.sort w).symm i, ?_, by simp⟩
      have : (w ∘ Tuple.sort w) ((Tuple.sort w).symm i) ≤ (w ∘ Tuple.sort w) r := by
        simpa [kthOrderStat] using h
      exact hs.le_iff_le.1 this
    · rintro ⟨j, hj, rfl⟩
      exact hs.monotone hj
  rw [e]
  simp

theorem measurableSet_countLt_le {m : ℕ} (r : ℕ) (x : ℝ) :
    MeasurableSet {w : Fin m → ℝ | countLt w x ≤ r} := by
  have hm : Measurable fun w : Fin m → ℝ => countLt w x := by
    have e : (fun w : Fin m → ℝ => countLt w x) = fun w => ∑ i, if w i < x then 1 else 0 := by
      funext w
      unfold countLt
      rw [Finset.card_filter]
    rw [e]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  exact hm (MeasurableSet.of_discrete (s := Set.Iic r))

theorem measurable_kthOrderStat {m : ℕ} (r : Fin m) :
    Measurable fun w : Fin m → ℝ => kthOrderStat w r := by
  refine measurable_of_Ici fun x => ?_
  have e : (fun w : Fin m → ℝ => kthOrderStat w r) ⁻¹' Set.Ici x = {w | countLt w x ≤ r} := by
    ext w
    simp [le_kthOrderStat_iff]
  rw [e]
  exact measurableSet_countLt_le _ _

/-! ## 2. Split conformal deterministic equivalence -/

theorem countLt_last {n : ℕ} (v : Fin (n + 1) → ℝ) :
    countLt v (v (Fin.last n)) = countLt (fun i : Fin n => v i.castSucc) (v (Fin.last n)) := by
  unfold countLt
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp

/-- **Split conformal equivalence**: the test score is below the `(r+1)`-th smallest calibration
score iff it is below the `(r+1)`-th smallest of all `n + 1` scores (`r < n`). -/
theorem test_le_cal_iff {n : ℕ} (v : Fin (n + 1) → ℝ) (r : ℕ) (hr : r < n) :
    v (Fin.last n) ≤ kthOrderStat (fun i : Fin n => v i.castSucc) ⟨r, hr⟩ ↔
      v (Fin.last n) ≤ kthOrderStat v ⟨r, by omega⟩ := by
  rw [le_kthOrderStat_iff, le_kthOrderStat_iff, countLt_last]

/-- Dual counting characterisation: `w₍ᵣ₎ ≤ x ↔ r + 1 ≤ #{i | w i ≤ x}`. -/
theorem kthOrderStat_le_iff {m : ℕ} (w : Fin m → ℝ) (r : Fin m) (x : ℝ) :
    kthOrderStat w r ≤ x ↔ r.val + 1 ≤ (univ.filter fun i => w i ≤ x).card := by
  constructor
  · intro h
    refine le_trans (succ_le_card_le_kthOrderStat w r) (Finset.card_le_card ?_)
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    linarith
  · intro h
    by_contra hlt
    push Not at hlt
    have h0 := countLt_kthOrderStat_le w r
    unfold countLt at h0
    have : (univ.filter fun i => w i ≤ x).card ≤
        (univ.filter fun i => w i < kthOrderStat w r).card := by
      apply Finset.card_le_card
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      linarith
    omega

/-- Sanity check of the equivalence on calibration `c = (1, 5)`, test `3`, `k = 2`:
`c₍₂₎ = 5` and the combined `(1, 5, 3)` has `v₍₂₎ = 3`; `3 ≤ 5` and `3 ≤ 3`. -/
theorem test_le_cal_example :
    kthOrderStat ![(1 : ℝ), 5, 3] 1 = 3 ∧ kthOrderStat ![(1 : ℝ), 5] 1 = 5 := by
  constructor <;> apply le_antisymm
  · rw [kthOrderStat_le_iff, Finset.card_filter, Fin.sum_univ_three]; norm_num
  · rw [le_kthOrderStat_iff, countLt, Finset.card_filter, Fin.sum_univ_three]; norm_num
  · rw [kthOrderStat_le_iff, Finset.card_filter, Fin.sum_univ_two]; norm_num
  · rw [le_kthOrderStat_iff, countLt, Finset.card_filter, Fin.sum_univ_two]; norm_num

/-! ## 3. Exchangeability and the symmetry lemma -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exchangeability of `n + 1` real scores: the joint law is invariant under permutations. -/
def IsExchangeable {n : ℕ} (μ : Measure Ω) (S : Fin (n + 1) → Ω → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin (n + 1)), ∀ A : Set (Fin (n + 1) → ℝ), MeasurableSet A →
    μ {ω | (fun i => S (σ i) ω) ∈ A} = μ {ω | (fun i => S i ω) ∈ A}

/-- Exchangeability from the push-forward formulation. -/
theorem isExchangeable_of_map {n : ℕ} {μ : Measure Ω} {S : Fin (n + 1) → Ω → ℝ}
    (hS : ∀ i, Measurable (S i))
    (h : ∀ σ : Equiv.Perm (Fin (n + 1)),
      μ.map (fun ω i => S (σ i) ω) = μ.map (fun ω i => S i ω)) :
    IsExchangeable μ S := by
  intro σ A hA
  have h1 : μ.map (fun ω i => S (σ i) ω) A = μ.map (fun ω i => S i ω) A := by rw [h σ]
  rwa [Measure.map_apply (measurable_pi_iff.2 fun i => hS (σ i)) hA,
    Measure.map_apply (measurable_pi_iff.2 hS) hA] at h1

/-- A predicate on (score vector, index) commuting with permutations. -/
def IsEquivariant {n : ℕ} (P : (Fin (n + 1) → ℝ) → Fin (n + 1) → Prop) : Prop :=
  ∀ (v : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)),
    P (v ∘ σ) i ↔ P v (σ i)

section Symmetry

variable {n : ℕ} {μ : Measure Ω} {S : Fin (n + 1) → Ω → ℝ}
  {P : (Fin (n + 1) → ℝ) → Fin (n + 1) → Prop} [∀ v, DecidablePred (P v)]

omit [∀ v, DecidablePred (P v)] in
/-- Under exchangeability, `μ {P (S ·) i}` does not depend on `i`. -/
theorem measure_eq_of_equivariant (hX : IsExchangeable μ S) (hP : IsEquivariant P)
    (hPm : ∀ i, MeasurableSet {v | P v i}) (i j : Fin (n + 1)) :
    μ {ω | P (fun l => S l ω) i} = μ {ω | P (fun l => S l ω) j} := by
  have h := hX (Equiv.swap i j) {v | P v i} (hPm i)
  have e : {ω | (fun l => S (Equiv.swap i j l) ω) ∈ {v | P v i}} =
      {ω | P (fun l => S l ω) j} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have := hP (fun l => S l ω) (Equiv.swap i j) i
    simp only [Equiv.swap_apply_left] at this
    exact this
  rw [e] at h
  exact h.symm

theorem sum_measure_eq_lintegral_card (hS : ∀ i, Measurable (S i))
    (hPm : ∀ i, MeasurableSet {v | P v i}) :
    ∑ i, μ {ω | P (fun l => S l ω) i} =
      ∫⁻ ω, ((univ.filter (P (fun l => S l ω))).card : ℝ≥0∞) ∂μ := by
  have hvec : Measurable (fun ω (l : Fin (n + 1)) => S l ω) := measurable_pi_iff.2 hS
  have hE : ∀ i, MeasurableSet {ω | P (fun l => S l ω) i} := fun i => hvec (hPm i)
  have hcard : ∀ ω, ((univ.filter (P (fun l => S l ω))).card : ℝ≥0∞) =
      ∑ i, {ω | P (fun l => S l ω) i}.indicator 1 ω := by
    intro ω
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  simp_rw [hcard]
  rw [lintegral_finsetSum _ (fun i _ => measurable_one.indicator (hE i))]
  simp_rw [lintegral_indicator_one (hE _)]

/-- **Symmetry lower bound**: if a.s. at least `k` indices satisfy the equivariant predicate,
then every index (e.g. the test point) satisfies it with probability `≥ k / (n + 1)`. -/
theorem measure_ge_of_card_ge [IsProbabilityMeasure μ] (hX : IsExchangeable μ S)
    (hP : IsEquivariant P) (hS : ∀ i, Measurable (S i)) (hPm : ∀ i, MeasurableSet {v | P v i})
    {k : ℕ} (hk : ∀ᵐ ω ∂μ, k ≤ (univ.filter (P (fun l => S l ω))).card) (j : Fin (n + 1)) :
    ENNReal.ofReal ((k : ℝ) / (n + 1)) ≤ μ {ω | P (fun l => S l ω) j} := by
  have hsum := sum_measure_eq_lintegral_card (μ := μ) hS hPm
  rw [Finset.sum_congr rfl (fun i _ => measure_eq_of_equivariant hX hP hPm i j),
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hge : (k : ℝ≥0∞) ≤ ∫⁻ ω, ((univ.filter (P (fun l => S l ω))).card : ℝ≥0∞) ∂μ := by
    calc (k : ℝ≥0∞) = ∫⁻ _, (k : ℝ≥0∞) ∂μ := by simp
      _ ≤ _ := lintegral_mono_ae (hk.mono fun ω h => by exact_mod_cast h)
  rw [← hsum] at hge
  have e : ((k : ℝ) / (n + 1)) = ((k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
  exact ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact_mod_cast hge)

/-- **Symmetry upper bound**: if a.s. at most `k` indices satisfy the equivariant predicate,
then every index satisfies it with probability `≤ k / (n + 1)`. -/
theorem measure_le_of_card_le [IsProbabilityMeasure μ] (hX : IsExchangeable μ S)
    (hP : IsEquivariant P) (hS : ∀ i, Measurable (S i)) (hPm : ∀ i, MeasurableSet {v | P v i})
    {k : ℕ} (hk : ∀ᵐ ω ∂μ, (univ.filter (P (fun l => S l ω))).card ≤ k) (j : Fin (n + 1)) :
    μ {ω | P (fun l => S l ω) j} ≤ ENNReal.ofReal ((k : ℝ) / (n + 1)) := by
  have hsum := sum_measure_eq_lintegral_card (μ := μ) hS hPm
  rw [Finset.sum_congr rfl (fun i _ => measure_eq_of_equivariant hX hP hPm i j),
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hle : ∫⁻ ω, ((univ.filter (P (fun l => S l ω))).card : ℝ≥0∞) ∂μ ≤ (k : ℝ≥0∞) := by
    calc _ ≤ ∫⁻ _, (k : ℝ≥0∞) ∂μ := lintegral_mono_ae (hk.mono fun ω h => by exact_mod_cast h)
      _ = k := by simp
  rw [← hsum] at hle
  have e : ((k : ℝ) / (n + 1)) = ((k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp))]
  rw [mul_comm]
  exact_mod_cast hle

end Symmetry

/-! ## 4. Exact finite-sample split conformal coverage -/

section Coverage

variable {n : ℕ} {μ : Measure Ω} {S : Fin (n + 1) → Ω → ℝ}

/-- The full-sample rank predicate: score `i` is at most the `(r+1)`-th smallest score. -/
noncomputable def rankPred (r : Fin (n + 1)) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Prop :=
  v i ≤ kthOrderStat v r

noncomputable instance (r : Fin (n + 1)) (v : Fin (n + 1) → ℝ) : DecidablePred (rankPred r v) :=
  fun i => inferInstanceAs (Decidable (v i ≤ kthOrderStat v r))

theorem rankPred_equivariant (r : Fin (n + 1)) : IsEquivariant (rankPred r) := by
  intro v σ i
  simp only [rankPred, kthOrderStat_comp_perm, Function.comp]

theorem rankPred_measurable (r : Fin (n + 1)) (i : Fin (n + 1)) :
    MeasurableSet {v | rankPred r v i} :=
  measurableSet_le (measurable_pi_apply i) (measurable_kthOrderStat r)

omit [MeasurableSpace Ω] in
theorem rankPred_event {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    {ω | rankPred ⟨k - 1, by omega⟩ (fun l => S l ω) (Fin.last n)} =
      {ω | S (Fin.last n) ω ≤
        kthOrderStat (fun i : Fin n => S i.castSucc ω) ⟨k - 1, by omega⟩} := by
  ext ω
  simp only [Set.mem_ofPred_eq, rankPred]
  exact (test_le_cal_iff (fun l => S l ω) (k - 1) (by omega)).symm

/-- **Split conformal coverage, rank form**: `P(test ≤ cal₍ₖ₎) ≥ k / (n + 1)`. -/
theorem conformal_coverage_card [IsProbabilityMeasure μ] (hX : IsExchangeable μ S)
    (hS : ∀ i, Measurable (S i)) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ENNReal.ofReal ((k : ℝ) / (n + 1)) ≤
      μ {ω | S (Fin.last n) ω ≤
        kthOrderStat (fun i : Fin n => S i.castSucc ω) ⟨k - 1, by omega⟩} := by
  rw [← rankPred_event hk1 hkn]
  refine measure_ge_of_card_ge hX (rankPred_equivariant _) hS (rankPred_measurable _)
    (Filter.Eventually.of_forall fun ω => ?_) (Fin.last n)
  have := succ_le_card_le_kthOrderStat (fun l => S l ω) ⟨k - 1, by omega⟩
  have e : (univ.filter (rankPred ⟨k - 1, by omega⟩ (fun l => S l ω))).card =
      (univ.filter fun i => S i ω ≤ kthOrderStat (fun l => S l ω) ⟨k - 1, by omega⟩).card := rfl
  simp only at this
  omega

/-- **Split conformal coverage**: with `k = ⌈(1 - α)(n + 1)⌉₊ ∈ [1, n]`,
`P(test ≤ cal₍ₖ₎) ≥ 1 - α`. -/
theorem conformal_coverage [IsProbabilityMeasure μ] (hX : IsExchangeable μ S)
    (hS : ∀ i, Measurable (S i)) {α : ℝ} {k : ℕ} (hk : k = ⌈(1 - α) * (n + 1)⌉₊)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ENNReal.ofReal (1 - α) ≤
      μ {ω | S (Fin.last n) ω ≤
        kthOrderStat (fun i : Fin n => S i.castSucc ω) ⟨k - 1, by omega⟩} := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (conformal_coverage_card hX hS hk1 hkn)
  rw [le_div_iff₀ (by positivity), hk]
  exact Nat.le_ceil _

/-- **No ties ⇒ exact coverage** `k / (n + 1)`. -/
theorem conformal_coverage_eq_of_noTies [IsProbabilityMeasure μ] (hX : IsExchangeable μ S)
    (hS : ∀ i, Measurable (S i)) (hinj : ∀ᵐ ω ∂μ, Function.Injective fun i => S i ω)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    μ {ω | S (Fin.last n) ω ≤
        kthOrderStat (fun i : Fin n => S i.castSucc ω) ⟨k - 1, by omega⟩} =
      ENNReal.ofReal ((k : ℝ) / (n + 1)) := by
  refine le_antisymm ?_ (conformal_coverage_card hX hS hk1 hkn)
  rw [← rankPred_event hk1 hkn]
  refine measure_le_of_card_le hX (rankPred_equivariant _) hS (rankPred_measurable _)
    (hinj.mono fun ω hω => ?_) (Fin.last n)
  have := card_le_kthOrderStat_of_injective (fun l => S l ω) hω ⟨k - 1, by omega⟩
  have e : (univ.filter (rankPred ⟨k - 1, by omega⟩ (fun l => S l ω))).card =
      (univ.filter fun i => S i ω ≤ kthOrderStat (fun l => S l ω) ⟨k - 1, by omega⟩).card := rfl
  simp only at this
  omega

/-- **No ties ⇒ coverage is not conservative by more than `1 / (n + 1)`**. -/
theorem conformal_coverage_lt_of_noTies [IsProbabilityMeasure μ] (hX : IsExchangeable μ S)
    (hS : ∀ i, Measurable (S i)) (hinj : ∀ᵐ ω ∂μ, Function.Injective fun i => S i ω)
    {α : ℝ} {k : ℕ} (hk : k = ⌈(1 - α) * (n + 1)⌉₊) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    μ {ω | S (Fin.last n) ω ≤
        kthOrderStat (fun i : Fin n => S i.castSucc ω) ⟨k - 1, by omega⟩} <
      ENNReal.ofReal (1 - α + 1 / (n + 1)) := by
  rw [conformal_coverage_eq_of_noTies hX hS hinj hk1 hkn]
  have hpos : (0 : ℝ) < (1 - α) * (n + 1) := by
    have : 0 < ⌈(1 - α) * (n + 1)⌉₊ := by omega
    exact Nat.ceil_pos.1 this
  have hlt : (k : ℝ) < (1 - α) * (n + 1) + 1 := by
    rw [hk]; exact Nat.ceil_lt_add_one hpos.le
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hdiv : (k : ℝ) / (n + 1) < 1 - α + 1 / (n + 1) := by
    rw [div_lt_iff₀ hn]
    calc (k : ℝ) < (1 - α) * (n + 1) + 1 := hlt
      _ = (1 - α + 1 / (n + 1)) * (n + 1) := by field_simp
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hdiv)).2 hdiv

end Coverage

/-! ## 5. Floating-point-safe conformal quantile -/

theorem kthOrderStat_sub_le {m : ℕ} (w ŵ : Fin m → ℝ) {ε : ℝ} (h : ∀ i, |ŵ i - w i| ≤ ε)
    (r : Fin m) : kthOrderStat w r - ε ≤ kthOrderStat ŵ r := by
  rw [le_kthOrderStat_iff]
  have h0 := countLt_kthOrderStat_le w r
  unfold countLt at h0 ⊢
  refine le_trans (Finset.card_le_card ?_) h0
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  have := abs_le.1 (h i)
  linarith

/-- Perturbing every score by at most `ε` moves every order statistic by at most `ε`. -/
theorem abs_kthOrderStat_sub_le {m : ℕ} (w ŵ : Fin m → ℝ) {ε : ℝ} (h : ∀ i, |ŵ i - w i| ≤ ε)
    (r : Fin m) : |kthOrderStat ŵ r - kthOrderStat w r| ≤ ε := by
  have h1 := kthOrderStat_sub_le w ŵ h r
  have h2 := kthOrderStat_sub_le ŵ w (fun i => by rw [abs_sub_comm]; exact h i) r
  rw [abs_le]
  constructor <;> linarith

/-- Deterministic FP safety: true coverage of the exact threshold implies coverage of the
computed threshold inflated by `2ε`. -/
theorem fp_safe_le {n : ℕ} (S Ŝ : Fin (n + 1) → ℝ) {ε : ℝ} (h : ∀ i, |Ŝ i - S i| ≤ ε)
    (r : Fin n) (hc : S (Fin.last n) ≤ kthOrderStat (fun i : Fin n => S i.castSucc) r) :
    Ŝ (Fin.last n) ≤ kthOrderStat (fun i : Fin n => Ŝ i.castSucc) r + 2 * ε := by
  have hq := abs_le.1 (abs_kthOrderStat_sub_le (fun i : Fin n => S i.castSucc)
    (fun i : Fin n => Ŝ i.castSucc) (fun i => h i.castSucc) r)
  have ht := abs_le.1 (h (Fin.last n))
  linarith

/-- **FP-safe split conformal coverage**: computed scores within `ε` of the exact ones and a
`2ε`-inflated computed threshold keep coverage `≥ 1 - α`. -/
theorem fp_conformal_coverage {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Fin (n + 1) → Ω → ℝ} (hX : IsExchangeable μ S) (hS : ∀ i, Measurable (S i))
    (Ŝ : Fin (n + 1) → Ω → ℝ) {ε : ℝ} (hε : ∀ᵐ ω ∂μ, ∀ i, |Ŝ i ω - S i ω| ≤ ε)
    {α : ℝ} {k : ℕ} (hk : k = ⌈(1 - α) * (n + 1)⌉₊) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ENNReal.ofReal (1 - α) ≤
      μ {ω | Ŝ (Fin.last n) ω ≤
        kthOrderStat (fun i : Fin n => Ŝ i.castSucc ω) ⟨k - 1, by omega⟩ + 2 * ε} := by
  refine le_trans (conformal_coverage hX hS hk hk1 hkn) (measure_mono_ae ?_)
  filter_upwards [hε] with ω hω hmem
  exact fp_safe_le (fun i => S i ω) (fun i => Ŝ i ω) hω _ hmem

/-! ## 6. Concrete example: `n = 19`, `α = 1/10` -/

theorem example_k : ⌈(1 - 1 / 10 : ℝ) * ((19 : ℕ) + 1)⌉₊ = 18 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

theorem example_coverage {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Fin 20 → Ω → ℝ}
    (hX : IsExchangeable μ S) (hS : ∀ i, Measurable (S i)) :
    ENNReal.ofReal (9 / 10) ≤
      μ {ω | S (Fin.last 19) ω ≤ kthOrderStat (fun i : Fin 19 => S i.castSucc ω) ⟨17, by norm_num⟩} := by
  have h := conformal_coverage (n := 19) hX hS (α := 1 / 10) example_k.symm (by norm_num)
    (by norm_num)
  calc ENNReal.ofReal (9 / 10) = ENNReal.ofReal (1 - 1 / 10) := by norm_num
    _ ≤ _ := h

theorem example_coverage_noTies {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Fin 20 → Ω → ℝ}
    (hX : IsExchangeable μ S) (hS : ∀ i, Measurable (S i))
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun i => S i ω) :
    μ {ω | S (Fin.last 19) ω ≤ kthOrderStat (fun i : Fin 19 => S i.castSucc ω) ⟨17, by norm_num⟩} =
        ENNReal.ofReal (9 / 10) ∧
      μ {ω | S (Fin.last 19) ω ≤ kthOrderStat (fun i : Fin 19 => S i.castSucc ω) ⟨17, by norm_num⟩} <
        ENNReal.ofReal (19 / 20) := by
  have h := conformal_coverage_eq_of_noTies (n := 19) hX hS hinj (k := 18) (by norm_num)
    (by norm_num)
  have e : ENNReal.ofReal (((18 : ℕ) : ℝ) / ((19 : ℕ) + 1)) = ENNReal.ofReal (9 / 10) := by
    norm_num
  rw [e] at h
  refine ⟨h, ?_⟩
  rw [h, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

end StatKit.ConformalPrediction
