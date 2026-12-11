import Mathlib

/-!
# StatKit.EmpiricalCDF: empirical CDF, Kolmogorov-Smirnov distance, finite-sample KS bounds

Sample `x : Fin n → ℝ`.
* `ecdf x t = #{xᵢ ≤ t}/n`, `ecdfLeft x t = #{xᵢ < t}/n`: `ecdf_nonneg`, `ecdf_le_one`,
  `ecdf_mono`, `ecdfLeft_le_ecdf`, `ecdf_eq_zero_of_lt_all`, `ecdf_eq_one_of_all_le`.
* Independent `X : Fin n → Ω → ℝ` with common `F t = μ.real {Xᵢ ≤ t}`: `ecdf_expectation`
  (`E F̂ₙ(t) = F(t)`), `ecdf_variance` (`= F(1-F)/n`, independence via `iIndepFun`),
  `ecdf_variance_le` (`≤ 1/(4n)`), `ecdf_hoeffding` (`P(|F̂ₙ(t) - F(t)| ≥ ε) ≤ 2 exp(-2nε²)`,
  Mathlib's sub-Gaussian Hoeffding for the centred indicators).
* `ksDist F G = sSup_t |F t - G t|` on `UnitBounded` functions: `ksDist_nonneg`,
  `ksDist_le_one`, `ksDist_comm`, `ksDist_triangle`, `abs_sub_le_ksDist`, `ksDist_le_iff`,
  `ksDist_eq_zero_iff`.
* Exact finite reduction: `ksSampleMax x F = max_i max |F̂(xᵢ) - F(xᵢ)| |F̂(xᵢ⁻) - F(xᵢ)|`;
  `ksDist_ecdf_le_sampleMax` (monotone `F ∈ [0,1]`), `ksDist_ecdf_eq_sampleMax` (continuous `F`).
* `ksDist_le_of_grid`: a `δ`-quantile grid of monotone `F` with `|G - F| ≤ η` on the grid gives
  `ksDist G F ≤ η + δ` for any monotone `G ∈ [0,1]`; `ecdf_uniform_ks_tail`
  (`P(ksDist F̂ₙ F > ε) ≤ 2m exp(-nε²/2)` for an `ε/2`-grid of size `m`, union bound);
  `fp_ks_band` (FP ECDF within `tol` ⇒ KS distance grows by at most `tol`).
* Example: `x3 = (0, 1, 2)` vs `fUnif` (`Uniform[0,2]` CDF): `ex_ksSampleMax`, `ex_ksDist`
  (both `= 1/3`).

Not covered: the DKW inequality with its sharp constant, asymptotic Kolmogorov distribution,
existence of quantile grids for arbitrary CDFs (supplied as a hypothesis), two-sample KS.
-/

namespace StatKit.EmpiricalCDF
open Finset Real MeasureTheory ProbabilityTheory Filter Topology

variable {n : ℕ}

/-! ## Empirical CDF -/

/-- Empirical CDF `F̂ₙ(t) = #{i | xᵢ ≤ t} / n`. -/
noncomputable def ecdf (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((Finset.univ.filter (fun i : Fin n => x i ≤ t)).card : ℝ) / n

/-- Left limit `F̂ₙ(t⁻) = #{i | xᵢ < t} / n`. -/
noncomputable def ecdfLeft (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((Finset.univ.filter (fun i : Fin n => x i < t)).card : ℝ) / n

theorem ecdf_eq_sum (x : Fin n → ℝ) (t : ℝ) :
    ecdf x t = (∑ i, if x i ≤ t then (1 : ℝ) else 0) / n := by
  rw [ecdf, Finset.card_filter]; push_cast; rfl

theorem ecdfLeft_eq_sum (x : Fin n → ℝ) (t : ℝ) :
    ecdfLeft x t = (∑ i, if x i < t then (1 : ℝ) else 0) / n := by
  rw [ecdfLeft, Finset.card_filter]; push_cast; rfl

theorem ecdf_nonneg (x : Fin n → ℝ) (t : ℝ) : 0 ≤ ecdf x t := by
  unfold ecdf; positivity

theorem ecdfLeft_nonneg (x : Fin n → ℝ) (t : ℝ) : 0 ≤ ecdfLeft x t := by
  unfold ecdfLeft; positivity

theorem card_filter_le_n (p : Fin n → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) ≤ n := by
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

theorem ecdf_le_one (x : Fin n → ℝ) (t : ℝ) : ecdf x t ≤ 1 :=
  div_le_one_of_le₀ (card_filter_le_n _) (Nat.cast_nonneg n)

theorem ecdfLeft_le_one (x : Fin n → ℝ) (t : ℝ) : ecdfLeft x t ≤ 1 :=
  div_le_one_of_le₀ (card_filter_le_n _) (Nat.cast_nonneg n)

theorem ecdf_mono (x : Fin n → ℝ) : Monotone (ecdf x) := by
  intro a b hab
  unfold ecdf
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_le_card (fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => h.trans hab)

theorem ecdfLeft_le_ecdf (x : Fin n → ℝ) (t : ℝ) : ecdfLeft x t ≤ ecdf x t := by
  unfold ecdf ecdfLeft
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_le_card (fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact le_of_lt)

theorem ecdf_eq_zero_of_lt_all (x : Fin n → ℝ) {t : ℝ} (h : ∀ i, t < x i) : ecdf x t = 0 := by
  rw [ecdf, Finset.filter_false_of_mem (fun i _ => not_le.2 (h i))]; simp

theorem ecdf_eq_one_of_all_le (hn : 0 < n) (x : Fin n → ℝ) {t : ℝ} (h : ∀ i, x i ≤ t) :
    ecdf x t = 1 := by
  rw [ecdf, Finset.filter_true_of_mem (fun i _ => h i), Finset.card_univ, Fintype.card_fin]
  exact div_self (by exact_mod_cast hn.ne')

/-- `ecdf` sandwich: `0 ≤ F̂ ≤ 1`. -/
theorem ecdf_mem_unit (x : Fin n → ℝ) (t : ℝ) : 0 ≤ ecdf x t ∧ ecdf x t ≤ 1 :=
  ⟨ecdf_nonneg x t, ecdf_le_one x t⟩

/-! ## Pointwise mean, variance and Hoeffding tail -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Indicator of `{x ≤ t}` as a real function. -/
noncomputable def ind (t : ℝ) : ℝ → ℝ := (Set.Iic t).indicator 1

theorem ind_apply (t y : ℝ) : ind t y = if y ≤ t then 1 else 0 := by
  simp [ind, Set.indicator_apply]

theorem measurable_ind (t : ℝ) : Measurable (ind t) :=
  (measurable_const.indicator measurableSet_Iic)

theorem ind_mem (t y : ℝ) : ind t y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ind_apply]; split_ifs <;> norm_num

omit [MeasurableSpace Ω] in
theorem ecdf_eq_avg_ind (X : Fin n → Ω → ℝ) (t : ℝ) (ω : Ω) :
    ecdf (fun i => X i ω) t = (1 / n : ℝ) * ∑ i, ind t (X i ω) := by
  rw [ecdf_eq_sum]; simp only [ind_apply]; ring

theorem integral_ind [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) (t : ℝ) :
    ∫ ω, ind t (Y ω) ∂μ = μ.real {ω | Y ω ≤ t} := by
  have : (fun ω => ind t (Y ω)) = (Y ⁻¹' Set.Iic t).indicator 1 := by
    funext ω
    by_cases h : Y ω ≤ t
    · simp only [ind_apply, h, ↓reduceIte]; rw [Set.indicator_of_mem (show ω ∈ Y ⁻¹' Set.Iic t from h)]; rfl
    · simp only [ind_apply, h, ↓reduceIte]; rw [Set.indicator_of_notMem (show ω ∉ Y ⁻¹' Set.Iic t from h)]
  rw [this, integral_indicator_one (hY measurableSet_Iic)]
  rfl

theorem integrable_ind [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) (t : ℝ) :
    Integrable (fun ω => ind t (Y ω)) μ :=
  Integrable.of_mem_Icc 0 1 ((measurable_ind t).comp hY).aemeasurable
    (Eventually.of_forall fun ω => ind_mem t (Y ω))

/-- **Unbiasedness**: `E[F̂ₙ(t)] = F(t)`. -/
theorem ecdf_expectation [IsProbabilityMeasure μ] (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {F : ℝ → ℝ} (t : ℝ) (hF : ∀ i, μ.real {ω | X i ω ≤ t} = F t) :
    ∫ ω, ecdf (fun i => X i ω) t ∂μ = F t := by
  simp_rw [ecdf_eq_avg_ind]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_ind (hX i) t)]
  simp_rw [integral_ind (hX _) t, hF]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem variance_ind [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) (t : ℝ) :
    Var[fun ω => ind t (Y ω); μ] = μ.real {ω | Y ω ≤ t} * (1 - μ.real {ω | Y ω ≤ t}) := by
  have hm : MemLp (fun ω => ind t (Y ω)) 2 μ :=
    MemLp.of_bound ((measurable_ind t).comp hY).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        have := ind_mem t (Y ω)
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])
  rw [variance_eq_sub hm]
  have hsq : (fun ω => ind t (Y ω)) ^ 2 = fun ω => ind t (Y ω) := by
    funext ω; simp only [Pi.pow_apply, ind_apply]; split_ifs <;> norm_num
  rw [hsq, integral_ind hY t]
  ring

/-- **Variance**: `Var[F̂ₙ(t)] = F(t)(1 - F(t))/n` for independent samples. -/
theorem ecdf_variance [IsProbabilityMeasure μ] (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {F : ℝ → ℝ} (t : ℝ)
    (hF : ∀ i, μ.real {ω | X i ω ≤ t} = F t) :
    Var[fun ω => ecdf (fun i => X i ω) t; μ] = F t * (1 - F t) / n := by
  simp_rw [ecdf_eq_avg_ind]
  rw [variance_const_mul]
  have hsum : (fun ω => ∑ i, ind t (X i ω)) = ∑ i, (fun ω => ind t (X i ω)) := by
    funext ω; simp
  have hI : iIndepFun (fun i => ind t ∘ X i) μ := hind.comp (fun _ => ind t) (fun _ => measurable_ind t)
  rw [hsum, IndepFun.variance_sum]
  · simp_rw [variance_ind (hX _) t, hF]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  · intro i _
    exact MemLp.of_bound ((measurable_ind t).comp (hX i)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        have := ind_mem t (X i ω)
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])
  · intro i _ j _ hij
    exact hI.indepFun hij

theorem ecdf_variance_le [IsProbabilityMeasure μ] (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {F : ℝ → ℝ} (t : ℝ)
    (hF : ∀ i, μ.real {ω | X i ω ≤ t} = F t) :
    Var[fun ω => ecdf (fun i => X i ω) t; μ] ≤ 1 / (4 * n) := by
  rw [ecdf_variance hn hX hind t hF]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ hn' (by positivity)]
  nlinarith [sq_nonneg (F t - 1 / 2)]

/-- One-sided Hoeffding for the empirical CDF. -/
theorem ecdf_hoeffding_upper [IsProbabilityMeasure μ] (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {F : ℝ → ℝ} (t : ℝ)
    (hF : ∀ i, μ.real {ω | X i ω ≤ t} = F t) (s : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hs : s = 1 ∨ s = -1) :
    μ.real {ω | ε ≤ s * (ecdf (fun i => X i ω) t - F t)} ≤ Real.exp (-2 * n * ε ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Z : Fin n → Ω → ℝ := fun i ω => s * (ind t (X i ω) - F t) with hZ
  have hZind : iIndepFun Z μ :=
    hind.comp (fun _ y => s * (ind t y - F t)) (fun _ => measurable_const.mul ((measurable_ind t).sub measurable_const))
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Z i) (1 / 4) μ := by
    intro i _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) ((measurable_ind t).comp (hX i)).aemeasurable
      (Eventually.of_forall fun ω => ind_mem t (X i ω))
    have hmean : μ[fun ω => ind t (X i ω)] = F t := by
      have := integral_ind (μ := μ) (hX i) t
      rw [hF] at this; exact this
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by
      ext; push_cast; norm_num
    rw [hc] at h
    simp only [Function.comp, hmean] at h
    rcases hs with rfl | rfl
    · simpa [hZ] using h
    · have := h.neg
      convert this using 1
      funext ω; simp [hZ]
  have hb := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZind hsub (ε := n * ε) (by positivity)
  have hset : {ω | ε ≤ s * (ecdf (fun i => X i ω) t - F t)} = {ω | n * ε ≤ ∑ i, Z i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hZ]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ecdf_eq_avg_ind]
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h hn'.le
      calc (n : ℝ) * ε ≤ n * (s * (1 / n * ∑ i, ind t (X i ω) - F t)) := this
        _ = _ := by field_simp
    · intro h
      have e : (n : ℝ) * (s * (1 / n * ∑ i, ind t (X i ω) - F t)) =
          s * (∑ i, ind t (X i ω) - n * F t) := by field_simp
      nlinarith
  rw [hset]
  refine hb.trans (le_of_eq ?_)
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **Two-sided Hoeffding** for `F̂ₙ(t)`: `P(|F̂ₙ(t) - F(t)| ≥ ε) ≤ 2 exp(-2nε²)`. -/
theorem ecdf_hoeffding [IsProbabilityMeasure μ] (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {F : ℝ → ℝ} (t : ℝ)
    (hF : ∀ i, μ.real {ω | X i ω ≤ t} = F t) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |ecdf (fun i => X i ω) t - F t|} ≤ 2 * Real.exp (-2 * n * ε ^ 2) := by
  have hsub : {ω | ε ≤ |ecdf (fun i => X i ω) t - F t|} ⊆
      {ω | ε ≤ 1 * (ecdf (fun i => X i ω) t - F t)} ∪
        {ω | ε ≤ -1 * (ecdf (fun i => X i ω) t - F t)} := by
    intro ω h
    simp only [Set.mem_ofPred_eq, Set.mem_union] at h ⊢
    rcases le_abs'.1 h with h | h
    · right; linarith
    · left; linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * n * ε ^ 2) + Real.exp (-2 * n * ε ^ 2) :=
        add_le_add (ecdf_hoeffding_upper hn hX hind t hF 1 hε.le (Or.inl rfl))
          (ecdf_hoeffding_upper hn hX hind t hF (-1) hε.le (Or.inr rfl))
    _ = _ := by ring


/-! ## Kolmogorov-Smirnov distance -/

/-- `ksDist F G = sup_t |F t - G t|`. -/
noncomputable def ksDist (F G : ℝ → ℝ) : ℝ := sSup (Set.range fun t => |F t - G t|)

/-- Values in `[0,1]`. -/
def UnitBounded (F : ℝ → ℝ) : Prop := ∀ t, 0 ≤ F t ∧ F t ≤ 1

theorem abs_sub_le_one {F G : ℝ → ℝ} (hF : UnitBounded F) (hG : UnitBounded G) (t : ℝ) :
    |F t - G t| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [hF t, hG t]

theorem ks_bdd {F G : ℝ → ℝ} (hF : UnitBounded F) (hG : UnitBounded G) :
    BddAbove (Set.range fun t => |F t - G t|) :=
  ⟨1, Set.forall_mem_range.2 (abs_sub_le_one hF hG)⟩

theorem abs_sub_le_ksDist {F G : ℝ → ℝ} (hF : UnitBounded F) (hG : UnitBounded G) (t : ℝ) :
    |F t - G t| ≤ ksDist F G :=
  le_csSup (ks_bdd hF hG) (Set.mem_range_self t)

theorem ksDist_nonneg {F G : ℝ → ℝ} (hF : UnitBounded F) (hG : UnitBounded G) :
    0 ≤ ksDist F G :=
  (abs_nonneg _).trans (abs_sub_le_ksDist hF hG 0)

theorem ksDist_le_of_forall {F G : ℝ → ℝ} {c : ℝ} (h : ∀ t, |F t - G t| ≤ c) : ksDist F G ≤ c :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 h)

theorem ksDist_le_iff {F G : ℝ → ℝ} (hF : UnitBounded F) (hG : UnitBounded G) (c : ℝ) :
    ksDist F G ≤ c ↔ ∀ t, |F t - G t| ≤ c :=
  ⟨fun h t => (abs_sub_le_ksDist hF hG t).trans h, ksDist_le_of_forall⟩

theorem ksDist_le_one {F G : ℝ → ℝ} (hF : UnitBounded F) (hG : UnitBounded G) : ksDist F G ≤ 1 :=
  ksDist_le_of_forall (abs_sub_le_one hF hG)

theorem ksDist_comm (F G : ℝ → ℝ) : ksDist F G = ksDist G F := by
  unfold ksDist; simp_rw [abs_sub_comm]

theorem ksDist_triangle {F G H : ℝ → ℝ} (hF : UnitBounded F) (hG : UnitBounded G)
    (hH : UnitBounded H) : ksDist F H ≤ ksDist F G + ksDist G H :=
  ksDist_le_of_forall fun t => (abs_sub_le (F t) (G t) (H t)).trans
    (add_le_add (abs_sub_le_ksDist hF hG t) (abs_sub_le_ksDist hG hH t))

theorem ksDist_self (F : ℝ → ℝ) : ksDist F F = 0 := by
  simp [ksDist]

theorem ksDist_eq_zero_iff {F G : ℝ → ℝ} (hF : UnitBounded F) (hG : UnitBounded G) :
    ksDist F G = 0 ↔ F = G := by
  constructor
  · intro h
    funext t
    have := abs_sub_le_ksDist hF hG t
    rw [h] at this
    linarith [abs_nonpos_iff.1 (this.trans le_rfl), abs_nonneg (F t - G t),
      sub_eq_zero.1 (abs_nonpos_iff.1 this)]
  · rintro rfl; exact ksDist_self F

/-! ## Exact finite-sample reduction to the sample points -/

/-- Largest one-sided deviation at the sample points (right values and left limits). -/
noncomputable def ksSampleMax [NeZero n] (x : Fin n → ℝ) (F : ℝ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i => max |ecdf x (x i) - F (x i)| |ecdfLeft x (x i) - F (x i)|)

theorem le_ksSampleMax_right [NeZero n] (x : Fin n → ℝ) (F : ℝ → ℝ) (i : Fin n) :
    |ecdf x (x i) - F (x i)| ≤ ksSampleMax x F :=
  (le_max_left _ _).trans (Finset.le_sup' (fun i => max |ecdf x (x i) - F (x i)|
    |ecdfLeft x (x i) - F (x i)|) (mem_univ i))

theorem le_ksSampleMax_left [NeZero n] (x : Fin n → ℝ) (F : ℝ → ℝ) (i : Fin n) :
    |ecdfLeft x (x i) - F (x i)| ≤ ksSampleMax x F :=
  (le_max_right _ _).trans (Finset.le_sup' (fun i => max |ecdf x (x i) - F (x i)|
    |ecdfLeft x (x i) - F (x i)|) (mem_univ i))

theorem ksSampleMax_nonneg [NeZero n] (x : Fin n → ℝ) (F : ℝ → ℝ) : 0 ≤ ksSampleMax x F :=
  (abs_nonneg _).trans (le_ksSampleMax_right x F 0)

/-- `F̂` is flat between sample points: below `t`, the largest sample point `x lo ≤ t` has the
same `ecdf`. -/
theorem ecdf_eq_at_lo (x : Fin n → ℝ) {t : ℝ} (lo : Fin n) (hlo : x lo ≤ t)
    (hmax : ∀ i, x i ≤ t → x i ≤ x lo) : ecdf x t = ecdf x (x lo) := by
  unfold ecdf
  congr 3
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hmax i, fun h => h.trans hlo⟩

/-- Above `t`, the smallest sample point `x hi > t` has `ecdfLeft (x hi) = ecdf t`. -/
theorem ecdf_eq_at_hi (x : Fin n → ℝ) {t : ℝ} (hi : Fin n) (hhi : t < x hi)
    (hmin : ∀ i, t < x i → x hi ≤ x i) : ecdf x t = ecdfLeft x (x hi) := by
  unfold ecdf ecdfLeft
  congr 3
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact lt_of_le_of_lt h hhi
  · intro h
    by_contra h'
    exact absurd (hmin i (not_le.1 h')) (not_le.2 h)

/-- Every deviation is bounded by the sample-point maximum (monotone `F ∈ [0,1]`). -/
theorem abs_ecdf_sub_le_sampleMax [NeZero n] (x : Fin n → ℝ) {F : ℝ → ℝ} (hmono : Monotone F)
    (hF : UnitBounded F) (t : ℝ) : |ecdf x t - F t| ≤ ksSampleMax x F := by
  rcases le_total (F t) (ecdf x t) with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    by_cases hS : (Finset.univ.filter (fun i : Fin n => x i ≤ t)).Nonempty
    · obtain ⟨lo, hlo, hmax⟩ := Finset.exists_max_image _ x hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlo hmax
      rw [ecdf_eq_at_lo x lo hlo hmax]
      calc ecdf x (x lo) - F t ≤ ecdf x (x lo) - F (x lo) := by linarith [hmono hlo]
        _ ≤ |ecdf x (x lo) - F (x lo)| := le_abs_self _
        _ ≤ _ := le_ksSampleMax_right x F lo
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have : ecdf x t = 0 := by rw [ecdf, hS]; simp
      linarith [ksSampleMax_nonneg x F, (hF t).1]
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    by_cases hS : (Finset.univ.filter (fun i : Fin n => t < x i)).Nonempty
    · obtain ⟨hi, hhi, hmin⟩ := Finset.exists_min_image _ x hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hhi hmin
      rw [ecdf_eq_at_hi x hi hhi hmin]
      calc -(ecdfLeft x (x hi) - F t) ≤ -(ecdfLeft x (x hi) - F (x hi)) := by
            linarith [hmono hhi.le]
        _ ≤ |ecdfLeft x (x hi) - F (x hi)| := neg_le_abs _
        _ ≤ _ := le_ksSampleMax_left x F hi
    · have hall : ∀ i, x i ≤ t := fun i => by
        by_contra h'
        exact hS ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact not_le.1 h'⟩
      have h1 := ecdf_eq_one_of_all_le (Nat.pos_of_ne_zero (NeZero.ne n)) x hall
      have := (hF t).2
      rw [h1] at h ⊢
      have : F t = 1 := le_antisymm this h
      rw [this]; simp [ksSampleMax_nonneg x F]

/-- **KS reduction**: `ksDist (F̂ₙ) F ≤ ksSampleMax x F` for monotone `F ∈ [0,1]`. -/
theorem ksDist_ecdf_le_sampleMax [NeZero n] (x : Fin n → ℝ) {F : ℝ → ℝ} (hmono : Monotone F)
    (hF : UnitBounded F) : ksDist (ecdf x) F ≤ ksSampleMax x F :=
  ksDist_le_of_forall (abs_ecdf_sub_le_sampleMax x hmono hF)

theorem ecdf_unitBounded (x : Fin n → ℝ) : UnitBounded (ecdf x) := ecdf_mem_unit x

/-- Left of each sample point, `F̂` eventually equals its left limit. -/
theorem ecdf_eventually_left (x : Fin n → ℝ) (y : ℝ) :
    ∀ᶠ s in 𝓝[<] y, ecdf x s = ecdfLeft x y := by
  have h : ∀ᶠ s in 𝓝[<] y, ∀ i, (x i ≤ s ↔ x i < y) := by
    rw [Filter.eventually_all]
    intro i
    rcases lt_or_ge (x i) y with h | h
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with s hs
      exact ⟨fun _ => h, fun _ => le_of_lt hs⟩
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < y)
      exact ⟨fun h' => absurd (lt_of_le_of_lt h' hs) (not_lt.2 h), fun h' => absurd h' (not_lt.2 h)⟩
  filter_upwards [h] with s hs
  unfold ecdf ecdfLeft
  congr 3
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hs i

/-- **Exact KS statistic** for continuous `F`: `ksDist (F̂ₙ) F = ksSampleMax x F`. -/
theorem ksDist_ecdf_eq_sampleMax [NeZero n] (x : Fin n → ℝ) {F : ℝ → ℝ} (hmono : Monotone F)
    (hF : UnitBounded F) (hcont : Continuous F) : ksDist (ecdf x) F = ksSampleMax x F := by
  refine le_antisymm (ksDist_ecdf_le_sampleMax x hmono hF) ?_
  refine Finset.sup'_le _ _ fun i _ => max_le (abs_sub_le_ksDist (ecdf_unitBounded x) hF _) ?_
  have ht : Tendsto (fun s => |ecdf x s - F s|) (𝓝[<] (x i)) (𝓝 |ecdfLeft x (x i) - F (x i)|) := by
    have hc : Tendsto (fun s => |ecdfLeft x (x i) - F s|) (𝓝[<] (x i))
        (𝓝 |ecdfLeft x (x i) - F (x i)|) :=
      ((tendsto_const_nhds.sub ((hcont.tendsto (x i)).mono_left nhdsWithin_le_nhds)).abs)
    refine hc.congr' ?_
    filter_upwards [ecdf_eventually_left x (x i)] with s hs
    rw [hs]
  exact le_of_tendsto ht (Eventually.of_forall fun s =>
    abs_sub_le_ksDist (ecdf_unitBounded x) hF s)

/-! ## Grid sandwiching and the uniform KS tail -/

/-- **Grid sandwich**: for monotone `F, G ∈ [0,1]` and a `δ`-quantile grid `g` of `F` with
`|G - F| ≤ η` on the grid, `ksDist G F ≤ η + δ`. (No ordering of `g` needed.) -/
theorem ksDist_le_of_grid {m : ℕ} (hm : 0 < m) {F G : ℝ → ℝ} (hFm : Monotone F)
    (hGm : Monotone G) (hF : UnitBounded F) (hG : UnitBounded G) (g : Fin m → ℝ) {δ η : ℝ}
    (h0 : F (g ⟨0, hm⟩) ≤ δ) (hlast : 1 - F (g ⟨m - 1, by omega⟩) ≤ δ)
    (hstep : ∀ j : ℕ, ∀ hj : j + 1 < m, F (g ⟨j + 1, hj⟩) - F (g ⟨j, by omega⟩) ≤ δ)
    (hgrid : ∀ j, |G (g j) - F (g j)| ≤ η) : ksDist G F ≤ η + δ := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hgrid ⟨0, hm⟩)
  refine ksDist_le_of_forall fun t => ?_
  rw [abs_le]
  by_cases hJ : (Finset.univ.filter (fun j : Fin m => g j ≤ t)).Nonempty
  · set j := (Finset.univ.filter (fun j : Fin m => g j ≤ t)).max' hJ with hjdef
    have hjt : g j ≤ t := by
      have := Finset.max'_mem _ hJ
      rw [← hjdef] at this
      simpa using this
    have hgj := abs_le.1 (hgrid j)
    by_cases hlastj : j.val + 1 < m
    · have hnext : t < g ⟨j.val + 1, hlastj⟩ := by
        by_contra hc
        have hmem : (⟨j.val + 1, hlastj⟩ : Fin m) ∈ Finset.univ.filter (fun j : Fin m => g j ≤ t) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact not_lt.1 hc
        have := Finset.le_max' _ _ hmem
        rw [← hjdef] at this
        exact absurd this (by rw [not_le, Fin.lt_def]; simp)
      have hgn := abs_le.1 (hgrid ⟨j.val + 1, hlastj⟩)
      have hs := hstep j.val hlastj
      have e : (⟨j.val, by omega⟩ : Fin m) = j := rfl
      rw [e] at hs
      have h1 := hFm hjt
      have h2 := hFm hnext.le
      have h3 := hGm hjt
      have h4 := hGm hnext.le
      constructor <;> linarith [hgj.1, hgj.2, hgn.1, hgn.2]
    · have hjl : j = ⟨m - 1, by omega⟩ := Fin.ext (by simp only; omega)
      rw [hjl] at hjt hgj
      have h1 := hFm hjt
      have h3 := hGm hjt
      constructor <;> linarith [hgj.1, hgj.2, (hF t).2, (hG t).2]
  · have h0t : t < g ⟨0, hm⟩ := by
      by_contra hc
      exact hJ ⟨⟨0, hm⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact not_lt.1 hc⟩
    have hg0 := abs_le.1 (hgrid ⟨0, hm⟩)
    have h1 := hFm h0t.le
    have h3 := hGm h0t.le
    constructor <;> linarith [hg0.1, hg0.2, (hF t).1, (hG t).1]

/-- **Uniform finite-sample KS tail** via an `ε/2`-quantile grid of `F`, Hoeffding at each grid
point and a union bound: `P(ksDist F̂ₙ F > ε) ≤ 2m exp(-nε²/2)`. -/
theorem ecdf_uniform_ks_tail [IsProbabilityMeasure μ] (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {F : ℝ → ℝ} (hFm : Monotone F)
    (hF : UnitBounded F) {m : ℕ} (hm : 0 < m) (g : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε)
    (h0 : F (g ⟨0, hm⟩) ≤ ε / 2) (hlast : 1 - F (g ⟨m - 1, by omega⟩) ≤ ε / 2)
    (hstep : ∀ j : ℕ, ∀ hj : j + 1 < m, F (g ⟨j + 1, hj⟩) - F (g ⟨j, by omega⟩) ≤ ε / 2)
    (hcdf : ∀ i j, μ.real {ω | X i ω ≤ g j} = F (g j)) :
    μ.real {ω | ε < ksDist (ecdf (fun i => X i ω)) F} ≤ 2 * m * Real.exp (-n * ε ^ 2 / 2) := by
  have hsub : {ω | ε < ksDist (ecdf (fun i => X i ω)) F} ⊆
      ⋃ j, {ω | ε / 2 ≤ |ecdf (fun i => X i ω) (g j) - F (g j)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra hc
    push Not at hc
    have := ksDist_le_of_grid hm hFm (ecdf_mono _) hF (ecdf_unitBounded _) g h0 hlast hstep
      (fun j => (hc j).le)
    linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ ∑ j, μ.real {ω | ε / 2 ≤ |ecdf (fun i => X i ω) (g j) - F (g j)|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin m, 2 * Real.exp (-2 * n * (ε / 2) ^ 2) :=
        Finset.sum_le_sum fun j _ => ecdf_hoeffding hn hX hind (g j) (fun i => hcdf i j)
          (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring_nf

/-- **FP-safe KS band**: a floating-point ECDF within `tol` of the exact one is within
`ksDist (F̂ₙ) F + tol` of `F`. -/
theorem fp_ks_band (x : Fin n → ℝ) {F : ℝ → ℝ} (hF : UnitBounded F) {ecdfFp : ℝ → ℝ} {tol : ℝ}
    (h : ∀ t, |ecdfFp t - ecdf x t| ≤ tol) : ksDist ecdfFp F ≤ ksDist (ecdf x) F + tol :=
  ksDist_le_of_forall fun t => (abs_sub_le _ (ecdf x t) _).trans (by
    linarith [h t, abs_sub_le_ksDist (ecdf_unitBounded x) hF t])

/-! ## Example: `x = (0, 1, 2)` against `Uniform[0, 2]` -/

/-- CDF of `Uniform[0, 2]`. -/
noncomputable def fUnif (t : ℝ) : ℝ := max 0 (min 1 (t / 2))

/-- The 3-point sample `(0, 1, 2)`. -/
noncomputable def x3 : Fin 3 → ℝ := ![0, 1, 2]

theorem fUnif_mono : Monotone fUnif := fun a b h => by
  unfold fUnif; gcongr

theorem fUnif_unit : UnitBounded fUnif := fun t => by
  unfold fUnif
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem fUnif_cont : Continuous fUnif :=
  continuous_const.max (continuous_const.min (continuous_id.div_const 2))

theorem x3_ecdf_0 : ecdf x3 0 = 1 / 3 := by
  rw [ecdf_eq_sum, Fin.sum_univ_three]; norm_num [x3]
theorem x3_ecdf_1 : ecdf x3 1 = 2 / 3 := by
  rw [ecdf_eq_sum, Fin.sum_univ_three]; norm_num [x3]
theorem x3_ecdf_2 : ecdf x3 2 = 1 := by
  rw [ecdf_eq_sum, Fin.sum_univ_three]; norm_num [x3]
theorem x3_ecdfLeft_0 : ecdfLeft x3 0 = 0 := by
  rw [ecdfLeft_eq_sum, Fin.sum_univ_three]; norm_num [x3]
theorem x3_ecdfLeft_1 : ecdfLeft x3 1 = 1 / 3 := by
  rw [ecdfLeft_eq_sum, Fin.sum_univ_three]; norm_num [x3]
theorem x3_ecdfLeft_2 : ecdfLeft x3 2 = 2 / 3 := by
  rw [ecdfLeft_eq_sum, Fin.sum_univ_three]; norm_num [x3]

theorem ex_ksSampleMax : ksSampleMax x3 fUnif = 1 / 3 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    fin_cases i
    · show max |ecdf x3 0 - fUnif 0| |ecdfLeft x3 0 - fUnif 0| ≤ 1 / 3
      rw [x3_ecdf_0, x3_ecdfLeft_0]; norm_num [fUnif]
    · show max |ecdf x3 1 - fUnif 1| |ecdfLeft x3 1 - fUnif 1| ≤ 1 / 3
      rw [x3_ecdf_1, x3_ecdfLeft_1]; norm_num [fUnif, abs_le]
    · show max |ecdf x3 2 - fUnif 2| |ecdfLeft x3 2 - fUnif 2| ≤ 1 / 3
      rw [x3_ecdf_2, x3_ecdfLeft_2]; norm_num [fUnif, abs_le]
  · have := le_ksSampleMax_right x3 fUnif 0
    have e : x3 0 = 0 := rfl
    rw [e, x3_ecdf_0] at this
    norm_num [fUnif] at this
    exact this

/-- The exact KS distance of `(0, 1, 2)` to `Uniform[0, 2]` is `1/3`. -/
theorem ex_ksDist : ksDist (ecdf x3) fUnif = 1 / 3 := by
  rw [ksDist_ecdf_eq_sampleMax x3 fUnif_mono fUnif_unit fUnif_cont, ex_ksSampleMax]

end StatKit.EmpiricalCDF
