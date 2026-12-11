import Mathlib
import StatKit.FPPValue

/-!
# StatKit.MultipleTesting: family-wise error rate control

Setting: a probability space `(Ω, μ)`, `m` hypotheses indexed by `Fin m`, p-values
`p : Fin m → Ω → ℝ`, and true-null set `H₀ : Finset (Fin m)`.

* `IsValidPValue μ P`: super-uniform, `μ {P ≤ t} ≤ t` for `t ∈ [0, 1]`.
* `FWER μ H₀ R = μ {ω | ∃ i ∈ H₀, i ∈ R ω}`.
* `fwer_le_card_mul`: union-bound engine.

Procedures (on `q : Fin m → ℝ`, lifted to `Ω`):
* **Bonferroni** `bonfSet` / adjusted p-values `bonfAdj`, FWER ≤ (|H₀|/m)α ≤ α.
* **Holm** via ranks `rank`, with `bonfSet_subset_holmSet` and FWER ≤ α.
* **Šidák** `sidakThreshold`, `bonferroni_le_sidak`, FWER ≤ α under independence.
* **FP safety** via inflated thresholds (`bonfSetFP`, `holmSetFP`).
* Concrete examples at `m = 4`, `α = 1/10`.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal

namespace StatKit.MultipleTesting

/-! ## 1. Definitions -/

def IsValidPValue {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : Ω → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → μ {ω | P ω ≤ t} ≤ ENNReal.ofReal t

noncomputable def FWER {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) (H₀ : Finset (Fin m)) (R : Ω → Finset (Fin m)) : ℝ≥0∞ :=
  μ {ω | ∃ i ∈ H₀, i ∈ R ω}

noncomputable def bonfSet {m : ℕ} (α : ℝ) (q : Fin m → ℝ) : Finset (Fin m) :=
  univ.filter (fun i => q i ≤ α / m)

noncomputable def bonfAdj {m : ℕ} (q : Fin m → ℝ) (i : Fin m) : ℝ :=
  min 1 (m * q i)

noncomputable def rank {m : ℕ} (q : Fin m → ℝ) (j : Fin m) : ℕ :=
  #{k : Fin m | q k < q j}

noncomputable def holmSet {m : ℕ} (α : ℝ) (q : Fin m → ℝ) : Finset (Fin m) :=
  univ.filter (fun i => ∀ j : Fin m, q j ≤ q i → q j ≤ α / (m - rank q j : ℕ))

noncomputable def bonfSetFP {m : ℕ} (α ε : ℝ) (qHat : Fin m → ℝ) : Finset (Fin m) :=
  univ.filter (fun i => qHat i + ε ≤ α / m)

noncomputable def holmSetFP {m : ℕ} (α ε : ℝ) (qHat : Fin m → ℝ) : Finset (Fin m) :=
  holmSet α (fun i => qHat i + ε)

noncomputable def sidakThreshold (α : ℝ) (m : ℕ) : ℝ :=
  1 - (1 - α) ^ ((m : ℝ)⁻¹)

noncomputable def sidakSet {m : ℕ} (α : ℝ) (q : Fin m → ℝ) : Finset (Fin m) :=
  univ.filter (fun i => q i ≤ sidakThreshold α m)

/-! ## 2. Deterministic lemmas -/

section Det
variable {m : ℕ}

theorem bonfAdj_le_one (q : Fin m → ℝ) (i : Fin m) : bonfAdj q i ≤ 1 :=
  min_le_left _ _

theorem bonfAdj_mono {q q' : Fin m → ℝ} {i : Fin m} (h : q i ≤ q' i) :
    bonfAdj q i ≤ bonfAdj q' i :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

theorem bonfAdj_le_iff (q : Fin m → ℝ) (i : Fin m) {α : ℝ}
    (_hα0 : 0 ≤ α) (hα1 : α < 1) (hm : (0 : ℝ) < m) :
    bonfAdj q i ≤ α ↔ q i ≤ α / m := by
  constructor
  · intro h
    have hmul : m * q i ≤ α := (min_le_iff.mp h).resolve_left (not_le.mpr hα1)
    exact (le_div_iff₀ hm).mpr (by linarith)
  · intro h
    have hmul : q i * m ≤ α := (le_div_iff₀ hm).mp h
    exact min_le_of_right_le (by linarith)

theorem bonfSet_mono_alpha {q : Fin m → ℝ} {α α' : ℝ} (h : α ≤ α') :
    bonfSet α q ⊆ bonfSet α' q := by
  intro i hi
  simp only [bonfSet, mem_filter, mem_univ, true_and] at hi ⊢
  exact hi.trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg _))

theorem rank_lt_m (q : Fin m → ℝ) (j : Fin m) : rank q j < m := by
  classical
  have hsub : ({k : Fin m | q k < q j} : Finset (Fin m)) ⊆ univ.erase j := by
    intro k hk
    simp only [mem_filter, mem_erase, mem_univ, true_and] at hk ⊢
    refine ⟨?_, trivial⟩
    rintro rfl
    exact lt_irrefl _ hk
  have hle : #{k : Fin m | q k < q j} ≤ #(univ.erase j) := card_le_card hsub
  have hcard : #(univ.erase j) = m - 1 := by
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  have hm : 0 < m := Fin.pos_iff_nonempty.2 ⟨j⟩
  have : rank q j ≤ m - 1 := by simpa [rank, hcard] using hle
  omega

theorem m_sub_rank_ge_one (q : Fin m → ℝ) (j : Fin m) : 1 ≤ m - rank q j := by
  have := rank_lt_m q j
  omega

theorem m_sub_rank_posReal (q : Fin m → ℝ) (j : Fin m) :
    (0 : ℝ) < (m : ℝ) - (rank q j : ℝ) := by
  have h : 1 ≤ m - rank q j := m_sub_rank_ge_one q j
  have : (0 : ℝ) < (m - rank q j : ℕ) := by exact_mod_cast h
  -- (m - rank : ℕ) = m - rank as reals when rank ≤ m
  have hr : rank q j ≤ m := Nat.le_of_lt (rank_lt_m q j)
  rwa [Nat.cast_sub hr] at this

theorem bonfSet_subset_holmSet (α : ℝ) (q : Fin m → ℝ) (hα : 0 ≤ α) (_hm : 0 < m) :
    bonfSet α q ⊆ holmSet α q := by
  intro i hi
  simp only [bonfSet, holmSet, mem_filter, mem_univ, true_and] at hi ⊢
  intro j hjqi
  have hr : rank q j ≤ m := Nat.le_of_lt (rank_lt_m q j)
  have hbr : ((m - rank q j : ℕ) : ℝ) ≤ m := by
    exact_mod_cast Nat.sub_le m (rank q j)
  have hbpos : (0 : ℝ) < (m - rank q j : ℕ) := by
    exact_mod_cast m_sub_rank_ge_one q j
  have hth : α / m ≤ α / (m - rank q j : ℕ) :=
    div_le_div_of_nonneg_left hα hbpos hbr
  -- align Nat cast of difference with Real subtraction used by / on ℕ
  have hcast : ((m - rank q j : ℕ) : ℝ) = (m : ℝ) - rank q j := Nat.cast_sub hr
  -- holmSet uses α / (m - rank) with Nat sub, same as above
  exact (le_trans hjqi hi).trans hth

theorem holmSet_of_le (α : ℝ) (q : Fin m → ℝ) {i j : Fin m}
    (hle : q j ≤ q i) (hi : i ∈ holmSet α q) : j ∈ holmSet α q := by
  simp only [holmSet, mem_filter, mem_univ, true_and] at hi ⊢
  intro k hk
  exact hi k (le_trans hk hle)

theorem rank_min_le (q : Fin m → ℝ) (H₀ : Finset (Fin m)) {iStar : Fin m}
    (hmin : ∀ j ∈ H₀, q iStar ≤ q j) :
    rank q iStar ≤ m - H₀.card := by
  classical
  have hsub : ({k : Fin m | q k < q iStar} : Finset (Fin m)) ⊆ univ \ H₀ := by
    intro k hk
    simp only [mem_filter, mem_sdiff, mem_univ, true_and] at hk ⊢
    intro hkH
    exact not_lt.mpr (hmin k hkH) hk
  have hle : rank q iStar ≤ #(univ \ H₀) := by simpa [rank] using card_le_card hsub
  have hcard : #(univ \ H₀) = m - H₀.card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  omega

theorem holm_min_le (α : ℝ) (q : Fin m → ℝ) (H₀ : Finset (Fin m))
    (hH : H₀.Nonempty) (hα : 0 ≤ α) {iStar : Fin m}
    (hmin : ∀ j ∈ H₀, q iStar ≤ q j) (hrej : iStar ∈ holmSet α q) :
    q iStar ≤ α / H₀.card := by
  simp only [holmSet, mem_filter, mem_univ, true_and] at hrej
  have hth : q iStar ≤ α / (m - rank q iStar : ℕ) := hrej iStar le_rfl
  have hcpos : (0 : ℝ) < H₀.card := by
    exact_mod_cast (Nat.pos_of_ne_zero fun h => by
      rw [Finset.card_eq_zero] at h; exact hH.ne_empty h)
  have hden : (H₀.card : ℝ) ≤ (m - rank q iStar : ℕ) := by
    have : H₀.card ≤ m - rank q iStar := by
      have hr := rank_min_le q H₀ hmin
      have hle : H₀.card ≤ m := by
        simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ H₀)
      omega
    exact_mod_cast this
  exact hth.trans (div_le_div_of_nonneg_left hα hcpos hden)

theorem bonfSet_fp_subset (α ε : ℝ) (q qHat : Fin m → ℝ)
    (herr : ∀ i, |qHat i - q i| ≤ ε) :
    bonfSetFP α ε qHat ⊆ bonfSet α q := by
  intro i hi
  simp only [bonfSetFP, bonfSet, mem_filter, mem_univ, true_and] at hi ⊢
  have : q i ≤ qHat i + ε := by
    have h := (abs_sub_le_iff.mp (herr i)).2
    linarith
  exact this.trans hi

theorem one_sub_pow_ge (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - n * t ≤ (1 - t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hpow1 : (1 - t) ^ n ≤ 1 := pow_le_one₀ h1t (by linarith)
    have hshrink : t * (1 - t) ^ n ≤ t := by
      calc
        t * (1 - t) ^ n ≤ t * 1 := mul_le_mul_of_nonneg_left hpow1 ht0
        _ = t := mul_one t
    have hstep : (1 - t) ^ n - t * (1 - t) ^ n = (1 - t) ^ (n + 1) := by
      rw [pow_succ]; ring
    calc
      1 - ((n + 1 : ℕ) : ℝ) * t = 1 - n * t - t := by push_cast; ring
      _ ≤ (1 - t) ^ n - t := by linarith [ih]
      _ ≤ (1 - t) ^ n - t * (1 - t) ^ n := by linarith [hshrink]
      _ = (1 - t) ^ (n + 1) := hstep

theorem bonferroni_le_sidak {α : ℝ} {k : ℕ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hk : 0 < k) :
    α / k ≤ sidakThreshold α k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have ht0 : 0 ≤ α / k := div_nonneg hα0 hkpos.le
  have ht1 : α / k ≤ 1 := (div_le_one hkpos).mpr (hα1.trans hk1)
  have hpow : 1 - α ≤ (1 - α / k) ^ k := by
    simpa [mul_div_cancel₀ _ hkpos.ne'] using one_sub_pow_ge k ht0 ht1
  have hbase0 : 0 ≤ 1 - α / k := sub_nonneg.mpr ht1
  have hL : 0 ≤ (1 - α) ^ (k : ℝ)⁻¹ := Real.rpow_nonneg h1a _
  have hEqL : ((1 - α) ^ (k : ℝ)⁻¹) ^ k = 1 - α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1a,
      inv_mul_cancel₀ (by exact_mod_cast hk.ne' : (k : ℝ) ≠ 0), Real.rpow_one]
  have hpow' : ((1 - α) ^ (k : ℝ)⁻¹) ^ k ≤ (1 - α / k) ^ k := by simpa [hEqL] using hpow
  have hroot : (1 - α) ^ (k : ℝ)⁻¹ ≤ 1 - α / k :=
    (pow_le_pow_iff_left₀ hL hbase0 hk.ne').1 hpow'
  have : α / k ≤ 1 - (1 - α) ^ (k : ℝ)⁻¹ := by linarith [hroot]
  simpa [sidakThreshold] using this

noncomputable def example_q : Fin 4 → ℝ
  | ⟨0, _⟩ => (2 : ℝ) / 100
  | ⟨1, _⟩ => (4 : ℝ) / 100
  | ⟨2, _⟩ => (3 : ℝ) / 100
  | ⟨3, _⟩ => (20 : ℝ) / 100

theorem example_bonf_threshold : (1 : ℝ) / 10 / 4 = 1 / 40 := by norm_num

theorem example_q0_le_bonf : example_q 0 ≤ (1 : ℝ) / 10 / 4 := by
  simp [example_q]; norm_num

theorem example_q2_gt_bonf : ¬ example_q 2 ≤ (1 : ℝ) / 10 / 4 := by
  simp [example_q]; norm_num

theorem example_q2_le_holm_rank1 : example_q 2 ≤ (1 : ℝ) / 10 / 3 := by
  simp [example_q]; norm_num

theorem example_holm_threshold_beats_bonf :
    (1 : ℝ) / 10 / 4 < (1 : ℝ) / 10 / 3 := by norm_num

theorem example_bonf_eq :
    bonfSet ((1 : ℝ) / 10) example_q = ({0} : Finset (Fin 4)) := by
  ext i
  fin_cases i <;> simp [bonfSet, example_q] <;> norm_num

theorem example_sidak_ge_bonf :
    (1 / 20 : ℝ) / 4 ≤ sidakThreshold (1 / 20) 4 :=
  bonferroni_le_sidak (by norm_num) (by norm_num) (by norm_num)

end Det

section Prob
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {m : ℕ}

theorem fwer_le_card_mul (H₀ : Finset (Fin m)) (R : Ω → Finset (Fin m))
    (p : Fin m → Ω → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hvalid : ∀ i ∈ H₀, IsValidPValue μ (p i))
    (himp : ∀ ω, (∃ i ∈ H₀, i ∈ R ω) → ∃ i ∈ H₀, p i ω ≤ t) :
    FWER μ H₀ R ≤ ENNReal.ofReal (H₀.card * t) := by
  have hsub : {ω | ∃ i ∈ H₀, i ∈ R ω} ⊆ ⋃ i ∈ H₀, {ω | p i ω ≤ t} := by
    intro ω hω; obtain ⟨i, hiH, hiR⟩ := himp ω hω
    exact Set.mem_biUnion hiH hiR
  calc
    FWER μ H₀ R ≤ μ (⋃ i ∈ H₀, {ω | p i ω ≤ t}) := measure_mono hsub
    _ ≤ ∑ i ∈ H₀, μ {ω | p i ω ≤ t} := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ H₀, ENNReal.ofReal t := sum_le_sum fun i hi => hvalid i hi t ht0 ht1
    _ = H₀.card * ENNReal.ofReal t := by simp [sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (H₀.card * t) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem bonferroni_fwer_le_card (α : ℝ) (p : Fin m → Ω → ℝ) (H₀ : Finset (Fin m))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hm : 0 < m)
    (hvalid : ∀ i ∈ H₀, IsValidPValue μ (p i)) :
    FWER μ H₀ (fun ω => bonfSet α (fun i => p i ω)) ≤
      ENNReal.ofReal ((H₀.card : ℝ) / m * α) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have ht0 : 0 ≤ α / m := div_nonneg hα0 hmpos.le
  have ht1 : α / m ≤ 1 := (div_le_one hmpos).mpr
    (hα1.trans (by exact_mod_cast Nat.succ_le_of_lt hm))
  have himp : ∀ ω, (∃ i ∈ H₀, i ∈ bonfSet α (fun j => p j ω)) →
      ∃ i ∈ H₀, p i ω ≤ α / m := by
    intro ω ⟨i, hiH, hiR⟩
    exact ⟨i, hiH, by simpa [bonfSet] using hiR⟩
  have h := fwer_le_card_mul H₀ (fun ω => bonfSet α (fun i => p i ω)) p ht0 ht1 hvalid himp
  have heq : (H₀.card : ℝ) * (α / m) = (H₀.card : ℝ) / m * α := by ring
  rwa [heq] at h

theorem bonferroni_fwer_le (α : ℝ) (p : Fin m → Ω → ℝ) (H₀ : Finset (Fin m))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hm : 0 < m)
    (hvalid : ∀ i ∈ H₀, IsValidPValue μ (p i)) :
    FWER μ H₀ (fun ω => bonfSet α (fun i => p i ω)) ≤ ENNReal.ofReal α := by
  refine (bonferroni_fwer_le_card α p H₀ hα0 hα1 hm hvalid).trans (ENNReal.ofReal_le_ofReal ?_)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hle : (H₀.card : ℝ) ≤ m := by
    simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ H₀)
  exact mul_le_of_le_one_left hα0 ((div_le_one hmpos).mpr hle)

theorem holm_fwer_le (α : ℝ) (p : Fin m → Ω → ℝ) (H₀ : Finset (Fin m))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hvalid : ∀ i ∈ H₀, IsValidPValue μ (p i)) :
    FWER μ H₀ (fun ω => holmSet α (fun i => p i ω)) ≤ ENNReal.ofReal α := by
  by_cases hH : H₀.Nonempty
  · have hcpos : (0 : ℝ) < H₀.card := by
      exact_mod_cast (Nat.pos_of_ne_zero fun h => by
        rw [Finset.card_eq_zero] at h; exact hH.ne_empty h)
    have ht0 : 0 ≤ α / H₀.card := div_nonneg hα0 hcpos.le
    have ht1 : α / H₀.card ≤ 1 := by
      have : (1 : ℝ) ≤ H₀.card := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h => by
          rw [Finset.card_eq_zero] at h; exact hH.ne_empty h)
      exact (div_le_one hcpos).mpr (hα1.trans this)
    have himp : ∀ ω, (∃ i ∈ H₀, i ∈ holmSet α (fun j => p j ω)) →
        ∃ i ∈ H₀, p i ω ≤ α / H₀.card := by
      intro ω ⟨i, hiH, hiR⟩
      classical
      obtain ⟨iStar, hiStarH, hmin⟩ := H₀.exists_min_image (fun j => p j ω) hH
      have hrej : iStar ∈ holmSet α (fun j => p j ω) :=
        holmSet_of_le α (fun j => p j ω) (hmin i hiH) hiR
      exact ⟨iStar, hiStarH, holm_min_le α (fun j => p j ω) H₀ hH hα0 hmin hrej⟩
    have h := fwer_le_card_mul H₀ (fun ω => holmSet α (fun i => p i ω)) p ht0 ht1 hvalid himp
    have : (H₀.card : ℝ) * (α / H₀.card) = α := by field_simp
    rwa [this] at h
  · have hE : H₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
    subst hE
    simp [FWER]

theorem bonferroni_fp_fwer_le (α ε : ℝ) (p pHat : Fin m → Ω → ℝ) (H₀ : Finset (Fin m))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hm : 0 < m)
    (herr : ∀ i ω, |pHat i ω - p i ω| ≤ ε)
    (hvalid : ∀ i ∈ H₀, IsValidPValue μ (p i)) :
    FWER μ H₀ (fun ω => bonfSetFP α ε (fun i => pHat i ω)) ≤ ENNReal.ofReal α := by
  have hmono : FWER μ H₀ (fun ω => bonfSetFP α ε (fun i => pHat i ω)) ≤
      FWER μ H₀ (fun ω => bonfSet α (fun i => p i ω)) :=
    measure_mono fun ω ⟨i, hiH, hiR⟩ =>
      ⟨i, hiH, bonfSet_fp_subset α ε (fun i => p i ω) (fun i => pHat i ω)
        (fun i => herr i ω) hiR⟩
  exact hmono.trans (bonferroni_fwer_le α p H₀ hα0 hα1 hm hvalid)

theorem holm_fp_fwer_le (α ε : ℝ) (p pHat : Fin m → Ω → ℝ) (H₀ : Finset (Fin m))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (herr : ∀ i ω, |pHat i ω - p i ω| ≤ ε)
    (hvalid : ∀ i ∈ H₀, IsValidPValue μ (p i)) :
    FWER μ H₀ (fun ω => holmSetFP α ε (fun i => pHat i ω)) ≤ ENNReal.ofReal α := by
  by_cases hH : H₀.Nonempty
  · have hcpos : (0 : ℝ) < H₀.card := by
      exact_mod_cast (Nat.pos_of_ne_zero fun h => by
        rw [Finset.card_eq_zero] at h; exact hH.ne_empty h)
    have ht0 : 0 ≤ α / H₀.card := div_nonneg hα0 hcpos.le
    have ht1 : α / H₀.card ≤ 1 := by
      have : (1 : ℝ) ≤ H₀.card := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h => by
          rw [Finset.card_eq_zero] at h; exact hH.ne_empty h)
      exact (div_le_one hcpos).mpr (hα1.trans this)
    have himp : ∀ ω, (∃ i ∈ H₀, i ∈ holmSetFP α ε (fun j => pHat j ω)) →
        ∃ i ∈ H₀, p i ω ≤ α / H₀.card := by
      intro ω ⟨i, hiH, hiR⟩
      classical
      obtain ⟨jStar, hjH, hjmin⟩ :=
        H₀.exists_min_image (fun j => pHat j ω + ε) hH
      have hrej : jStar ∈ holmSetFP α ε (fun j => pHat j ω) :=
        holmSet_of_le α (fun j => pHat j ω + ε) (hjmin i hiH) hiR
      have hbound :=
        holm_min_le α (fun j => pHat j ω + ε) H₀ hH hα0 hjmin hrej
      have hq : p jStar ω ≤ pHat jStar ω + ε := by
        have h := (abs_sub_le_iff.mp (herr jStar ω)).2
        linarith
      exact ⟨jStar, hjH, hq.trans hbound⟩
    have h := fwer_le_card_mul H₀ (fun ω => holmSetFP α ε (fun i => pHat i ω)) p
      ht0 ht1 hvalid himp
    have : (H₀.card : ℝ) * (α / H₀.card) = α := by field_simp
    rwa [this] at h
  · have hE : H₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
    subst hE
    simp [FWER]

/-- Šidák FWER ≤ α under mutual independence of the coordinate p-values. -/
theorem sidak_fwer_le [IsProbabilityMeasure μ] (α : ℝ) (p : Fin m → Ω → ℝ)
    (H₀ : Finset (Fin m)) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hm : 0 < m)
    (hvalid : ∀ i ∈ H₀, IsValidPValue μ (p i))
    (hmeas : ∀ i, Measurable (p i))
    (hind : iIndepFun (fun i : Fin m => p i) μ) :
    FWER μ H₀ (fun ω => sidakSet α (fun i => p i ω)) ≤ ENNReal.ofReal α := by
  classical
  set t := sidakThreshold α m
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have ht0 : 0 ≤ t := (div_nonneg hα0 hmpos.le).trans (bonferroni_le_sidak hα0 hα1 hm)
  have ht1 : t ≤ 1 := by
    have : 0 ≤ (1 - α) ^ (m : ℝ)⁻¹ := Real.rpow_nonneg (sub_nonneg.mpr hα1) _
    simpa [t, sidakThreshold] using sub_le_self (1 : ℝ) this
  have hαeq : (1 - t) ^ m = 1 - α := by
    have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    simp only [t, sidakThreshold]
    have : 1 - (1 - (1 - α) ^ (m : ℝ)⁻¹) = (1 - α) ^ (m : ℝ)⁻¹ := by ring
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul h1a,
      inv_mul_cancel₀ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0), Real.rpow_one]
  have hset :
      {ω | ∃ i ∈ H₀, i ∈ sidakSet α (fun j => p j ω)} =
        ⋃ i ∈ H₀, {ω | p i ω ≤ t} := by
    ext ω; simp [sidakSet, t]
  have hinter :
      μ (⋂ i ∈ H₀, p i ⁻¹' {x : ℝ | t < x}) =
        ∏ i ∈ H₀, μ (p i ⁻¹' {x : ℝ | t < x}) :=
    hind.measure_inter_preimage_eq_mul H₀
      (sets := fun _ => {x : ℝ | t < x})
      (fun _ _ => measurableSet_lt measurable_const measurable_id)
  have hinter' :
      μ (⋂ i ∈ H₀, {ω | t < p i ω}) = ∏ i ∈ H₀, μ {ω | t < p i ω} := hinter
  have hone : ∀ i ∈ H₀, ENNReal.ofReal (1 - t) ≤ μ {ω | t < p i ω} := by
    intro i hi
    have hle := hvalid i hi t ht0 ht1
    have hms : MeasurableSet {ω | p i ω ≤ t} :=
      measurableSet_le (hmeas i) measurable_const
    have hEq : {ω | t < p i ω} = {ω | p i ω ≤ t}ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
      exact not_le.symm
    have : μ {ω | t < p i ω} = 1 - μ {ω | p i ω ≤ t} := by
      rw [hEq, measure_compl hms (measure_ne_top _ _), measure_univ]
    rw [this, ENNReal.ofReal_sub 1 ht0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hle _
  have hprod : ENNReal.ofReal ((1 - t) ^ H₀.card) ≤ μ (⋂ i ∈ H₀, {ω | t < p i ω}) := by
    rw [hinter']
    have hp := Finset.prod_le_prod (fun i hi => hone i hi)
    have hc : ∏ i ∈ H₀, ENNReal.ofReal (1 - t) =
        ENNReal.ofReal ((1 - t) ^ H₀.card) := by
      rw [prod_const, ENNReal.ofReal_pow (sub_nonneg.mpr ht1)]
    rwa [← hc]
  have hge : ENNReal.ofReal (1 - α) ≤ μ (⋂ i ∈ H₀, {ω | t < p i ω}) := by
    refine le_trans ?_ hprod
    refine ENNReal.ofReal_le_ofReal ?_
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcard : H₀.card ≤ m := by
      simpa [card_univ, Fintype.card_fin] using card_le_card (subset_univ H₀)
    have : (1 - t) ^ m ≤ (1 - t) ^ H₀.card :=
      pow_le_pow_of_le_one h1t0 (by linarith : 1 - t ≤ 1) hcard
    rwa [hαeq] at this
  have hcompl :
      μ (⋃ i ∈ H₀, {ω | p i ω ≤ t}) = 1 - μ (⋂ i ∈ H₀, {ω | t < p i ω}) := by
    have hu : (⋃ i ∈ H₀, {ω | p i ω ≤ t}) = (⋂ i ∈ H₀, {ω | t < p i ω})ᶜ := by
      ext ω; simp [not_lt]
    rw [hu, measure_compl]
    · simp [measure_univ]
    · exact MeasurableSet.biInter H₀.countable_toSet fun i _ =>
        measurableSet_lt measurable_const (hmeas i)
    · exact measure_ne_top _ _
  simp only [FWER]
  rw [hset, hcompl]
  refine (tsub_le_tsub_left hge _).trans_eq ?_
  have h := ENNReal.ofReal_sub 1 (sub_nonneg.mpr hα1)
  -- ofReal (1 - (1-α)) = 1 - ofReal (1-α)
  simpa [sub_sub_cancel, ENNReal.ofReal_one] using h.symm

end Prob

end StatKit.MultipleTesting
