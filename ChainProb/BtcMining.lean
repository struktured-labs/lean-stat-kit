/-
Bitcoin proof-of-work mining as independent Bernoulli trials (idealized model).

Model assumptions (stated, not derived):
* Each hash attempt succeeds (block hash ≤ target, i.e. hash ∈ {0,…,target} out of 2^256 values)
  independently with probability `p = (target+1)/2^256` — the random-oracle idealization of SHA-256d.
* Attempts are an infinite i.i.d. stream `ω : ℕ → Bool` with law `Measure.infinitePi` of
  `bernoulliMeasure true false p` (`true` = success).
* Not claimed: anything about real SHA-256, network latency, difficulty retargeting, orphan races,
  multiple miners, or wall-clock time.
-/
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory ProbabilityTheory Filter Topology unitInterval
open scoped ENNReal NNReal

namespace BtcMining

/-! ## Success probability of a single hash -/

/-- Probability that one (idealized uniform) 256-bit hash is `≤ target`. -/
noncomputable def hashProb (target : ℕ) : ℝ := ((target : ℝ) + 1) / 2 ^ 256

lemma hashProb_pos (target : ℕ) : 0 < hashProb target := by
  unfold hashProb; positivity

lemma hashProb_le_one {target : ℕ} (h : target < 2 ^ 256) : hashProb target ≤ 1 := by
  unfold hashProb
  rw [div_le_one (by positivity)]
  have h' : target + 1 ≤ 2 ^ 256 := h
  exact_mod_cast h'

/-- `hashProb` packaged as an element of the unit interval. -/
noncomputable def hashP (target : ℕ) (h : target < 2 ^ 256) : I :=
  ⟨hashProb target, (hashProb_pos target).le, hashProb_le_one h⟩

lemma hashP_ne_zero (target : ℕ) (h : target < 2 ^ 256) : hashP target h ≠ 0 := fun h0 =>
  (hashProb_pos target).ne' (congrArg Subtype.val h0)

/-! ## The i.i.d. hash stream -/

/-- Outcomes of an infinite sequence of hash attempts (`true` = valid block). -/
abbrev Ω := ℕ → Bool

/-- Law of the hash stream: i.i.d. Bernoulli(`p`) attempts. -/
noncomputable def miningMeasure (p : I) : Measure Ω :=
  Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p)

instance (p : I) : IsProbabilityMeasure (miningMeasure p) := by
  unfold miningMeasure; infer_instance

/-- No valid block among the first `k` attempts. -/
def noBlockWithin (k : ℕ) : Set Ω := {ω | ∀ i < k, ω i = false}

/-- First valid block is attempt number `k+1` (index `k`). -/
def firstBlockAt (k : ℕ) : Set Ω := {ω | (∀ i < k, ω i = false) ∧ ω k = true}

/-- No valid block ever. -/
def neverBlock : Set Ω := {ω | ∀ i, ω i = false}

/-- Number of failed hashes before the first valid block (`0` on the null event `neverBlock`). -/
noncomputable def failuresBeforeBlock (ω : Ω) : ℕ := sInf {n | ω n = true}

/-- Number of hashes until (and including) the first valid block. -/
noncomputable def hashesUntilBlock (ω : Ω) : ℕ := failuresBeforeBlock ω + 1

lemma noBlockWithin_eq_pi (k : ℕ) :
    noBlockWithin k = Set.pi (Finset.range k : Set ℕ) (fun _ => {false}) := by
  ext ω; simp [noBlockWithin]

lemma firstBlockAt_eq_pi (k : ℕ) : firstBlockAt k =
    Set.pi (Finset.range (k + 1) : Set ℕ) (fun i => if i < k then {false} else {true}) := by
  ext ω
  simp only [firstBlockAt, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    split_ifs with h
    · simpa using h1 i h
    · have : i = k := by omega
      subst this; simpa using h2
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · simpa [hi] using h i (by omega)
    · simpa using h k (by omega)

lemma ber_false (p : I) :
    bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - p) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (MeasurableSet.singleton _) (by simp) (by simp),
    ← ENNReal.ofReal_coe_nnreal, coe_toNNReal, coe_symm_eq]

lemma ber_true (p : I) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal p := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (MeasurableSet.singleton _) (by simp) (by simp),
    ← ENNReal.ofReal_coe_nnreal, coe_toNNReal]

lemma one_sub_nonneg' (p : I) : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]

/-! ## Cylinder probabilities -/

theorem prob_no_block_ennreal (p : I) (k : ℕ) :
    miningMeasure p (noBlockWithin k) = ENNReal.ofReal ((1 - p) ^ k) := by
  rw [noBlockWithin_eq_pi, miningMeasure, Measure.infinitePi_pi _ (fun _ _ => .of_discrete)]
  simp only [ber_false, Finset.prod_const, Finset.card_range]
  rw [ENNReal.ofReal_pow (one_sub_nonneg' p)]

theorem prob_first_block_at_ennreal (p : I) (k : ℕ) :
    miningMeasure p (firstBlockAt k) = ENNReal.ofReal ((1 - p) ^ k * p) := by
  rw [firstBlockAt_eq_pi, miningMeasure, Measure.infinitePi_pi _ (fun _ _ => .of_discrete),
    Finset.prod_range_succ]
  have hk : ∀ i ∈ Finset.range k,
      bernoulliMeasure true false p (if i < k then {false} else {true}) =
        ENNReal.ofReal (1 - p) := by
    intro i hi; rw [ite_eq_left (Finset.mem_range.mp hi), ber_false]
  rw [Finset.prod_congr rfl hk, ite_eq_right (lt_irrefl k), ber_true, Finset.prod_const,
    Finset.card_range, ← ENNReal.ofReal_pow (one_sub_nonneg' p),
    ← ENNReal.ofReal_mul (pow_nonneg (one_sub_nonneg' p) _)]

/-- **P(no block in `k` attempts) = (1-p)^k** for an arbitrary success probability `p`. -/
theorem prob_no_block' (p : I) (k : ℕ) :
    (miningMeasure p).real (noBlockWithin k) = (1 - p) ^ k := by
  rw [measureReal_def, prob_no_block_ennreal, ENNReal.toReal_ofReal (pow_nonneg (one_sub_nonneg' p) _)]

/-- **P(first block at attempt `k+1`) = (1-p)^k · p**. -/
theorem prob_first_block_at (p : I) (k : ℕ) :
    (miningMeasure p).real (firstBlockAt k) = (1 - p) ^ k * p := by
  rw [measureReal_def, prob_first_block_at_ennreal,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (one_sub_nonneg' p) _) p.2.1)]

lemma coe_pos_of_ne_zero {p : I} (hp : p ≠ 0) : (0 : ℝ) < p :=
  lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))

/-- With `p > 0` a block is found almost surely. -/
theorem prob_never_block (p : I) (hp : p ≠ 0) : miningMeasure p neverBlock = 0 := by
  have hle : ∀ k, miningMeasure p neverBlock ≤ ENNReal.ofReal ((1 - p) ^ k) := fun k => by
    rw [← prob_no_block_ennreal]; exact measure_mono (fun ω h i _ => h i)
  have hlt : (1 : ℝ) - p < 1 := by linarith [coe_pos_of_ne_zero hp]
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 - (p : ℝ)) ^ k)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (one_sub_nonneg' p) hlt)
  exact le_antisymm (ge_of_tendsto' ht hle) bot_le

/-! ## The waiting time is geometric -/

lemma failures_eq_iff (ω : Ω) (k : ℕ) :
    failuresBeforeBlock ω = k ↔ ω ∈ firstBlockAt k ∨ (k = 0 ∧ ω ∈ neverBlock) := by
  by_cases hS : ∃ n, ω n = true
  · have hne : ω ∉ neverBlock := by
      intro h; obtain ⟨n, hn⟩ := hS; rw [h n] at hn; exact Bool.false_ne_true hn
    have hS1 : ({n | ω n = true} : Set ℕ).Nonempty := hS
    simp only [firstBlockAt, Set.mem_ofPred_eq, hne, and_false, or_false]
    constructor
    · intro h
      have hmem : ω (failuresBeforeBlock ω) = true := Nat.sInf_mem hS1
      refine ⟨fun i hi => ?_, h ▸ hmem⟩
      have : i ∉ {n | ω n = true} := Nat.notMem_of_lt_sInf (by rw [← h] at hi; exact hi)
      simpa using this
    · rintro ⟨h1, h2⟩
      refine le_antisymm (Nat.sInf_le h2) (not_lt.mp fun hlt => ?_)
      have hmem : ω (failuresBeforeBlock ω) = true := Nat.sInf_mem hS1
      rw [h1 _ hlt] at hmem; exact Bool.false_ne_true hmem
  · have hS0 : ∀ n, ω n = false := fun n => by
      cases hω : ω n
      · rfl
      · exact absurd ⟨n, hω⟩ hS
    have hnev : ω ∈ neverBlock := hS0
    have hS' : {n | ω n = true} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun n hn => by
        rw [Set.mem_ofPred_eq, hS0 n] at hn; exact Bool.false_ne_true hn)
    rw [failuresBeforeBlock, hS', Nat.sInf_empty]
    simp only [hnev, and_true]
    constructor
    · intro h; right; exact h.symm
    · rintro (⟨_, h⟩ | h)
      · rw [hS0 k] at h; exact absurd h Bool.false_ne_true
      · exact h.symm

lemma failures_preimage (k : ℕ) :
    failuresBeforeBlock ⁻¹' {k} = firstBlockAt k ∪ {ω | k = 0 ∧ ω ∈ neverBlock} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
    failures_eq_iff]

lemma measurableSet_firstBlockAt (k : ℕ) : MeasurableSet (firstBlockAt k) := by
  rw [firstBlockAt_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => .of_discrete)

lemma measurableSet_neverBlock : MeasurableSet neverBlock := by
  have : neverBlock = Set.pi Set.univ (fun _ => ({false} : Set Bool)) := by
    ext ω; simp [neverBlock]
  rw [this]; exact MeasurableSet.pi Set.countable_univ (fun _ _ => .of_discrete)

lemma measurable_failures : Measurable failuresBeforeBlock := by
  refine measurable_to_countable' (fun k => ?_)
  rw [failures_preimage]
  refine (measurableSet_firstBlockAt k).union ?_
  by_cases hk : k = 0
  · subst hk; simp only [true_and, Set.ofPred_mem_eq]; exact measurableSet_neverBlock
  · simp [hk]

/-- **The number of failed hashes before the first block has law `geometricMeasure p`**
(Mathlib's geometric distribution, `{n} ↦ (1-p)^n p`). -/
theorem failuresBeforeBlock_law (p : I) (hp : p ≠ 0) :
    (miningMeasure p).map failuresBeforeBlock = geometricMeasure p := by
  refine Measure.ext_of_singleton (fun k => ?_)
  rw [Measure.map_apply measurable_failures (MeasurableSet.singleton k), failures_preimage,
    geometricMeasure_singleton hp, ← prob_first_block_at_ennreal p k]
  apply le_antisymm
  · calc _ ≤ miningMeasure p (firstBlockAt k) +
          miningMeasure p {ω | k = 0 ∧ ω ∈ neverBlock} := measure_union_le _ _
      _ = _ := by rw [measure_mono_null (s := {ω | k = 0 ∧ ω ∈ neverBlock}) (fun ω h => h.2) (prob_never_block p hp), add_zero]
  · exact measure_mono Set.subset_union_left

/-- **Headline (1).** Bitcoin mining at target `target`: the number of hashes until the first
valid block is geometric — it equals `k+1` with probability `(1-p)^k · p`, `p = (target+1)/2^256`;
and its failure count has Mathlib's `geometricMeasure` law. -/
theorem hashesUntilBlock_geometric (target : ℕ) (h : target < 2 ^ 256) :
    (miningMeasure (hashP target h)).map failuresBeforeBlock = geometricMeasure (hashP target h) ∧
    ∀ k : ℕ, (miningMeasure (hashP target h)).real {ω | hashesUntilBlock ω = k + 1} =
      (1 - hashProb target) ^ k * hashProb target := by
  have hne := hashP_ne_zero target h
  refine ⟨failuresBeforeBlock_law _ hne, fun k => ?_⟩
  have hset : {ω | hashesUntilBlock ω = k + 1} = failuresBeforeBlock ⁻¹' {k} := by
    ext ω; simp [hashesUntilBlock]
  rw [hset, measureReal_def, ← Measure.map_apply measurable_failures (.singleton k),
    failuresBeforeBlock_law _ hne, ← measureReal_def, geometricMeasure_real_singleton hne]
  rfl

/-! ## Expected number of hashes -/

lemma norm_one_sub_lt {p : I} (hp : p ≠ 0) : ‖(1 : ℝ) - p‖ < 1 := by
  have := coe_pos_of_ne_zero hp
  rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith [p.2.2]

/-- Mean number of failed hashes before a block: `(1-p)/p`. -/
theorem expected_failures (p : I) (hp : p ≠ 0) :
    ∫ ω, (failuresBeforeBlock ω : ℝ) ∂(miningMeasure p) = (1 - p) / p := by
  have hp0 := coe_pos_of_ne_zero hp
  rw [← integral_map (φ := failuresBeforeBlock) (f := fun n : ℕ => (n : ℝ))
      measurable_failures.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    failuresBeforeBlock_law p hp, integral_geometricMeasure hp]
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one (norm_one_sub_lt hp)).mul_left (p : ℝ)
  calc ∑' n : ℕ, ((1 - (p : ℝ)) ^ n * p) • (n : ℝ)
      = ∑' n : ℕ, (p : ℝ) * (n * (1 - p) ^ n) :=
        tsum_congr (fun n => by simp only [smul_eq_mul]; ring)
    _ = (1 - p) / p := by
        rw [hs.tsum_eq, sub_sub_cancel]; field_simp

/-- Mean number of hashes until (and including) the first block: `1/p`. -/
theorem expected_hashes (p : I) (hp : p ≠ 0) :
    ∫ ω, (hashesUntilBlock ω : ℝ) ∂(miningMeasure p) = 1 / p := by
  have hp0 := coe_pos_of_ne_zero hp
  have hfun : (fun ω => (hashesUntilBlock ω : ℝ)) =
      fun ω => (fun n : ℕ => (n : ℝ) + 1) (failuresBeforeBlock ω) := by
    funext ω; simp [hashesUntilBlock]
  rw [hfun, ← integral_map (φ := failuresBeforeBlock) (f := fun n : ℕ => (n : ℝ) + 1)
      measurable_failures.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    failuresBeforeBlock_law p hp, integral_geometricMeasure hp]
  have hlt : (1 : ℝ) - p < 1 := by linarith
  have hs := ((hasSum_coe_mul_geometric_of_norm_lt_one (norm_one_sub_lt hp)).add
    (hasSum_geometric_of_lt_one (one_sub_nonneg' p) hlt)).mul_left (p : ℝ)
  calc ∑' n : ℕ, ((1 - (p : ℝ)) ^ n * p) • ((n : ℝ) + 1)
      = ∑' n : ℕ, (p : ℝ) * (n * (1 - p) ^ n + (1 - p) ^ n) :=
        tsum_congr (fun n => by simp only [smul_eq_mul]; ring)
    _ = 1 / p := by
        rw [hs.tsum_eq, sub_sub_cancel]; field_simp; ring

/-- **Headline (2).** Expected hashes per block is `1/p = 2^256/(target+1)`;
expected failures is `(1-p)/p`. -/
theorem expected_hashes_eq_inv_p (target : ℕ) (h : target < 2 ^ 256) :
    ∫ ω, (hashesUntilBlock ω : ℝ) ∂(miningMeasure (hashP target h)) = 1 / hashProb target ∧
    ∫ ω, (hashesUntilBlock ω : ℝ) ∂(miningMeasure (hashP target h)) =
      2 ^ 256 / ((target : ℝ) + 1) ∧
    ∫ ω, (failuresBeforeBlock ω : ℝ) ∂(miningMeasure (hashP target h)) =
      (1 - hashProb target) / hashProb target := by
  refine ⟨expected_hashes _ (hashP_ne_zero target h), ?_,
    expected_failures _ (hashP_ne_zero target h)⟩
  rw [expected_hashes _ (hashP_ne_zero target h)]
  show 1 / hashProb target = _
  rw [hashProb, one_div_div]

/-! ## No block in `k` attempts -/

/-- **Headline (3a).** P(no block in `k` hashes) = `(1-p)^k`. -/
theorem prob_no_block (target : ℕ) (h : target < 2 ^ 256) (k : ℕ) :
    (miningMeasure (hashP target h)).real (noBlockWithin k) = (1 - hashProb target) ^ k :=
  prob_no_block' _ k

/-- **Headline (3b).** P(no block in `k` hashes) ≤ `exp(-p k)`. -/
theorem prob_no_block_le_exp (target : ℕ) (h : target < 2 ^ 256) (k : ℕ) :
    (miningMeasure (hashP target h)).real (noBlockWithin k) ≤
      Real.exp (-(hashProb target) * k) := by
  rw [prob_no_block]
  calc (1 - hashProb target) ^ k ≤ (Real.exp (-(hashProb target))) ^ k :=
        pow_le_pow_left₀ (by linarith [hashProb_le_one h]) (Real.one_sub_le_exp_neg _) k
    _ = Real.exp (-(hashProb target) * k) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Headline (3c).** P(no block in `k` hashes) → 0 as `k → ∞`. -/
theorem prob_no_block_tendsto_zero (target : ℕ) (h : target < 2 ^ 256) :
    Tendsto (fun k : ℕ => (miningMeasure (hashP target h)).real (noBlockWithin k))
      atTop (𝓝 0) := by
  simp_rw [prob_no_block]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hashProb_le_one h])
    (by linarith [hashProb_pos target])

/-! ## Sanity checks ("tests") -/

/-- Maximal target `2^256-1`: every hash wins. -/
example : hashProb (2 ^ 256 - 1) = 1 := by norm_num [hashProb]

/-- Target `2^255-1`: a fair coin; expected 2 hashes per block. -/
example : hashProb (2 ^ 255 - 1) = 1 / 2 := by norm_num [hashProb]

example : ∫ ω, (hashesUntilBlock ω : ℝ) ∂(miningMeasure (hashP (2 ^ 255 - 1) (by norm_num))) = 2 := by
  rw [(expected_hashes_eq_inv_p _ _).2.1]; norm_num

/-- Bitcoin difficulty-1 target `0x00000000FFFF << 208`. -/
def diff1Target : ℕ := 0xFFFF * 2 ^ 208

lemma diff1Target_lt : diff1Target < 2 ^ 256 := by norm_num [diff1Target]

/-- At difficulty 1 the expected number of hashes per block is just over `2^32`
(`2^32 < E < 2^32 + 2^17`), matching the folklore "difficulty × 2^32". -/
example : (2 : ℝ) ^ 32 <
      ∫ ω, (hashesUntilBlock ω : ℝ) ∂(miningMeasure (hashP diff1Target diff1Target_lt)) ∧
    ∫ ω, (hashesUntilBlock ω : ℝ) ∂(miningMeasure (hashP diff1Target diff1Target_lt)) <
      2 ^ 32 + 2 ^ 17 := by
  rw [(expected_hashes_eq_inv_p _ _).2.1]
  norm_num [diff1Target]

/-- Fair-coin target: P(no block in 3 hashes) = 1/8. -/
example : (miningMeasure (hashP (2 ^ 255 - 1) (by norm_num))).real (noBlockWithin 3) = 1 / 8 := by
  rw [prob_no_block]; norm_num [hashProb]

end BtcMining

#print axioms BtcMining.hashesUntilBlock_geometric
#print axioms BtcMining.failuresBeforeBlock_law
#print axioms BtcMining.expected_hashes_eq_inv_p
#print axioms BtcMining.prob_no_block
#print axioms BtcMining.prob_no_block_le_exp
#print axioms BtcMining.prob_no_block_tendsto_zero
