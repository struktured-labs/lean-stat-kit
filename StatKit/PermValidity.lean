/-
  StatKit.PermValidity: EXACT FINITE-SAMPLE VALIDITY of permutation tests.

  Headline (`permutation_test_valid`): let a finite group `G` act on a finite data space `Ω`,
  let `P : Ω → K` be a probability mass function (nonnegative, sums to 1) that is `G`-invariant
  (`P (g • x) = P x`, i.e. exchangeability), and let `T : Ω → β` be ANY statistic into a linear
  order.  Then the permutation p-value
      `p(x) = #{g : G | T x ≤ T (g • x)} / |G|`
  satisfies `P(p(X) ≤ α) ≤ α` for every `α ≥ 0` (so in particular all `α ∈ [0,1]`).
  `K` is any ordered field: `ℚ` (exact) and `ℝ` both work.

  Proof (self-contained, no measure theory): average the indicator of `{p ≤ α}` over the group
  using invariance of `P`; then a rank lemma (`rank_card_le`): among `N` real values the number of
  indices whose "upper rank" `#{j | t i ≤ t j}` is `≤ a` is itself `≤ a`.

  Instances: `S_n` acting on `Fin n → V` (`permPValue_valid`, bridges to `StatKit.Permutation.permPValue`),
  i.i.d. sampling from a finite distribution (`iid_exchangeable`), the two-sample difference-in-means
  test (`twoSample_valid`), a concrete exact-ℚ p-value (`twoSample_example`), and the Monte-Carlo
  permutation p-value with the +1 correction (`mc_pvalue_valid`).

  Assumptions are explicit hypotheses (invariance / exchangeability of the data law).  Nothing is
  claimed about non-exchangeable data, and the MC theorem takes exchangeability of the B+1
  statistics as a hypothesis (it does not derive it from drawing random permutations).
-/
import Mathlib
import StatKit.Permutation

open Finset

namespace StatKit.PermValidity

/-! ## 1. Rank lemma and group-averaging lemma -/

section Core

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Among `t : ι → V`, the number of indices `i` with upper rank `#{j | t i ≤ t j} ≤ a`
is at most `a` (for `a ≥ 0`): the minimiser of `t` over that set has rank at least the set's size. -/
theorem rank_card_le {ι V : Type*} [Fintype ι] [LinearOrder V] (t : ι → V) (a : K) (ha : 0 ≤ a) :
    ((#{i | ((#{j | t i ≤ t j} : ℕ) : K) ≤ a} : ℕ) : K) ≤ a := by
  set S : Finset ι := {i | ((#{j | t i ≤ t j} : ℕ) : K) ≤ a} with hS
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simpa using ha
  · obtain ⟨i0, hi0, hmin⟩ := S.exists_min_image t h
    have hsub : S ⊆ ({j | t i0 ≤ t j} : Finset ι) := fun i hi => by simpa using hmin i hi
    have h1 : ((#S : ℕ) : K) ≤ ((#{j | t i0 ≤ t j} : ℕ) : K) := by exact_mod_cast card_le_card hsub
    exact h1.trans (by simpa [hS] using hi0)

/-- Group-averaging lemma: if `P` is a PMF invariant under a finite family of bijections `σ i`, and
for every `x` at most `α·|ι|` of the points `σ i x` lie in the event `A`, then `P(A) ≤ α`. -/
theorem avg_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι] [Nonempty ι]
    (P : Ω → K) (hP : ∀ x, 0 ≤ P x) (hsum : ∑ x, P x = 1)
    (σ : ι → Equiv.Perm Ω) (hinv : ∀ i x, P (σ i x) = P x)
    (A : Ω → Prop) [DecidablePred A] (α : K)
    (hA : ∀ x, ((#{i | A (σ i x)} : ℕ) : K) ≤ α * (Fintype.card ι : K)) :
    ∑ x with A x, P x ≤ α := by
  have hcard : (0 : K) < (Fintype.card ι : K) := by exact_mod_cast Fintype.card_pos
  have key : (Fintype.card ι : K) * ∑ x with A x, P x
      = ∑ x, P x * ((#{i | A (σ i x)} : ℕ) : K) := by
    calc (Fintype.card ι : K) * ∑ x with A x, P x
        = ∑ _i : ι, ∑ x with A x, P x := by simp [mul_comm]
      _ = ∑ i : ι, ∑ x, if A x then P x else 0 := by simp [sum_filter]
      _ = ∑ i : ι, ∑ x, if A (σ i x) then P x else 0 := by
          refine sum_congr rfl fun i _ => ?_
          rw [← Equiv.sum_comp (σ i) (fun y => if A y then P y else 0)]
          exact sum_congr rfl fun x _ => by simp [hinv]
      _ = ∑ x, ∑ i : ι, if A (σ i x) then P x else 0 := sum_comm
      _ = ∑ x, P x * ((#{i | A (σ i x)} : ℕ) : K) := by
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hle : ∑ x, P x * ((#{i | A (σ i x)} : ℕ) : K) ≤ ∑ x, P x * (α * (Fintype.card ι : K)) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hA x) (hP x)
  rw [← sum_mul, hsum, one_mul] at hle
  rw [← mul_le_mul_iff_of_pos_left hcard, key]
  linarith [mul_comm α (Fintype.card ι : K)]

end Core

/-! ## 2. Headline: exact validity for a finite group acting on a finite space -/

section GroupTest

variable {G Ω β : Type*} [Group G] [Fintype G] [MulAction G Ω] [LinearOrder β]

/-- Permutation (randomisation) p-value of `T` at `x` w.r.t. the group `G`:
`#{g : G | T x ≤ T (g • x)} / |G|`. -/
def gPValue (T : Ω → β) (x : Ω) : ℚ :=
  (#{g : G | T x ≤ T (g • x)} : ℚ) / (Fintype.card G : ℚ)

/-- The p-value of `g • x` is the upper rank of `T (g • x)` among the orbit values `T (h • x)`. -/
theorem card_pvalue_smul (T : Ω → β) (x : Ω) (g : G) :
    #{h : G | T (g • x) ≤ T (h • g • x)} = #{h : G | T (g • x) ≤ T (h • x)} :=
  card_equiv (Equiv.mulRight g) (by intro h; simp [mul_smul])

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Exact validity of permutation tests (headline).**  If a finite group `G` acts on a finite
space `Ω`, the data PMF `P` is `G`-invariant, and `T` is any statistic, then
`P(gPValue T X ≤ α) ≤ α` for all `α ≥ 0`. -/
theorem permutation_test_valid [Fintype Ω] (T : Ω → β) (P : Ω → K)
    (hP : ∀ x, 0 ≤ P x) (hsum : ∑ x, P x = 1) (hinv : ∀ (g : G) x, P (g • x) = P x)
    (α : K) (hα : 0 ≤ α) :
    ∑ x with ((gPValue (G := G) T x : ℚ) : K) ≤ α, P x ≤ α := by
  have hG : (0 : K) < (Fintype.card G : K) := by exact_mod_cast Fintype.card_pos
  refine avg_bound P hP hsum (fun g : G => MulAction.toPerm g) (fun g x => hinv g x) _ α ?_
  intro x
  have hrank := rank_card_le (K := K) (fun g : G => T (g • x)) (α * (Fintype.card G : K))
    (mul_nonneg hα hG.le)
  refine le_of_eq_of_le ?_ hrank
  congr 2
  ext g
  simp only [mem_filter, mem_univ, true_and, MulAction.toPerm_apply, gPValue]
  rw [card_pvalue_smul]
  push_cast
  rw [div_le_iff₀ hG]

/-- `PMF` form of the headline: `P.toOuterMeasure {x | p(x) ≤ α} ≤ ofReal α`. -/
theorem permutation_test_valid_pmf [Fintype Ω] (T : Ω → β) (P : PMF Ω)
    (hinv : ∀ (g : G) x, P (g • x) = P x) (α : ℝ) (hα : 0 ≤ α) :
    P.toOuterMeasure {x | ((gPValue (G := G) T x : ℚ) : ℝ) ≤ α} ≤ ENNReal.ofReal α := by
  classical
  have hne : ∀ x, P x ≠ ⊤ := fun x => P.apply_ne_top x
  have hsum : ∑ x, (P x).toReal = 1 := by
    have := P.tsum_coe
    rw [tsum_fintype] at this
    have h2 := congrArg ENNReal.toReal this
    rwa [ENNReal.toReal_sum (fun x _ => hne x), ENNReal.toReal_one] at h2
  have hmain := permutation_test_valid (G := G) (K := ℝ) T (fun x => (P x).toReal)
    (fun x => ENNReal.toReal_nonneg) hsum (fun g x => by simp [hinv g x]) α hα
  rw [PMF.toOuterMeasure_apply_fintype]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [← sum_filter]
  calc ∑ x with ((gPValue (G := G) T x : ℚ) : ℝ) ≤ α, P x
      = ENNReal.ofReal (∑ x with ((gPValue (G := G) T x : ℚ) : ℝ) ≤ α, (P x).toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => ENNReal.toReal_nonneg)]
        exact sum_congr rfl fun x _ => (ENNReal.ofReal_toReal (hne x)).symm
    _ ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal hmain

/-- Why the hypothesis is needed: without invariance, validity fails.  `S₂ = Perm Bool` acts on
`Bool`, `T = id`; the p-value is `1` at `false` and `1/2` at `true`, so for the (non-invariant)
point mass at `true`, `P(p ≤ 1/2) = 1 > 1/2`. -/
theorem not_valid_without_invariance :
    ∃ P : Bool → ℚ, (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧
      ¬ (∑ x with ((gPValue (G := Equiv.Perm Bool) (id : Bool → Bool) x : ℚ) : ℚ) ≤ 1 / 2, P x ≤ 1 / 2) := by
  refine ⟨fun b => if b then 1 else 0, ?_, ?_, ?_⟩ <;> decide +kernel

end GroupTest

/-! ## 3. Symmetric group acting on samples; bridge to `StatKit.Permutation.permPValue` -/

section SymmetricGroup

variable {n : ℕ} {V : Type*}

/-- `S_n` acts on samples `Fin n → V` by `π • x = x ∘ π⁻¹`. -/
@[instance_reducible] def sampleAction (n : ℕ) (V : Type*) : MulAction (Equiv.Perm (Fin n)) (Fin n → V) where
  smul π x := x ∘ ⇑π⁻¹
  one_smul x := by funext i; simp [HSMul.hSMul, SMul.smul]
  mul_smul π σ x := by funext i; simp [HSMul.hSMul, SMul.smul, mul_inv_rev]

attribute [local instance] sampleAction

theorem sampleAction_smul (π : Equiv.Perm (Fin n)) (x : Fin n → V) : π • x = x ∘ ⇑π⁻¹ := rfl

/-- The generic group p-value for `S_n` acting on samples is exactly the existing
`StatKit.Permutation.permPValue` (`#{π | T x ≤ T (x ∘ π)} / n!`). -/
theorem gPValue_eq_permPValue {β : Type*} [LinearOrder β] (T : (Fin n → V) → β) (x : Fin n → V) :
    gPValue (G := Equiv.Perm (Fin n)) T x = StatKit.Permutation.permPValue T x := by
  unfold gPValue StatKit.Permutation.permPValue
  rw [Fintype.card_perm, Fintype.card_fin]
  congr 2
  exact card_equiv (Equiv.inv _) (by intro π; simp only [mem_filter, mem_univ, true_and, sampleAction_smul]; rfl)

/-- **Validity of the exact permutation test (Mathlib-free statement).**  For data on a finite
alphabet `V`, any exchangeable PMF `P` on `Fin n → V` (`P (x ∘ π) = P x` for all `π ∈ S_n`) and any
statistic `T`, the exact permutation p-value `permPValue T` satisfies `P(p ≤ α) ≤ α`. -/
theorem permPValue_valid {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] {β : Type*} [LinearOrder β] (T : (Fin n → V) → β) (P : (Fin n → V) → K)
    (hP : ∀ x, 0 ≤ P x) (hsum : ∑ x, P x = 1)
    (hex : ∀ (π : Equiv.Perm (Fin n)) x, P (x ∘ π) = P x) (α : K) (hα : 0 ≤ α) :
    ∑ x with ((StatKit.Permutation.permPValue T x : ℚ) : K) ≤ α, P x ≤ α := by
  have := permutation_test_valid (G := Equiv.Perm (Fin n)) (K := K) T P hP hsum
    (fun g x => by rw [sampleAction_smul]; exact hex g⁻¹ x) α hα
  simpa only [gPValue_eq_permPValue] using this

/-- I.i.d. samples from a finite distribution `q` are exchangeable: `∏ q (x i)` is permutation
invariant. -/
theorem iid_exchangeable {K : Type*} [CommMonoid K] (q : V → K) (π : Equiv.Perm (Fin n)) (x : Fin n → V) :
    ∏ i, q ((x ∘ π) i) = ∏ i, q (x i) :=
  Equiv.prod_comp π (fun i => q (x i))

theorem iid_sum_one {K : Type*} [CommSemiring K] [Fintype V] (q : V → K) (hq : ∑ v, q v = 1) :
    ∑ x : Fin n → V, ∏ i, q (x i) = 1 := by
  have := Finset.prod_univ_sum (fun (_ : Fin n) => (univ : Finset V)) (fun _ v => q v)
  simp only [Fintype.piFinset_univ, hq, prod_const_one] at this
  exact this.symm

/-- Permutation test validity for i.i.d. sampling from a finite distribution `q` (null hypothesis:
all `n` observations have the same law). -/
theorem iid_permutation_valid {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] {β : Type*} [LinearOrder β] (T : (Fin n → V) → β) (q : V → K)
    (hq : ∀ v, 0 ≤ q v) (hqsum : ∑ v, q v = 1) (α : K) (hα : 0 ≤ α) :
    ∑ x with ((StatKit.Permutation.permPValue T x : ℚ) : K) ≤ α, ∏ i, q (x i) ≤ α :=
  permPValue_valid T (fun x => ∏ i, q (x i)) (fun _ => prod_nonneg fun _ _ => hq _)
    (iid_sum_one q hqsum) (fun π x => iid_exchangeable q π x) α hα

end SymmetricGroup

/-! ## 4. Two-sample test: difference in means -/

section TwoSample

variable {V : Type*}

/-- Difference of group means for a pooled sample `x : Fin (m+k) → V`: first `m` positions form
sample 1, last `k` positions sample 2, `f : V → ℚ` reads off the numeric value. -/
def twoSampleStat (f : V → ℚ) (m k : ℕ) (x : Fin (m + k) → V) : ℚ :=
  (∑ i : Fin m, f (x (Fin.castAdd k i))) / m - (∑ j : Fin k, f (x (Fin.natAdd m j))) / k

/-- **Two-sample permutation test is exactly valid** under the null that all `m+k` observations
are i.i.d. from one finite distribution `q`: `P(p ≤ α) ≤ α` for the one-sided
(large difference in means) exact permutation p-value over all `(m+k)!` permutations. -/
theorem twoSample_valid {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] (f : V → ℚ) (m k : ℕ) (q : V → K) (hq : ∀ v, 0 ≤ q v) (hqsum : ∑ v, q v = 1)
    (α : K) (hα : 0 ≤ α) :
    ∑ x with ((StatKit.Permutation.permPValue (twoSampleStat f m k) x : ℚ) : K) ≤ α,
      ∏ i, q (x i) ≤ α :=
  iid_permutation_valid (twoSampleStat f m k) q hq hqsum α hα

/-- Concrete exact example (all `5! = 120` permutations enumerated by kernel `decide`,
no `native_decide`): sample 1 = (9, 8), sample 2 = (3, 1, 2).  Sample 1 is the top pair, so only
that split (12 of 120 permutations) is as extreme: exact p-value `12/120 = 1/10`. -/
theorem twoSample_example_top :
    StatKit.Permutation.permPValue (twoSampleStat (id : ℚ → ℚ) 2 3) ![9, 8, 3, 1, 2] = 1 / 10 := by
  decide +kernel

/-- Sample 1 = (5, 2), sample 2 = (4, 1, 3): exact p-value `2/5` (4 of the 10 splits have
sum of sample 1 ≥ 7). -/
theorem twoSample_example_mid :
    StatKit.Permutation.permPValue (twoSampleStat (id : ℚ → ℚ) 2 3) ![5, 2, 4, 1, 3] = 2 / 5 := by
  decide +kernel

/-- 3 vs 3: sample 1 = (6, 5, 3), sample 2 = (4, 1, 2); all `6! = 720` permutations enumerated by
kernel `decide`.  Only 2 of the 20 splits ({6,5,4}, {6,5,3}) have sample-1 sum ≥ 14: `p = 1/10`. -/
theorem twoSample_example_33 :
    StatKit.Permutation.permPValue (twoSampleStat (id : ℚ → ℚ) 3 3) ![6, 5, 3, 4, 1, 2] = 1 / 10 := by
  decide +kernel

end TwoSample

/-! ## 5. Monte-Carlo permutation p-value with the +1 correction -/

section MonteCarlo

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {V : Type*} [Fintype V] [LinearOrder V]

/-- MC permutation p-value from `B+1` statistics `x 0` (observed) and `x 1 … x B` (resampled):
`(1 + #{b ≤ B | x 0 ≤ x b}) / (B + 1)`. -/
def mcPValue (B : ℕ) (x : Fin (B + 1) → V) : ℚ :=
  (1 + (#{b : Fin B | x 0 ≤ x b.succ} : ℚ)) / ((B : ℚ) + 1)

omit [Fintype V] in
theorem mcPValue_eq (B : ℕ) (x : Fin (B + 1) → V) :
    mcPValue B x = (#{j : Fin (B + 1) | x 0 ≤ x j} : ℚ) / ((B : ℚ) + 1) := by
  unfold mcPValue
  congr 1
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  push_cast
  simp

omit [Fintype V] [LinearOrder V] in
theorem arrowCongr_swap_apply {B : ℕ} (j : Fin (B + 1)) (x : Fin (B + 1) → V) :
    Equiv.arrowCongr (Equiv.swap 0 j) (Equiv.refl V) x = x ∘ ⇑(Equiv.swap 0 j) := by
  funext i; simp [Equiv.arrowCongr_apply]

/-- **The `+1`-corrected Monte-Carlo permutation p-value is super-uniform** whenever the `B+1`
statistics are exchangeable (`P (x ∘ σ) = P x` for all `σ ∈ S_{B+1}`): `P(p_MC ≤ α) ≤ α`,
for every `α ≥ 0`.  (Statistics take values in a finite linear order `V`; ties are allowed.) -/
theorem mc_pvalue_valid (B : ℕ) (P : (Fin (B + 1) → V) → K) (hP : ∀ x, 0 ≤ P x)
    (hsum : ∑ x, P x = 1) (hex : ∀ (σ : Equiv.Perm (Fin (B + 1))) x, P (x ∘ σ) = P x)
    (α : K) (hα : 0 ≤ α) :
    ∑ x with ((mcPValue B x : ℚ) : K) ≤ α, P x ≤ α := by
  have hN : (0 : K) < (Fintype.card (Fin (B + 1)) : K) := by exact_mod_cast Fintype.card_pos
  have hN' : (0 : K) < (B : K) + 1 := by positivity
  refine avg_bound P hP hsum
    (fun j : Fin (B + 1) => (Equiv.arrowCongr (Equiv.swap 0 j) (Equiv.refl V)))
    (fun j x => ?_) _ α ?_
  · simpa only [arrowCongr_swap_apply] using hex (Equiv.swap 0 j) x
  · intro x
    have hrank := rank_card_le (K := K) x (α * (Fintype.card (Fin (B + 1)) : K))
      (mul_nonneg hα hN.le)
    refine le_of_eq_of_le ?_ hrank
    congr 2
    ext j
    have hc : #{i : Fin (B + 1) | (x ∘ ⇑(Equiv.swap 0 j)) 0 ≤ (x ∘ ⇑(Equiv.swap 0 j)) i}
        = #{i : Fin (B + 1) | x j ≤ x i} :=
      card_equiv (Equiv.swap 0 j) (by intro i; simp)
    simp only [mem_filter, mem_univ, true_and, arrowCongr_swap_apply, mcPValue_eq]
    rw [hc]
    push_cast
    rw [div_le_iff₀ hN', Fintype.card_fin]
    push_cast
    rfl

end MonteCarlo


end StatKit.PermValidity
