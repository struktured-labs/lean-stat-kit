import ChainProb.BtcMining
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Nakamoto whitepaper §11 ("Calculations"): attacker catch-up and double-spend probability.

Model (stated, not derived), on top of `BtcMining`:
* The block race is an i.i.d. stream `ω : ℕ → Bool` with law `miningMeasure p`
  (`Measure.infinitePi` of `bernoulliMeasure true false p`): `true` = the honest chain finds the
  next block (prob `p`), `false` = the attacker does (prob `q = 1 - p`).
* The attacker starts `z` blocks behind; each honest block raises the deficit by 1, each attacker
  block lowers it by 1 (biased ±1 random walk). "Catch up" = the deficit ever reaches 0.

Not covered:
* The Poisson count of attacker progress is Nakamoto's own approximation. `nakamotoP` is a
  definition, not derived from the race model; only its `(q/p)^{z-k}` factor is linked, via
  `nakamotoP_eq_catchUp`.
* There is no negative-binomial bound on the event that the attacker mines `z` blocks before
  the honest chain does.
* The case `p = 0` is excluded from the attacker-majority theorem
  (`catchUp_prob_of_attacker_majority`).
* Network latency, selfish mining, difficulty changes, and wall-clock time.
-/
open MeasureTheory ProbabilityTheory Filter Topology unitInterval BtcMining
open scoped ENNReal NNReal

namespace BtcNakamoto

/-! ## Race model on finite prefixes -/

/-- Probability of one block outcome: `true` = honest (`p`), `false` = attacker (`1-p`). -/
noncomputable def w (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

lemma w_nonneg (p : I) (b : Bool) : 0 ≤ w p b := by
  cases b
  · simpa [w] using one_sub_nonneg' p
  · simpa [w] using p.2.1

/-- `hit z l`: an attacker `z` blocks behind catches up (deficit `0`) within the block list `l`. -/
def hit : ℕ → List Bool → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | z + 1, b :: l => hit (if b then z + 2 else z) l

@[simp] lemma hit_zero (l : List Bool) : hit 0 l = true := by cases l <;> rfl

lemma hit_append : ∀ (z : ℕ) (l l' : List Bool), hit z l = true → hit z (l ++ l') = true
  | 0, _, _, _ => hit_zero _
  | _ + 1, [], _, h => by simp [hit] at h
  | z + 1, b :: l, l', h => by
      simp only [List.cons_append, hit] at h ⊢
      exact hit_append _ l l' h

/-- Combinatorial finite-horizon catch-up probability: sum of path weights over the
`2^n` block sequences of length `n` on which the attacker catches up. -/
noncomputable def catchN (p : ℝ) (n z : ℕ) : ℝ :=
  ∑ x : Fin n → Bool, if hit z (List.ofFn x) = true then ∏ i, w p (x i) else 0

lemma sum_cons {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, F x = ∑ x : Fin n → Bool, F (Fin.cons true x) +
      ∑ x : Fin n → Bool, F (Fin.cons false x) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

lemma catchN_zero (p : ℝ) (n : ℕ) : catchN p n 0 = 1 := by
  induction n with
  | zero => simp [catchN]
  | succ n ih =>
    have ih' : ∑ x : Fin n → Bool, ∏ i, w p (x i) = 1 := by simpa [catchN] using ih
    rw [catchN, sum_cons]
    simp only [hit_zero, ite_true, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih']
    simp [w]

lemma catchN_empty (p : ℝ) (z : ℕ) : catchN p 0 (z + 1) = 0 := by simp [catchN, hit]

/-- First-step (ruin) recurrence for the finite-horizon probabilities. -/
lemma catchN_succ (p : ℝ) (n z : ℕ) :
    catchN p (n + 1) (z + 1) = p * catchN p n (z + 2) + (1 - p) * catchN p n z := by
  rw [catchN, sum_cons, catchN, catchN, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;>
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, hit, Fin.prod_univ_succ, w,
      ite_true, Bool.false_eq_true, ite_false] <;>
    split_ifs <;> simp

/-! ## Gambler's-ruin algebra -/

/-- `p·r² + q = r` for `r = q/p`. -/
lemma ruin_identity {p : ℝ} (hp : 0 < p) : p * ((1 - p) / p) ^ 2 + (1 - p) = (1 - p) / p := by
  field_simp; ring

/-- **Recurrence characterization**: `c(z) = (q/p)^z` solves the ruin recurrence
`c(z) = p·c(z+1) + q·c(z-1)` (written for `z+1 ≥ 1`), with `c(0) = 1`. -/
theorem catchUp_pow_recurrence {p : ℝ} (hp : 0 < p) (z : ℕ) :
    ((1 - p) / p) ^ (z + 1) = p * ((1 - p) / p) ^ (z + 2) + (1 - p) * ((1 - p) / p) ^ z := by
  have h := ruin_identity hp
  calc ((1 - p) / p) ^ (z + 1) = ((1 - p) / p) ^ z * ((1 - p) / p) := pow_succ _ _
    _ = ((1 - p) / p) ^ z * (p * ((1 - p) / p) ^ 2 + (1 - p)) := by rw [h]
    _ = _ := by ring

/-- Every finite horizon is dominated by `(q/p)^z` (minimality / supersolution bound). -/
lemma catchN_le_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ n z, catchN p n z ≤ ((1 - p) / p) ^ z := by
  have hr : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
  intro n
  induction n with
  | zero =>
    intro z; cases z with
    | zero => simp [catchN_zero]
    | succ z => rw [catchN_empty]; exact pow_nonneg hr _
  | succ n ih =>
    intro z; cases z with
    | zero => simp [catchN_zero]
    | succ z =>
      rw [catchN_succ, catchUp_pow_recurrence hp0]
      have h1 := ih (z + 2); have h2 := ih z
      have hq : 0 ≤ 1 - p := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le, mul_le_mul_of_nonneg_left h2 hq]

/-- Uniqueness for the ruin recurrence: increments are geometric and `f` is an affine
function of the geometric partial sums. -/
lemma ruin_increments {p : ℝ} (hp0 : 0 < p) (f : ℕ → ℝ)
    (hrec : ∀ z, f (z + 1) = p * f (z + 2) + (1 - p) * f z) :
    ∀ z, f z = f 0 + (f 1 - f 0) * ∑ k ∈ Finset.range z, ((1 - p) / p) ^ k := by
  have hd : ∀ z, f (z + 1) - f z = ((1 - p) / p) ^ z * (f 1 - f 0) := by
    intro z
    induction z with
    | zero => simp
    | succ z ih =>
      have h : p * (f (z + 2) - f (z + 1)) = (1 - p) * (f (z + 1) - f z) := by
        linarith [hrec z]
      have h' : f (z + 1 + 1) - f (z + 1) = (1 - p) / p * (f (z + 1) - f z) := by
        rw [div_mul_eq_mul_div, eq_div_iff hp0.ne']; linarith
      rw [h', ih, pow_succ]; ring
  intro z
  induction z with
  | zero => simp
  | succ z ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ← ih]
    linarith [hd z]

/-- Attacker majority or tie (`q ≥ p`): the only `[0,1]`-valued solution with `c(0)=1` is `1`. -/
theorem ruin_unique_of_attacker_majority {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) (f : ℕ → ℝ)
    (h0 : f 0 = 1) (hrec : ∀ z, f (z + 1) = p * f (z + 2) + (1 - p) * f z)
    (hnn : ∀ z, 0 ≤ f z) (hle : ∀ z, f z ≤ 1) : ∀ z, f z = 1 := by
  have hr : 1 ≤ (1 - p) / p := by rw [le_div_iff₀ hp0]; linarith
  have hf := ruin_increments hp0 f hrec
  set d := f 1 - f 0 with hd
  have hS : ∀ z : ℕ, (z : ℝ) ≤ ∑ k ∈ Finset.range z, ((1 - p) / p) ^ k := fun z => by
    have := Finset.sum_le_sum (s := Finset.range z) (fun k _ => one_le_pow₀ (n := k) hr)
    simpa using this
  have hd0 : d = 0 := by
    rcases lt_trichotomy d 0 with h | h | h
    · exfalso
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / -d)
      have h1 : 1 < (N : ℝ) * -d := by rwa [div_lt_iff₀ (by linarith)] at hN
      have h2 := hf N
      have h3 : d * ∑ k ∈ Finset.range N, ((1 - p) / p) ^ k ≤ d * N :=
        mul_le_mul_of_nonpos_left (hS N) h.le
      linarith [hnn N]
    · exact h
    · exfalso; have := hf 1; simp at this; linarith [hle 1]
  intro z; rw [hf z, hd0, h0]; ring

/-- Honest majority (`q < p`): a `[0,1]`-valued solution with `c(0)=1` lying below `(q/p)^z`
equals `(q/p)^z`. -/
theorem ruin_unique_of_honest_majority {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) (f : ℕ → ℝ)
    (h0 : f 0 = 1) (hrec : ∀ z, f (z + 1) = p * f (z + 2) + (1 - p) * f z)
    (hnn : ∀ z, 0 ≤ f z) (hle : ∀ z, f z ≤ ((1 - p) / p) ^ z) :
    ∀ z, f z = ((1 - p) / p) ^ z := by
  have hp0 : 0 < p := by linarith
  have hf := ruin_increments hp0 f hrec
  set r := (1 - p) / p with hrdef
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hp0.le
  have hr1 : r < 1 := by rw [hrdef, div_lt_one hp0]; linarith
  have hgeom : ∀ z, (∑ k ∈ Finset.range z, r ^ k) * (r - 1) = r ^ z - 1 := fun z =>
    geom_sum_mul r z
  set d := f 1 - f 0 with hd
  have hd1 : d ≤ r - 1 := by
    have h1 := hf 1; have h2 := hle 1
    simp only [Finset.sum_range_one, pow_zero, mul_one, pow_one] at h1 h2
    linarith
  have hdeq : d = r - 1 := by
    by_contra hne
    have hlt : d < r - 1 := lt_of_le_of_ne hd1 hne
    set c := d / (r - 1) with hc
    have hrm : r - 1 < 0 := by linarith
    have hc1 : 1 < c := by rw [hc, lt_div_iff_of_neg hrm]; linarith
    have hdc : d = c * (r - 1) := by rw [hc, div_mul_cancel₀ _ hrm.ne]
    have hfz : ∀ z, f z = 1 - c + c * r ^ z := fun z => by
      rw [hf z, h0, hdc, mul_assoc, mul_comm (r - 1), hgeom]; ring
    have hev := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).eventually
      (gt_mem_nhds (show (0 : ℝ) < (c - 1) / c by apply div_pos <;> linarith))
    obtain ⟨z, hz⟩ := hev.exists
    have : r ^ z * c < c - 1 := (lt_div_iff₀ (by linarith)).mp hz
    linarith [hnn z, hfz z]
  intro z
  rw [hf z, h0, hdeq, mul_comm, hgeom]; ring

/-! ## Measure-theoretic catch-up events -/

/-- First `n` block outcomes. -/
def pre (n : ℕ) (ω : Ω) : Fin n → Bool := fun i => ω i

lemma measurable_pre (n : ℕ) : Measurable (pre n) := by
  unfold pre; fun_prop

/-- Attacker starting `z` behind has caught up within the first `n` blocks. -/
def catchWithin (n z : ℕ) : Set Ω := {ω | hit z (List.ofFn (pre n ω)) = true}

/-- Attacker starting `z` behind ever catches up (random walk ever reaches `0`). -/
def catchUp (z : ℕ) : Set Ω := {ω | ∃ n, hit z (List.ofFn (pre n ω)) = true}

lemma pre_preimage_singleton (n : ℕ) (x : Fin n → Bool) :
    pre n ⁻¹' {x} =
      Set.pi (Finset.range n : Set ℕ) (fun i => {if h : i < n then x ⟨i, h⟩ else true}) := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
  constructor
  · rintro rfl i hi; simp [pre, hi]
  · intro h; funext i; have := h i i.2; simpa [pre, i.2] using this

lemma ber_w (p : I) (b : Bool) : bernoulliMeasure true false p {b} = ENNReal.ofReal (w p b) := by
  cases b
  · simpa [w] using ber_false p
  · simpa [w] using ber_true p

lemma measure_pre_singleton (p : I) (n : ℕ) (x : Fin n → Bool) :
    miningMeasure p (pre n ⁻¹' {x}) = ENNReal.ofReal (∏ i, w p (x i)) := by
  rw [pre_preimage_singleton, miningMeasure, Measure.infinitePi_pi _ (fun _ _ => .of_discrete),
    Finset.prod_range]
  simp only [Fin.is_lt, dite_true, Fin.eta, ber_w]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => w_nonneg p (x i))]

/-- **Measure = combinatorics**: P(catch up within `n` blocks) is the path-weight sum. -/
theorem prob_catchWithin (p : I) (n z : ℕ) :
    (miningMeasure p).real (catchWithin n z) = catchN p n z := by
  have hset : catchWithin n z = pre n ⁻¹'
      ↑(Finset.univ.filter fun x : Fin n → Bool => hit z (List.ofFn x) = true) := by
    ext ω; simp [catchWithin]
  have hnn : ∀ x : Fin n → Bool, 0 ≤ ∏ i, w p (x i) := fun x =>
    Finset.prod_nonneg fun i _ => w_nonneg p (x i)
  rw [measureReal_def, hset, ← sum_measure_preimage_singleton _
    (fun y _ => measurable_pre n (measurableSet_singleton y))]
  simp_rw [measure_pre_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hnn x),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ => hnn x), catchN, Finset.sum_filter]

lemma catchWithin_mono (z : ℕ) : Monotone (fun n => catchWithin n z) := by
  refine monotone_nat_of_le_succ fun n ω h => ?_
  simp only [catchWithin, Set.mem_ofPred_eq] at h ⊢
  have e : (fun i : Fin n => pre (n + 1) ω i.castSucc) = pre n ω := by funext i; simp [pre]
  rw [List.ofFn_succ_last, e]
  exact hit_append _ _ _ h

lemma catchUp_eq (z : ℕ) : catchUp z = ⋃ n, catchWithin n z := by
  ext ω; simp [catchUp, catchWithin]

theorem tendsto_catchN (p : I) (z : ℕ) :
    Tendsto (fun n => catchN p n z) atTop (𝓝 ((miningMeasure p).real (catchUp z))) := by
  have h := tendsto_measure_iUnion_atTop (μ := miningMeasure p) (catchWithin_mono z)
  rw [← catchUp_eq] at h
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top (miningMeasure p) (catchUp z))).comp h
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]; rw [← measureReal_def, prob_catchWithin]

/-- P(catch up from 0) = 1. -/
lemma catchUp_prob_zero (p : I) : (miningMeasure p).real (catchUp 0) = 1 := by
  have h := tendsto_catchN p 0
  simp_rw [catchN_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The true catch-up probability satisfies the ruin (first-step) recurrence. -/
theorem catchUp_prob_recurrence (p : I) (z : ℕ) :
    (miningMeasure p).real (catchUp (z + 1)) =
      p * (miningMeasure p).real (catchUp (z + 2)) +
        (1 - p) * (miningMeasure p).real (catchUp z) := by
  have h1 := (tendsto_catchN p (z + 1)).comp (tendsto_add_atTop_nat 1)
  have h2 := ((tendsto_catchN p (z + 2)).const_mul (p : ℝ)).add
    ((tendsto_catchN p z).const_mul (1 - (p : ℝ)))
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  rw [Function.comp_apply, catchN_succ]

/-- Finite-horizon bound: P(attacker catches up within `n` blocks) ≤ (q/p)^z. -/
theorem prob_catchWithin_le (p : I) (hp : 0 < (p : ℝ)) (n z : ℕ) :
    (miningMeasure p).real (catchWithin n z) ≤ ((1 - p) / p) ^ z := by
  rw [prob_catchWithin]; exact catchN_le_pow hp p.2.2 n z

/-- **Whitepaper §11, headline (`q < p`)**: an attacker `z` blocks behind ever catches up
with probability exactly `(q/p)^z`. -/
theorem catchUp_prob_of_honest_majority (p : I) (hp : 1 / 2 < (p : ℝ)) (z : ℕ) :
    (miningMeasure p).real (catchUp z) = ((1 - p) / p) ^ z := by
  have hp0 : 0 < (p : ℝ) := by linarith
  refine ruin_unique_of_honest_majority hp p.2.2 (fun z => (miningMeasure p).real (catchUp z))
    (catchUp_prob_zero p) (catchUp_prob_recurrence p) (fun _ => measureReal_nonneg)
    (fun z => le_of_tendsto' (tendsto_catchN p z) fun n => catchN_le_pow hp0 p.2.2 n z) z

/-- **Whitepaper §11, `q ≥ p`**: the attacker catches up almost surely. -/
theorem catchUp_prob_of_attacker_majority (p : I) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) ≤ 1 / 2)
    (z : ℕ) : (miningMeasure p).real (catchUp z) = 1 :=
  ruin_unique_of_attacker_majority hp0 hp (fun z => (miningMeasure p).real (catchUp z))
    (catchUp_prob_zero p) (catchUp_prob_recurrence p) (fun _ => measureReal_nonneg)
    (fun _ => measureReal_le_one) z

/-! ## Shape of `(q/p)^z` for `0 < q < p` -/

theorem catchUp_lt_one {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) {z : ℕ} (hz : 1 ≤ z) :
    ((1 - p) / p) ^ z < 1 :=
  pow_lt_one₀ (div_nonneg (by linarith) (by linarith))
    (by rw [div_lt_one (by linarith)]; linarith) (by omega)

theorem catchUp_strictAnti {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    StrictAnti (fun z : ℕ => ((1 - p) / p) ^ z) :=
  pow_right_strictAnti₀ (div_pos (by linarith) (by linarith))
    (by rw [div_lt_one (by linarith)]; linarith)

theorem catchUp_tendsto_zero {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    Tendsto (fun z : ℕ => ((1 - p) / p) ^ z) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by linarith) (by linarith))
    (by rw [div_lt_one (by linarith)]; linarith)

/-- Exponential form: `(q/p)^z = exp(-z·log(p/q))`. -/
theorem catchUp_exp_form {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (z : ℕ) :
    ((1 - p) / p) ^ z = Real.exp (-(z * Real.log (p / (1 - p)))) := by
  have hr : 0 < (1 - p) / p := div_pos (by linarith) (by linarith)
  have hl : Real.log ((1 - p) / p) = -Real.log (p / (1 - p)) := by rw [← Real.log_inv, inv_div]
  rw [show -(↑z * Real.log (p / (1 - p))) = z * Real.log ((1 - p) / p) by rw [hl]; ring,
    Real.exp_nat_mul, Real.exp_log hr]


/-! ## Nakamoto's double-spend formula (whitepaper §11) -/

/-- Poisson weight `e^{-λ} λ^k / k!`. -/
noncomputable def poissonW (lam : ℝ) (k : ℕ) : ℝ := Real.exp (-lam) * lam ^ k / k.factorial

/-- Whitepaper §11: attacker share `q`, `z` confirmations, `λ = z·q/p`,
`P(z) = 1 - Σ_{k=0}^{z} Poisson(λ;k)·(1 - (q/p)^{z-k})`. -/
noncomputable def nakamotoP (q : ℝ) (z : ℕ) : ℝ :=
  1 - ∑ k ∈ Finset.range (z + 1),
    poissonW (z * (q / (1 - q))) k * (1 - (q / (1 - q)) ^ (z - k))

lemma poissonW_nonneg {lam : ℝ} (h : 0 ≤ lam) (k : ℕ) : 0 ≤ poissonW lam k := by
  unfold poissonW; positivity

lemma sum_poissonW_le_one {lam : ℝ} (h : 0 ≤ lam) (n : ℕ) :
    ∑ k ∈ Finset.range n, poissonW lam k ≤ 1 := by
  have e : ∑ k ∈ Finset.range n, poissonW lam k =
      Real.exp (-lam) * ∑ k ∈ Finset.range n, lam ^ k / k.factorial := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [poissonW, mul_div_assoc]
  rw [e]
  calc Real.exp (-lam) * ∑ k ∈ Finset.range n, lam ^ k / k.factorial
      ≤ Real.exp (-lam) * Real.exp lam :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg h n) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- `0 ≤ P(z) ≤ 1` for any attacker share `0 ≤ q ≤ 1/2`. -/
theorem nakamotoP_mem_unit {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (z : ℕ) :
    0 ≤ nakamotoP q z ∧ nakamotoP q z ≤ 1 := by
  have h1q : 0 < 1 - q := by linarith
  have hr0 : 0 ≤ q / (1 - q) := div_nonneg hq0 h1q.le
  have hr1 : q / (1 - q) ≤ 1 := by rw [div_le_one h1q]; linarith
  have hlam : 0 ≤ (z : ℝ) * (q / (1 - q)) := mul_nonneg (Nat.cast_nonneg z) hr0
  have ht0 : ∀ k ∈ Finset.range (z + 1),
      0 ≤ poissonW (z * (q / (1 - q))) k * (1 - (q / (1 - q)) ^ (z - k)) := fun k _ =>
    mul_nonneg (poissonW_nonneg hlam k) (by linarith [pow_le_one₀ (n := z - k) hr0 hr1])
  have ht1 : ∀ k ∈ Finset.range (z + 1),
      poissonW (z * (q / (1 - q))) k * (1 - (q / (1 - q)) ^ (z - k)) ≤
        poissonW (z * (q / (1 - q))) k := fun k _ =>
    mul_le_of_le_one_right (poissonW_nonneg hlam k)
      (by linarith [pow_nonneg (n := z - k) hr0])
  have hS := (Finset.sum_le_sum ht1).trans (sum_poissonW_le_one hlam (z + 1))
  have hS0 := Finset.sum_nonneg ht0
  unfold nakamotoP
  constructor <;> linarith

/-- The `(q/p)^{z-k}` in Nakamoto's formula is exactly the proven catch-up probability of the
random-walk model (only the Poisson count of attacker progress is the whitepaper's approximation). -/
theorem nakamotoP_eq_catchUp (p : I) (hp : 1 / 2 < (p : ℝ)) (z : ℕ) :
    nakamotoP (1 - p) z = 1 - ∑ k ∈ Finset.range (z + 1),
      poissonW (z * ((1 - p) / p)) k * (1 - (miningMeasure p).real (catchUp (z - k))) := by
  unfold nakamotoP
  simp_rw [catchUp_prob_of_honest_majority p hp, sub_sub_cancel]

/-! ### Whitepaper table sanity checks (interval bounds, no floats) -/

/-- Whitepaper: `q = 0.1, z = 1 → P = 0.2045873`. -/
theorem nakamotoP_q01_z1 : 0.2045872 < nakamotoP (1 / 10) 1 ∧ nakamotoP (1 / 10) 1 < 0.2045873 := by
  have hE := Real.exp_bound (x := -(1 / 9)) (by norm_num [abs_div]) (n := 10) (by norm_num)
  rw [abs_le] at hE
  norm_num [Finset.sum_range_succ, Nat.factorial] at hE
  unfold nakamotoP poissonW
  norm_num [Finset.sum_range_succ, Nat.factorial]
  constructor <;> linarith [hE.1, hE.2]

/-- Whitepaper: `q = 0.1, z = 5 → P = 0.0009137`. -/
theorem nakamotoP_q01_z5 :
    0.00091368 < nakamotoP (1 / 10) 5 ∧ nakamotoP (1 / 10) 5 < 0.00091369 := by
  have hE := Real.exp_bound (x := -(5 / 9)) (by norm_num [abs_div]) (n := 14) (by norm_num)
  rw [abs_le] at hE
  norm_num [Finset.sum_range_succ, Nat.factorial] at hE
  unfold nakamotoP poissonW
  norm_num [Finset.sum_range_succ, Nat.factorial]
  constructor <;> linarith [hE.1, hE.2]

/-- Interval bounds for `exp (k·x)` from the Taylor remainder bound at `x` (`|x| ≤ 1`). -/
lemma exp_nat_mul_bounds {x : ℝ} {n : ℕ} (k : ℕ) (hx : |x| ≤ 1) (hn : 0 < n)
    (h0 : 0 ≤ ∑ m ∈ Finset.range n, x ^ m / m.factorial -
      |x| ^ n * ((n.succ : ℝ) / (n.factorial * n))) :
    (∑ m ∈ Finset.range n, x ^ m / m.factorial -
        |x| ^ n * ((n.succ : ℝ) / (n.factorial * n))) ^ k ≤ Real.exp (k * x) ∧
      Real.exp (k * x) ≤ (∑ m ∈ Finset.range n, x ^ m / m.factorial +
        |x| ^ n * ((n.succ : ℝ) / (n.factorial * n))) ^ k := by
  have hE := Real.exp_bound hx hn
  rw [abs_le] at hE
  rw [Real.exp_nat_mul]
  exact ⟨pow_le_pow_left₀ h0 (by linarith [hE.1]) k,
    pow_le_pow_left₀ (Real.exp_pos x).le (by linarith [hE.2]) k⟩

/-- Whitepaper: `q = 0.3, z = 5 → P = 0.1773523`. -/
theorem nakamotoP_q03_z5 :
    0.1773523 < nakamotoP (3 / 10) 5 ∧ nakamotoP (3 / 10) 5 < 0.1773524 := by
  have hb := exp_nat_mul_bounds (x := -(5 / 7)) (n := 20) 3 (by norm_num [abs_div]) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial, abs_div])
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_div] at hb
  unfold nakamotoP poissonW
  norm_num [Finset.sum_range_succ, Nat.factorial]
  constructor <;> linarith [hb.1, hb.2]

/-! ### Exponential bound and `P(z) → 0` (honest majority) -/

lemma hasSum_exp_real (x : ℝ) : HasSum (fun n => x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- Exponential tilting of the Poisson tail: for `0 < r ≤ 1`,
`e^{zr} ≤ Σ_{k≤z} (zr)^k/k! + r^z·e^z`. -/
lemma exp_le_partial_add {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (z : ℕ) :
    Real.exp (z * r) ≤
      ∑ k ∈ Finset.range (z + 1), ((z : ℝ) * r) ^ k / k.factorial + r ^ z * Real.exp z := by
  have hz : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  refine le_of_tendsto' (hasSum_exp_real ((z : ℝ) * r)).tendsto_sum_nat fun N => ?_
  have hterm : ∀ k ∈ Finset.range N, ((z : ℝ) * r) ^ k / k.factorial ≤
      (if k < z + 1 then ((z : ℝ) * r) ^ k / k.factorial else 0) +
        r ^ z * ((z : ℝ) ^ k / k.factorial) := by
    intro k _
    split_ifs with hk
    · have : 0 ≤ r ^ z * ((z : ℝ) ^ k / k.factorial) := by positivity
      linarith
    · have hrk : r ^ k ≤ r ^ z := pow_le_pow_of_le_one hr0.le hr1 (by omega)
      rw [zero_add, mul_pow]
      calc (z : ℝ) ^ k * r ^ k / k.factorial ≤ (z : ℝ) ^ k * r ^ z / k.factorial := by gcongr
        _ = r ^ z * ((z : ℝ) ^ k / k.factorial) := by ring
  have h1 : ∑ k ∈ Finset.range N,
      (if k < z + 1 then ((z : ℝ) * r) ^ k / k.factorial else 0) ≤
        ∑ k ∈ Finset.range (z + 1), ((z : ℝ) * r) ^ k / k.factorial := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact hk.2
    · intro k _ _; positivity
  calc ∑ k ∈ Finset.range N, ((z : ℝ) * r) ^ k / k.factorial
      ≤ ∑ k ∈ Finset.range N, ((if k < z + 1 then ((z : ℝ) * r) ^ k / k.factorial else 0) +
          r ^ z * ((z : ℝ) ^ k / k.factorial)) := Finset.sum_le_sum hterm
    _ = ∑ k ∈ Finset.range N, (if k < z + 1 then ((z : ℝ) * r) ^ k / k.factorial else 0) +
          r ^ z * ∑ k ∈ Finset.range N, (z : ℝ) ^ k / k.factorial := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add h1
        (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hz N) (by positivity))

lemma exp_tilt_eq {r : ℝ} (z : ℕ) :
    Real.exp (-(z * r)) * (r ^ z * Real.exp z) = (r * Real.exp (1 - r)) ^ z := by
  rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
  congr 2; ring

/-- **Clean exponential confirmation bound** (beyond the whitepaper):
for `0 < q < 1/2`, `r = q/p`: `P(z) ≤ 2·(r·e^{1-r})^z`, and `r·e^{1-r} < 1`. -/
theorem nakamotoP_le_exp {q : ℝ} (hq0 : 0 < q) (hq : q < 1 / 2) (z : ℕ) :
    nakamotoP q z ≤ 2 * ((q / (1 - q)) * Real.exp (1 - q / (1 - q))) ^ z := by
  have h1q : 0 < 1 - q := by linarith
  set r := q / (1 - q) with hr
  have hr0 : 0 < r := div_pos hq0 h1q
  have hr1 : r ≤ 1 := by rw [hr, div_le_one h1q]; linarith
  have hz : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  set b := (r * Real.exp (1 - r)) ^ z
  -- split P = (1 - S) + T
  have hsplit : nakamotoP q z = (1 - ∑ k ∈ Finset.range (z + 1), poissonW (z * r) k) +
      ∑ k ∈ Finset.range (z + 1), poissonW (z * r) k * r ^ (z - k) := by
    unfold nakamotoP
    rw [← hr]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; ring
  have hS : ∑ k ∈ Finset.range (z + 1), poissonW (z * r) k =
      Real.exp (-(z * r)) * ∑ k ∈ Finset.range (z + 1), ((z : ℝ) * r) ^ k / k.factorial := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [poissonW, mul_div_assoc]
  have hT : ∑ k ∈ Finset.range (z + 1), poissonW (z * r) k * r ^ (z - k) =
      Real.exp (-(z * r)) * (r ^ z * ∑ k ∈ Finset.range (z + 1), (z : ℝ) ^ k / k.factorial) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have : r ^ k * r ^ (z - k) = r ^ z := by rw [← pow_add, Nat.add_sub_cancel' hk']
    rw [poissonW, mul_pow, ← this]; ring
  have hA : 1 - ∑ k ∈ Finset.range (z + 1), poissonW (z * r) k ≤ b := by
    have h := exp_le_partial_add hr0 hr1 z
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(z * r))).le
    rw [mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, exp_tilt_eq] at h'
    rw [hS]; linarith
  have hB : ∑ k ∈ Finset.range (z + 1), poissonW (z * r) k * r ^ (z - k) ≤ b := by
    show _ ≤ (r * Real.exp (1 - r)) ^ z
    rw [hT, ← exp_tilt_eq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hz _) (by positivity))
      (Real.exp_pos _).le
  rw [hsplit]; linarith

lemma tilt_base_lt_one {r : ℝ} (hr1 : r < 1) : r * Real.exp (1 - r) < 1 := by
  have h := Real.add_one_lt_exp (x := r - 1) (by linarith)
  have he : Real.exp (r - 1) * Real.exp (1 - r) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (1 - r)
  nlinarith

/-- **`P(z) → 0`** as confirmations grow, for any attacker share `0 < q < 1/2`. -/
theorem nakamotoP_tendsto_zero {q : ℝ} (hq0 : 0 < q) (hq : q < 1 / 2) :
    Tendsto (fun z : ℕ => nakamotoP q z) atTop (𝓝 0) := by
  have h1q : 0 < 1 - q := by linarith
  have hr0 : 0 ≤ q / (1 - q) := (div_pos hq0 h1q).le
  have hr1 : q / (1 - q) < 1 := by rw [div_lt_one h1q]; linarith
  have hb0 : 0 ≤ q / (1 - q) * Real.exp (1 - q / (1 - q)) := by positivity
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 (tilt_base_lt_one hr1)).const_mul 2
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun z => (nakamotoP_mem_unit hq0.le hq.le z).1) (fun z => nakamotoP_le_exp hq0 hq z)

end BtcNakamoto

#print axioms BtcNakamoto.catchUp_prob_of_honest_majority
#print axioms BtcNakamoto.catchUp_prob_of_attacker_majority
#print axioms BtcNakamoto.catchUp_prob_recurrence
#print axioms BtcNakamoto.prob_catchWithin
#print axioms BtcNakamoto.prob_catchWithin_le
#print axioms BtcNakamoto.catchUp_pow_recurrence
#print axioms BtcNakamoto.catchUp_exp_form
#print axioms BtcNakamoto.nakamotoP_mem_unit
#print axioms BtcNakamoto.nakamotoP_eq_catchUp
#print axioms BtcNakamoto.nakamotoP_q01_z1
#print axioms BtcNakamoto.nakamotoP_q01_z5
#print axioms BtcNakamoto.nakamotoP_q03_z5
#print axioms BtcNakamoto.nakamotoP_le_exp
#print axioms BtcNakamoto.nakamotoP_tendsto_zero
