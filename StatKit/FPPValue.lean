import Mathlib
import StatKit.MCResampling

/-!
# StatKit.FPPValue: floating-point rounding error of computed p-values

Mathlib has no IEEE floats, so rounding is modeled abstractly.

**Model** (`RoundModel`): a rounding map `fl : ℝ → ℝ` with unit roundoff `u ∈ [0, 1)` such that
* `rel_err`: `|fl x - x| ≤ u |x|` for every real `x` (round-to-nearest, no overflow/underflow);
* `exact_nat`: every natural `n ≤ M` is representable, `fl n = n`.
Every arithmetic operation is "exact result, then one `fl`" (`add`, `div`), so the standard model
`fl(a op b) = (a op b)(1 + δ)`, `|δ| ≤ u`, holds (`std_model`).

**Concrete instance**: `binRound p x = round(x / 2^(e+1-p)) · 2^(e+1-p)` with `e = ⌊log₂ |x|⌋`
(`p`-bit significand, round-to-nearest, unbounded exponent) satisfies the model with
`u = 2^-p`, `M = 2^p` (`binRound_rel_err`, `binRound_nat`); `binary64 = binModel 53` has
`u = 2^-53`, `M = 2^53`.

Results
* Count, then divide once (`div_exact_err`, `countPValue_fl_err`, `plusOne_fl_err`,
  `mcPValue_fl_err`, `permPValue_fl_err`): if the integers are `≤ M`, the computed p-value has
  relative error `≤ u` (absolute `≤ u`).  `countLoop_exact`: a floating-point counter `s ← fl(s+1)`
  is exact while the count is `≤ M`.  `div_general_err`: inexact inputs give
  `≤ (3u + u²)/(1 - u)` relative error.
* Naive summation of `B` increments `h = fl(1/B)` (`naive_pvalue_err`, `naive_pvalue_err_abs`,
  `pow_sub_one_le_gamma`): error `≤ ((1+u)^(c+1) - 1)·p̂ ≤ (1+u)^(B+1) - 1 ≤ γ_{B+1}`,
  `γ_n = n u/(1 - n u)`.  `naive_sum_not_within_u`: the counting bound `u·p̂` is FALSE for naive
  summation in the model (explicit adversarial rounding `upModel`).
* Decision safety (`decide_safe`, `decide_complete`, `reject_safe`, `reject_complete`,
  `decision_agrees`, `count_decide_safe`, `count_decide_complete`).
* Combined Monte Carlo + rounding (`hoeffding_of_computed`, `fl_hoeffding`, `naive_hoeffding`,
  `perm_fl_hoeffding`, `perm_naive_hoeffding`): `P(|p̂_fl - p| ≥ ε + e_round) ≤ 2 exp(-2Bε²)`.
* Exact examples with `binary64`, `B = 20000`: counting error `≤ 2^-53 < 1.2·10^-16`
  (`example_count_B20000`), naive-summation bound `< 2.3·10^-12` (`example_naive_B20000`),
  `P(|p̂_fl - 1/10| ≥ 1/100 + 2^-53) ≤ 1/20` (`example_perm_fl_B20000`) and the naive-summation
  analogue (`example_perm_naive_B20000`), decision margin example (`example_decide_alpha`).

Not modeled: IEEE exponent range (overflow, underflow, subnormals), ties-to-even (only the
error bound of round-to-nearest is used; `binRound` rounds ties upward), NaN/infinities,
fused multiply-add, compiler reassociation, and summation orders other than left-to-right.
-/

open MeasureTheory ProbabilityTheory Finset

namespace StatKit.FPPValue

/-! ## 1. The rounding model -/

/-- Abstract round-to-nearest floating-point model with unit roundoff `u`. -/
structure RoundModel where
  /-- unit roundoff -/
  u : ℝ
  /-- rounding map -/
  fl : ℝ → ℝ
  /-- naturals `0..M` are exactly representable -/
  M : ℕ
  u_nonneg : 0 ≤ u
  u_lt_one : u < 1
  rel_err : ∀ x : ℝ, |fl x - x| ≤ u * |x|
  exact_nat : ∀ n : ℕ, n ≤ M → fl n = n

namespace RoundModel

variable (R : RoundModel)

/-- Floating-point addition: exact sum, rounded once. -/
noncomputable def add (a b : ℝ) : ℝ := R.fl (a + b)

/-- Floating-point division: exact quotient, rounded once. -/
noncomputable def div (a b : ℝ) : ℝ := R.fl (a / b)

theorem fl_zero : R.fl 0 = 0 := by
  have h := R.exact_nat 0 (Nat.zero_le _)
  simpa using h

/-- Standard model: `fl x = x (1 + δ)` with `|δ| ≤ u`. -/
theorem std_model (x : ℝ) : ∃ δ : ℝ, |δ| ≤ R.u ∧ R.fl x = x * (1 + δ) := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨0, by simpa using R.u_nonneg, by simp [R.fl_zero]⟩
  · refine ⟨(R.fl x - x) / x, ?_, ?_⟩
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
      exact R.rel_err x
    · field_simp
      ring

theorem add_std (a b : ℝ) : ∃ δ : ℝ, |δ| ≤ R.u ∧ R.add a b = (a + b) * (1 + δ) :=
  R.std_model (a + b)

theorem div_std (a b : ℝ) : ∃ δ : ℝ, |δ| ≤ R.u ∧ R.div a b = (a / b) * (1 + δ) :=
  R.std_model (a / b)

theorem rel_err_nonneg {x : ℝ} (hx : 0 ≤ x) : |R.fl x - x| ≤ R.u * x := by
  simpa [abs_of_nonneg hx] using R.rel_err x

end RoundModel

/-! ## 2. Count, then divide once -/

section Counting

variable (R : RoundModel)

/-- `fl(fl a / fl b)` for exactly representable naturals: relative error `≤ u`. -/
theorem div_exact_err (a b : ℕ) (ha : a ≤ R.M) (hb : b ≤ R.M) :
    |R.div (R.fl a) (R.fl b) - (a : ℝ) / b| ≤ R.u * ((a : ℝ) / b) := by
  rw [R.exact_nat a ha, R.exact_nat b hb]
  exact R.rel_err_nonneg (by positivity)

/-- Count-based p-value `c / N` (`c ≤ N ≤ M`): relative error `≤ u` and absolute error `≤ u`. -/
theorem countPValue_fl_err (c N : ℕ) (hcN : c ≤ N) (hN : N ≤ R.M) :
    |R.div (R.fl c) (R.fl N) - (c : ℝ) / N| ≤ R.u * ((c : ℝ) / N) ∧
      |R.div (R.fl c) (R.fl N) - (c : ℝ) / N| ≤ R.u := by
  have h := div_exact_err R c N (hcN.trans hN) hN
  refine ⟨h, h.trans ?_⟩
  have h1 : (c : ℝ) / N ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with hN0 | hN0
    · simp [hN0]
    · rw [div_le_one (by exact_mod_cast hN0)]; exact_mod_cast hcN
  nlinarith [R.u_nonneg]

/-- The `+1` p-value computed as `fl(fl(c+1) / fl(B+1))`. -/
noncomputable def flPlusOne (c B : ℕ) : ℝ := R.div (R.fl ((c + 1 : ℕ) : ℝ)) (R.fl ((B + 1 : ℕ) : ℝ))

/-- `(1 + c)/(B + 1)` in floating point: relative error `≤ u` when `c ≤ B` and `B + 1 ≤ M`. -/
theorem plusOne_fl_err (c B : ℕ) (hc : c ≤ B) (hB : B + 1 ≤ R.M) :
    |flPlusOne R c B - (1 + (c : ℝ)) / (B + 1)| ≤ R.u * ((1 + (c : ℝ)) / (B + 1)) := by
  have h := div_exact_err R (c + 1) (B + 1) (by omega) hB
  have e : ((c + 1 : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ) = (1 + (c : ℝ)) / (B + 1) := by
    push_cast; ring
  rw [e] at h
  exact h

/-- The Monte Carlo `+1` p-value of `StatKit.PermValidity` in floating point. -/
theorem mcPValue_fl_err {V : Type*} [Fintype V] [LinearOrder V] (B : ℕ) (x : Fin (B + 1) → V)
    (hB : B + 1 ≤ R.M) :
    |flPlusOne R (#{b : Fin B | x 0 ≤ x b.succ}) B - (StatKit.PermValidity.mcPValue B x : ℝ)|
      ≤ R.u * (StatKit.PermValidity.mcPValue B x : ℝ) := by
  have hc : #{b : Fin B | x 0 ≤ x b.succ} ≤ B := by
    calc #{b : Fin B | x 0 ≤ x b.succ} ≤ #(univ : Finset (Fin B)) := card_filter_le _ _
      _ = B := by simp
  have e : (StatKit.PermValidity.mcPValue B x : ℝ) =
      (1 + ((#{b : Fin B | x 0 ≤ x b.succ} : ℕ) : ℝ)) / (B + 1) := by
    unfold StatKit.PermValidity.mcPValue; push_cast; ring
  rw [e]
  exact plusOne_fl_err R _ B hc hB

/-- Exact permutation p-value `count / n!` in floating point (`n! ≤ M`, e.g. `n ≤ 18` for
binary64): relative error `≤ u`. -/
theorem permPValue_fl_err {n : ℕ} {α β : Type*} [LinearOrder β] (T : (Fin n → α) → β)
    (x : Fin n → α) (hn : n.factorial ≤ R.M) :
    |R.div (R.fl (#{π : Equiv.Perm (Fin n) | T x ≤ T (x ∘ π)} : ℕ)) (R.fl (n.factorial : ℕ))
        - (StatKit.Permutation.permPValue T x : ℝ)| ≤ R.u * (StatKit.Permutation.permPValue T x : ℝ) := by
  have hc : #{π : Equiv.Perm (Fin n) | T x ≤ T (x ∘ π)} ≤ n.factorial := by
    calc #{π : Equiv.Perm (Fin n) | T x ≤ T (x ∘ π)} ≤ #(univ : Finset (Equiv.Perm (Fin n))) :=
          card_filter_le _ _
      _ = n.factorial := by simp [Fintype.card_perm]
  have e : (StatKit.Permutation.permPValue T x : ℝ) =
      ((#{π : Equiv.Perm (Fin n) | T x ≤ T (x ∘ π)} : ℕ) : ℝ) / (n.factorial : ℕ) := by
    unfold StatKit.Permutation.permPValue; push_cast; ring
  rw [e]
  exact div_exact_err R _ _ (hc.trans hn) hn

/-- Inexact (rounded) numerator and denominator: relative error `≤ (3u + u²)/(1 - u)`. -/
theorem div_general_err (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    |R.div (R.fl a) (R.fl b) - a / b| ≤ (3 * R.u + R.u ^ 2) / (1 - R.u) * (a / b) := by
  obtain ⟨d1, hd1, e1⟩ := R.std_model b
  obtain ⟨d2, hd2, e2⟩ := R.std_model a
  obtain ⟨d3, hd3, e3⟩ := R.std_model (R.fl a / R.fl b)
  have hu0 := R.u_nonneg
  have hu1 := R.u_lt_one
  have hd1' : 1 - R.u ≤ 1 + d1 := by linarith [neg_abs_le d1]
  have hpos : 0 < 1 + d1 := by linarith
  have key : R.div (R.fl a) (R.fl b) - a / b =
      (a / b) * ((d2 + d3 + d2 * d3 - d1) / (1 + d1)) := by
    unfold RoundModel.div
    rw [e3, e2, e1]
    field_simp
    ring
  have hN : |d2 + d3 + d2 * d3 - d1| ≤ 3 * R.u + R.u ^ 2 := by
    have h23 : |d2 * d3| ≤ R.u ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hd2 hd3 (abs_nonneg _) hu0
    calc |d2 + d3 + d2 * d3 - d1| ≤ |d2| + |d3| + |d2 * d3| + |d1| := by
          have := abs_sub (d2 + d3 + d2 * d3) d1
          have := abs_add_three d2 d3 (d2 * d3)
          linarith
      _ ≤ 3 * R.u + R.u ^ 2 := by linarith
  rw [key, abs_mul, abs_of_nonneg (div_nonneg ha hb.le), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg ha hb.le)
  rw [abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (by linarith)]
  have hX : 0 ≤ 3 * R.u + R.u ^ 2 := by positivity
  nlinarith [abs_nonneg (d2 + d3 + d2 * d3 - d1)]

/-- Floating-point counter: `s ← fl(s + 1)` on each hit. -/
noncomputable def countLoop (b : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if b k then R.fl (countLoop b k + 1) else countLoop b k

/-- Exact hit count of the first `k` indicators. -/
def cnt (b : ℕ → Bool) (k : ℕ) : ℕ := ∑ i ∈ range k, if b i then 1 else 0

theorem cnt_succ (b : ℕ → Bool) (k : ℕ) : cnt b (k + 1) = cnt b k + if b k then 1 else 0 := by
  unfold cnt; rw [sum_range_succ]

theorem cnt_le (b : ℕ → Bool) (k : ℕ) : cnt b k ≤ k := by
  induction k with
  | zero => simp [cnt]
  | succ k ih => rw [cnt_succ]; split <;> omega

/-- **Counting is exact**: the floating-point counter equals the true count while it is `≤ M`. -/
theorem countLoop_exact (b : ℕ → Bool) (k : ℕ) (hk : cnt b k ≤ R.M) :
    countLoop R b k = cnt b k := by
  induction k with
  | zero => simp [countLoop, cnt]
  | succ k ih =>
    rw [cnt_succ] at hk
    have ih' := ih (by split at hk <;> omega)
    by_cases hb : b k = true
    · simp only [countLoop, hb, ite_true, ih', cnt_succ, Nat.cast_add, Nat.cast_one]
      simp only [hb, ite_true] at hk
      have := R.exact_nat (cnt b k + 1) hk
      push_cast at this
      exact this
    · simp only [countLoop, hb, ih', cnt_succ]
      simp

/-- Count with the exact counter, divide once: relative error `≤ u` (needs `B ≤ M`). -/
theorem count_then_divide_err (b : ℕ → Bool) (B : ℕ) (hB : B ≤ R.M) :
    |R.div (countLoop R b B) (R.fl B) - (cnt b B : ℝ) / B| ≤ R.u * ((cnt b B : ℝ) / B) := by
  have hc := (cnt_le b B).trans hB
  have h := div_exact_err R _ _ hc hB
  rw [R.exact_nat (cnt b B) hc] at h
  rwa [countLoop_exact R b B hc]

end Counting

/-! ## 3. Naive summation of increments `1/B` -/

section Summation

variable (R : RoundModel)

/-- Naive accumulation: `s ← fl(s + h)` on each hit (`h` = the floating-point increment). -/
noncomputable def naiveSum (h : ℝ) (b : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if b k then R.fl (naiveSum h b k + h) else naiveSum h b k

theorem one_le_pow_one_add {u : ℝ} (hu : 0 ≤ u) (m : ℕ) : 1 ≤ (1 + u) ^ m :=
  one_le_pow₀ (by linarith)

/-- Accumulated error with an exact-valued increment `h ≥ 0`. -/
theorem naiveSum_err_aux (h : ℝ) (hh : 0 ≤ h) (b : ℕ → Bool) (k : ℕ) :
    |naiveSum R h b k - cnt b k * h| ≤ ((1 + R.u) ^ cnt b k - 1) * (cnt b k * h) := by
  have hu := R.u_nonneg
  induction k with
  | zero => simp [naiveSum, cnt]
  | succ k ih =>
    by_cases hb : b k = true
    · have hc : cnt b (k + 1) = cnt b k + 1 := by rw [cnt_succ]; simp [hb]
      have hs : naiveSum R h b (k + 1) = R.fl (naiveSum R h b k + h) := by
        simp [naiveSum, hb]
      rw [hs, hc]
      obtain ⟨δ, hδ, e⟩ := R.std_model (naiveSum R h b k + h)
      rw [e]
      set s := naiveSum R h b k
      set m : ℕ := cnt b k
      set P := (1 + R.u) ^ m
      have hP : 1 ≤ P := one_le_pow_one_add hu m
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h1 : |s + h| ≤ |s - m * h| + (m + 1) * h := by
        have := abs_add_le (s - m * h) ((m + 1) * h)
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m + 1) * h)] at this
        calc |s + h| = |s - m * h + (m + 1) * h| := by ring_nf
          _ ≤ _ := this
      have h2 : |δ * (s + h)| ≤ R.u * (|s - m * h| + (m + 1) * h) := by
        rw [abs_mul]; exact mul_le_mul hδ h1 (abs_nonneg _) hu
      have h3 : |(s + h) * (1 + δ) - ((m + 1 : ℕ) : ℝ) * h|
          ≤ |s - m * h| + |δ * (s + h)| := by
        have : (s + h) * (1 + δ) - ((m + 1 : ℕ) : ℝ) * h = (s - m * h) + δ * (s + h) := by
          push_cast; ring
        rw [this]; exact abs_add_le _ _
      have hpow : (1 + R.u) ^ (m + 1) = (1 + R.u) * P := by rw [pow_succ]; ring
      rw [hpow]
      push_cast
      have hfin : (1 + R.u) * ((P - 1) * (m * h)) + R.u * ((m + 1) * h)
          ≤ ((1 + R.u) * P - 1) * ((m + 1) * h) := by
        nlinarith [mul_nonneg (mul_nonneg hh (by linarith : (0 : ℝ) ≤ 1 + R.u))
          (by linarith : (0 : ℝ) ≤ P - 1)]
      have h3' := h3
      push_cast at h3'
      nlinarith [abs_nonneg (s - m * h)]
    · have hc : cnt b (k + 1) = cnt b k := by rw [cnt_succ]; simp [hb]
      have hs : naiveSum R h b (k + 1) = naiveSum R h b k := by simp [naiveSum, hb]
      rw [hs, hc]; exact ih

/-- **Naive summation** with increment `h = fl(1/B)`: with `c` hits and `p̂ = c/B`,
`|ŝ - p̂| ≤ ((1+u)^(c+1) - 1) p̂`. -/
theorem naive_pvalue_err (b : ℕ → Bool) (B : ℕ) (hB : 0 < B) :
    |naiveSum R (R.fl (1 / B)) b B - (cnt b B : ℝ) / B|
      ≤ ((1 + R.u) ^ (cnt b B + 1) - 1) * ((cnt b B : ℝ) / B) := by
  have hu := R.u_nonneg
  have hu1 := R.u_lt_one
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨δ, hδ, e⟩ := R.std_model (1 / B)
  have hδl : -R.u ≤ δ := by linarith [neg_abs_le δ]
  have hδu : δ ≤ R.u := (le_abs_self δ).trans hδ
  have hh : 0 ≤ R.fl (1 / B) := by rw [e]; exact mul_nonneg (by positivity) (by linarith)
  have aux := naiveSum_err_aux R _ hh b B
  set c : ℕ := cnt b B
  set P := (1 + R.u) ^ c
  have hP : 1 ≤ P := one_le_pow_one_add hu c
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set q : ℝ := (c : ℝ) / B
  have hq : 0 ≤ q := by positivity
  have hch : (c : ℝ) * R.fl (1 / B) = q * (1 + δ) := by rw [e]; simp only [q]; field_simp
  rw [hch] at aux
  have hd : |q * (1 + δ) - q| ≤ R.u * q := by
    rw [show q * (1 + δ) - q = q * δ by ring, abs_mul, abs_of_nonneg hq, mul_comm]
    exact mul_le_mul_of_nonneg_right hδ hq
  have htri : |naiveSum R (R.fl (1 / B)) b B - q|
      ≤ |naiveSum R (R.fl (1 / B)) b B - q * (1 + δ)| + |q * (1 + δ) - q| := abs_sub_le _ _ _
  have hpow : (1 + R.u) ^ (c + 1) = (1 + R.u) * P := by rw [pow_succ]; ring
  rw [hpow]
  have hb1 : (P - 1) * (q * (1 + δ)) ≤ (P - 1) * (q * (1 + R.u)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hq) (by linarith)
  nlinarith

/-- Absolute naive-summation bound: `|ŝ - p̂| ≤ (1+u)^(B+1) - 1`. -/
theorem naive_pvalue_err_abs (b : ℕ → Bool) (B : ℕ) (hB : 0 < B) :
    |naiveSum R (R.fl (1 / B)) b B - (cnt b B : ℝ) / B| ≤ (1 + R.u) ^ (B + 1) - 1 := by
  have hu := R.u_nonneg
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have h := naive_pvalue_err R b B hB
  have hq1 : (cnt b B : ℝ) / B ≤ 1 := by
    rw [div_le_one hBr]; exact_mod_cast cnt_le b B
  have hq0 : (0 : ℝ) ≤ (cnt b B : ℝ) / B := by positivity
  have hmono : (1 + R.u) ^ (cnt b B + 1) ≤ (1 + R.u) ^ (B + 1) :=
    pow_le_pow_right₀ (by linarith) (by have := cnt_le b B; omega)
  have hP : 1 ≤ (1 + R.u) ^ (cnt b B + 1) := one_le_pow_one_add hu _
  calc _ ≤ ((1 + R.u) ^ (cnt b B + 1) - 1) * ((cnt b B : ℝ) / B) := h
    _ ≤ ((1 + R.u) ^ (cnt b B + 1) - 1) * 1 :=
        mul_le_mul_of_nonneg_left hq1 (by linarith)
    _ ≤ (1 + R.u) ^ (B + 1) - 1 := by linarith

/-- `(1+u)^n ≤ 1/(1 - n u)` when `n u < 1`. -/
theorem pow_le_inv_one_sub {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (hn : n * u < 1) :
    (1 + u) ^ n ≤ 1 / (1 - n * u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn
    have hn' : (n : ℝ) * u < 1 := by nlinarith
    have ih' := ih hn'
    have h1 : 0 < 1 - n * u := by linarith
    have h2 : 0 < 1 - (n + 1) * u := by linarith
    rw [pow_succ]
    calc (1 + u) ^ n * (1 + u) ≤ 1 / (1 - n * u) * (1 + u) :=
          mul_le_mul_of_nonneg_right ih' (by linarith)
      _ ≤ 1 / (1 - ((n + 1 : ℕ) : ℝ) * u) := by
          push_cast
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ h1 h2]
          nlinarith [sq_nonneg u, mul_nonneg (Nat.cast_nonneg n) (sq_nonneg u)]

/-- `γ_n` bound: `(1+u)^n - 1 ≤ n u / (1 - n u)` when `n u < 1`. -/
theorem pow_sub_one_le_gamma {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (hn : n * u < 1) :
    (1 + u) ^ n - 1 ≤ n * u / (1 - n * u) := by
  have h := pow_le_inv_one_sub hu n hn
  have h1 : 0 < 1 - n * u := by linarith
  have : 1 / (1 - n * u) - 1 = n * u / (1 - n * u) := by field_simp; ring
  linarith

/-! ### Naive summation is not within `u`: an adversarial model -/

open Classical in
/-- Adversarial (but valid) rounding: representable naturals stay, everything else is rounded up
by the full factor `1 + u`. -/
noncomputable def upModel (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) (M : ℕ) : RoundModel where
  u := u
  fl := fun x => if ∃ n : ℕ, n ≤ M ∧ (n : ℝ) = x then x else x * (1 + u)
  M := M
  u_nonneg := hu0
  u_lt_one := hu1
  rel_err := by
    intro x
    split_ifs
    · simp only [sub_self, abs_zero]; positivity
    · rw [show x * (1 + u) - x = u * x by ring, abs_mul, abs_of_nonneg hu0]
  exact_nat := fun n hn => if_pos ⟨n, hn, rfl⟩

theorem not_nat_of_between (M k : ℕ) (x : ℝ) (h1 : (k : ℝ) < x) (h2 : x < k + 1) :
    ¬ ∃ n : ℕ, n ≤ M ∧ (n : ℝ) = x := by
  rintro ⟨n, -, rfl⟩
  have a : k < n := by exact_mod_cast h1
  have b : n < k + 1 := by exact_mod_cast h2
  omega

/-- With `B = 2` hits and any `0 < u ≤ 1/4`, naive summation misses `p̂ = 1` by more than `u`. -/
theorem naive_sum_exceeds_u {u : ℝ} (hu : 0 < u) (hu4 : u ≤ 1 / 4) (M : ℕ) :
    u * ((cnt (fun _ => true) 2 : ℝ) / (2 : ℕ)) <
      |naiveSum (upModel u hu.le (by linarith) M) ((upModel u hu.le (by linarith) M).fl (1 / (2 : ℕ)))
          (fun _ => true) 2 - (cnt (fun _ => true) 2 : ℝ) / (2 : ℕ)| := by
  set R := upModel u hu.le (by linarith) M
  have flv : ∀ x, (¬ ∃ n : ℕ, n ≤ M ∧ (n : ℝ) = x) → R.fl x = x * (1 + u) :=
    fun x hx => if_neg hx
  have hc : cnt (fun _ => true) 2 = 2 := by decide
  have hh : R.fl (1 / (2 : ℕ)) = (1 / 2) * (1 + u) := by
    rw [flv _ (not_nat_of_between M 0 _ (by norm_num) (by norm_num))]; norm_num
  have s1 : naiveSum R (R.fl (1 / (2 : ℕ))) (fun _ => true) 1 = (1 / 2) * (1 + u) * (1 + u) := by
    simp only [naiveSum, ite_true, zero_add, hh]
    exact flv _ (not_nat_of_between M 0 _ (by push_cast; positivity) (by push_cast; nlinarith))
  have s2 : naiveSum R (R.fl (1 / (2 : ℕ))) (fun _ => true) 2
      = ((1 / 2) * (1 + u) * (1 + u) + (1 / 2) * (1 + u)) * (1 + u) := by
    show (if (fun _ => true) 1 = true then R.fl (naiveSum R (R.fl (1 / (2 : ℕ))) (fun _ => true) 1
      + R.fl (1 / (2 : ℕ))) else _) = _
    rw [if_pos rfl, s1, hh]
    exact flv _ (not_nat_of_between M 1 _ (by push_cast; nlinarith) (by push_cast; nlinarith))
  rw [s2, hc]
  have key : ((1 / 2) * (1 + u) * (1 + u) + (1 / 2) * (1 + u)) * (1 + u) - ((2 : ℕ) : ℝ) / (2 : ℕ)
      = (5 / 2) * u + 2 * u ^ 2 + (1 / 2) * u ^ 3 := by push_cast; ring
  rw [key, abs_of_pos (by positivity)]
  norm_num
  nlinarith [pow_pos hu 2, pow_pos hu 3]

/-- **Summation is not counting**: no proof of the counting bound `|ŝ - p̂| ≤ u p̂` can exist for
naive summation over all rounding models. -/
theorem naive_sum_not_within_u :
    ¬ ∀ (R : RoundModel) (b : ℕ → Bool) (B : ℕ), 0 < B →
      |naiveSum R (R.fl (1 / B)) b B - (cnt b B : ℝ) / B| ≤ R.u * ((cnt b B : ℝ) / B) := by
  intro h
  have := h (upModel (1 / 4) (by norm_num) (by norm_num) 0) (fun _ => true) 2 (by norm_num)
  have hx := naive_sum_exceeds_u (u := 1 / 4) (by norm_num) le_rfl 0
  change _ ≤ (1 / 4 : ℝ) * _ at this
  linarith

end Summation

/-! ## 4. Decision safety -/

section Decision

variable {q p e α m : ℝ}

/-- Computed `q ≤ α - m` with margin `m ≥` error bound `e` certifies the exact `p ≤ α`. -/
theorem decide_safe (herr : |q - p| ≤ e) (hm : e ≤ m) (hq : q ≤ α - m) : p ≤ α := by
  have := neg_abs_le (q - p); linarith

/-- Converse: an exact `p ≤ α - m` guarantees the computed `q ≤ α`. -/
theorem decide_complete (herr : |q - p| ≤ e) (hm : e ≤ m) (hp : p ≤ α - m) : q ≤ α := by
  have := le_abs_self (q - p); linarith

/-- Computed `q > α + m` certifies the exact `p > α` (non-rejection is safe). -/
theorem reject_safe (herr : |q - p| ≤ e) (hm : e ≤ m) (hq : α + m < q) : α < p := by
  have := le_abs_self (q - p); linarith

/-- Converse: exact `p > α + m` guarantees computed `q > α`. -/
theorem reject_complete (herr : |q - p| ≤ e) (hm : e ≤ m) (hp : α + m < p) : α < q := by
  have := neg_abs_le (q - p); linarith

/-- Away from the threshold (`|p - α| > e`), computed and exact decisions agree. -/
theorem decision_agrees (herr : |q - p| ≤ e) (hgap : e < |p - α|) : (q ≤ α ↔ p ≤ α) := by
  have h1 := le_abs_self (q - p)
  have h2 := neg_abs_le (q - p)
  rcases le_or_gt p α with hp | hp
  · rw [abs_of_nonpos (by linarith)] at hgap
    exact ⟨fun _ => hp, fun _ => by linarith⟩
  · rw [abs_of_pos (by linarith)] at hgap
    exact ⟨fun hq => by linarith, fun h => absurd h (not_le.mpr hp)⟩

/-- Count-based p-value: computed `≤ α - u` certifies exact `c/N ≤ α`. -/
theorem count_decide_safe (R : RoundModel) (c N : ℕ) (hcN : c ≤ N) (hN : N ≤ R.M)
    (hq : R.div (R.fl c) (R.fl N) ≤ α - R.u) : (c : ℝ) / N ≤ α :=
  decide_safe (countPValue_fl_err R c N hcN hN).2 le_rfl hq

/-- Count-based p-value: exact `c/N ≤ α - u` guarantees computed `≤ α`. -/
theorem count_decide_complete (R : RoundModel) (c N : ℕ) (hcN : c ≤ N) (hN : N ≤ R.M)
    (hp : (c : ℝ) / N ≤ α - R.u) : R.div (R.fl c) (R.fl N) ≤ α :=
  decide_complete (countPValue_fl_err R c N hcN hN).2 le_rfl hp

end Decision

/-! ## 5. Monte Carlo error + rounding error -/

section Combined

open StatKit.MCUncertainty

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℕ} {X : Fin B → Ω → ℝ} {p : ℝ}

/-- Any computed estimate within `e` of `p̂` inherits Hoeffding with the threshold shifted by `e`:
`P(|f - p| ≥ ε + e) ≤ 2 exp(-2Bε²)`. -/
theorem hoeffding_of_computed (f : Ω → ℝ) {e : ℝ} (hf : ∀ ω, |f ω - pHat X ω| ≤ e)
    (hB : 0 < B) (hm : ∀ i, Measurable (X i)) (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hmean : ∀ i, μ[X i] = p) (hind : iIndepFun X μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε + e ≤ |f ω - p|} ≤ 2 * Real.exp (-2 * B * ε ^ 2) := by
  refine (measureReal_mono ?_).trans (hoeffding_pHat hB hm hbin hmean hind hε)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have := abs_sub_le (f ω) (pHat X ω) p
  linarith [hf ω]

/-- The hit count `∑ X i` as a natural number. -/
noncomputable def hits (X : Fin B → Ω → ℝ) (ω : Ω) : ℕ := #{i : Fin B | X i ω = 1}

omit [MeasurableSpace Ω] in
theorem count_eq_hits (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (ω : Ω) :
    count X ω = (hits X ω : ℝ) := by
  unfold count hits
  rw [Finset.natCast_card_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases hbin i ω with h | h <;> simp [h]

omit [MeasurableSpace Ω] in
theorem hits_le (X : Fin B → Ω → ℝ) (ω : Ω) : hits X ω ≤ B := by
  unfold hits
  calc #{i : Fin B | X i ω = 1} ≤ #(univ : Finset (Fin B)) := card_filter_le _ _
    _ = B := by simp

/-- Floating-point MC estimate: count the hits, then divide once. -/
noncomputable def flPHat (R : RoundModel) (X : Fin B → Ω → ℝ) (ω : Ω) : ℝ :=
  R.div (R.fl (hits X ω)) (R.fl B)

omit [MeasurableSpace Ω] in
theorem flPHat_err (R : RoundModel) (hBM : B ≤ R.M) (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (ω : Ω) : |flPHat R X ω - pHat X ω| ≤ R.u := by
  unfold flPHat pHat
  rw [count_eq_hits hbin]
  exact (countPValue_fl_err R _ B (hits_le X ω) hBM).2

/-- Hit indicators as a `ℕ`-indexed Boolean stream (for the summation loop). -/
noncomputable def bits (X : Fin B → Ω → ℝ) (ω : Ω) (k : ℕ) : Bool :=
  if hk : k < B then decide (X ⟨k, hk⟩ ω = 1) else false

omit [MeasurableSpace Ω] in
theorem cnt_bits (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (ω : Ω) :
    (cnt (bits X ω) B : ℝ) = count X ω := by
  unfold cnt count
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun i => if bits X ω i = true then (1 : ℝ) else 0)]
  refine sum_congr rfl fun i _ => ?_
  have : bits X ω i = decide (X i ω = 1) := by simp [bits, i.isLt]
  rw [this]
  rcases hbin i ω with h | h <;> simp [h]

/-- Floating-point MC estimate by naive summation of `fl(1/B)`. -/
noncomputable def naivePHat (R : RoundModel) (X : Fin B → Ω → ℝ) (ω : Ω) : ℝ :=
  naiveSum R (R.fl (1 / B)) (bits X ω) B

omit [MeasurableSpace Ω] in
theorem naivePHat_err (R : RoundModel) (hB : 0 < B) (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (ω : Ω) : |naivePHat R X ω - pHat X ω| ≤ (1 + R.u) ^ (B + 1) - 1 := by
  unfold naivePHat pHat
  rw [← cnt_bits hbin]
  exact naive_pvalue_err_abs R _ B hB

/-- **Count-then-divide**: `P(|p̂_fl - p| ≥ ε + u) ≤ 2 exp(-2Bε²)` (needs `B ≤ M`). -/
theorem fl_hoeffding (R : RoundModel) (hBM : B ≤ R.M) (hB : 0 < B) (hm : ∀ i, Measurable (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hmean : ∀ i, μ[X i] = p) (hind : iIndepFun X μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε + R.u ≤ |flPHat R X ω - p|} ≤ 2 * Real.exp (-2 * B * ε ^ 2) :=
  hoeffding_of_computed _ (flPHat_err R hBM hbin) hB hm hbin hmean hind hε

/-- **Naive summation**: `P(|ŝ - p| ≥ ε + (1+u)^(B+1) - 1) ≤ 2 exp(-2Bε²)`. -/
theorem naive_hoeffding (R : RoundModel) (hB : 0 < B) (hm : ∀ i, Measurable (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hmean : ∀ i, μ[X i] = p) (hind : iIndepFun X μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε + ((1 + R.u) ^ (B + 1) - 1) ≤ |naivePHat R X ω - p|}
      ≤ 2 * Real.exp (-2 * B * ε ^ 2) :=
  hoeffding_of_computed _ (naivePHat_err R hB hbin) hB hm hbin hmean hind hε

end Combined

section PermCombined

open StatKit.MCUncertainty StatKit.MCResampling StatKit.PermValidity

variable {n : ℕ} {V β : Type*} [LinearOrder β]

/-- Uniform permutation resampling, count-then-divide in floating point:
`P(|p̂_fl - permPValue| ≥ ε + u) ≤ 2 exp(-2Bε²)`. -/
theorem perm_fl_hoeffding (R : RoundModel) (T : (Fin n → V) → β) (x : Fin n → V) {B : ℕ}
    (hB : 0 < B) (hBM : B ≤ R.M) {ε : ℝ} (hε : 0 ≤ ε) :
    (resampleLaw (Equiv.Perm (Fin n)) B).real
        {ω | ε + R.u ≤ |flPHat R (resampleX T x B) ω - StatKit.Permutation.permPValue T x|}
      ≤ 2 * Real.exp (-2 * B * ε ^ 2) :=
  fl_hoeffding R hBM hB (resampleX_measurable T x B) (resampleX_bin T x B)
    (perm_resample_mean T x B) (resampleX_indep T x B) hε

/-- Uniform permutation resampling, naive summation in floating point. -/
theorem perm_naive_hoeffding (R : RoundModel) (T : (Fin n → V) → β) (x : Fin n → V) {B : ℕ}
    (hB : 0 < B) {ε : ℝ} (hε : 0 ≤ ε) :
    (resampleLaw (Equiv.Perm (Fin n)) B).real
        {ω | ε + ((1 + R.u) ^ (B + 1) - 1) ≤
          |naivePHat R (resampleX T x B) ω - StatKit.Permutation.permPValue T x|}
      ≤ 2 * Real.exp (-2 * B * ε ^ 2) :=
  naive_hoeffding R hB (resampleX_measurable T x B) (resampleX_bin T x B)
    (perm_resample_mean T x B) (resampleX_indep T x B) hε

end PermCombined

/-! ## 6. Concrete binary rounding (`p`-bit significand, unbounded exponent) -/

section Binary

/-- Round-to-nearest with a `p`-bit significand: `round(x / 2^(e+1-p)) · 2^(e+1-p)`,
`e = ⌊log₂ |x|⌋`. -/
noncomputable def binRound (p : ℕ) (x : ℝ) : ℝ :=
  (round (x / (2 : ℝ) ^ (Int.log 2 |x| + 1 - (p : ℤ))) : ℝ) * (2 : ℝ) ^ (Int.log 2 |x| + 1 - (p : ℤ))

theorem binRound_rel_err (p : ℕ) (x : ℝ) : |binRound p x - x| ≤ ((2 : ℝ) ^ p)⁻¹ * |x| := by
  by_cases hx : x = 0
  · subst hx; simp [binRound]
  obtain ⟨e, he⟩ : ∃ e, Int.log 2 |x| = e := ⟨_, rfl⟩
  have hq : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := zpow_pos (by norm_num) _
  have h1 : binRound p x - x = ((round (x / (2 : ℝ) ^ (e + 1 - (p : ℤ))) : ℝ)
      - x / (2 : ℝ) ^ (e + 1 - (p : ℤ))) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
    rw [binRound, he]; field_simp
  rw [h1, abs_mul, abs_of_pos hq]
  have hr : |(round (x / (2 : ℝ) ^ (e + 1 - (p : ℤ))) : ℝ) - x / (2 : ℝ) ^ (e + 1 - (p : ℤ))|
      ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
  have hlog : (2 : ℝ) ^ e ≤ |x| := by
    have := Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.mpr hx)
    rw [he] at this; exact_mod_cast this
  have hqe : (2 : ℝ) ^ (e + 1 - (p : ℤ)) = 2 * (2 : ℝ) ^ e * ((2 : ℝ) ^ p)⁻¹ := by
    rw [zpow_sub₀ two_ne_zero, zpow_add_one₀ two_ne_zero, zpow_natCast]; ring
  calc _ ≤ 1 / 2 * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := mul_le_mul_of_nonneg_right hr hq.le
    _ = (2 : ℝ) ^ e * ((2 : ℝ) ^ p)⁻¹ := by rw [hqe]; ring
    _ ≤ |x| * ((2 : ℝ) ^ p)⁻¹ := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = _ := by ring

theorem binRound_nat (p : ℕ) (hp : 1 ≤ p) (n : ℕ) (hn : n ≤ 2 ^ p) : binRound p n = n := by
  rcases Nat.eq_zero_or_pos n with h0 | hn0
  · subst h0; simp [binRound]
  obtain ⟨e, he⟩ : ∃ e, Nat.log 2 n = e := ⟨_, rfl⟩
  have hlog : Int.log 2 |(n : ℝ)| = e := by
    rw [abs_of_nonneg (Nat.cast_nonneg n), Int.log_natCast, he]
  have hep : e ≤ p := by
    rw [← he]
    calc Nat.log 2 n ≤ Nat.log 2 (2 ^ p) := Nat.log_mono_right hn
      _ = p := Nat.log_pow (by norm_num) p
  suffices h : ∃ k : ℤ, (n : ℝ) / (2 : ℝ) ^ ((e : ℤ) + 1 - (p : ℤ)) = k by
    obtain ⟨k, hk⟩ := h
    rw [binRound, hlog, hk, round_intCast, ← hk]
    field_simp
  rcases lt_or_eq_of_le hep with hlt | heq
  · refine ⟨n * 2 ^ (p - 1 - e), ?_⟩
    have hz : ((e : ℤ) + 1 - (p : ℤ)) = -((p - 1 - e : ℕ) : ℤ) := by omega
    rw [hz, zpow_neg, zpow_natCast, div_inv_eq_mul]; push_cast; ring
  · have hpow := Nat.pow_log_le_self 2 hn0.ne'
    rw [he, heq] at hpow
    have hn2 : n = 2 ^ p := le_antisymm hn hpow
    refine ⟨2 ^ (p - 1), ?_⟩
    have hz : ((e : ℤ) + 1 - (p : ℤ)) = 1 := by omega
    rw [hz, zpow_one, hn2]
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    push_cast
    simp [pow_succ]

/-- The binary rounding model with a `p`-bit significand: `u = 2^-p`, `M = 2^p`. -/
noncomputable def binModel (p : ℕ) (hp : 1 ≤ p) : RoundModel where
  u := ((2 : ℝ) ^ p)⁻¹
  fl := binRound p
  M := 2 ^ p
  u_nonneg := by positivity
  u_lt_one := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
  rel_err := binRound_rel_err p
  exact_nat := fun n hn => binRound_nat p hp n hn

/-- binary64-precision instance (53-bit significand): `u = 2^-53`, integers up to `2^53` exact. -/
noncomputable def binary64 : RoundModel := binModel 53 (by norm_num)

theorem binary64_u : binary64.u = ((2 : ℝ) ^ 53)⁻¹ := rfl

theorem binary64_M : binary64.M = 2 ^ 53 := rfl

end Binary

/-! ## 7. Exact examples (`binary64`, `B = 20000`) -/

section Examples

open StatKit.MCUncertainty StatKit.MCResampling

/-- `2^-53 < 1.2 × 10^-16`. -/
theorem u64_lt : ((2 : ℝ) ^ 53)⁻¹ < 12 / 10 ^ 17 := by norm_num

/-- Count-then-divide, `c = 2000`, `N = 20000` (`p̂ = 1/10`): error `≤ 2^-53 / 10`. -/
theorem example_count_B20000 :
    |binary64.div (binary64.fl (2000 : ℕ)) (binary64.fl (20000 : ℕ)) - 1 / 10|
      ≤ ((2 : ℝ) ^ 53)⁻¹ / 10 := by
  have h := (countPValue_fl_err binary64 2000 20000 (by norm_num) (by rw [binary64_M]; norm_num)).1
  rw [binary64_u] at h
  norm_num at h ⊢
  linarith

/-- Naive summation of `20000` increments: bound `(1+2^-53)^20001 - 1 ≤ 20002 · 2^-53 < 2.3·10^-12`
(vs `2^-53` for counting). -/
theorem example_naive_B20000 : (1 + binary64.u) ^ (20000 + 1) - 1 < 23 / 10 ^ 13 := by
  rw [binary64_u]
  have h := pow_sub_one_le_gamma (u := ((2 : ℝ) ^ 53)⁻¹) (by positivity) (20000 + 1)
    (by norm_num)
  refine lt_of_le_of_lt h ?_
  norm_num

/-- Decision at `α = 1/20` with `B = 20000` draws: a computed count-based p-value
`≤ 1/20 - 2^-53` certifies the exact `p̂ ≤ 1/20`. -/
theorem example_decide_alpha (c : ℕ) (hc : c ≤ 20000)
    (hq : binary64.div (binary64.fl c) (binary64.fl (20000 : ℕ)) ≤ 1 / 20 - ((2 : ℝ) ^ 53)⁻¹) :
    (c : ℝ) / (20000 : ℕ) ≤ 1 / 20 :=
  count_decide_safe binary64 c 20000 hc (by rw [binary64_M]; norm_num) hq

/-- Combined (count-then-divide): `P(|p̂_fl - 1/10| ≥ 1/100 + 2^-53) ≤ 1/20` on the two-sample
example of `StatKit.MCResampling` with `20000` uniform permutation draws. -/
theorem example_perm_fl_B20000 :
    (resampleLaw (Equiv.Perm (Fin 5)) 20000).real
        {ω | (1 / 100 : ℝ) + ((2 : ℝ) ^ 53)⁻¹ ≤
          |flPHat binary64 (resampleX exStat exData 20000) ω - 1 / 10|} ≤ 1 / 20 := by
  have h := perm_fl_hoeffding binary64 exStat exData (B := 20000) (by norm_num)
    (by rw [binary64_M]; norm_num) (ε := 1 / 100) (by norm_num)
  rw [example_exact_pvalue, binary64_u] at h
  simp only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  exact h.trans hoeffding_B20000

/-- Combined (naive summation): `P(|ŝ - 1/10| ≥ 1/100 + 2.3·10^-12) ≤ 1/20`. -/
theorem example_perm_naive_B20000 :
    (resampleLaw (Equiv.Perm (Fin 5)) 20000).real
        {ω | (1 / 100 : ℝ) + 23 / 10 ^ 13 ≤
          |naivePHat binary64 (resampleX exStat exData 20000) ω - 1 / 10|} ≤ 1 / 20 := by
  have h := perm_naive_hoeffding binary64 exStat exData (B := 20000) (by norm_num)
    (ε := 1 / 100) (by norm_num)
  rw [example_exact_pvalue] at h
  simp only [Nat.cast_ofNat, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  refine le_trans (measureReal_mono ?_) (h.trans hoeffding_B20000)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hlt := example_naive_B20000
  generalize (1 + binary64.u) ^ (20000 + 1) - 1 = E at hlt ⊢
  linarith

end Examples

end StatKit.FPPValue
