import StatKit.ConvexOptimization

/-!
# StatKit.RobustStatistics: robust estimation and outlier resistance

Robust location estimation on finite samples `X : Fin n → ℝ`, with every statement exact.

* Huber loss `huberLoss δ` and clipped score `huberPsi δ`: nonnegativity, zero set, evenness and
  oddness, bounded and monotone 1-Lipschitz score, the sandwich `δ|r| - δ²/2 ≤ ρ ≤ min (r²/2) (δ|r|)`,
  first-order convexity, 1-smoothness, `δ`-Lipschitzness and the exact `C¹` derivative
  `HasDerivAt (huberLoss δ) (huberPsi δ r) r` (all three regions and the kinks `r = ±δ`).
* The Huber M-estimator: objective derivative, `IsHuberMin ↔ ∑ ψ(Xᵢ - θ) = 0` (sufficiency by
  convexity, necessity by `IsLocalMin.hasDerivAt_eq_zero`), shift equivariance, the mean regime.
* Tukey biweight `tukeyLoss c`, redescending `tukeyPsi c`: boundedness by `c²/6`, complete outlier
  rejection, `C¹` derivative via `(max 0 t)³`, and the sharp score bound `16c/(25√5)` attained at `c/√5`.
* Sample medians `IsMedian`: exact L1 optimality and its converse, equivariance, and finite-sample
  breakdown: the mean breaks with one corrupted point, the median survives any strict minority, the
  `k`-trimmed mean survives `k` corruptions on each side.
* Influence functions (mean, Huber, Tukey, median), gross-error sensitivities, asymptotic relative
  efficiency of the median (`2/π` Gaussian, `2` Laplace) and breakdown/efficiency trade-offs.
* Median-of-means: deterministic block-majority robustness and the binomial Chernoff tail
  `P(Bin(K, p) ≥ K/2) ≤ (2√(p(1-p)))^K ≤ (√3/2)^K ≤ exp(-K/8)` for `p ≤ 1/4`.
* Concrete verified examples.
-/

namespace StatKit.RobustStatistics

open Finset Filter Topology Asymptotics

noncomputable section

/-! ## 0. Elementary helpers -/

/-- A quadratic remainder bound gives a derivative. -/
theorem hasDerivAt_of_sq_bound {f : ℝ → ℝ} {f' x K : ℝ}
    (h : ∀ y, |f y - f x - f' * (y - x)| ≤ K * (y - x) ^ 2) : HasDerivAt f f' x := by
  rw [hasDerivAt_iff_isLittleO]
  have ht : Tendsto (fun y : ℝ => y - x) (𝓝 x) (𝓝 0) := by
    have := (tendsto_id (x := 𝓝 x)).sub_const x
    simpa using this
  have h2 : (fun y : ℝ => (y - x) ^ 2) =o[𝓝 x] fun y => y - x :=
    (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)).comp_tendsto ht
  refine IsBigO.trans_isLittleO ?_ h2
  refine IsBigO.of_bound K (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (y - x)), smul_eq_mul,
    mul_comm (y - x) f']
  exact h y

/-- Nonnegative numbers compare as their squares. -/
theorem le_of_sq_le_sq_nonneg {A B : ℝ} (hB : 0 ≤ B) (h : A ^ 2 ≤ B ^ 2) : A ≤ B := by
  nlinarith

/-- Dividing by a positive number preserves order. -/
theorem div_le_div_of_pos {a b c : ℝ} (hc : 0 < c) (h : a ≤ b) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.2 hc.le)

/-! ## 1. Huber loss and the clipped score -/

/-- Huber loss with threshold `δ`. -/
def huberLoss (δ r : ℝ) : ℝ := if |r| ≤ δ then (1 / 2) * r ^ 2 else δ * (|r| - δ / 2)

/-- Huber score: `r` clipped to `[-δ, δ]`. -/
def huberPsi (δ r : ℝ) : ℝ := max (-δ) (min δ r)

variable {δ r x y : ℝ}

theorem huberLoss_of_abs_le (h : |r| ≤ δ) : huberLoss δ r = (1 / 2) * r ^ 2 := by
  simp only [huberLoss, h, ↓reduceIte]

theorem huberLoss_of_lt_abs (h : δ < |r|) : huberLoss δ r = δ * (|r| - δ / 2) := by
  simp only [huberLoss, not_le.mpr h, ↓reduceIte]

theorem huberPsi_of_abs_le (h : |r| ≤ δ) : huberPsi δ r = r := by
  rw [abs_le] at h
  rw [huberPsi, min_eq_right h.2, max_eq_right h.1]

theorem huberPsi_of_ge (hδ : 0 ≤ δ) (h : δ ≤ r) : huberPsi δ r = δ := by
  rw [huberPsi, min_eq_left h, max_eq_right (by linarith)]

theorem huberPsi_of_le_neg (hδ : 0 ≤ δ) (h : r ≤ -δ) : huberPsi δ r = -δ := by
  rw [huberPsi, min_eq_right (by linarith), max_eq_left h]

theorem huberLoss_of_ge (hδ : 0 ≤ δ) (h : δ ≤ r) : huberLoss δ r = δ * r - δ ^ 2 / 2 := by
  unfold huberLoss
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ r)]
  split_ifs with h1
  · have : r = δ := le_antisymm h1 h
    subst this
    ring
  · ring

/-- Evenness of the Huber loss. -/
theorem huberLoss_neg (δ r : ℝ) : huberLoss δ (-r) = huberLoss δ r := by
  simp only [huberLoss, abs_neg, neg_sq]

theorem huberLoss_of_le_neg (hδ : 0 ≤ δ) (h : r ≤ -δ) : huberLoss δ r = -δ * r - δ ^ 2 / 2 := by
  rw [← huberLoss_neg, huberLoss_of_ge hδ (by linarith)]
  ring

/-- The three Huber regions with explicit loss and score. -/
theorem huber_regions (hδ : 0 ≤ δ) (r : ℝ) :
    (-δ ≤ r ∧ r ≤ δ ∧ huberLoss δ r = (1 / 2) * r ^ 2 ∧ huberPsi δ r = r) ∨
    (δ < r ∧ huberLoss δ r = δ * r - δ ^ 2 / 2 ∧ huberPsi δ r = δ) ∨
    (r < -δ ∧ huberLoss δ r = -δ * r - δ ^ 2 / 2 ∧ huberPsi δ r = -δ) := by
  rcases lt_or_ge δ r with h | h
  · exact Or.inr (Or.inl ⟨h, huberLoss_of_ge hδ h.le, huberPsi_of_ge hδ h.le⟩)
  rcases lt_or_ge r (-δ) with h' | h'
  · exact Or.inr (Or.inr ⟨h', huberLoss_of_le_neg hδ h'.le, huberPsi_of_le_neg hδ h'.le⟩)
  have ha : |r| ≤ δ := abs_le.mpr ⟨h', h⟩
  exact Or.inl ⟨h', h, huberLoss_of_abs_le ha, huberPsi_of_abs_le ha⟩

theorem huberLoss_nonneg (hδ : 0 ≤ δ) (r : ℝ) : 0 ≤ huberLoss δ r := by
  rcases huber_regions hδ r with ⟨h1, h2, h3, _⟩ | ⟨h1, h3, _⟩ | ⟨h1, h3, _⟩ <;> rw [h3] <;>
    nlinarith [sq_nonneg r]

theorem huberLoss_zero (hδ : 0 ≤ δ) : huberLoss δ 0 = 0 := by
  rw [huberLoss_of_abs_le (by rw [abs_zero]; exact hδ)]
  ring

theorem huberLoss_pos (hδ : 0 < δ) (hr : r ≠ 0) : 0 < huberLoss δ r := by
  rcases huber_regions hδ.le r with ⟨h1, h2, h3, _⟩ | ⟨h1, h3, _⟩ | ⟨h1, h3, _⟩ <;> rw [h3]
  · have : 0 < r ^ 2 := by positivity
    linarith
  · nlinarith
  · nlinarith

theorem huberLoss_eq_zero_iff (hδ : 0 < δ) : huberLoss δ r = 0 ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr
    exact (huberLoss_pos hδ hr).ne' h
  · rintro rfl
    exact huberLoss_zero hδ.le

theorem huberPsi_neg (hδ : 0 ≤ δ) (r : ℝ) : huberPsi δ (-r) = -huberPsi δ r := by
  rcases huber_regions hδ r with ⟨h1, h2, _, h4⟩ | ⟨h1, _, h4⟩ | ⟨h1, _, h4⟩ <;> rw [h4]
  · exact huberPsi_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
  · exact huberPsi_of_le_neg hδ (by linarith)
  · rw [huberPsi_of_ge hδ (by linarith), neg_neg]

theorem huberPsi_zero (hδ : 0 ≤ δ) : huberPsi δ 0 = 0 :=
  huberPsi_of_abs_le (by rw [abs_zero]; exact hδ)

/-- Bounded score: `|ψ(r)| ≤ δ`. -/
theorem abs_huberPsi_le (hδ : 0 ≤ δ) (r : ℝ) : |huberPsi δ r| ≤ δ := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem huberPsi_mono (δ : ℝ) : Monotone (huberPsi δ) := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

/-- The clipped score is 1-Lipschitz. -/
theorem huberPsi_lipschitz (δ x y : ℝ) : |huberPsi δ x - huberPsi δ y| ≤ |x - y| := by
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  simp only [huberPsi, max_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- The score has the sign of the residual. -/
theorem huberPsi_mul_self_nonneg (hδ : 0 ≤ δ) (r : ℝ) : 0 ≤ r * huberPsi δ r := by
  rcases huber_regions hδ r with ⟨_, _, _, h4⟩ | ⟨h1, _, h4⟩ | ⟨h1, _, h4⟩ <;> rw [h4] <;>
    nlinarith [sq_nonneg r]

/-- Huber loss is below the quadratic loss. -/
theorem huberLoss_le_half_sq (hδ : 0 ≤ δ) (r : ℝ) : huberLoss δ r ≤ (1 / 2) * r ^ 2 := by
  rcases huber_regions hδ r with ⟨_, _, h3, _⟩ | ⟨h1, h3, _⟩ | ⟨h1, h3, _⟩ <;> rw [h3]
  · nlinarith [sq_nonneg (r - δ)]
  · nlinarith [sq_nonneg (r + δ)]

/-- Huber loss is below the scaled absolute loss `δ|r|`. -/
theorem huberLoss_le_mul_abs (hδ : 0 ≤ δ) (r : ℝ) : huberLoss δ r ≤ δ * |r| := by
  rcases huber_regions hδ r with ⟨h1, h2, h3, _⟩ | ⟨h1, h3, _⟩ | ⟨h1, h3, _⟩ <;> rw [h3]
  · rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  · rw [abs_of_pos (by linarith)]; nlinarith [sq_nonneg δ]
  · rw [abs_of_neg (by linarith)]; nlinarith [sq_nonneg δ]

/-- Exact tail gap: `δ|r| - δ²/2 ≤ ρ(r)`. -/
theorem huberLoss_ge_tail (hδ : 0 ≤ δ) (r : ℝ) : δ * |r| - δ ^ 2 / 2 ≤ huberLoss δ r := by
  rcases huber_regions hδ r with ⟨h1, h2, h3, _⟩ | ⟨h1, h3, _⟩ | ⟨h1, h3, _⟩ <;> rw [h3]
  · rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (r - δ)]
    · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (r + δ)]
  · rw [abs_of_pos (by linarith)]
  · rw [abs_of_neg (by linarith)]; linarith

/-- The tail gap is attained outside `[-δ, δ]`. -/
theorem huberLoss_eq_tail (hδ : 0 ≤ δ) (h : δ ≤ |r|) : huberLoss δ r = δ * |r| - δ ^ 2 / 2 := by
  rcases le_total 0 r with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    exact huberLoss_of_ge hδ h
  · rw [abs_of_nonpos h0] at h ⊢
    rw [huberLoss_of_le_neg hδ (by linarith)]
    ring

/-- First-order convexity of the Huber loss. -/
theorem huberLoss_convex_fo (hδ : 0 ≤ δ) (x y : ℝ) :
    huberLoss δ x + huberPsi δ x * (y - x) ≤ huberLoss δ y := by
  rcases huber_regions hδ x with ⟨a1, a2, a3, a4⟩ | ⟨a1, a3, a4⟩ | ⟨a1, a3, a4⟩ <;>
  rcases huber_regions hδ y with ⟨b1, b2, b3, b4⟩ | ⟨b1, b3, b4⟩ | ⟨b1, b3, b4⟩ <;>
  rw [a3, a4, b3] <;>
  nlinarith [sq_nonneg (y - x), sq_nonneg (y - δ), sq_nonneg (y + δ), sq_nonneg (x - δ),
    sq_nonneg (x + δ)]

/-- One-smoothness of the Huber loss (quadratic upper model). -/
theorem huberLoss_smooth_fo (hδ : 0 ≤ δ) (x y : ℝ) :
    huberLoss δ y ≤ huberLoss δ x + huberPsi δ x * (y - x) + (1 / 2) * (y - x) ^ 2 := by
  rcases huber_regions hδ x with ⟨a1, a2, a3, a4⟩ | ⟨a1, a3, a4⟩ | ⟨a1, a3, a4⟩ <;>
  rcases huber_regions hδ y with ⟨b1, b2, b3, b4⟩ | ⟨b1, b3, b4⟩ | ⟨b1, b3, b4⟩ <;>
  rw [a3, a4, b3] <;>
  nlinarith [sq_nonneg (y - x), sq_nonneg (y - δ), sq_nonneg (y + δ), sq_nonneg (x - δ),
    sq_nonneg (x + δ)]

/-- The Huber loss is `δ`-Lipschitz. -/
theorem huberLoss_lipschitz (hδ : 0 ≤ δ) (x y : ℝ) :
    |huberLoss δ x - huberLoss δ y| ≤ δ * |x - y| := by
  have h1 := huberLoss_convex_fo hδ x y
  have h2 := huberLoss_convex_fo hδ y x
  have b1 : huberPsi δ x * (x - y) ≤ δ * |x - y| := by
    calc huberPsi δ x * (x - y) ≤ |huberPsi δ x * (x - y)| := le_abs_self _
      _ = |huberPsi δ x| * |x - y| := abs_mul _ _
      _ ≤ δ * |x - y| := mul_le_mul_of_nonneg_right (abs_huberPsi_le hδ x) (abs_nonneg _)
  have b2 : huberPsi δ y * (y - x) ≤ δ * |x - y| := by
    calc huberPsi δ y * (y - x) ≤ |huberPsi δ y * (y - x)| := le_abs_self _
      _ = |huberPsi δ y| * |y - x| := abs_mul _ _
      _ ≤ δ * |y - x| := mul_le_mul_of_nonneg_right (abs_huberPsi_le hδ y) (abs_nonneg _)
      _ = δ * |x - y| := by rw [abs_sub_comm]
  rw [abs_le]
  constructor <;> nlinarith

/-- Two-sided Taylor remainder of the Huber loss. -/
theorem huberLoss_taylor (hδ : 0 ≤ δ) (x y : ℝ) :
    |huberLoss δ y - huberLoss δ x - huberPsi δ x * (y - x)| ≤ (1 / 2) * (y - x) ^ 2 := by
  have h1 := huberLoss_convex_fo hδ x y
  have h2 := huberLoss_smooth_fo hδ x y
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Exact `C¹` derivative of the Huber loss: `ρ' = ψ` everywhere. -/
theorem huberLoss_hasDerivAt (hδ : 0 ≤ δ) (r : ℝ) : HasDerivAt (huberLoss δ) (huberPsi δ r) r :=
  hasDerivAt_of_sq_bound (K := 1 / 2) fun y => huberLoss_taylor hδ r y

theorem deriv_huberLoss (hδ : 0 ≤ δ) (r : ℝ) : deriv (huberLoss δ) r = huberPsi δ r :=
  (huberLoss_hasDerivAt hδ r).deriv

theorem huberLoss_differentiable (hδ : 0 ≤ δ) : Differentiable ℝ (huberLoss δ) := fun r =>
  (huberLoss_hasDerivAt hδ r).differentiableAt

/-- Quadratic region: derivative `r`. -/
theorem huberLoss_hasDerivAt_inner (hδ : 0 ≤ δ) (h : |r| ≤ δ) : HasDerivAt (huberLoss δ) r r := by
  have := huberLoss_hasDerivAt hδ r
  rwa [huberPsi_of_abs_le h] at this

/-- Upper linear region: derivative `δ`. -/
theorem huberLoss_hasDerivAt_upper (hδ : 0 ≤ δ) (h : δ ≤ r) : HasDerivAt (huberLoss δ) δ r := by
  have := huberLoss_hasDerivAt hδ r
  rwa [huberPsi_of_ge hδ h] at this

/-- Lower linear region: derivative `-δ`. -/
theorem huberLoss_hasDerivAt_lower (hδ : 0 ≤ δ) (h : r ≤ -δ) :
    HasDerivAt (huberLoss δ) (-δ) r := by
  have := huberLoss_hasDerivAt hδ r
  rwa [huberPsi_of_le_neg hδ h] at this

/-- At the kink `r = δ`: derivative `δ`. -/
theorem huberLoss_hasDerivAt_kink (hδ : 0 ≤ δ) : HasDerivAt (huberLoss δ) δ δ :=
  huberLoss_hasDerivAt_upper hδ le_rfl

/-- At the kink `r = -δ`: derivative `-δ`. -/
theorem huberLoss_hasDerivAt_neg_kink (hδ : 0 ≤ δ) : HasDerivAt (huberLoss δ) (-δ) (-δ) :=
  huberLoss_hasDerivAt_lower hδ le_rfl

theorem huberLoss_zero_delta (r : ℝ) : huberLoss 0 r = 0 := by
  unfold huberLoss
  split_ifs with h
  · have : r = 0 := abs_nonpos_iff.mp h
    subst this
    ring
  · ring

theorem huberPsi_zero_delta (r : ℝ) : huberPsi 0 r = 0 := by
  simp only [huberPsi, neg_zero, max_def, min_def]
  split_ifs <;> linarith

/-! ## 2. The Huber M-estimator -/

/-- Huber objective. -/
def huberObj (δ : ℝ) {n : ℕ} (X : Fin n → ℝ) (θ : ℝ) : ℝ := ∑ i, huberLoss δ (X i - θ)

/-- Huber estimating equation (score sum). -/
def huberScore (δ : ℝ) {n : ℕ} (X : Fin n → ℝ) (θ : ℝ) : ℝ := ∑ i, huberPsi δ (X i - θ)

/-- `θ` is a global minimizer of the Huber objective. -/
def IsHuberMin (δ : ℝ) {n : ℕ} (X : Fin n → ℝ) (θ : ℝ) : Prop := ∀ t, huberObj δ X θ ≤ huberObj δ X t

/-- Sample mean. -/
def sampleMean {n : ℕ} (X : Fin n → ℝ) : ℝ := (∑ i, X i) / n

variable {n : ℕ}

theorem huberObj_nonneg (hδ : 0 ≤ δ) (X : Fin n → ℝ) (θ : ℝ) : 0 ≤ huberObj δ X θ :=
  Finset.sum_nonneg fun _ _ => huberLoss_nonneg hδ _

theorem abs_huberScore_le (hδ : 0 ≤ δ) (X : Fin n → ℝ) (θ : ℝ) : |huberScore δ X θ| ≤ n * δ := by
  unfold huberScore
  calc |∑ i, huberPsi δ (X i - θ)| ≤ ∑ i, |huberPsi δ (X i - θ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => abs_huberPsi_le hδ _
    _ = n * δ := by simp

/-- The Huber score sum is antitone in the location. -/
theorem huberScore_antitone (δ : ℝ) (X : Fin n → ℝ) : Antitone (huberScore δ X) := fun a b h =>
  Finset.sum_le_sum fun i _ => huberPsi_mono δ (by linarith)

/-- Objective lower model from convexity. -/
theorem huberObj_convex_fo (hδ : 0 ≤ δ) (X : Fin n → ℝ) (θ t : ℝ) :
    huberObj δ X θ - (t - θ) * huberScore δ X θ ≤ huberObj δ X t := by
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin n)))
    fun i _ => huberLoss_convex_fo hδ (X i - θ) (X i - t)
  have e : ∀ i ∈ (univ : Finset (Fin n)), huberLoss δ (X i - θ) + huberPsi δ (X i - θ) *
      ((X i - t) - (X i - θ)) = huberLoss δ (X i - θ) - (t - θ) * huberPsi δ (X i - θ) := by
    intros; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  exact h

/-- Objective upper model from 1-smoothness. -/
theorem huberObj_smooth_fo (hδ : 0 ≤ δ) (X : Fin n → ℝ) (θ t : ℝ) :
    huberObj δ X t ≤ huberObj δ X θ - (t - θ) * huberScore δ X θ + n * ((1 / 2) * (t - θ) ^ 2) := by
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin n)))
    fun i _ => huberLoss_smooth_fo hδ (X i - θ) (X i - t)
  have e : ∀ i ∈ (univ : Finset (Fin n)), huberLoss δ (X i - θ) + huberPsi δ (X i - θ) *
      ((X i - t) - (X i - θ)) + (1 / 2) * ((X i - t) - (X i - θ)) ^ 2 =
      huberLoss δ (X i - θ) - (t - θ) * huberPsi δ (X i - θ) + (1 / 2) * (t - θ) ^ 2 := by
    intros; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

/-- Derivative of the Huber objective in the location. -/
theorem huberObj_hasDerivAt (hδ : 0 ≤ δ) (X : Fin n → ℝ) (θ : ℝ) :
    HasDerivAt (huberObj δ X) (-huberScore δ X θ) θ := by
  have h : ∀ i ∈ (univ : Finset (Fin n)), HasDerivAt (fun t => huberLoss δ (X i - t))
      (huberPsi δ (X i - θ) * (-1)) θ := fun i _ =>
    (huberLoss_hasDerivAt hδ (X i - θ)).comp θ ((hasDerivAt_id θ).const_sub (X i))
  have hs := HasDerivAt.sum h
  unfold huberObj huberScore
  convert hs using 1
  · funext t
    simp
  · simp [Finset.sum_neg_distrib]

/-- Sufficiency: a zero of the score sum minimizes the Huber objective. -/
theorem isHuberMin_of_score_eq_zero (hδ : 0 ≤ δ) {X : Fin n → ℝ} {θ : ℝ}
    (h : huberScore δ X θ = 0) : IsHuberMin δ X θ := fun t => by
  have := huberObj_convex_fo hδ X θ t
  rw [h, mul_zero, sub_zero] at this
  exact this

/-- Necessity: a minimizer solves the Huber estimating equation. -/
theorem score_eq_zero_of_isHuberMin (hδ : 0 ≤ δ) {X : Fin n → ℝ} {θ : ℝ}
    (h : IsHuberMin δ X θ) : huberScore δ X θ = 0 := by
  have hmin : IsLocalMin (huberObj δ X) θ := Eventually.of_forall h
  have := hmin.hasDerivAt_eq_zero (huberObj_hasDerivAt hδ X θ)
  linarith

/-- Huber M-estimator first-order characterization. -/
theorem isHuberMin_iff (hδ : 0 ≤ δ) {X : Fin n → ℝ} {θ : ℝ} :
    IsHuberMin δ X θ ↔ huberScore δ X θ = 0 :=
  ⟨score_eq_zero_of_isHuberMin hδ, isHuberMin_of_score_eq_zero hδ⟩

theorem huberObj_shift (δ : ℝ) (X : Fin n → ℝ) (c t : ℝ) :
    huberObj δ (fun i => X i + c) t = huberObj δ X (t - c) := by
  unfold huberObj
  congr 1
  funext i
  congr 1
  ring

theorem huberScore_shift (δ : ℝ) (X : Fin n → ℝ) (c t : ℝ) :
    huberScore δ (fun i => X i + c) t = huberScore δ X (t - c) := by
  unfold huberScore
  congr 1
  funext i
  congr 1
  ring

/-- Shift equivariance of Huber minimizers. -/
theorem isHuberMin_shift {X : Fin n → ℝ} {θ : ℝ} (c : ℝ) (h : IsHuberMin δ X θ) :
    IsHuberMin δ (fun i => X i + c) (θ + c) := fun t => by
  rw [huberObj_shift, huberObj_shift, add_sub_cancel_right]
  exact h (t - c)

theorem isHuberMin_shift_iff {X : Fin n → ℝ} {θ : ℝ} (c : ℝ) :
    IsHuberMin δ (fun i => X i + c) (θ + c) ↔ IsHuberMin δ X θ := by
  constructor
  · intro h
    have := isHuberMin_shift (-c) h
    simpa using this
  · exact isHuberMin_shift c

/-- Residuals about the sample mean sum to zero. -/
theorem sum_sub_sampleMean (X : Fin n → ℝ) : ∑ i, (X i - sampleMean X) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sampleMean, mul_div_cancel₀ _ hn', sub_self]

/-- Mean regime: if `δ` dominates every residual about the mean, the mean is a Huber minimizer. -/
theorem isHuberMin_sampleMean (hδ : 0 ≤ δ) (X : Fin n → ℝ)
    (h : ∀ i, |X i - sampleMean X| ≤ δ) : IsHuberMin δ X (sampleMean X) := by
  apply isHuberMin_of_score_eq_zero hδ
  unfold huberScore
  rw [Finset.sum_congr rfl fun i _ => huberPsi_of_abs_le (h i)]
  exact sum_sub_sampleMean X

/-- In the mean regime the Huber objective at the mean is half the residual sum of squares. -/
theorem huberObj_sampleMean (X : Fin n → ℝ) (h : ∀ i, |X i - sampleMean X| ≤ δ) :
    huberObj δ X (sampleMean X) = (1 / 2) * ∑ i, (X i - sampleMean X) ^ 2 := by
  unfold huberObj
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => huberLoss_of_abs_le (h i)

/-- The Huber objective is `nδ`-Lipschitz in the location. -/
theorem huberObj_lipschitz (hδ : 0 ≤ δ) (X : Fin n → ℝ) (s t : ℝ) :
    |huberObj δ X s - huberObj δ X t| ≤ n * δ * |s - t| := by
  unfold huberObj
  rw [← Finset.sum_sub_distrib]
  calc |∑ i, (huberLoss δ (X i - s) - huberLoss δ (X i - t))|
      ≤ ∑ i, |huberLoss δ (X i - s) - huberLoss δ (X i - t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, δ * |s - t| := Finset.sum_le_sum fun i _ => by
        have := huberLoss_lipschitz hδ (X i - s) (X i - t)
        rwa [show X i - s - (X i - t) = -(s - t) by ring, abs_neg] at this
    _ = n * δ * |s - t| := by simp [mul_assoc]

/-! ## 3. Tukey's biweight -/

/-- Tukey biweight (bisquare) loss with tuning constant `c`. -/
def tukeyLoss (c r : ℝ) : ℝ :=
  if |r| ≤ c then (c ^ 2 / 6) * (1 - (1 - (r / c) ^ 2) ^ 3) else c ^ 2 / 6

/-- Tukey's redescending score. -/
def tukeyPsi (c r : ℝ) : ℝ := if |r| ≤ c then r * (1 - (r / c) ^ 2) ^ 2 else 0

variable {c : ℝ}

theorem abs_le_iff_tukey (hc : 0 < c) : |r| ≤ c ↔ 0 ≤ 1 - (r / c) ^ 2 := by
  rw [sub_nonneg, div_pow, div_le_iff₀ (by positivity), one_mul, ← sq_abs r]
  constructor
  · intro h
    nlinarith [abs_nonneg r]
  · intro h
    nlinarith [abs_nonneg r]

theorem tukey_u_le_one (hc : 0 < c) (h : |r| ≤ c) : (r / c) ^ 2 ≤ 1 := by
  have := (abs_le_iff_tukey hc).1 h
  linarith

theorem tukey_u_eq_one (hc : 0 < c) (h : |r| = c) : (r / c) ^ 2 = 1 := by
  rw [div_pow, ← sq_abs, h, div_self (by positivity)]

theorem tukeyLoss_eq_max (hc : 0 < c) (r : ℝ) :
    tukeyLoss c r = (c ^ 2 / 6) * (1 - (max 0 (1 - (r / c) ^ 2)) ^ 3) := by
  unfold tukeyLoss
  split_ifs with h
  · rw [max_eq_right ((abs_le_iff_tukey hc).1 h)]
  · rw [max_eq_left (le_of_lt (not_le.mp (mt (abs_le_iff_tukey hc).2 h)))]
    ring

theorem tukeyPsi_eq_max (hc : 0 < c) (r : ℝ) :
    tukeyPsi c r = r * (max 0 (1 - (r / c) ^ 2)) ^ 2 := by
  unfold tukeyPsi
  split_ifs with h
  · rw [max_eq_right ((abs_le_iff_tukey hc).1 h)]
  · rw [max_eq_left (le_of_lt (not_le.mp (mt (abs_le_iff_tukey hc).2 h)))]
    ring

theorem tukeyLoss_zero (c : ℝ) (hc : 0 ≤ c) : tukeyLoss c 0 = 0 := by
  have h0 : |(0 : ℝ)| ≤ c := by rw [abs_zero]; exact hc
  simp only [tukeyLoss, h0, ↓reduceIte]
  simp

theorem tukeyPsi_zero (c : ℝ) : tukeyPsi c 0 = 0 := by
  unfold tukeyPsi
  split_ifs <;> simp

theorem tukeyLoss_nonneg (hc : 0 < c) (r : ℝ) : 0 ≤ tukeyLoss c r := by
  unfold tukeyLoss
  split_ifs with h
  · have h0 := (abs_le_iff_tukey hc).1 h
    have h1 : (1 - (r / c) ^ 2) ≤ 1 := by nlinarith [sq_nonneg (r / c)]
    have : (1 - (r / c) ^ 2) ^ 3 ≤ 1 := pow_le_one₀ h0 h1
    have : 0 ≤ c ^ 2 / 6 := by positivity
    nlinarith
  · positivity

/-- Exact boundedness: `ρ ≤ c²/6`. -/
theorem tukeyLoss_le (hc : 0 < c) (r : ℝ) : tukeyLoss c r ≤ c ^ 2 / 6 := by
  unfold tukeyLoss
  split_ifs with h
  · have h0 := (abs_le_iff_tukey hc).1 h
    have : 0 ≤ (1 - (r / c) ^ 2) ^ 3 := pow_nonneg h0 3
    have : 0 ≤ c ^ 2 / 6 := by positivity
    nlinarith
  · exact le_rfl

theorem tukeyLoss_neg (c r : ℝ) : tukeyLoss c (-r) = tukeyLoss c r := by
  simp only [tukeyLoss, abs_neg, neg_div, neg_sq]

theorem tukeyPsi_neg (c r : ℝ) : tukeyPsi c (-r) = -tukeyPsi c r := by
  simp only [tukeyPsi, abs_neg, neg_div, neg_sq]
  split_ifs <;> ring

/-- Complete outlier rejection: the score vanishes for `|r| ≥ c`. -/
theorem tukeyPsi_eq_zero_of_le (hc : 0 < c) (h : c ≤ |r|) : tukeyPsi c r = 0 := by
  unfold tukeyPsi
  split_ifs with h'
  · rw [tukey_u_eq_one hc (le_antisymm h' h)]
    ring
  · rfl

/-- Gross outliers contribute the constant `c²/6`. -/
theorem tukeyLoss_eq_of_le (hc : 0 < c) (h : c ≤ |r|) : tukeyLoss c r = c ^ 2 / 6 := by
  unfold tukeyLoss
  split_ifs with h'
  · rw [tukey_u_eq_one hc (le_antisymm h' h)]
    ring
  · rfl

/-- Tukey loss is below the quadratic loss. -/
theorem tukeyLoss_le_half_sq (hc : 0 < c) (r : ℝ) : tukeyLoss c r ≤ (1 / 2) * r ^ 2 := by
  unfold tukeyLoss
  split_ifs with h
  · have h0 := (abs_le_iff_tukey hc).1 h
    have hu : r ^ 2 = c ^ 2 * (r / c) ^ 2 := by field_simp
    set u := (r / c) ^ 2 with huu
    have hu0 : 0 ≤ u := sq_nonneg _
    have hb : 1 - (1 - u) ^ 3 ≤ 3 * u := by nlinarith [sq_nonneg u, mul_nonneg hu0 (sq_nonneg u)]
    have : 0 ≤ c ^ 2 / 6 := by positivity
    rw [hu]
    nlinarith
  · have : c ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs r]
      have : c < |r| := not_le.mp h
      nlinarith
    nlinarith [sq_nonneg c]

/-- Cube of the positive part is `C¹`. -/
theorem posCube_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => (max 0 s) ^ 3) (3 * (max 0 t) ^ 2) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_left ht.le]
    have e : (fun s : ℝ => (max 0 s) ^ 3) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [max_eq_left (le_of_lt hs)]
      ring
    have := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e
    simpa using this
  · have hl : HasDerivWithinAt (fun s : ℝ => (max 0 s) ^ 3) 0 (Set.Iic 0) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr (fun s hs => ?_) (by simp)
      rw [max_eq_left (Set.mem_Iic.mp hs)]
      ring
    have hr : HasDerivWithinAt (fun s : ℝ => (max 0 s) ^ 3) 0 (Set.Ici 0) 0 := by
      have h3 : HasDerivWithinAt (fun x : ℝ => x ^ 3) 0 (Set.Ici 0) 0 := by
        simpa using (hasDerivAt_pow 3 (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)
      refine h3.congr (fun s hs => ?_) (by simp)
      rw [max_eq_right (Set.mem_Ici.mp hs)]
    have := hl.union hr
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa using this
  · rw [max_eq_right ht.le]
    have e : (fun s : ℝ => (max 0 s) ^ 3) =ᶠ[𝓝 t] fun s => s ^ 3 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_right (le_of_lt hs)]
    have h3 := (hasDerivAt_pow 3 t).congr_of_eventuallyEq e
    convert h3 using 1

/-- Exact `C¹` derivative of the Tukey loss: `ρ' = ψ`. -/
theorem tukeyLoss_hasDerivAt (hc : 0 < c) (r : ℝ) : HasDerivAt (tukeyLoss c) (tukeyPsi c r) r := by
  have hq : HasDerivAt (fun x : ℝ => 1 - (x / c) ^ 2) (-(2 * r / c ^ 2)) r := by
    have h1 : HasDerivAt (fun x : ℝ => x / c) (1 / c) r := (hasDerivAt_id' r).div_const c
    have h2 := (h1.mul h1).const_sub 1
    have e : (fun x : ℝ => 1 - (x / c) ^ 2) = fun x => 1 - x / c * (x / c) := by
      funext x
      ring
    rw [e]
    convert h2 using 1
    ring
  have h3 := (((posCube_hasDerivAt (1 - (r / c) ^ 2)).comp r hq).const_sub 1).const_mul (c ^ 2 / 6)
  have hfun : tukeyLoss c = fun x => c ^ 2 / 6 *
      (1 - ((fun s : ℝ => (max 0 s) ^ 3) ∘ (fun x : ℝ => 1 - (x / c) ^ 2)) x) := by
    funext x
    rw [tukeyLoss_eq_max hc]
    rfl
  rw [hfun, tukeyPsi_eq_max hc]
  convert h3 using 1
  field_simp
  try ring

theorem deriv_tukeyLoss (hc : 0 < c) (r : ℝ) : deriv (tukeyLoss c) r = tukeyPsi c r :=
  (tukeyLoss_hasDerivAt hc r).deriv

/-- The degree-five inequality `u (1 - u)⁴ ≤ 256/3125` for `u ≤ 1` (maximum at `u = 1/5`). -/
theorem tukey_poly_bound {u : ℝ} (h1 : u ≤ 1) : u * (1 - u) ^ 4 ≤ 256 / 3125 := by
  have hv : 0 ≤ 1 - u := by linarith
  have hq : 0 ≤ 16 / 125 + 8 / 25 * (1 - u) + 3 / 5 * (1 - u) ^ 2 + (1 - u) ^ 3 := by
    nlinarith [pow_nonneg hv 2, pow_nonneg hv 3]
  have key := mul_nonneg (sq_nonneg (u - 1 / 5)) hq
  nlinarith [key]

/-- Sharp bounded score: `|ψ(r)| ≤ 16 c / (25 √5)`. -/
theorem abs_tukeyPsi_le (hc : 0 < c) (r : ℝ) : |tukeyPsi c r| ≤ 16 / 25 * c / Real.sqrt 5 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [le_div_iff₀ hs0]
  unfold tukeyPsi
  split_ifs with h
  · have hu1 := tukey_u_le_one hc h
    have hp := tukey_poly_bound hu1
    have hr2 : r ^ 2 = c ^ 2 * (r / c) ^ 2 := by field_simp
    rw [abs_mul, abs_pow, sq_abs (1 - (r / c) ^ 2)]
    have hB : 0 ≤ 16 / 25 * c := by linarith
    apply le_of_sq_le_sq_nonneg hB
    have e : (|r| * (1 - (r / c) ^ 2) ^ 2 * Real.sqrt 5) ^ 2 =
        5 * c ^ 2 * ((r / c) ^ 2 * (1 - (r / c) ^ 2) ^ 4) := by
      rw [mul_pow, mul_pow, sq_abs, hs, hr2]
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 5 * c ^ 2)
    nlinarith
  · rw [abs_zero, zero_mul]
    linarith

/-- The score bound is attained at `r = c / √5`. -/
theorem tukeyPsi_at_optimum (hc : 0 < c) :
    tukeyPsi c (c / Real.sqrt 5) = 16 / 25 * c / Real.sqrt 5 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : 1 ≤ Real.sqrt 5 := by nlinarith
  have h : |c / Real.sqrt 5| ≤ c := by
    rw [abs_of_pos (by positivity), div_le_iff₀ hs0]
    nlinarith
  simp only [tukeyPsi, h, ↓reduceIte]
  have e : c / Real.sqrt 5 / c = 1 / Real.sqrt 5 := by field_simp
  rw [e, div_pow, one_pow, hs]
  ring

/-- Tukey loss and score agree with ordinary least squares to first order near zero:
the score is at most the residual in magnitude. -/
theorem abs_tukeyPsi_le_abs (hc : 0 < c) (r : ℝ) : |tukeyPsi c r| ≤ |r| := by
  unfold tukeyPsi
  split_ifs with h
  · have h0 := (abs_le_iff_tukey hc).1 h
    have h1 : 1 - (r / c) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (r / c)]
    rw [abs_mul, abs_pow, sq_abs (1 - (r / c) ^ 2)]
    have : (1 - (r / c) ^ 2) ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    nlinarith [abs_nonneg r]
  · simp

/-! ## 4. Sample medians: L1 optimality -/

/-- `m` is a sample median: at most half the points lie strictly below, and at most half strictly above. -/
def IsMedian {n : ℕ} (X : Fin n → ℝ) (m : ℝ) : Prop :=
  2 * (univ.filter fun i => X i < m).card ≤ n ∧ 2 * (univ.filter fun i => m < X i).card ≤ n

/-- L1 comparison to the right of a point with at most half the sample above it. -/
theorem sum_abs_le_of_ge {X : Fin n → ℝ} {m θ : ℝ}
    (hm : 2 * (univ.filter fun i => m < X i).card ≤ n) (hθ : m ≤ θ) :
    ∑ i, |X i - m| ≤ ∑ i, |X i - θ| := by
  have key : ∀ i ∈ (univ : Finset (Fin n)),
      |X i - m| + ((θ - m) - 2 * (θ - m) * (if m < X i then 1 else 0)) ≤ |X i - θ| := by
    intro i _
    split_ifs with h
    · have h1 := abs_sub_le (X i) θ m
      rw [abs_of_nonneg (sub_nonneg.2 hθ)] at h1
      linarith
    · push Not at h
      rw [abs_of_nonpos (by linarith : X i - m ≤ 0), abs_of_nonpos (by linarith : X i - θ ≤ 0)]
      linarith
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hmR : (2 : ℝ) * ((univ.filter fun i => m < X i).card : ℝ) ≤ n := by exact_mod_cast hm
  nlinarith [mul_nonneg (sub_nonneg.2 hθ) (sub_nonneg.2 hmR)]

/-- L1 comparison to the left of a point with at most half the sample below it. -/
theorem sum_abs_le_of_le {X : Fin n → ℝ} {m θ : ℝ}
    (hm : 2 * (univ.filter fun i => X i < m).card ≤ n) (hθ : θ ≤ m) :
    ∑ i, |X i - m| ≤ ∑ i, |X i - θ| := by
  have key : ∀ i ∈ (univ : Finset (Fin n)),
      |X i - m| + ((m - θ) - 2 * (m - θ) * (if X i < m then 1 else 0)) ≤ |X i - θ| := by
    intro i _
    split_ifs with h
    · have h1 := abs_sub_le (X i) θ m
      rw [abs_of_nonpos (by linarith : θ - m ≤ 0)] at h1
      linarith
    · push Not at h
      rw [abs_of_nonneg (by linarith : 0 ≤ X i - m), abs_of_nonneg (by linarith : 0 ≤ X i - θ)]
      linarith
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hmR : (2 : ℝ) * ((univ.filter fun i => X i < m).card : ℝ) ≤ n := by exact_mod_cast hm
  nlinarith [mul_nonneg (sub_nonneg.2 hθ) (sub_nonneg.2 hmR)]

/-- Exact L1 optimality of any sample median. -/
theorem IsMedian.sum_abs_le {X : Fin n → ℝ} {m : ℝ} (hm : IsMedian X m) (θ : ℝ) :
    ∑ i, |X i - m| ≤ ∑ i, |X i - θ| := by
  rcases le_total m θ with h | h
  · exact sum_abs_le_of_ge hm.2 h
  · exact sum_abs_le_of_le hm.1 h

/-- Converse: an L1 minimizer is a sample median. -/
theorem isMedian_of_sum_abs_min {X : Fin n → ℝ} {m : ℝ}
    (h : ∀ θ, ∑ i, |X i - m| ≤ ∑ i, |X i - θ|) : IsMedian X m := by
  constructor
  · by_contra hc
    push Not at hc
    have hne : (univ.filter fun i => X i < m).Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨j, hjS, hj⟩ := Finset.exists_max_image _ X hne
    have hjm : X j < m := (Finset.mem_filter.1 hjS).2
    have key : ∀ i ∈ (univ : Finset (Fin n)), |X i - X j| ≤
        |X i - m| + (m - X j) - 2 * (m - X j) * (if X i < m then 1 else 0) := by
      intro i _
      split_ifs with hi
      · have : X i ≤ X j := hj i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        rw [abs_of_nonpos (by linarith : X i - X j ≤ 0), abs_of_neg (by linarith : X i - m < 0)]
        linarith
      · have h1 := abs_sub_le (X i) m (X j)
        rw [abs_of_pos (by linarith : (0 : ℝ) < m - X j)] at h1
        linarith
    have hs := Finset.sum_le_sum key
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hcR : (n : ℝ) < 2 * ((univ.filter fun i => X i < m).card : ℝ) := by exact_mod_cast hc
    have := h (X j)
    nlinarith [mul_lt_mul_of_pos_left hcR (by linarith : (0 : ℝ) < m - X j)]
  · by_contra hc
    push Not at hc
    have hne : (univ.filter fun i => m < X i).Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨j, hjS, hj⟩ := Finset.exists_min_image _ X hne
    have hjm : m < X j := (Finset.mem_filter.1 hjS).2
    have key : ∀ i ∈ (univ : Finset (Fin n)), |X i - X j| ≤
        |X i - m| + (X j - m) - 2 * (X j - m) * (if m < X i then 1 else 0) := by
      intro i _
      split_ifs with hi
      · have : X j ≤ X i := hj i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        rw [abs_of_nonneg (by linarith : 0 ≤ X i - X j), abs_of_pos (by linarith : 0 < X i - m)]
        linarith
      · have h1 := abs_sub_le (X i) m (X j)
        rw [abs_of_neg (by linarith : m - X j < 0)] at h1
        linarith
    have hs := Finset.sum_le_sum key
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hcR : (n : ℝ) < 2 * ((univ.filter fun i => m < X i).card : ℝ) := by exact_mod_cast hc
    have := h (X j)
    nlinarith [mul_lt_mul_of_pos_left hcR (by linarith : (0 : ℝ) < X j - m)]

/-- Medians are exactly the L1 minimizers. -/
theorem isMedian_iff_sum_abs_min {X : Fin n → ℝ} {m : ℝ} :
    IsMedian X m ↔ ∀ θ, ∑ i, |X i - m| ≤ ∑ i, |X i - θ| :=
  ⟨fun h => h.sum_abs_le, isMedian_of_sum_abs_min⟩

/-- Any two medians have the same L1 risk. -/
theorem IsMedian.sum_abs_eq {X : Fin n → ℝ} {m m₂ : ℝ} (h : IsMedian X m) (h₂ : IsMedian X m₂) :
    ∑ i, |X i - m| = ∑ i, |X i - m₂| :=
  le_antisymm (h.sum_abs_le m₂) (h₂.sum_abs_le m)

theorem isMedian_add_const {X : Fin n → ℝ} {m : ℝ} (c : ℝ) :
    IsMedian (fun i => X i + c) (m + c) ↔ IsMedian X m := by
  simp only [IsMedian, add_lt_add_iff_right]

theorem isMedian_mul_pos {X : Fin n → ℝ} {m a : ℝ} (ha : 0 < a) :
    IsMedian (fun i => a * X i) (a * m) ↔ IsMedian X m := by
  have e : ∀ u v : ℝ, a * u < a * v ↔ u < v := fun u v =>
    ⟨fun h => by by_contra h'; push Not at h'; nlinarith, fun h => by nlinarith⟩
  simp only [IsMedian, e]

theorem isMedian_neg {X : Fin n → ℝ} {m : ℝ} : IsMedian (fun i => -X i) (-m) ↔ IsMedian X m := by
  simp only [IsMedian, neg_lt_neg_iff]
  exact And.comm

/-- Affine equivariance of the median. -/
theorem isMedian_affine {X : Fin n → ℝ} {m a b : ℝ} (ha : 0 < a) :
    IsMedian (fun i => a * X i + b) (a * m + b) ↔ IsMedian X m := by
  rw [isMedian_add_const (X := fun i => a * X i) b, isMedian_mul_pos ha]

theorem isMedian_const (n : ℕ) (a : ℝ) : IsMedian (fun _ : Fin n => a) a := by
  simp [IsMedian]

/-! ## 5. Finite-sample breakdown points -/

/-- Median breakdown: if a strict majority `G` of the sample lies in `[a, b]`, every median lies
in `[a, b]`, whatever the remaining points are. -/
theorem IsMedian.mem_of_majority {X : Fin n → ℝ} {m a b : ℝ} (G : Finset (Fin n))
    (hG : n < 2 * G.card) (hab : ∀ i ∈ G, a ≤ X i ∧ X i ≤ b) (hm : IsMedian X m) :
    a ≤ m ∧ m ≤ b := by
  constructor
  · by_contra h
    push Not at h
    have hsub : G ⊆ univ.filter fun i => m < X i := fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith [(hab i hi).1]⟩
    have h1 := Finset.card_le_card hsub
    have h2 := hm.2
    omega
  · by_contra h
    push Not at h
    have hsub : G ⊆ univ.filter fun i => X i < m := fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith [(hab i hi).2]⟩
    have h1 := Finset.card_le_card hsub
    have h2 := hm.1
    omega

/-- Median breakdown under corruption: `X'` agrees with a clean `X` on a strict majority `G`. -/
theorem median_breakdown {X X' : Fin n → ℝ} {m a b : ℝ} (G : Finset (Fin n))
    (hG : n < 2 * G.card) (hagree : ∀ i ∈ G, X' i = X i) (hab : ∀ i ∈ G, a ≤ X i ∧ X i ≤ b)
    (hm : IsMedian X' m) : a ≤ m ∧ m ≤ b :=
  hm.mem_of_majority G hG (fun i hi => by rw [hagree i hi]; exact hab i hi)

/-- Every median of a nonempty sample lies in its range. -/
theorem IsMedian.mem_range {X : Fin n → ℝ} {m a b : ℝ} (hn : 0 < n)
    (hab : ∀ i, a ≤ X i ∧ X i ≤ b) (hm : IsMedian X m) : a ≤ m ∧ m ≤ b :=
  hm.mem_of_majority univ (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    (fun i _ => hab i)

/-- Some sample point lies at or below any median of a nonempty sample. -/
theorem IsMedian.exists_le {X : Fin n → ℝ} {m : ℝ} (hn : 0 < n) (hm : IsMedian X m) :
    ∃ i, X i ≤ m := by
  by_contra h
  push Not at h
  have : (univ.filter fun i => m < X i) = univ := Finset.filter_true_of_mem fun i _ => h i
  have h2 := hm.2
  rw [this, Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- Some sample point lies at or above any median of a nonempty sample. -/
theorem IsMedian.exists_ge {X : Fin n → ℝ} {m : ℝ} (hn : 0 < n) (hm : IsMedian X m) :
    ∃ i, m ≤ X i := by
  by_contra h
  push Not at h
  have : (univ.filter fun i => X i < m) = univ := Finset.filter_true_of_mem fun i _ => h i
  have h2 := hm.1
  rw [this, Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- The sample mean after adding `t` to a single coordinate. -/
theorem sampleMean_bump (X : Fin n → ℝ) (i0 : Fin n) (t : ℝ) :
    sampleMean (fun i => X i + if i = i0 then t else 0) = sampleMean X + t / n := by
  unfold sampleMean
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ i0]
  simp only [Finset.mem_univ, ↓reduceIte, add_div]

/-- Mean breakdown point `1/n`: a single corrupted coordinate drives the mean anywhere. -/
theorem mean_breakdown (hn : 0 < n) (X : Fin n → ℝ) (i0 : Fin n) (M : ℝ) :
    ∃ X' : Fin n → ℝ, (∀ i, i ≠ i0 → X' i = X i) ∧ M ≤ |sampleMean X'| := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨fun i => X i + if i = i0 then (n : ℝ) * (|M| + |sampleMean X|) else 0,
    fun i hi => by simp [hi], ?_⟩
  rw [sampleMean_bump, mul_div_cancel_left₀ _ hn']
  have h1 := neg_abs_le (sampleMean X)
  have h2 := le_abs_self M
  rw [abs_of_nonneg (by linarith [abs_nonneg M])]
  linarith

/-- Unbounded influence of one coordinate on the mean. -/
theorem sampleMean_unbounded (hn : 0 < n) (X : Fin n → ℝ) (i0 : Fin n) (M : ℝ) :
    ∃ t : ℝ, M < sampleMean (fun i => X i + if i = i0 then t else 0) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨n * (|M| + |sampleMean X| + 1), ?_⟩
  rw [sampleMean_bump, mul_div_cancel_left₀ _ hn0.ne']
  linarith [neg_abs_le (sampleMean X), le_abs_self M]

/-! ## 6. Trimmed means -/

/-- Indices kept by the `k`-trimmed mean. -/
def trimMiddle (n k : ℕ) : Finset (Fin n) := univ.filter fun i => k ≤ i.val ∧ i.val < n - k

/-- The `k`-trimmed mean of a sorted sample. -/
def trimmedMean (k : ℕ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (∑ i ∈ trimMiddle n k, X i) / ((n : ℝ) - 2 * k)

theorem mem_trimMiddle {k : ℕ} {i : Fin n} : i ∈ trimMiddle n k ↔ k ≤ i.val ∧ i.val < n - k := by
  simp [trimMiddle]

theorem trimMiddle_card {k : ℕ} (h : 2 * k ≤ n) : (trimMiddle n k).card = n - 2 * k := by
  rw [← Finset.card_map Fin.valEmbedding]
  have e : (trimMiddle n k).map Fin.valEmbedding = Finset.Ico k (n - k) := by
    ext j
    simp only [Finset.mem_map, mem_trimMiddle, Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hj
      exact ⟨⟨j, by omega⟩, hj, rfl⟩
  rw [e, Nat.card_Ico]
  omega

theorem trimMiddle_zero (n : ℕ) : trimMiddle n 0 = univ := by
  ext i
  simp [mem_trimMiddle, i.isLt]

/-- With no trimming, the trimmed mean is the sample mean. -/
theorem trimmedMean_zero (X : Fin n → ℝ) : trimmedMean 0 X = sampleMean X := by
  simp [trimmedMean, trimMiddle_zero, sampleMean]

/-- Sorted samples: at most `k` points below `a` forces every index `≥ k` to be `≥ a`. -/
theorem sorted_ge_of_few_below {X : Fin n → ℝ} (hX : Monotone X) {k : ℕ} {a : ℝ}
    (ha : (univ.filter fun i => X i < a).card ≤ k) {i : Fin n} (hi : k ≤ i.val) : a ≤ X i := by
  by_contra h
  push Not at h
  have hsub : Finset.Iic i ⊆ univ.filter fun j => X j < a := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_lt (hX (Finset.mem_Iic.1 hj)) h⟩
  have h1 := Finset.card_le_card hsub
  rw [Fin.card_Iic] at h1
  omega

/-- Sorted samples: at most `k` points above `b` forces every index `< n - k` to be `≤ b`. -/
theorem sorted_le_of_few_above {X : Fin n → ℝ} (hX : Monotone X) {k : ℕ} {b : ℝ}
    (hb : (univ.filter fun i => b < X i).card ≤ k) {i : Fin n} (hi : i.val < n - k) :
    X i ≤ b := by
  by_contra h
  push Not at h
  have hsub : Finset.Ici i ⊆ univ.filter fun j => b < X j := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_lt_of_le h (hX (Finset.mem_Ici.1 hj))⟩
  have h1 := Finset.card_le_card hsub
  rw [Fin.card_Ici] at h1
  omega

/-- Every kept entry of a sorted sample with at most `k` low and `k` high outliers lies in `[a, b]`. -/
theorem trimMiddle_mem {X : Fin n → ℝ} (hX : Monotone X) {k : ℕ} {a b : ℝ}
    (ha : (univ.filter fun i => X i < a).card ≤ k) (hb : (univ.filter fun i => b < X i).card ≤ k)
    {i : Fin n} (hi : i ∈ trimMiddle n k) : a ≤ X i ∧ X i ≤ b := by
  rw [mem_trimMiddle] at hi
  exact ⟨sorted_ge_of_few_below hX ha hi.1, sorted_le_of_few_above hX hb hi.2⟩

/-- Trimmed-mean breakdown `(k + 1)/n`: `k` arbitrary outliers on each side cannot move it out
of `[a, b]`. -/
theorem trimmedMean_mem {X : Fin n → ℝ} (hX : Monotone X) {k : ℕ} (hk : 2 * k < n) {a b : ℝ}
    (ha : (univ.filter fun i => X i < a).card ≤ k) (hb : (univ.filter fun i => b < X i).card ≤ k) :
    a ≤ trimmedMean k X ∧ trimmedMean k X ≤ b := by
  have hmid : ∀ i ∈ trimMiddle n k, a ≤ X i ∧ X i ≤ b := fun i hi => trimMiddle_mem hX ha hb hi
  have hpos : (0 : ℝ) < (n : ℝ) - 2 * k := by
    have : ((2 * k : ℕ) : ℝ) < n := by exact_mod_cast hk
    push_cast at this
    linarith
  have hcR : ((trimMiddle n k).card : ℝ) = (n : ℝ) - 2 * k := by
    rw [trimMiddle_card hk.le, Nat.cast_sub hk.le]
    push_cast
    ring
  have hlow := Finset.card_nsmul_le_sum (trimMiddle n k) X a (fun i hi => (hmid i hi).1)
  have hupp := Finset.sum_le_card_nsmul (trimMiddle n k) X b (fun i hi => (hmid i hi).2)
  rw [nsmul_eq_mul, hcR] at hlow hupp
  unfold trimmedMean
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

/-- A sorted sample inside `[a, b]` has every trimmed mean inside `[a, b]`. -/
theorem trimmedMean_mem_of_range {X : Fin n → ℝ} (hX : Monotone X) {k : ℕ} (hk : 2 * k < n)
    {a b : ℝ} (hab : ∀ i, a ≤ X i ∧ X i ≤ b) : a ≤ trimmedMean k X ∧ trimmedMean k X ≤ b := by
  apply trimmedMean_mem hX hk
  · rw [Finset.filter_false_of_mem fun i _ => not_lt.mpr (hab i).1]
    simp
  · rw [Finset.filter_false_of_mem fun i _ => not_lt.mpr (hab i).2]
    simp

/-! ## 7. Influence functions and gross-error sensitivity -/

/-- Influence function of the mean at a distribution with mean `μ`. -/
def meanIF (μ x : ℝ) : ℝ := x - μ

/-- Influence function of the Huber M-estimator (`A = E ψ'` > 0). -/
def huberIF (δ A θ x : ℝ) : ℝ := huberPsi δ (x - θ) / A

/-- Influence function of the Tukey M-estimator. -/
def tukeyIF (c A θ x : ℝ) : ℝ := tukeyPsi c (x - θ) / A

/-- Influence function of the median at a density with value `f0` at the median `m`. -/
def medianIF (f0 m x : ℝ) : ℝ := (if m < x then 1 else if x < m then -1 else 0) / (2 * f0)

/-- The mean has unbounded influence (infinite gross-error sensitivity). -/
theorem meanIF_unbounded (μ M : ℝ) : ∃ x, M < |meanIF μ x| := by
  refine ⟨μ + |M| + 1, ?_⟩
  rw [meanIF, show μ + |M| + 1 - μ = |M| + 1 by ring, abs_of_pos (by positivity)]
  linarith [le_abs_self M]

theorem meanIF_add (μ x t : ℝ) : meanIF μ (x + t) = meanIF μ x + t := by
  unfold meanIF
  ring

/-- Huber gross-error sensitivity is at most `δ/A`. -/
theorem abs_huberIF_le (hδ : 0 ≤ δ) {A : ℝ} (hA : 0 < A) (θ x : ℝ) :
    |huberIF δ A θ x| ≤ δ / A := by
  rw [huberIF, abs_div, abs_of_pos hA]
  exact div_le_div_of_pos hA (abs_huberPsi_le hδ _)

/-- ... and it is attained, so the Huber gross-error sensitivity is exactly `δ/A`. -/
theorem huberIF_at_tail (hδ : 0 ≤ δ) (A θ : ℝ) : huberIF δ A θ (θ + δ) = δ / A := by
  rw [huberIF, add_sub_cancel_left, huberPsi_of_ge hδ le_rfl]

/-- Near the centre the Huber influence function is the mean influence function rescaled. -/
theorem huberIF_eq_meanIF (A θ x : ℝ) (h : |x - θ| ≤ δ) : huberIF δ A θ x = meanIF θ x / A := by
  rw [huberIF, huberPsi_of_abs_le h, meanIF]

/-- Tukey's influence function redescends to zero beyond `c`. -/
theorem tukeyIF_eq_zero (hc : 0 < c) (A θ x : ℝ) (h : c ≤ |x - θ|) : tukeyIF c A θ x = 0 := by
  rw [tukeyIF, tukeyPsi_eq_zero_of_le hc h, zero_div]

/-- Tukey gross-error sensitivity `16 c / (25 √5 A)`. -/
theorem abs_tukeyIF_le (hc : 0 < c) {A : ℝ} (hA : 0 < A) (θ x : ℝ) :
    |tukeyIF c A θ x| ≤ (16 / 25 * c / Real.sqrt 5) / A := by
  rw [tukeyIF, abs_div, abs_of_pos hA]
  exact div_le_div_of_pos hA (abs_tukeyPsi_le hc _)

/-- Median gross-error sensitivity `1/(2 f0)`. -/
theorem abs_medianIF_le {f0 : ℝ} (hf : 0 < f0) (m x : ℝ) : |medianIF f0 m x| ≤ 1 / (2 * f0) := by
  have h2 : 0 < 2 * f0 := by linarith
  rw [medianIF, abs_div, abs_of_pos h2]
  apply div_le_div_of_pos h2
  split_ifs <;> simp

theorem medianIF_of_gt {f0 m x : ℝ} (h : m < x) : medianIF f0 m x = 1 / (2 * f0) := by
  simp only [medianIF, h, ↓reduceIte]

theorem medianIF_of_lt {f0 m x : ℝ} (h : x < m) : medianIF f0 m x = -1 / (2 * f0) := by
  simp only [medianIF, not_lt.mpr h.le, h, ↓reduceIte]

/-- The median influence function is odd about the median. -/
theorem medianIF_reflect (f0 m t : ℝ) : medianIF f0 m (m + t) = -medianIF f0 m (m - t) := by
  unfold medianIF
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h1 : ¬m < m + t := by linarith
    have h2 : m + t < m := by linarith
    have h3 : m < m - t := by linarith
    simp only [h1, h2, h3, ↓reduceIte]
    ring
  · simp
  · have h1 : m < m + t := by linarith
    have h2 : ¬m < m - t := by linarith
    have h3 : m - t < m := by linarith
    simp only [h1, h2, h3, ↓reduceIte]
    ring

/-! ## 8. Asymptotic relative efficiency of the median -/

/-- Asymptotic variance `1/(4 f(m)²)` of the sample median. -/
def medianAsympVar (f0 : ℝ) : ℝ := 1 / (4 * f0 ^ 2)

/-- Density of `N(0, σ²)` at `0`. -/
def gaussianDensityZero (σ : ℝ) : ℝ := 1 / (σ * Real.sqrt (2 * Real.pi))

/-- Density of `Laplace(0, b)` at `0`. -/
def laplaceDensityZero (b : ℝ) : ℝ := 1 / (2 * b)

/-- Variance of `Laplace(0, b)`. -/
def laplaceVar (b : ℝ) : ℝ := 2 * b ^ 2

/-- ARE of the median relative to the mean: mean variance over median asymptotic variance. -/
def areMedianVsMean (var f0 : ℝ) : ℝ := var / medianAsympVar f0

/-- Gaussian ARE of the median vs the mean. -/
def areMedianGaussian : ℝ := 2 / Real.pi

/-- Laplace ARE of the median vs the mean. -/
def areMedianLaplace : ℝ := 2

theorem medianAsympVar_gaussian {σ : ℝ} (hσ : 0 < σ) :
    medianAsympVar (gaussianDensityZero σ) = Real.pi * σ ^ 2 / 2 := by
  have hs : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hs0 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  unfold medianAsympVar gaussianDensityZero
  rw [div_pow, one_pow, mul_pow, hs]
  field_simp
  ring

theorem medianAsympVar_laplace {b : ℝ} (hb : 0 < b) : medianAsympVar (laplaceDensityZero b) = b ^ 2 := by
  unfold medianAsympVar laplaceDensityZero
  field_simp
  ring

/-- Gaussian ARE: `σ² / (π σ²/2) = 2/π`. -/
theorem areMedianVsMean_gaussian {σ : ℝ} (hσ : 0 < σ) :
    areMedianVsMean (σ ^ 2) (gaussianDensityZero σ) = areMedianGaussian := by
  rw [areMedianVsMean, medianAsympVar_gaussian hσ, areMedianGaussian]
  have := Real.pi_pos
  field_simp

/-- Laplace ARE: `2b² / b² = 2`. -/
theorem areMedianVsMean_laplace {b : ℝ} (hb : 0 < b) :
    areMedianVsMean (laplaceVar b) (laplaceDensityZero b) = areMedianLaplace := by
  rw [areMedianVsMean, medianAsympVar_laplace hb, laplaceVar, areMedianLaplace]
  field_simp

theorem areMedianGaussian_gt : 3 / 5 < areMedianGaussian := by
  have := Real.pi_lt_d2
  rw [areMedianGaussian, lt_div_iff₀ Real.pi_pos]
  norm_num at this
  linarith

theorem areMedianGaussian_lt : areMedianGaussian < 2 / 3 := by
  have := Real.pi_gt_three
  rw [areMedianGaussian, div_lt_iff₀ Real.pi_pos]
  linarith

theorem half_lt_areMedianGaussian : 1 / 2 < areMedianGaussian := by
  linarith [areMedianGaussian_gt]

theorem areMedianGaussian_lt_one : areMedianGaussian < 1 := by
  linarith [areMedianGaussian_lt]

theorem one_lt_areMedianLaplace : 1 < areMedianLaplace := by
  norm_num [areMedianLaplace]

/-- The median loses efficiency under Gaussian data but gains it under Laplace data. -/
theorem are_gaussian_lt_laplace : areMedianGaussian < 1 ∧ 1 < areMedianLaplace :=
  ⟨areMedianGaussian_lt_one, one_lt_areMedianLaplace⟩

/-- Efficiency loss of the median at the Gaussian: between a third and two fifths. -/
theorem median_gaussian_efficiency_loss : 1 / 3 < 1 - areMedianGaussian ∧ 1 - areMedianGaussian < 2 / 5 := by
  constructor <;> linarith [areMedianGaussian_gt, areMedianGaussian_lt]

/-! ## 9. Breakdown-efficiency trade-off -/

/-- Finite-sample breakdown point of the mean. -/
def meanBreakdown (n : ℕ) : ℝ := 1 / n

/-- Finite-sample breakdown point of the median, `⌈n/2⌉/n`. -/
def medianBreakdown (n : ℕ) : ℝ := (((n + 1) / 2 : ℕ) : ℝ) / n

/-- Finite-sample breakdown point of the `k`-trimmed mean. -/
def trimmedBreakdown (n k : ℕ) : ℝ := ((k : ℝ) + 1) / n

theorem trimmedBreakdown_zero (n : ℕ) : trimmedBreakdown n 0 = meanBreakdown n := by
  simp [trimmedBreakdown, meanBreakdown]

theorem meanBreakdown_le_trimmed (n k : ℕ) : meanBreakdown n ≤ trimmedBreakdown n k := by
  unfold meanBreakdown trimmedBreakdown
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    apply div_le_div_of_pos this
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

theorem trimmed_le_medianBreakdown {n k : ℕ} (hk : 2 * k < n) :
    trimmedBreakdown n k ≤ medianBreakdown n := by
  unfold trimmedBreakdown medianBreakdown
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply div_le_div_of_pos hn
  have : k + 1 ≤ (n + 1) / 2 := by omega
  have : ((k + 1 : ℕ) : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this
  linarith

/-- For `n ≥ 3` the median strictly beats the mean in breakdown. -/
theorem meanBreakdown_lt_median {n : ℕ} (hn : 3 ≤ n) : meanBreakdown n < medianBreakdown n := by
  unfold meanBreakdown medianBreakdown
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_lt_div_iff_of_pos_right hn0]
  have : 2 ≤ (n + 1) / 2 := by omega
  have : ((2 : ℕ) : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this
  linarith

/-- The median breakdown point is at least one half. -/
theorem half_le_medianBreakdown {n : ℕ} (hn : 0 < n) : 1 / 2 ≤ medianBreakdown n := by
  unfold medianBreakdown
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn0]
  have : n ≤ 2 * ((n + 1) / 2) := by omega
  have : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
  linarith

/-- Trade-off: for `n ≥ 3` the median has higher breakdown than the mean, yet lower Gaussian
efficiency. -/
theorem breakdown_efficiency_tradeoff {n : ℕ} (hn : 3 ≤ n) :
    meanBreakdown n < medianBreakdown n ∧ areMedianGaussian < 1 :=
  ⟨meanBreakdown_lt_median hn, areMedianGaussian_lt_one⟩

/-! ## 10. Median of means -/

/-- Block-majority robustness: if a strict majority `G` of block means is `ε`-close to `μ`, every
median of the block means is `ε`-close to `μ`. -/
theorem mom_median_close {K : ℕ} {μHat : Fin K → ℝ} {μ ε m : ℝ} (G : Finset (Fin K))
    (hG : K < 2 * G.card) (hgood : ∀ k ∈ G, |μHat k - μ| ≤ ε) (hm : IsMedian μHat m) :
    |m - μ| ≤ ε := by
  have h := hm.mem_of_majority G hG (a := μ - ε) (b := μ + ε) fun k hk => by
    have := abs_le.1 (hgood k hk)
    constructor <;> linarith
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- Filter form of the block-majority theorem. -/
theorem mom_median_close_filter {K : ℕ} {μHat : Fin K → ℝ} {μ ε m : ℝ}
    (hG : K < 2 * (univ.filter fun k => |μHat k - μ| ≤ ε).card) (hm : IsMedian μHat m) :
    |m - μ| ≤ ε :=
  mom_median_close _ hG (fun _ hk => (Finset.mem_filter.1 hk).2) hm

/-- If the median of means fails, at least half the blocks fail. -/
theorem mom_failure_needs_half {K : ℕ} {μHat : Fin K → ℝ} {μ ε m : ℝ} (hm : IsMedian μHat m)
    (hfail : ε < |m - μ|) : K ≤ 2 * (univ.filter fun k => ε < |μHat k - μ|).card := by
  by_contra h
  push Not at h
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin K)))
    (fun k => ε < |μHat k - μ|)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have hG : K < 2 * (univ.filter fun k => ¬ε < |μHat k - μ|).card := by omega
  have := mom_median_close _ hG (fun k hk => not_lt.mp (Finset.mem_filter.1 hk).2) hm
  linarith

/-- Chebyshev block calibration: at `ε = 2σ/√B` each block mean fails with probability at most
`σ²/(B ε²) = 1/4`. -/
theorem mom_chebyshev_quarter {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) :
    σ ^ 2 / (B * (2 * σ / Real.sqrt B) ^ 2) = 1 / 4 := by
  have hs : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
  have hs0 : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  rw [div_pow, hs]
  field_simp
  ring

/-- Probability that at least half of `K` independent `p`-coins come up failures. -/
def momFailBound (K : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ (range (K + 1)).filter (fun j => K ≤ 2 * j), (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j)

/-- One term of the Chernoff argument: for `2j ≥ K` and `p ≤ q`,
`p^j q^(K-j) ≤ (√p √q)^K`. -/
theorem chernoff_term {p q s r : ℝ} {K j : ℕ} (hs0 : 0 ≤ s) (hsr : s ≤ r) (hs : s ^ 2 = p)
    (hr : r ^ 2 = q) (hj : K ≤ 2 * j) (hjK : j ≤ K) : p ^ j * q ^ (K - j) ≤ (s * r) ^ K := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  have he : 2 * (K - j) + d = K := by omega
  have h2 : r ^ K = r ^ (2 * (K - j)) * r ^ d := by rw [← pow_add, he]
  rw [← hs, ← hr, ← pow_mul, ← pow_mul, mul_pow, hd, pow_add, h2]
  have h3 := pow_le_pow_left₀ hs0 hsr d
  have h4 : 0 ≤ s ^ K * r ^ (2 * (K - j)) := by
    have : 0 ≤ r := le_trans hs0 hsr
    positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

/-- Binomial Chernoff bound `P(Bin(K, p) ≥ K/2) ≤ (2√(p(1-p)))^K` for `p ≤ 1/2`. -/
theorem momFailBound_le_chernoff {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (K : ℕ) :
    momFailBound K p ≤ (2 * Real.sqrt (p * (1 - p))) ^ K := by
  have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hsr : Real.sqrt p ≤ Real.sqrt (1 - p) := Real.sqrt_le_sqrt (by linarith)
  have hs := Real.sq_sqrt hp0
  have hr := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - p)
  rw [Real.sqrt_mul hp0, mul_pow]
  calc momFailBound K p ≤ ∑ j ∈ (range (K + 1)).filter (fun j => K ≤ 2 * j),
        (K.choose j : ℝ) * (Real.sqrt p * Real.sqrt (1 - p)) ^ K := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (chernoff_term hs0 hsr hs hr hj.2 (by omega))
          (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ range (K + 1), (K.choose j : ℝ) * (Real.sqrt p * Real.sqrt (1 - p)) ^ K := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intros
        positivity
    _ = 2 ^ K * (Real.sqrt p * Real.sqrt (1 - p)) ^ K := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose K

/-- At failure probability `p ≤ 1/4` the Chernoff base is at most `√3/2`. -/
theorem chernoff_base_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 4) :
    2 * Real.sqrt (p * (1 - p)) ≤ Real.sqrt 3 / 2 := by
  apply le_of_sq_le_sq_nonneg (by positivity)
  rw [mul_pow, div_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by norm_num)]
  nlinarith

/-- `√3/2 ≤ e^{-1/8}`, from `e^{-1/4} ≥ 1 - 1/4`. -/
theorem sqrt3_half_le_exp : Real.sqrt 3 / 2 ≤ Real.exp (-(1 / 8)) := by
  apply le_of_sq_le_sq_nonneg (Real.exp_pos _).le
  rw [div_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
  have := Real.add_one_le_exp (((2 : ℕ) : ℝ) * (-(1 / 8)))
  norm_num at this ⊢
  linarith

theorem sqrt3_half_pow_le_exp (K : ℕ) : (Real.sqrt 3 / 2) ^ K ≤ Real.exp (-(K : ℝ) / 8) := by
  calc (Real.sqrt 3 / 2) ^ K ≤ (Real.exp (-(1 / 8))) ^ K :=
        pow_le_pow_left₀ (by positivity) sqrt3_half_le_exp K
    _ = Real.exp (-(K : ℝ) / 8) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

/-- Median-of-means sub-Gaussian tail: `P(at least half the blocks fail) ≤ e^{-K/8}` when each block
fails with probability `p ≤ 1/4`. -/
theorem momFailBound_le_exp {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 4) (K : ℕ) :
    momFailBound K p ≤ Real.exp (-(K : ℝ) / 8) :=
  calc momFailBound K p ≤ (2 * Real.sqrt (p * (1 - p))) ^ K :=
        momFailBound_le_chernoff hp0 (by linarith) K
    _ ≤ (Real.sqrt 3 / 2) ^ K := pow_le_pow_left₀ (by positivity) (chernoff_base_le hp0 hp) K
    _ ≤ Real.exp (-(K : ℝ) / 8) := sqrt3_half_pow_le_exp K

theorem momFailBound_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) : 0 ≤ momFailBound K p := by
  unfold momFailBound
  apply Finset.sum_nonneg
  intro j _
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- Confidence form: `K ≥ 8 log(1/α)` blocks give failure probability at most `α`. -/
theorem momFailBound_le_alpha {p α : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 4) (hα : 0 < α) (K : ℕ)
    (hK : 8 * Real.log (1 / α) ≤ K) : momFailBound K p ≤ α := by
  refine (momFailBound_le_exp hp0 hp K).trans ?_
  have : -(K : ℝ) / 8 ≤ Real.log α := by
    rw [one_div, Real.log_inv] at hK
    linarith
  calc Real.exp (-(K : ℝ) / 8) ≤ Real.exp (Real.log α) := Real.exp_le_exp.mpr this
    _ = α := Real.exp_log hα

/-! ## 11. Concrete verified examples -/

theorem ex_huberLoss_half : huberLoss 1 (1 / 2) = 1 / 8 := by
  rw [huberLoss_of_abs_le (by rw [abs_le]; norm_num)]
  norm_num

theorem ex_huberLoss_three : huberLoss 1 3 = 5 / 2 := by
  rw [huberLoss_of_ge (by norm_num) (by norm_num)]
  norm_num

theorem ex_huberPsi_three : huberPsi 1 3 = 1 := huberPsi_of_ge (by norm_num) (by norm_num)

theorem ex_huberPsi_neg_three : huberPsi 1 (-3) = -1 := huberPsi_of_le_neg (by norm_num) (by norm_num)

/-- The Huber score of `![0, 1, 100]` at `δ = 1` vanishes at `θ = 1`. -/
theorem ex_huberScore_zero : huberScore 1 ![(0 : ℝ), 1, 100] 1 = 0 := by
  simp only [huberScore, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [huberPsi_of_le_neg (by norm_num) (by norm_num), huberPsi_of_abs_le (by norm_num),
    huberPsi_of_ge (by norm_num) (by norm_num)]
  norm_num

/-- The Huber M-estimate of `![0, 1, 100]` at `δ = 1` is the median-like `θ = 1`, far from the mean. -/
theorem ex_huber_min : IsHuberMin 1 ![(0 : ℝ), 1, 100] 1 :=
  isHuberMin_of_score_eq_zero (by norm_num) ex_huberScore_zero

theorem ex_huber_mean : sampleMean ![(0 : ℝ), 1, 100] = 101 / 3 := by
  simp only [sampleMean, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

theorem ex_tukeyLoss_zero : tukeyLoss 1 0 = 0 := tukeyLoss_zero 1 (by norm_num)

theorem ex_tukeyLoss_two : tukeyLoss 1 2 = 1 / 6 := by
  rw [tukeyLoss_eq_of_le (by norm_num) (by norm_num)]
  norm_num

theorem ex_tukeyPsi_two : tukeyPsi 1 2 = 0 := tukeyPsi_eq_zero_of_le (by norm_num) (by norm_num)

theorem ex_tukeyPsi_half : tukeyPsi 1 (1 / 2) = 9 / 32 := by
  simp only [tukeyPsi, show |(1 / 2 : ℝ)| ≤ 1 by rw [abs_le]; norm_num, ↓reduceIte]
  norm_num

/-- Clean 5-point sample. -/
def exClean : Fin 5 → ℝ := ![1, 2, 3, 4, 5]

/-- The same sample with its largest point grossly corrupted. -/
def exCorrupt : Fin 5 → ℝ := ![1, 2, 3, 4, 1000000]

theorem ex_mean_clean : sampleMean exClean = 3 := by
  simp only [sampleMean, exClean, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num

theorem ex_mean_corrupt : sampleMean exCorrupt = 200002 := by
  simp only [sampleMean, exCorrupt, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num

theorem ex_median_corrupt : IsMedian exCorrupt 3 := by
  have h1 : (univ.filter fun i => exCorrupt i < 3) = {0, 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i <;> simp [exCorrupt] <;> norm_num
  have h2 : (univ.filter fun i => 3 < exCorrupt i) = {3, 4} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i <;> simp [exCorrupt] <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [h1]; decide
  · rw [h2]; decide

theorem ex_median_clean : IsMedian exClean 3 := by
  have h1 : (univ.filter fun i => exClean i < 3) = {0, 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i <;> simp [exClean] <;> norm_num
  have h2 : (univ.filter fun i => 3 < exClean i) = {3, 4} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases i <;> simp [exClean] <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [h1]; decide
  · rw [h2]; decide

/-- Every median of the corrupted sample stays in `[1, 4]` (four clean points out of five). -/
theorem ex_median_corrupt_bounded {m : ℝ} (hm : IsMedian exCorrupt m) : 1 ≤ m ∧ m ≤ 4 := by
  refine hm.mem_of_majority {0, 1, 2, 3} (by decide) fun i hi => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp [exCorrupt] <;> norm_num

theorem ex_trimMiddle : trimMiddle 5 1 = {1, 2, 3} := by decide

theorem ex_trimmed_corrupt : trimmedMean 1 exCorrupt = 3 := by
  rw [trimmedMean, ex_trimMiddle, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [exCorrupt, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

theorem ex_trimmed_clean : trimmedMean 1 exClean = 3 := by
  rw [trimmedMean, ex_trimMiddle, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [exClean, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- One corrupted point moves the mean by `199999` while the median and trimmed mean stay at `3`. -/
theorem ex_robustness_summary :
    sampleMean exCorrupt - sampleMean exClean = 199999 ∧ IsMedian exCorrupt 3 ∧
      trimmedMean 1 exCorrupt = trimmedMean 1 exClean := by
  refine ⟨?_, ex_median_corrupt, ?_⟩
  · rw [ex_mean_corrupt, ex_mean_clean]
    norm_num
  · rw [ex_trimmed_corrupt, ex_trimmed_clean]

/-- Gaussian vs Laplace efficiencies: `3/5 < 2/π < 1 < 2`. -/
theorem ex_are_chain : 3 / 5 < areMedianGaussian ∧ areMedianGaussian < 1 ∧ 1 < areMedianLaplace :=
  ⟨areMedianGaussian_gt, areMedianGaussian_lt_one, one_lt_areMedianLaplace⟩

/-- Five block means, three of them within `1/10` of `μ = 1`: every median is within `1/10`. -/
def exBlocks : Fin 5 → ℝ := ![1, 21 / 20, 19 / 20, 100, -100]

theorem ex_mom_majority {m : ℝ} (hm : IsMedian exBlocks m) : |m - 1| ≤ 1 / 10 := by
  refine mom_median_close {0, 1, 2} (by decide) (fun k hk => ?_) hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> simp [exBlocks] <;> norm_num [abs_le]

/-- Eight blocks failing independently with probability `≤ 1/4`: median-of-means failure
probability at most `e^{-1}`. -/
theorem ex_mom_eight {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 4) : momFailBound 8 p ≤ Real.exp (-1) := by
  have h := momFailBound_le_exp hp0 hp 8
  norm_num at h
  exact h

theorem ex_sqrt3_half_pow_eight : (Real.sqrt 3 / 2) ^ 8 = 81 / 256 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_pow, show (8 : ℕ) = 2 * 4 from rfl, pow_mul, h]
  norm_num

/-- Chebyshev calibration with `σ = 1`, `B = 4`: `ε = 1` gives failure probability `1/4`. -/
theorem ex_mom_chebyshev : (1 : ℝ) ^ 2 / (4 * (2 * 1 / Real.sqrt 4) ^ 2) = 1 / 4 :=
  mom_chebyshev_quarter (by norm_num) (by norm_num)

end

end StatKit.RobustStatistics
