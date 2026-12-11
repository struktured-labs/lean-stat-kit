import Mathlib

/-!
# StatKit.Bootstrap: plug-in variance, exact nonparametric bootstrap moments, Efron's jackknife

Sample `x : Fin n → ℝ`.
* `sampleMean x = (∑ xᵢ)/n`, `bootVar x = ∑ (xᵢ - x̄)²/n` (plug-in / empirical-distribution
  variance), `sampleVar x = ∑ (xᵢ - x̄)²/(n - 1)` (Bessel): nonnegativity,
  `bootVar_eq_mul_sampleVar` (`bootVar = ((n-1)/n) sampleVar`), `bootVar_le_sampleVar`,
  shift invariance, `c²` scale equivariance, `bootVar_eq_moments` (`∑ xᵢ²/n - x̄²`).
* Exact bootstrap distribution: `resampleAvg g = (∑_{idx : Fin m → Fin n} g idx)/n^m` is the
  uniform average over all `n^m` resamples; `bootSampleMean x idx = (∑ⱼ x_{idx j})/m`.
  `boot_mean_eq_sampleMean` (bootstrap mean of the resample mean is `x̄`), `boot_var_mean`
  (bootstrap variance of the resample mean is exactly `bootVar x / m`), `boot_var_mean_self`
  (`m = n`: `((n-1)/n) (s²/n)`).
* i.i.d.-moment version (pairwise independent, `L²`, common mean / variance `σ²`):
  `expect_bootVar` (`E bootVar = ((n-1)/n) σ²`, exact bias `-σ²/n`), `expect_sampleVar`
  (`E sampleVar = σ²`).
* Efron's jackknife: `jackMean` (leave-one-out mean), `jackMean_sub`, `jackMean_avg`,
  `jackVarMean_eq` (jackknife variance of `x̄` is exactly `s²/n`), `bootVar_div_lt_jackVarMean`
  (strictly above the plug-in `bootVar/n` for nonconstant data); `jackLOO_sum_sq` (exact
  leave-one-out sum of squares), `jackBootVar_avg` (`= n(n-2)/(n-1)² · bootVar`),
  `jackBiasCorrected_bootVar_eq_sampleVar` (jackknife bias correction of `bootVar` is exactly
  `sampleVar`), `expect_jackBiasCorrected` (hence exactly unbiased).
* Example `x4 = (1, 2, 4, 5)`: `x̄ = 3`, `bootVar = 5/2`, `sampleVar = 10/3`,
  `jackVarMean = 5/6`, bootstrap variance of the mean `5/8 < 5/6`, jackknife-corrected `10/3`.

Not covered: bootstrap consistency / Edgeworth expansions, bootstrap confidence intervals,
jackknife for non-smooth statistics, Monte Carlo bootstrap error (see `MCResampling`).
-/

namespace StatKit.Bootstrap
open Finset MeasureTheory ProbabilityTheory

variable {n m : ℕ}

/-! ## Sample moments -/

/-- Sample mean `x̄ = (∑ xᵢ)/n`. -/
noncomputable def sampleMean (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- Plug-in (bootstrap / empirical-distribution) variance `∑ (xᵢ - x̄)²/n`. -/
noncomputable def bootVar (x : Fin n → ℝ) : ℝ := (∑ i, (x i - sampleMean x) ^ 2) / n

/-- Bessel-corrected sample variance `∑ (xᵢ - x̄)²/(n - 1)`. -/
noncomputable def sampleVar (x : Fin n → ℝ) : ℝ := (∑ i, (x i - sampleMean x) ^ 2) / ((n : ℝ) - 1)

/-- Discrete expectation under the empirical distribution `(1/n) ∑ δ_{xᵢ}`. -/
noncomputable def bootExp (x : Fin n → ℝ) (f : ℝ → ℝ) : ℝ := (∑ i, f (x i)) / n

theorem bootExp_id (x : Fin n → ℝ) : bootExp x id = sampleMean x := rfl

theorem bootExp_dev_sq (x : Fin n → ℝ) :
    bootExp x (fun t => (t - sampleMean x) ^ 2) = bootVar x := rfl

theorem cast_ne_zero_of_pos (hn : 0 < n) : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'

theorem cast_sub_one_pos (h2 : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast h2
  linarith

theorem sum_eq_mul_sampleMean (hn : 0 < n) (x : Fin n → ℝ) : ∑ i, x i = n * sampleMean x := by
  rw [sampleMean, mul_div_assoc', mul_div_cancel_left₀ _ (cast_ne_zero_of_pos hn)]

/-- Deviations from the mean sum to zero. -/
theorem sum_dev_eq_zero (hn : 0 < n) (x : Fin n → ℝ) : ∑ i, (x i - sampleMean x) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_eq_mul_sampleMean hn, sub_self]

theorem sumSq_nonneg (x : Fin n → ℝ) : 0 ≤ ∑ i, (x i - sampleMean x) ^ 2 :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem bootVar_nonneg (x : Fin n → ℝ) : 0 ≤ bootVar x :=
  div_nonneg (sumSq_nonneg x) (Nat.cast_nonneg n)

theorem sampleVar_nonneg (x : Fin n → ℝ) : 0 ≤ sampleVar x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sampleVar]
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (sumSq_nonneg x) (by linarith)

/-- `bootVar = ((n - 1)/n) · sampleVar`. -/
theorem bootVar_eq_mul_sampleVar (h2 : 2 ≤ n) (x : Fin n → ℝ) :
    bootVar x = ((n - 1 : ℝ) / n) * sampleVar x := by
  have hn : (n : ℝ) ≠ 0 := cast_ne_zero_of_pos (by omega)
  have h1 : (n : ℝ) - 1 ≠ 0 := (cast_sub_one_pos h2).ne'
  rw [bootVar, sampleVar]
  field_simp

/-- `sampleVar = (n/(n - 1)) · bootVar`. -/
theorem sampleVar_eq_mul_bootVar (h2 : 2 ≤ n) (x : Fin n → ℝ) :
    sampleVar x = ((n : ℝ) / (n - 1)) * bootVar x := by
  have hn : (n : ℝ) ≠ 0 := cast_ne_zero_of_pos (by omega)
  have h1 : (n : ℝ) - 1 ≠ 0 := (cast_sub_one_pos h2).ne'
  rw [bootVar, sampleVar]
  field_simp

theorem bootVar_le_sampleVar (h2 : 2 ≤ n) (x : Fin n → ℝ) : bootVar x ≤ sampleVar x := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 := cast_sub_one_pos h2
  have hS := sumSq_nonneg x
  rw [bootVar, sampleVar, div_le_div_iff₀ hn h1]
  nlinarith

theorem bootVar_lt_sampleVar (h2 : 2 ≤ n) (x : Fin n → ℝ)
    (hS : 0 < ∑ i, (x i - sampleMean x) ^ 2) : bootVar x < sampleVar x := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 := cast_sub_one_pos h2
  rw [bootVar, sampleVar, div_lt_div_iff₀ hn h1]
  nlinarith

/-- `bootVar x = ∑ xᵢ²/n - (∑ xᵢ)²/n²`. -/
theorem bootVar_eq_moments (hn : 0 < n) (x : Fin n → ℝ) :
    bootVar x = (∑ i, x i ^ 2) / n - (∑ i, x i) ^ 2 / (n : ℝ) ^ 2 := by
  have hn' := cast_ne_zero_of_pos hn
  have e : ∀ i, (x i - sampleMean x) ^ 2 = x i ^ 2 - 2 * sampleMean x * x i + sampleMean x ^ 2 :=
    fun i => by ring
  rw [bootVar, Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sampleMean]
  field_simp
  ring

/-- Sum of squares about an arbitrary centre: `∑ (xᵢ - c)² = ∑ (xᵢ - x̄)² + n (x̄ - c)²`. -/
theorem sum_sq_shift (hn : 0 < n) (x : Fin n → ℝ) (c : ℝ) :
    ∑ j, (x j - c) ^ 2 = ∑ j, (x j - sampleMean x) ^ 2 + n * (sampleMean x - c) ^ 2 := by
  have e : ∀ j, (x j - c) ^ 2 = (x j - sampleMean x) ^ 2
      + 2 * (sampleMean x - c) * (x j - sampleMean x) + (sampleMean x - c) ^ 2 :=
    fun j => by ring
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_dev_eq_zero hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-! ## Shift invariance and scale equivariance -/

theorem sampleMean_add_const (hn : 0 < n) (x : Fin n → ℝ) (c : ℝ) :
    sampleMean (fun i => x i + c) = sampleMean x + c := by
  rw [sampleMean, sampleMean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ (cast_ne_zero_of_pos hn)]

theorem sampleMean_mul_const (x : Fin n → ℝ) (c : ℝ) :
    sampleMean (fun i => c * x i) = c * sampleMean x := by
  rw [sampleMean, sampleMean, ← Finset.mul_sum, mul_div_assoc]

theorem bootVar_add_const (hn : 0 < n) (x : Fin n → ℝ) (c : ℝ) :
    bootVar (fun i => x i + c) = bootVar x := by
  unfold bootVar
  rw [sampleMean_add_const hn]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sampleVar_add_const (hn : 0 < n) (x : Fin n → ℝ) (c : ℝ) :
    sampleVar (fun i => x i + c) = sampleVar x := by
  unfold sampleVar
  rw [sampleMean_add_const hn]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bootVar_mul_const (x : Fin n → ℝ) (c : ℝ) :
    bootVar (fun i => c * x i) = c ^ 2 * bootVar x := by
  unfold bootVar
  rw [sampleMean_mul_const, mul_div_assoc', Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sampleVar_mul_const (x : Fin n → ℝ) (c : ℝ) :
    sampleVar (fun i => c * x i) = c ^ 2 * sampleVar x := by
  unfold sampleVar
  rw [sampleMean_mul_const, mul_div_assoc', Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-! ## Exact nonparametric bootstrap over all `n^m` resamples -/

/-- Uniform average of `g` over all `n^m` resampling maps `idx : Fin m → Fin n`. -/
noncomputable def resampleAvg (g : (Fin m → Fin n) → ℝ) : ℝ :=
  (∑ idx : Fin m → Fin n, g idx) / (n : ℝ) ^ m

/-- Mean of the bootstrap resample `(x_{idx 0}, …, x_{idx (m-1)})`. -/
noncomputable def bootSampleMean (x : Fin n → ℝ) (idx : Fin m → Fin n) : ℝ :=
  (∑ j, x (idx j)) / m

theorem sum_pi_prod (h : Fin m → Fin n → ℝ) :
    ∑ idx : Fin m → Fin n, ∏ k, h k (idx k) = ∏ k, ∑ i, h k i := by
  exact (Fintype.prod_sum h).symm

/-- Product factorisation: coordinates of a uniform resample are independent and uniform. -/
theorem resampleAvg_prod (h : Fin m → Fin n → ℝ) :
    resampleAvg (fun idx : Fin m → Fin n => ∏ k, h k (idx k)) = ∏ k, (∑ i, h k i) / n := by
  unfold resampleAvg
  rw [sum_pi_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem resampleAvg_sum {ι : Type*} (s : Finset ι) (g : ι → (Fin m → Fin n) → ℝ) :
    resampleAvg (fun idx : Fin m → Fin n => ∑ j ∈ s, g j idx) = ∑ j ∈ s, resampleAvg (g j) := by
  unfold resampleAvg
  rw [Finset.sum_comm, Finset.sum_div]

theorem resampleAvg_div_const (g : (Fin m → Fin n) → ℝ) (c : ℝ) :
    resampleAvg (fun idx : Fin m → Fin n => g idx / c) = resampleAvg g / c := by
  unfold resampleAvg
  rw [← Finset.sum_div]
  ring

/-- Factor `if l = j then f else 1` (one active coordinate). -/
def coordFactor (j : Fin m) (f : Fin n → ℝ) (l : Fin m) (i : Fin n) : ℝ :=
  if l = j then f i else 1

/-- Factor with two active coordinates `j ≠ k`. -/
def pairFactor (j k : Fin m) (f g : Fin n → ℝ) (l : Fin m) (i : Fin n) : ℝ :=
  (if l = j then f i else 1) * (if l = k then g i else 1)

/-- Each resampled coordinate is uniform on the sample: `E f(x_{idx j}) = (∑ f)/n`. -/
theorem resampleAvg_coord (hn : 0 < n) (j : Fin m) (f : Fin n → ℝ) :
    resampleAvg (fun idx : Fin m → Fin n => f (idx j)) = (∑ i, f i) / n := by
  have hn' := cast_ne_zero_of_pos hn
  have h : (fun idx : Fin m → Fin n => f (idx j)) =
      fun idx => ∏ l, coordFactor j f l (idx l) := by
    funext idx
    simp [coordFactor]
  rw [h, resampleAvg_prod]
  rw [Finset.prod_eq_single j (fun b _ hb => by simp [coordFactor, hb, hn'])
    (fun h => absurd (Finset.mem_univ j) h)]
  simp [coordFactor]

/-- Distinct resampled coordinates are independent: a centred factor kills the product. -/
theorem resampleAvg_pair_zero {j k : Fin m} (hjk : j ≠ k) {f g : Fin n → ℝ}
    (hf : ∑ i, f i = 0) :
    resampleAvg (fun idx : Fin m → Fin n => f (idx j) * g (idx k)) = 0 := by
  have h : (fun idx : Fin m → Fin n => f (idx j) * g (idx k)) =
      fun idx => ∏ l, pairFactor j k f g l (idx l) := by
    funext idx
    simp only [pairFactor]
    rw [Finset.prod_mul_distrib]
    simp
  rw [h, resampleAvg_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [pairFactor, hjk, hf]

/-- **Exact bootstrap mean**: averaging the resample mean over all `n^m` resamples gives `x̄`. -/
theorem boot_mean_eq_sampleMean (hn : 0 < n) (hm : 0 < m) (x : Fin n → ℝ) :
    resampleAvg (fun idx : Fin m → Fin n => bootSampleMean x idx) = sampleMean x := by
  have hm' : (m : ℝ) ≠ 0 := cast_ne_zero_of_pos hm
  show resampleAvg (fun idx : Fin m → Fin n => (∑ j, x (idx j)) / (m : ℝ)) = sampleMean x
  rw [resampleAvg_div_const, resampleAvg_sum]
  rw [Finset.sum_congr rfl (fun j _ => resampleAvg_coord hn j x)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sampleMean,
    mul_div_cancel_left₀ _ hm']

theorem bootSampleMean_sub (hm : 0 < m) (x : Fin n → ℝ) (idx : Fin m → Fin n) :
    bootSampleMean x idx - sampleMean x = (∑ j, (x (idx j) - sampleMean x)) / m := by
  have hm' : (m : ℝ) ≠ 0 := cast_ne_zero_of_pos hm
  rw [bootSampleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hm']

/-- **Exact bootstrap variance of the mean**: over all `n^m` resamples,
`Var*(X̄*) = bootVar x / m`. -/
theorem boot_var_mean (hn : 0 < n) (hm : 0 < m) (x : Fin n → ℝ) :
    resampleAvg (fun idx : Fin m → Fin n => (bootSampleMean x idx - sampleMean x) ^ 2)
      = bootVar x / m := by
  have hm' : (m : ℝ) ≠ 0 := cast_ne_zero_of_pos hm
  have key : (fun idx : Fin m → Fin n => (bootSampleMean x idx - sampleMean x) ^ 2) =
      fun idx => (∑ j, ∑ k, (x (idx j) - sampleMean x) * (x (idx k) - sampleMean x))
        / (m : ℝ) ^ 2 := by
    funext idx
    rw [← Finset.sum_mul_sum, ← sq, bootSampleMean_sub hm, div_pow]
  have inner : ∀ j : Fin m, resampleAvg (fun idx : Fin m → Fin n =>
      ∑ k, (x (idx j) - sampleMean x) * (x (idx k) - sampleMean x)) = bootVar x := by
    intro j
    rw [resampleAvg_sum, Finset.sum_eq_single j]
    · rw [bootVar]
      simp only [sq]
      exact resampleAvg_coord hn j (fun i => (x i - sampleMean x) * (x i - sampleMean x))
    · intro k _ hk
      exact resampleAvg_pair_zero (f := fun i => x i - sampleMean x)
        (g := fun i => x i - sampleMean x) (Ne.symm hk) (sum_dev_eq_zero hn x)
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [key, resampleAvg_div_const, resampleAvg_sum]
  rw [Finset.sum_congr rfl (fun j _ => inner j)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `m = n`: the bootstrap variance of `X̄` is `((n-1)/n) · (s²/n)`, below the classical `s²/n`. -/
theorem boot_var_mean_self (h2 : 2 ≤ n) (x : Fin n → ℝ) :
    resampleAvg (fun idx : Fin n → Fin n => (bootSampleMean x idx - sampleMean x) ^ 2)
      = ((n - 1 : ℝ) / n) * (sampleVar x / n) := by
  rw [boot_var_mean (by omega) (by omega), bootVar_eq_mul_sampleVar h2]
  ring

/-! ## Expectation of `bootVar` and `sampleVar` under i.i.d.-type sampling -/

section Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Exact downward bias of the plug-in variance**: `E[bootVar] = ((n-1)/n) σ²`. -/
theorem expect_bootVar [IsProbabilityMeasure μ] (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hL : ∀ i, MemLp (X i) 2 μ) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {mu σ2 : ℝ} (hmean : ∀ i, ∫ ω, X i ω ∂μ = mu) (hvar : ∀ i, Var[X i; μ] = σ2) :
    ∫ ω, bootVar (fun i => X i ω) ∂μ = ((n - 1 : ℝ) / n) * σ2 := by
  have hn' := cast_ne_zero_of_pos hn
  have h2 : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = σ2 + mu ^ 2 := by
    intro i
    have h := variance_eq_sub (hL i)
    simp only [Pi.pow_apply, hvar i, hmean i] at h
    linarith
  have hsum : (fun ω => ∑ i, X i ω) = ∑ i, X i := by funext ω; simp
  have hSL : MemLp (fun ω => ∑ i, X i ω) 2 μ := by
    exact memLp_finsetSum _ (fun i _ => hL i)
  have hS1 : ∫ ω, ∑ i, X i ω ∂μ = n * mu := by
    rw [integral_finsetSum _ (fun i _ => (hL i).integrable one_le_two)]
    simp [hmean]
  have hSv : Var[fun ω => ∑ i, X i ω; μ] = n * σ2 := by
    rw [hsum, IndepFun.variance_sum (fun i _ => hL i) (fun i _ j _ hij => hind hij)]
    simp [hvar]
  have hS2 : ∫ ω, (∑ i, X i ω) ^ 2 ∂μ = n * σ2 + (n * mu) ^ 2 := by
    have h := variance_eq_sub hSL
    simp only [Pi.pow_apply, hSv, hS1] at h
    linarith
  have hpt : ∀ ω, bootVar (fun i => X i ω)
      = (∑ i, X i ω ^ 2) / n - (∑ i, X i ω) ^ 2 / (n : ℝ) ^ 2 :=
    fun ω => bootVar_eq_moments hn _
  simp_rw [hpt]
  have hI1 : Integrable (fun ω => (∑ i, X i ω ^ 2) / (n : ℝ)) μ :=
    (integrable_finsetSum _ (fun i _ => (hL i).integrable_sq)).div_const _
  have hI2 : Integrable (fun ω => (∑ i, X i ω) ^ 2 / (n : ℝ) ^ 2) μ :=
    hSL.integrable_sq.div_const _
  rw [integral_sub hI1 hI2, integral_div, integral_div,
    integral_finsetSum _ (fun i _ => (hL i).integrable_sq), hS2]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Exact unbiasedness of the Bessel correction**: `E[sampleVar] = σ²` (`n ≥ 2`). -/
theorem expect_sampleVar [IsProbabilityMeasure μ] (h2n : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hL : ∀ i, MemLp (X i) 2 μ) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {mu σ2 : ℝ} (hmean : ∀ i, ∫ ω, X i ω ∂μ = mu) (hvar : ∀ i, Var[X i; μ] = σ2) :
    ∫ ω, sampleVar (fun i => X i ω) ∂μ = σ2 := by
  have hn' : (n : ℝ) ≠ 0 := cast_ne_zero_of_pos (by omega)
  have h1 : (n : ℝ) - 1 ≠ 0 := (cast_sub_one_pos h2n).ne'
  simp_rw [sampleVar_eq_mul_bootVar h2n]
  rw [integral_const_mul, expect_bootVar (by omega) hL hind hmean hvar]
  field_simp

/-- Exact bias of the plug-in variance: `E[bootVar] - σ² = -σ²/n`. -/
theorem bias_bootVar [IsProbabilityMeasure μ] (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hL : ∀ i, MemLp (X i) 2 μ) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {mu σ2 : ℝ} (hmean : ∀ i, ∫ ω, X i ω ∂μ = mu) (hvar : ∀ i, Var[X i; μ] = σ2) :
    ∫ ω, bootVar (fun i => X i ω) ∂μ - σ2 = -σ2 / n := by
  have hn' := cast_ne_zero_of_pos hn
  rw [expect_bootVar hn hL hind hmean hvar]
  field_simp
  ring

end Expectation

/-! ## Efron's jackknife -/

/-- Leave-one-out mean `x̄₍₋ᵢ₎ = (∑_{j ≠ i} xⱼ)/(n - 1)`. -/
noncomputable def jackMean (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, x j) / ((n : ℝ) - 1)

/-- Efron's jackknife variance estimate for `x̄`: `((n-1)/n) ∑ (x̄₍₋ᵢ₎ - x̄)²`. -/
noncomputable def jackVarMean (x : Fin n → ℝ) : ℝ :=
  ((n - 1 : ℝ) / n) * ∑ i, (jackMean x i - sampleMean x) ^ 2

/-- Leave-one-out plug-in variance `∑_{j ≠ i} (xⱼ - x̄₍₋ᵢ₎)²/(n - 1)`. -/
noncomputable def jackBootVar (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, (x j - jackMean x i) ^ 2) / ((n : ℝ) - 1)

/-- Jackknife bias-corrected plug-in variance `n·bootVar - (n-1)·mean_i bootVar₍₋ᵢ₎`. -/
noncomputable def jackBiasCorrectedBootVar (x : Fin n → ℝ) : ℝ :=
  n * bootVar x - ((n : ℝ) - 1) * ((∑ i, jackBootVar x i) / n)

theorem sum_erase_univ (f : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, f j = ∑ j, f j - f i :=
  Finset.sum_erase_eq_sub (Finset.mem_univ i)

theorem jackMean_sub (h2 : 2 ≤ n) (x : Fin n → ℝ) (i : Fin n) :
    jackMean x i - sampleMean x = -(x i - sampleMean x) / ((n : ℝ) - 1) := by
  have hn' : (n : ℝ) ≠ 0 := cast_ne_zero_of_pos (by omega)
  have h1 : (n : ℝ) - 1 ≠ 0 := (cast_sub_one_pos h2).ne'
  rw [jackMean, sum_erase_univ, sampleMean]
  field_simp
  ring

/-- The jackknife means average back to `x̄`. -/
theorem jackMean_avg (h2 : 2 ≤ n) (x : Fin n → ℝ) :
    (∑ i, jackMean x i) / n = sampleMean x := by
  have hn' : (n : ℝ) ≠ 0 := cast_ne_zero_of_pos (by omega)
  have e : ∀ i, jackMean x i = sampleMean x + -(x i - sampleMean x) / ((n : ℝ) - 1) := by
    intro i; rw [← jackMean_sub h2]; ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_neg_distrib, sum_dev_eq_zero (by omega), neg_zero, zero_div, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn']

/-- **Efron's jackknife variance of the mean is exactly `s²/n`.** -/
theorem jackVarMean_eq (h2 : 2 ≤ n) (x : Fin n → ℝ) : jackVarMean x = sampleVar x / n := by
  have hn' : (n : ℝ) ≠ 0 := cast_ne_zero_of_pos (by omega)
  have h1 : (n : ℝ) - 1 ≠ 0 := (cast_sub_one_pos h2).ne'
  unfold jackVarMean sampleVar
  simp_rw [jackMean_sub h2, div_pow, neg_sq]
  rw [← Finset.sum_div]
  field_simp

/-- The jackknife variance of `x̄` strictly exceeds the plug-in bootstrap `bootVar/n` for
nonconstant data. -/
theorem bootVar_div_lt_jackVarMean (h2 : 2 ≤ n) (x : Fin n → ℝ)
    (hS : 0 < ∑ i, (x i - sampleMean x) ^ 2) : bootVar x / n < jackVarMean x := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlt := bootVar_lt_sampleVar h2 x hS
  rw [jackVarMean_eq h2, div_lt_div_iff₀ hn hn]
  nlinarith

/-- Exact leave-one-out sum of squares:
`∑_{j ≠ i} (xⱼ - x̄₍₋ᵢ₎)² = ∑ (xⱼ - x̄)² - (n/(n-1)) (xᵢ - x̄)²`. -/
theorem jackLOO_sum_sq (h2 : 2 ≤ n) (x : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, (x j - jackMean x i) ^ 2
      = ∑ j, (x j - sampleMean x) ^ 2 - (n : ℝ) / (n - 1) * (x i - sampleMean x) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := cast_ne_zero_of_pos (by omega)
  have h1 : (n : ℝ) - 1 ≠ 0 := (cast_sub_one_pos h2).ne'
  have hj := jackMean_sub h2 x i
  have hc : sampleMean x - jackMean x i = (x i - sampleMean x) / ((n : ℝ) - 1) := by
    linear_combination (-1 : ℝ) * hj
  have e2 : x i - jackMean x i = (x i - sampleMean x) + (sampleMean x - jackMean x i) := by ring
  rw [sum_erase_univ (fun j => (x j - jackMean x i) ^ 2), sum_sq_shift (by omega) x, e2, hc]
  field_simp
  ring

/-- Average leave-one-out plug-in variance: `(1/n) ∑ᵢ bootVar₍₋ᵢ₎ = n(n-2)/(n-1)² · bootVar`. -/
theorem jackBootVar_avg (h2 : 2 ≤ n) (x : Fin n → ℝ) :
    (∑ i, jackBootVar x i) / n = ((n : ℝ) * (n - 2) / (n - 1) ^ 2) * bootVar x := by
  have hn' : (n : ℝ) ≠ 0 := cast_ne_zero_of_pos (by omega)
  have h1 : (n : ℝ) - 1 ≠ 0 := (cast_sub_one_pos h2).ne'
  unfold jackBootVar
  simp_rw [jackLOO_sum_sq h2 x]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, bootVar]
  field_simp
  ring

/-- **Jackknife bias correction recovers Bessel exactly**: the jackknife bias-corrected plug-in
variance equals `sampleVar` identically. -/
theorem jackBiasCorrected_bootVar_eq_sampleVar (h2 : 2 ≤ n) (x : Fin n → ℝ) :
    jackBiasCorrectedBootVar x = sampleVar x := by
  have hn' : (n : ℝ) ≠ 0 := cast_ne_zero_of_pos (by omega)
  have h1 : (n : ℝ) - 1 ≠ 0 := (cast_sub_one_pos h2).ne'
  rw [jackBiasCorrectedBootVar, jackBootVar_avg h2, sampleVar, bootVar]
  field_simp
  ring

/-- The jackknife bias-corrected plug-in variance is exactly unbiased for `σ²`. -/
theorem expect_jackBiasCorrected {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h2n : 2 ≤ n) {X : Fin n → Ω → ℝ}
    (hL : ∀ i, MemLp (X i) 2 μ) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {mu σ2 : ℝ} (hmean : ∀ i, ∫ ω, X i ω ∂μ = mu) (hvar : ∀ i, Var[X i; μ] = σ2) :
    ∫ ω, jackBiasCorrectedBootVar (fun i => X i ω) ∂μ = σ2 := by
  simp_rw [jackBiasCorrected_bootVar_eq_sampleVar h2n]
  exact expect_sampleVar h2n hL hind hmean hvar

/-! ## Example `x4 = (1, 2, 4, 5)` -/

/-- Sample `(1, 2, 4, 5)`. -/
noncomputable def x4 : Fin 4 → ℝ := ![1, 2, 4, 5]

theorem ex_sampleMean : sampleMean x4 = 3 := by
  norm_num [sampleMean, x4, Fin.sum_univ_four]

theorem ex_sumSq : ∑ i, (x4 i - sampleMean x4) ^ 2 = 10 := by
  rw [ex_sampleMean]
  norm_num [x4, Fin.sum_univ_four]

theorem ex_bootVar : bootVar x4 = 5 / 2 := by
  rw [bootVar, ex_sumSq]; norm_num

theorem ex_sampleVar : sampleVar x4 = 10 / 3 := by
  rw [sampleVar, ex_sumSq]; norm_num

theorem ex_jackVarMean : jackVarMean x4 = 5 / 6 := by
  rw [jackVarMean_eq (by norm_num), ex_sampleVar]; norm_num

theorem ex_boot_var_mean :
    resampleAvg (fun idx : Fin 4 → Fin 4 => (bootSampleMean x4 idx - sampleMean x4) ^ 2)
      = 5 / 8 := by
  rw [boot_var_mean (by norm_num) (by norm_num), ex_bootVar]; norm_num

theorem ex_boot_lt_jack : bootVar x4 / 4 < jackVarMean x4 := by
  rw [ex_bootVar, ex_jackVarMean]; norm_num

theorem ex_jackBiasCorrected : jackBiasCorrectedBootVar x4 = 10 / 3 := by
  rw [jackBiasCorrected_bootVar_eq_sampleVar (by norm_num), ex_sampleVar]

end StatKit.Bootstrap
