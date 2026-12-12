import StatKit.EmpiricalBayes

/-!
# StatKit.PointProcesses: Poisson, renewal and Hawkes point processes with exact formulas

Homogeneous and inhomogeneous Poisson processes (counting law, moments, cumulants, Poisson-Erlang
duality, time rescaling, likelihood, MLE, Fisher information), superposition and independent
thinning, compound Poisson sums, Campbell's theorem and the Laplace functional on a finite site
space, renewal theory with the inspection paradox, and the linear Hawkes process with exponential
kernel (branching ratio, stationary rate, cluster sizes, asymptotic Fano factor, Markov recursion
and Ogata log-likelihood). Every statement is exact.
-/

namespace StatKit.PointProcesses

open Finset Filter Topology
open StatKit.EmpiricalBayes (IsProbVec)

noncomputable section

/-! ## 1. The Poisson counting law -/

/-- Poisson(μ) probability mass function. -/
def pmf (μ : ℝ) (k : ℕ) : ℝ := Real.exp (-μ) * μ ^ k / (k.factorial : ℝ)

/-- Probability that a homogeneous Poisson process of rate lam has k points in a window of length t. -/
def poisPMF (lam t : ℝ) (k : ℕ) : ℝ := Real.exp (-lam * t) * (lam * t) ^ k / (k.factorial : ℝ)

theorem poisPMF_eq_pmf (lam t : ℝ) (k : ℕ) : poisPMF lam t k = pmf (lam * t) k := by
  simp [poisPMF, pmf, neg_mul]

theorem poisPMF_scale (lam t : ℝ) (k : ℕ) : poisPMF lam t k = poisPMF 1 (lam * t) k := by
  simp [poisPMF_eq_pmf]

section Pmf

variable {μ : ℝ}

theorem pmf_nonneg (h : 0 ≤ μ) (k : ℕ) : 0 ≤ pmf μ k := by unfold pmf; positivity

theorem pmf_pos (h : 0 < μ) (k : ℕ) : 0 < pmf μ k := by unfold pmf; positivity

theorem pmf_zero (μ : ℝ) : pmf μ 0 = Real.exp (-μ) := by simp [pmf]

theorem pmf_succ (μ : ℝ) (k : ℕ) : pmf μ (k + 1) = μ / (k + 1) * pmf μ k := by
  unfold pmf
  rw [Nat.factorial_succ]; push_cast
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem succ_mul_pmf_succ (μ : ℝ) (k : ℕ) : ((k : ℝ) + 1) * pmf μ (k + 1) = μ * pmf μ k := by
  rw [pmf_succ]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem pmf_param_zero (n : ℕ) : pmf 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp [pmf]

theorem pmf_hasSum (μ : ℝ) : HasSum (fun k => pmf μ k) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp μ).mul_left (Real.exp (-μ)) using 1
  · funext k; simp [pmf, mul_div_assoc]
  · simp [← Real.exp_eq_exp_ℝ, ← Real.exp_add]

theorem pmf_summable (μ : ℝ) : Summable (fun k => pmf μ k) := (pmf_hasSum μ).summable

theorem pmf_tsum (μ : ℝ) : ∑' k, pmf μ k = 1 := (pmf_hasSum μ).tsum_eq

theorem pmf_le_one (h : 0 ≤ μ) (k : ℕ) : pmf μ k ≤ 1 := by
  rw [← pmf_tsum μ]
  exact (pmf_summable μ).le_tsum k (fun j _ => pmf_nonneg h j)

theorem hasSum_of_succ {f : ℕ → ℝ} {a : ℝ} (h0 : f 0 = 0) (h : HasSum (fun n => f (n + 1)) a) :
    HasSum f a :=
  (hasSum_nat_add_iff' 1).mp (by simpa [h0] using h)

theorem pmf_hasSum_mean (μ : ℝ) : HasSum (fun k : ℕ => (k : ℝ) * pmf μ k) μ := by
  apply hasSum_of_succ (by simp)
  have h := (pmf_hasSum μ).mul_left μ
  rw [mul_one] at h
  convert h using 1
  funext n; push_cast; exact succ_mul_pmf_succ μ n

theorem pmf_hasSum_fact2 (μ : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * pmf μ k) (μ ^ 2) := by
  apply hasSum_of_succ (by simp)
  have h := (pmf_hasSum_mean μ).mul_left μ
  rw [show μ * μ = μ ^ 2 by ring] at h
  convert h using 1
  funext n; push_cast
  have := succ_mul_pmf_succ μ n
  linear_combination (n : ℝ) * this

theorem pmf_hasSum_fact3 (μ : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * pmf μ k) (μ ^ 3) := by
  apply hasSum_of_succ (by simp)
  have h := (pmf_hasSum_fact2 μ).mul_left μ
  rw [show μ * μ ^ 2 = μ ^ 3 by ring] at h
  convert h using 1
  funext n; push_cast
  have := succ_mul_pmf_succ μ n
  linear_combination ((n : ℝ) * ((n : ℝ) - 1)) * this

theorem pmf_hasSum_sq (μ : ℝ) : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * pmf μ k) (μ ^ 2 + μ) := by
  convert (pmf_hasSum_fact2 μ).add (pmf_hasSum_mean μ) using 1
  funext k; ring

theorem pmf_hasSum_var (μ : ℝ) : HasSum (fun k : ℕ => ((k : ℝ) - μ) ^ 2 * pmf μ k) μ := by
  have h := (((pmf_hasSum_fact2 μ).add (pmf_hasSum_mean μ)).sub
    ((pmf_hasSum_mean μ).mul_left (2 * μ))).add ((pmf_hasSum μ).mul_left (μ ^ 2))
  convert h using 1
  · funext k; ring
  · ring

theorem pmf_hasSum_central3 (μ : ℝ) : HasSum (fun k : ℕ => ((k : ℝ) - μ) ^ 3 * pmf μ k) μ := by
  have h := (pmf_hasSum_fact3 μ).add (((pmf_hasSum_fact2 μ).mul_left (3 - 3 * μ)).add
    (((pmf_hasSum_mean μ).mul_left (1 - 3 * μ + 3 * μ ^ 2)).sub ((pmf_hasSum μ).mul_left (μ ^ 3))))
  convert h using 1
  · funext k; ring
  · ring

theorem pmf_mean (μ : ℝ) : ∑' k : ℕ, (k : ℝ) * pmf μ k = μ := (pmf_hasSum_mean μ).tsum_eq

theorem pmf_var (μ : ℝ) : ∑' k : ℕ, ((k : ℝ) - μ) ^ 2 * pmf μ k = μ := (pmf_hasSum_var μ).tsum_eq

theorem pmf_second_moment (μ : ℝ) : ∑' k : ℕ, (k : ℝ) ^ 2 * pmf μ k = μ ^ 2 + μ :=
  (pmf_hasSum_sq μ).tsum_eq

theorem pmf_central3 (μ : ℝ) : ∑' k : ℕ, ((k : ℝ) - μ) ^ 3 * pmf μ k = μ :=
  (pmf_hasSum_central3 μ).tsum_eq

/-- Index of dispersion (Fano factor) of the Poisson law equals one. -/
theorem pmf_fano (hμ : μ ≠ 0) :
    (∑' k : ℕ, ((k : ℝ) - μ) ^ 2 * pmf μ k) / (∑' k : ℕ, (k : ℝ) * pmf μ k) = 1 := by
  rw [pmf_var, pmf_mean, div_self hμ]

theorem pmf_hasSum_pgf (μ z : ℝ) :
    HasSum (fun k : ℕ => z ^ k * pmf μ k) (Real.exp (μ * (z - 1))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp (z * μ)).mul_left (Real.exp (-μ)) using 1
  · funext k; simp only [pmf, mul_pow]; ring
  · simp only [← Real.exp_eq_exp_ℝ]; rw [← Real.exp_add]; congr 1; ring

theorem pmf_hasSum_mgf (μ s : ℝ) :
    HasSum (fun k : ℕ => Real.exp (s * k) * pmf μ k) (Real.exp (μ * (Real.exp s - 1))) := by
  convert pmf_hasSum_pgf μ (Real.exp s) using 1
  funext k; rw [mul_comm s, Real.exp_nat_mul]

/-- Poisson cumulant generating function. -/
def poisCGF (μ s : ℝ) : ℝ := μ * (Real.exp s - 1)

theorem log_mgf_eq_cgf (μ s : ℝ) :
    Real.log (∑' k : ℕ, Real.exp (s * k) * pmf μ k) = poisCGF μ s := by
  rw [(pmf_hasSum_mgf μ s).tsum_eq, Real.log_exp]; rfl

theorem hasDerivAt_poisCGF (μ s : ℝ) : HasDerivAt (poisCGF μ) (μ * Real.exp s) s := by
  have := ((Real.hasDerivAt_exp s).sub_const 1).const_mul μ
  exact this

theorem deriv_poisCGF (μ : ℝ) : deriv (poisCGF μ) = fun s => μ * Real.exp s := by
  funext s; exact (hasDerivAt_poisCGF μ s).deriv

theorem iteratedDeriv_const_mul_exp (μ : ℝ) (n : ℕ) :
    iteratedDeriv n (fun s => μ * Real.exp s) = fun s => μ * Real.exp s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; funext s
    exact ((Real.hasDerivAt_exp s).const_mul μ).deriv

theorem iteratedDeriv_poisCGF (μ : ℝ) (n : ℕ) :
    iteratedDeriv (n + 1) (poisCGF μ) = fun s => μ * Real.exp s := by
  rw [iteratedDeriv_succ', deriv_poisCGF, iteratedDeriv_const_mul_exp]

/-- Every cumulant of the Poisson law equals its mean. -/
theorem poisson_cumulant (μ : ℝ) (n : ℕ) : iteratedDeriv (n + 1) (poisCGF μ) 0 = μ := by
  rw [iteratedDeriv_poisCGF]; simp

theorem poisson_kappa1 (μ : ℝ) : iteratedDeriv 1 (poisCGF μ) 0 = μ := poisson_cumulant μ 0
theorem poisson_kappa2 (μ : ℝ) : iteratedDeriv 2 (poisCGF μ) 0 = μ := poisson_cumulant μ 1
theorem poisson_kappa3 (μ : ℝ) : iteratedDeriv 3 (poisCGF μ) 0 = μ := poisson_cumulant μ 2

theorem poisCGF_zero (μ : ℝ) : poisCGF μ 0 = 0 := by simp [poisCGF]

/-! ### Unimodality and the mode -/

theorem pmf_le_succ_iff (hμ : 0 < μ) (k : ℕ) : pmf μ k ≤ pmf μ (k + 1) ↔ (k : ℝ) + 1 ≤ μ := by
  rw [pmf_succ, le_mul_iff_one_le_left (pmf_pos hμ k), one_le_div (by positivity)]

theorem pmf_succ_le_iff (hμ : 0 < μ) (k : ℕ) : pmf μ (k + 1) ≤ pmf μ k ↔ μ ≤ (k : ℝ) + 1 := by
  rw [pmf_succ, mul_le_iff_le_one_left (pmf_pos hμ k), div_le_one (by positivity)]

theorem pmf_lt_succ_iff (hμ : 0 < μ) (k : ℕ) : pmf μ k < pmf μ (k + 1) ↔ (k : ℝ) + 1 < μ := by
  rw [pmf_succ, lt_mul_iff_one_lt_left (pmf_pos hμ k), one_lt_div (by positivity)]

theorem pmf_mono_up (hμ : 0 < μ) (k j : ℕ) (h : k + j ≤ ⌊μ⌋₊) : pmf μ k ≤ pmf μ (k + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine (ih (by omega)).trans ?_
    rw [← add_assoc]
    apply (pmf_le_succ_iff hμ (k + j)).2
    have h' : k + j + 1 ≤ ⌊μ⌋₊ := by omega
    have h2 : ((k + j + 1 : ℕ) : ℝ) ≤ ⌊μ⌋₊ := by exact_mod_cast h'
    have h3 : ((⌊μ⌋₊ : ℕ) : ℝ) ≤ μ := Nat.floor_le hμ.le
    push_cast at h2 ⊢; linarith

theorem pmf_mono_down (hμ : 0 < μ) (j : ℕ) : pmf μ (⌊μ⌋₊ + j) ≤ pmf μ ⌊μ⌋₊ := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine le_trans ?_ ih
    rw [← add_assoc]
    apply (pmf_succ_le_iff hμ (⌊μ⌋₊ + j)).2
    have h3 := Nat.lt_floor_add_one μ
    push_cast
    have : (0 : ℝ) ≤ j := by positivity
    linarith

/-- The Poisson pmf is maximised at the floor of its mean. -/
theorem pmf_le_mode (hμ : 0 < μ) (k : ℕ) : pmf μ k ≤ pmf μ ⌊μ⌋₊ := by
  rcases le_total k ⌊μ⌋₊ with h | h
  · have := pmf_mono_up hμ k (⌊μ⌋₊ - k) (by omega)
    rwa [Nat.add_sub_cancel' h] at this
  · have := pmf_mono_down hμ (k - ⌊μ⌋₊)
    rwa [Nat.add_sub_cancel' h] at this

end Pmf

/-! ### The homogeneous Poisson process -/

section HPP

variable {lam t : ℝ}

theorem poisPMF_nonneg (hl : 0 ≤ lam) (ht : 0 ≤ t) (k : ℕ) : 0 ≤ poisPMF lam t k := by
  rw [poisPMF_eq_pmf]; exact pmf_nonneg (mul_nonneg hl ht) k

theorem poisPMF_pos (hl : 0 < lam) (ht : 0 < t) (k : ℕ) : 0 < poisPMF lam t k := by
  rw [poisPMF_eq_pmf]; exact pmf_pos (mul_pos hl ht) k

/-- Void probability: no point in a window of length t. -/
theorem poisPMF_void (lam t : ℝ) : poisPMF lam t 0 = Real.exp (-lam * t) := by simp [poisPMF]

theorem poisPMF_succ (lam t : ℝ) (k : ℕ) :
    poisPMF lam t (k + 1) = lam * t / (k + 1) * poisPMF lam t k := by
  simp only [poisPMF_eq_pmf]; exact pmf_succ _ k

theorem poisPMF_tsum (lam t : ℝ) : ∑' k, poisPMF lam t k = 1 := by
  simp only [poisPMF_eq_pmf]; exact pmf_tsum _

theorem poisPMF_hasSum (lam t : ℝ) : HasSum (fun k => poisPMF lam t k) 1 := by
  simp only [poisPMF_eq_pmf]; exact pmf_hasSum _

theorem poisPMF_mean (lam t : ℝ) : ∑' k : ℕ, (k : ℝ) * poisPMF lam t k = lam * t := by
  simp only [poisPMF_eq_pmf]; exact pmf_mean _

theorem poisPMF_var (lam t : ℝ) :
    ∑' k : ℕ, ((k : ℝ) - lam * t) ^ 2 * poisPMF lam t k = lam * t := by
  simp only [poisPMF_eq_pmf]; exact pmf_var _

theorem poisPMF_fano (hl : lam ≠ 0) (ht : t ≠ 0) :
    (∑' k : ℕ, ((k : ℝ) - lam * t) ^ 2 * poisPMF lam t k) / (∑' k : ℕ, (k : ℝ) * poisPMF lam t k) = 1 := by
  simp only [poisPMF_eq_pmf]; exact pmf_fano (mul_ne_zero hl ht)

theorem poisPMF_pgf (lam t z : ℝ) :
    ∑' k : ℕ, z ^ k * poisPMF lam t k = Real.exp (lam * t * (z - 1)) := by
  simp only [poisPMF_eq_pmf]; exact (pmf_hasSum_pgf _ z).tsum_eq

theorem poisPMF_mgf (lam t s : ℝ) :
    ∑' k : ℕ, Real.exp (s * k) * poisPMF lam t k = Real.exp (lam * t * (Real.exp s - 1)) := by
  simp only [poisPMF_eq_pmf]; exact (pmf_hasSum_mgf _ s).tsum_eq

theorem poisPMF_cgf (lam t s : ℝ) :
    Real.log (∑' k : ℕ, Real.exp (s * k) * poisPMF lam t k) = lam * t * (Real.exp s - 1) := by
  rw [poisPMF_mgf, Real.log_exp]

theorem hpp_cumulants (lam t : ℝ) :
    iteratedDeriv 1 (poisCGF (lam * t)) 0 = lam * t ∧ iteratedDeriv 2 (poisCGF (lam * t)) 0 = lam * t ∧
      iteratedDeriv 3 (poisCGF (lam * t)) 0 = lam * t :=
  ⟨poisson_kappa1 _, poisson_kappa2 _, poisson_kappa3 _⟩

theorem poisPMF_void_mul (lam s t : ℝ) : poisPMF lam (s + t) 0 = poisPMF lam s 0 * poisPMF lam t 0 := by
  simp only [poisPMF_void]; rw [← Real.exp_add]; ring_nf

theorem poisPMF_void_strictAnti (hl : 0 < lam) : StrictMono (fun t => -poisPMF lam t 0) := by
  intro a b hab
  simp only [poisPMF_void, neg_lt_neg_iff]
  exact Real.exp_lt_exp.2 (by nlinarith)

end HPP

/-! ### Poisson-Erlang duality -/

/-- Density of the Erlang(n + 1, lam) law, the arrival time of the (n + 1)st point. -/
def erlangPDF (n : ℕ) (lam t : ℝ) : ℝ := lam * poisPMF lam t n

theorem erlangPDF_eq (n : ℕ) (lam t : ℝ) :
    erlangPDF n lam t = lam ^ (n + 1) * t ^ n * Real.exp (-lam * t) / (n.factorial : ℝ) := by
  simp only [erlangPDF, poisPMF]; ring

theorem erlangPDF_nonneg {lam t : ℝ} (hl : 0 ≤ lam) (ht : 0 ≤ t) (n : ℕ) : 0 ≤ erlangPDF n lam t :=
  mul_nonneg hl (poisPMF_nonneg hl ht n)

theorem hasDerivAt_poisPMF_zero (lam t : ℝ) :
    HasDerivAt (fun t => poisPMF lam t 0) (-(lam * poisPMF lam t 0)) t := by
  have he : HasDerivAt (fun t => Real.exp (-lam * t)) (Real.exp (-lam * t) * (-lam * 1)) t :=
    ((hasDerivAt_id' t).const_mul (-lam)).exp
  have e : (fun t => poisPMF lam t 0) = fun t => Real.exp (-lam * t) := by
    funext s; simp [poisPMF]
  rw [e]; convert he using 1; simp [poisPMF]; ring

theorem hasDerivAt_poisPMF_succ (lam t : ℝ) (j : ℕ) :
    HasDerivAt (fun t => poisPMF lam t (j + 1)) (lam * (poisPMF lam t j - poisPMF lam t (j + 1))) t := by
  have he : HasDerivAt (fun t => Real.exp (-lam * t)) (Real.exp (-lam * t) * (-lam * 1)) t :=
    ((hasDerivAt_id' t).const_mul (-lam)).exp
  have hp : HasDerivAt (fun t => (lam * t) ^ (j + 1))
      (((j + 1 : ℕ) : ℝ) * (lam * t) ^ (j + 1 - 1) * (lam * 1)) t :=
    ((hasDerivAt_id' t).const_mul lam).pow (j + 1)
  have h : HasDerivAt (fun t => poisPMF lam t (j + 1)) _ t :=
    (he.mul hp).div_const ((j + 1).factorial : ℝ)
  convert h using 1
  simp only [poisPMF, Nat.factorial_succ, Nat.add_sub_cancel]; push_cast
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The Erlang survival function is the Poisson cdf: its derivative is minus the Erlang density. -/
theorem hasDerivAt_erlangSurv (lam t : ℝ) (n : ℕ) :
    HasDerivAt (fun t => ∑ j ∈ range (n + 1), poisPMF lam t j) (-erlangPDF n lam t) t := by
  induction n with
  | zero => simpa [erlangPDF] using hasDerivAt_poisPMF_zero lam t
  | succ n ih =>
    have h := ih.add (hasDerivAt_poisPMF_succ lam t n)
    have e : (fun t => ∑ j ∈ range (n + 1 + 1), poisPMF lam t j) =
        fun t => (∑ j ∈ range (n + 1), poisPMF lam t j) + poisPMF lam t (n + 1) := by
      funext s; rw [sum_range_succ]
    rw [e]; convert h using 1; simp only [erlangPDF]; ring

theorem poisCdf_at_zero (lam : ℝ) (n : ℕ) : ∑ j ∈ range (n + 1), poisPMF lam 0 j = 1 := by
  rw [sum_range_succ']; simp [poisPMF]

theorem continuous_erlangPDF (n : ℕ) (lam : ℝ) : Continuous (fun t => erlangPDF n lam t) := by
  unfold erlangPDF poisPMF; fun_prop

/-- Poisson-Gamma duality: P(T_{n+1} ≤ t) = 1 - P(N(t) ≤ n). -/
theorem erlang_cdf_eq (n : ℕ) (lam t : ℝ) :
    ∫ s in (0 : ℝ)..t, erlangPDF n lam s = 1 - ∑ j ∈ range (n + 1), poisPMF lam t j := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => -∑ j ∈ range (n + 1), poisPMF lam s j) (f' := fun s => erlangPDF n lam s)
    (a := 0) (b := t) (fun x _ => by
      have h := (hasDerivAt_erlangSurv lam x n).neg
      rw [neg_neg] at h
      exact h)
    ((continuous_erlangPDF n lam).intervalIntegrable _ _)
  rw [h, poisCdf_at_zero]; ring

/-- Erlang survival function equals the Poisson cdf at n. -/
theorem erlang_survival_eq (n : ℕ) (lam t : ℝ) :
    1 - ∫ s in (0 : ℝ)..t, erlangPDF n lam s = ∑ j ∈ range (n + 1), poisPMF lam t j := by
  rw [erlang_cdf_eq]; ring

theorem exponential_cdf (lam t : ℝ) : ∫ s in (0 : ℝ)..t, erlangPDF 0 lam s = 1 - Real.exp (-lam * t) := by
  rw [erlang_cdf_eq]; simp [poisPMF]

/-! ## 3. Superposition and independent thinning -/

/-- Discrete convolution of two laws on ℕ (law of the sum of independent counts). -/
def pconv (p q : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), p i * q (n - i)

/-- Superposition: the sum of independent Poisson(μ₁), Poisson(μ₂) counts is Poisson(μ₁ + μ₂). -/
theorem pmf_conv (μ₁ μ₂ : ℝ) (n : ℕ) : pconv (pmf μ₁) (pmf μ₂) n = pmf (μ₁ + μ₂) n := by
  unfold pconv
  rw [show pmf (μ₁ + μ₂) n = Real.exp (-μ₁) * Real.exp (-μ₂) / (n.factorial : ℝ) * (μ₁ + μ₂) ^ n by
        unfold pmf; rw [neg_add, Real.exp_add]; ring]
  rw [add_pow, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hc : (n.choose i : ℝ) = n.factorial / (i.factorial * (n - i).factorial) := by
    rw [eq_div_iff (by positivity)]
    have := Nat.choose_mul_factorial_mul_factorial hi'
    rw [← mul_assoc]; exact_mod_cast this
  rw [hc]; unfold pmf
  have h1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n - i).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem poisPMF_superpose (lam₁ lam₂ t : ℝ) (n : ℕ) :
    pconv (poisPMF lam₁ t) (poisPMF lam₂ t) n = poisPMF (lam₁ + lam₂) t n := by
  have e1 : poisPMF lam₁ t = pmf (lam₁ * t) := funext (poisPMF_eq_pmf lam₁ t)
  have e2 : poisPMF lam₂ t = pmf (lam₂ * t) := funext (poisPMF_eq_pmf lam₂ t)
  rw [e1, e2, pmf_conv, poisPMF_eq_pmf, add_mul]

theorem pconv_comm (p q : ℕ → ℝ) (n : ℕ) : pconv p q n = pconv q p n := by
  unfold pconv
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have hi' : i < n + 1 := mem_range.mp hi
  rw [mul_comm, show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]

/-- Point mass at zero (the empty superposition). -/
def delta0 (n : ℕ) : ℝ := if n = 0 then 1 else 0

/-- Iterated convolution of a list of count laws. -/
def convList : List (ℕ → ℝ) → ℕ → ℝ
  | [] => delta0
  | p :: ps => pconv p (convList ps)

theorem pmf_param_zero_eq : pmf 0 = delta0 := by
  funext n; rw [pmf_param_zero]; rfl

/-- Superposition of finitely many independent Poisson processes. -/
theorem convList_pmf (l : List ℝ) : convList (l.map pmf) = pmf l.sum := by
  induction l with
  | nil => simp [convList, pmf_param_zero_eq]
  | cons μ l ih => funext n; simp [convList, ih, pmf_conv]

theorem superpose_finset {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (t : ℝ) :
    convList (s.toList.map (fun i => pmf (lam i * t))) = pmf ((∑ i ∈ s, lam i) * t) := by
  have := convList_pmf (s.toList.map (fun i => lam i * t))
  rw [List.map_map] at this
  rw [show (fun i => pmf (lam i * t)) = pmf ∘ (fun i => lam i * t) from rfl, this, sum_mul,
    Finset.sum_map_toList]

/-- Joint law of the kept and dropped counts after independent p-thinning of Poisson(μ). -/
def thinJoint (μ p : ℝ) (k d : ℕ) : ℝ :=
  pmf μ (k + d) * ((k + d).choose k : ℝ) * p ^ k * (1 - p) ^ d

/-- Thinning theorem: kept and dropped counts are independent Poisson(pμ), Poisson((1-p)μ). -/
theorem thinJoint_eq (μ p : ℝ) (k d : ℕ) :
    thinJoint μ p k d = pmf (p * μ) k * pmf ((1 - p) * μ) d := by
  unfold thinJoint pmf
  have hc : ((k + d).choose k : ℝ) = (k + d).factorial / (k.factorial * d.factorial) := by
    rw [eq_div_iff (by positivity)]
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k d)
    rw [Nat.add_sub_cancel_left] at this
    rw [← mul_assoc]; exact_mod_cast this
  rw [hc]
  have he : Real.exp (-μ) = Real.exp (-(p * μ)) * Real.exp (-((1 - p) * μ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  simp only [mul_pow]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (d.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((k + d).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem thin_kept (μ p : ℝ) (k : ℕ) : HasSum (fun d => thinJoint μ p k d) (pmf (p * μ) k) := by
  simp_rw [thinJoint_eq]
  simpa using (pmf_hasSum ((1 - p) * μ)).mul_left (pmf (p * μ) k)

theorem thin_dropped (μ p : ℝ) (d : ℕ) : HasSum (fun k => thinJoint μ p k d) (pmf ((1 - p) * μ) d) := by
  simp_rw [thinJoint_eq]
  simpa using (pmf_hasSum (p * μ)).mul_right (pmf ((1 - p) * μ) d)

/-- Independence of the kept and dropped counts: the joint law is the product of the marginals. -/
theorem thin_independent (μ p : ℝ) (k d : ℕ) :
    thinJoint μ p k d = (∑' d', thinJoint μ p k d') * (∑' k', thinJoint μ p k' d) := by
  rw [(thin_kept μ p k).tsum_eq, (thin_dropped μ p d).tsum_eq, thinJoint_eq]

theorem thinJoint_hasSum_total (μ p : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), thinJoint μ p k (n - k) = pmf μ n * (p + (1 - p)) ^ n := by
  rw [add_pow, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  unfold thinJoint
  rw [Nat.add_sub_cancel' hk']; ring

/-- Binomial law. -/
def binomPMF (n : ℕ) (p : ℝ) (k : ℕ) : ℝ := (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Binomial thinning of Poisson(μ) is Poisson(pμ) (mixture form). -/
theorem thin_mixture (μ p : ℝ) (k : ℕ) :
    HasSum (fun n => pmf μ n * binomPMF n p k) (pmf (p * μ) k) := by
  apply (hasSum_nat_add_iff' k).mp
  have h0 : ∑ i ∈ range k, pmf μ i * binomPMF i p k = 0 := by
    apply sum_eq_zero; intro i hi
    have : i.choose k = 0 := Nat.choose_eq_zero_of_lt (mem_range.mp hi)
    simp [binomPMF, this]
  rw [h0, sub_zero]
  convert thin_kept μ p k using 1
  funext d
  rw [thinJoint, binomPMF, Nat.add_sub_cancel, add_comm d k]; ring

theorem thin_kept_mean (μ p : ℝ) : ∑' k : ℕ, (k : ℝ) * (∑' d, thinJoint μ p k d) = p * μ := by
  simp_rw [(thin_kept μ p _).tsum_eq]; exact pmf_mean _

/-! ## 2. Inhomogeneous Poisson processes, time rescaling and likelihood -/

/-- Count law on (a, b] of an inhomogeneous Poisson process with compensator Λ. -/
def ippPMF (Λ : ℝ → ℝ) (a b : ℝ) (k : ℕ) : ℝ := pmf (Λ b - Λ a) k

section IPP

variable {Λ : ℝ → ℝ} {a b c : ℝ}

theorem ippPMF_void (Λ : ℝ → ℝ) (a b : ℝ) : ippPMF Λ a b 0 = Real.exp (-(Λ b - Λ a)) := pmf_zero _

theorem ippPMF_nonneg (h : Λ a ≤ Λ b) (k : ℕ) : 0 ≤ ippPMF Λ a b k := pmf_nonneg (sub_nonneg.2 h) k

theorem ippPMF_tsum (Λ : ℝ → ℝ) (a b : ℝ) : ∑' k, ippPMF Λ a b k = 1 := pmf_tsum _

theorem ippPMF_mean (Λ : ℝ → ℝ) (a b : ℝ) : ∑' k : ℕ, (k : ℝ) * ippPMF Λ a b k = Λ b - Λ a :=
  pmf_mean _

theorem ippPMF_var (Λ : ℝ → ℝ) (a b : ℝ) :
    ∑' k : ℕ, ((k : ℝ) - (Λ b - Λ a)) ^ 2 * ippPMF Λ a b k = Λ b - Λ a := pmf_var _

/-- Independent increments: the count on (a, c] is the convolution of the counts on (a, b], (b, c]. -/
theorem ippPMF_additive (Λ : ℝ → ℝ) (a b c : ℝ) (n : ℕ) :
    pconv (ippPMF Λ a b) (ippPMF Λ b c) n = ippPMF Λ a c n := by
  show pconv (pmf (Λ b - Λ a)) (pmf (Λ c - Λ b)) n = pmf (Λ c - Λ a) n
  rw [pmf_conv]; congr 1; ring

/-- A constant intensity reduces the inhomogeneous process to the homogeneous one. -/
theorem ippPMF_const (lam a b : ℝ) (k : ℕ) : ippPMF (fun s => lam * s) a b k = poisPMF lam (b - a) k := by
  rw [poisPMF_eq_pmf]; unfold ippPMF; congr 1; ring

/-- Time rescaling: the count of a unit-rate process on (Λ a, Λ b] has the same law. -/
theorem time_rescale_count (Λ : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    poisPMF 1 (Λ b - Λ a) k = ippPMF Λ a b k := by
  rw [poisPMF_eq_pmf, one_mul]; rfl

theorem time_rescale_void (Λ : ℝ → ℝ) (a b : ℝ) :
    poisPMF 1 (Λ b - Λ a) 0 = Real.exp (-(Λ b - Λ a)) := by
  rw [time_rescale_count, ippPMF_void]

/-- Finite step intensity: rate r i on a piece of length l i; the total count is Poisson(∑ r i l i). -/
theorem step_intensity_count {m : ℕ} (r l : Fin m → ℝ) :
    convList (List.ofFn fun i => pmf (r i * l i)) = pmf (∑ i, r i * l i) := by
  have := convList_pmf (List.ofFn fun i => r i * l i)
  rw [List.map_ofFn, List.sum_ofFn] at this
  exact this

/-- Compensator of a locally integrable intensity. -/
def compensator (lamf : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, lamf s

theorem hasDerivAt_compensator {lamf : ℝ → ℝ} (hf : Continuous lamf) (t : ℝ) :
    HasDerivAt (compensator lamf) (lamf t) t :=
  (hf.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem compensator_sub {lamf : ℝ → ℝ} (hf : Continuous lamf) (a b : ℝ) :
    compensator lamf b - compensator lamf a = ∫ s in a..b, lamf s := by
  unfold compensator
  exact intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

theorem ippPMF_compensator {lamf : ℝ → ℝ} (hf : Continuous lamf) (a b : ℝ) (k : ℕ) :
    ippPMF (compensator lamf) a b k = pmf (∫ s in a..b, lamf s) k := by
  unfold ippPMF; rw [compensator_sub hf]

theorem compensator_mono {lamf : ℝ → ℝ} (hf : Continuous lamf) (h0 : ∀ s, 0 ≤ lamf s) (hab : a ≤ b) :
    compensator lamf a ≤ compensator lamf b := by
  rw [← sub_nonneg, compensator_sub hf]
  exact intervalIntegral.integral_nonneg hab (fun s _ => h0 s)

/-- Derivative of the void probability in the right endpoint is minus the intensity times it. -/
theorem hasDerivAt_ipp_void {lamb : ℝ} (hΛ : HasDerivAt Λ lamb b) (a : ℝ) :
    HasDerivAt (fun b => ippPMF Λ a b 0) (-lamb * ippPMF Λ a b 0) b := by
  have e : (fun b => ippPMF Λ a b 0) = fun b => Real.exp (Λ a - Λ b) := by
    funext b; rw [ippPMF_void, neg_sub]
  rw [e, ippPMF_void, neg_sub]
  have h := (hΛ.const_sub (Λ a)).exp
  convert h using 1; ring

theorem compensator_strictMono {lamf : ℝ → ℝ} (hd : ∀ t, HasDerivAt Λ (lamf t) t)
    (hpos : ∀ t, 0 < lamf t) : StrictMono Λ :=
  strictMono_of_hasDerivAt_pos hd hpos

/-- Time rescaling: the rescaled time g = Λ⁻¹ has derivative 1 / λ, so the rescaled intensity is one. -/
theorem time_rescale_unit_rate {lamf g : ℝ → ℝ} {τ : ℝ} (hg : ContinuousAt g τ)
    (hΛ : HasDerivAt Λ (lamf (g τ)) (g τ)) (hl : lamf (g τ) ≠ 0) (hinv : ∀ᶠ y in 𝓝 τ, Λ (g y) = y) :
    HasDerivAt g (lamf (g τ))⁻¹ τ ∧ lamf (g τ) * (lamf (g τ))⁻¹ = 1 :=
  ⟨hΛ.of_local_left_inverse hg hl hinv, mul_inv_cancel₀ hl⟩

end IPP

/-- Log-likelihood of event times ts on [0, T] under intensity lamf with compensator Λ. -/
def ippLogLik (lamf Λ : ℝ → ℝ) (ts : List ℝ) (T : ℝ) : ℝ :=
  (ts.map fun s => Real.log (lamf s)).sum - (Λ T - Λ 0)

theorem exp_ippLogLik {lamf : ℝ → ℝ} (h : ∀ s, 0 < lamf s) (Λ : ℝ → ℝ) (ts : List ℝ) (T : ℝ) :
    Real.exp (ippLogLik lamf Λ ts T) = (ts.map lamf).prod * Real.exp (-(Λ T - Λ 0)) := by
  unfold ippLogLik
  rw [sub_eq_add_neg, Real.exp_add]; congr 1
  induction ts with
  | nil => simp
  | cons s ts ih => simp [Real.exp_add, ih, Real.exp_log (h s)]

/-- Log-likelihood of n events on [0, T] under a constant rate lam. -/
def hppLogLik (n T lam : ℝ) : ℝ := n * Real.log lam - lam * T

theorem ippLogLik_const (lam T : ℝ) (ts : List ℝ) :
    ippLogLik (fun _ => lam) (fun s => lam * s) ts T = hppLogLik ts.length T lam := by
  simp [ippLogLik, hppLogLik, List.map_const', List.sum_replicate, nsmul_eq_mul]

section MLE

variable {n T lam : ℝ}

/-- The MLE of a constant rate is n / T. -/
theorem hpp_mle (hn : 0 < n) (hT : 0 < T) (hl : 0 < lam) : hppLogLik n T lam ≤ hppLogLik n T (n / T) := by
  unfold hppLogLik
  have hx : 0 < lam * T / n := by positivity
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 : Real.log (lam * T / n) = Real.log lam - Real.log (n / T) := by
    rw [show lam * T / n = lam / (n / T) by field_simp, Real.log_div hl.ne' (by positivity)]
  rw [h2] at h1
  have h3 : n / T * T = n := by field_simp
  have h5 := mul_le_mul_of_nonneg_left h1 hn.le
  have h6 : n * (lam * T / n - 1) = lam * T - n := by field_simp
  rw [h3]; linarith

theorem hpp_mle_strict (hn : 0 < n) (hT : 0 < T) (hl : 0 < lam) (hne : lam ≠ n / T) :
    hppLogLik n T lam < hppLogLik n T (n / T) := by
  unfold hppLogLik
  have hx : 0 < lam * T / n := by positivity
  have hx1 : lam * T / n ≠ 1 := by
    intro h; apply hne; field_simp at h ⊢; linarith
  have h1 := Real.log_lt_sub_one_of_pos hx hx1
  have h2 : Real.log (lam * T / n) = Real.log lam - Real.log (n / T) := by
    rw [show lam * T / n = lam / (n / T) by field_simp, Real.log_div hl.ne' (by positivity)]
  rw [h2] at h1
  have h3 : n / T * T = n := by field_simp
  have h5 := mul_lt_mul_of_pos_left h1 hn
  have h6 : n * (lam * T / n - 1) = lam * T - n := by field_simp
  rw [h3]; linarith

theorem hpp_score (hl : 0 < lam) : HasDerivAt (hppLogLik n T) (n / lam - T) lam := by
  have h : HasDerivAt (hppLogLik n T) (n * lam⁻¹ - 1 * T) lam :=
    ((Real.hasDerivAt_log hl.ne').const_mul n).sub ((hasDerivAt_id' lam).mul_const T)
  convert h using 1; ring

theorem hpp_score_zero_at_mle (hn : n ≠ 0) : n / (n / T) - T = 0 := by
  field_simp; ring

theorem hpp_score_deriv (hl : lam ≠ 0) :
    HasDerivAt (fun l => n / l - T) (-(n / lam ^ 2)) lam := by
  have h := ((hasDerivAt_inv hl).const_mul n).sub_const T
  convert h using 1
  · funext l; ring
  · ring

theorem hpp_observed_info_pos (hn : 0 < n) (hl : lam ≠ 0) : -(n / lam ^ 2) < 0 := by
  have : 0 < lam ^ 2 := by positivity
  have : 0 < n / lam ^ 2 := by positivity
  linarith

theorem hppLogLik_concave (hn : 0 ≤ n) (hT : 0 ≤ T) : ConcaveOn ℝ (Set.Ioi 0) (hppLogLik n T) := by
  have h1 : ConcaveOn ℝ (Set.Ioi 0) (fun l : ℝ => n * Real.log l) := by
    simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.smul hn
  have h2 : ConvexOn ℝ (Set.Ioi 0) (fun l : ℝ => l * T) := by
    simpa [smul_eq_mul, mul_comm] using (convexOn_id (convex_Ioi (0 : ℝ))).smul hT
  exact h1.sub h2

/-- Fisher information of the rate: E[N / λ²] = T / λ when N ~ Poisson(λ T). -/
theorem hpp_fisher (hl : lam ≠ 0) :
    HasSum (fun k : ℕ => (k : ℝ) / lam ^ 2 * pmf (lam * T) k) (T / lam) := by
  convert (pmf_hasSum_mean (lam * T)).mul_left (1 / lam ^ 2) using 1
  · funext k; ring
  · field_simp

/-- The score has mean zero. -/
theorem hpp_score_mean (hl : lam ≠ 0) :
    HasSum (fun k : ℕ => ((k : ℝ) / lam - T) * pmf (lam * T) k) 0 := by
  convert ((pmf_hasSum_mean (lam * T)).mul_left (1 / lam)).sub ((pmf_hasSum (lam * T)).mul_left T) using 1
  · funext k; ring
  · field_simp; ring

/-- The variance of the score equals the Fisher information T / λ. -/
theorem hpp_score_var (hl : lam ≠ 0) :
    HasSum (fun k : ℕ => ((k : ℝ) / lam - T) ^ 2 * pmf (lam * T) k) (T / lam) := by
  convert (pmf_hasSum_var (lam * T)).mul_left (1 / lam ^ 2) using 1
  · funext k; field_simp
  · field_simp

theorem hpp_mle_unbiased (hT : T ≠ 0) :
    HasSum (fun k : ℕ => (k : ℝ) / T * pmf (lam * T) k) lam := by
  convert (pmf_hasSum_mean (lam * T)).mul_left (1 / T) using 1
  · funext k; ring
  · field_simp

/-- The MLE attains the Cramér-Rao bound λ / T = 1 / I(λ). -/
theorem hpp_mle_var (hT : T ≠ 0) :
    HasSum (fun k : ℕ => ((k : ℝ) / T - lam) ^ 2 * pmf (lam * T) k) (lam / T) := by
  convert (pmf_hasSum_var (lam * T)).mul_left (1 / T ^ 2) using 1
  · funext k; field_simp
  · field_simp

theorem hpp_cramer_rao (hl : lam ≠ 0) (hT : T ≠ 0) : lam / T = 1 / (T / lam) := by
  field_simp

end MLE

/-! ## 3b. Compound Poisson sums with a finite mark law -/

section Compound

variable {m : ℕ} (w y : Fin m → ℝ)

/-- r-th derivative of the mark MGF: ∑ w i y i ^ r exp (s y i). -/
def markMGFd (r : ℕ) (s : ℝ) : ℝ := ∑ i, w i * y i ^ r * Real.exp (s * y i)

/-- Mark moment generating function. -/
def markMGF (s : ℝ) : ℝ := ∑ i, w i * Real.exp (s * y i)

/-- Raw mark moments. -/
def markMom (r : ℕ) : ℝ := ∑ i, w i * y i ^ r

theorem markMGF_eq (s : ℝ) : markMGF w y s = markMGFd w y 0 s := by
  simp [markMGF, markMGFd]

theorem markMGFd_zero (r : ℕ) : markMGFd w y r 0 = markMom w y r := by
  simp [markMGFd, markMom]

theorem markMGF_zero {w : Fin m → ℝ} (hw : IsProbVec w) : markMGF w y 0 = 1 := by
  simp [markMGF, hw.sum_eq_one]

theorem hasDerivAt_markMGFd (r : ℕ) (s : ℝ) :
    HasDerivAt (markMGFd w y r) (markMGFd w y (r + 1) s) s := by
  have h : HasDerivAt (markMGFd w y r)
      (∑ i, w i * y i ^ r * (Real.exp (s * y i) * (1 * y i))) s :=
    HasDerivAt.fun_sum fun i _ => (((hasDerivAt_id' s).mul_const (y i)).exp).const_mul (w i * y i ^ r)
  convert h using 1
  unfold markMGFd; apply sum_congr rfl; intro i _; ring

/-- Compound Poisson cumulant generating function μ (M_Y(s) - 1). -/
def cpCGF (μ s : ℝ) : ℝ := μ * (markMGF w y s - 1)

theorem deriv_cpCGF (μ : ℝ) : deriv (cpCGF w y μ) = fun s => μ * markMGFd w y 1 s := by
  funext s
  have h := ((hasDerivAt_markMGFd w y 0 s).sub_const 1).const_mul μ
  have e : cpCGF w y μ = fun s => μ * (markMGFd w y 0 s - 1) := by
    funext s; simp [cpCGF, markMGF_eq]
  rw [e]; exact h.deriv

theorem iteratedDeriv_mul_markMGFd (μ : ℝ) (r n : ℕ) :
    iteratedDeriv n (fun s => μ * markMGFd w y r s) = fun s => μ * markMGFd w y (r + n) s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; funext s
    exact ((hasDerivAt_markMGFd w y (r + n) s).const_mul μ).deriv

/-- The (n+1)-st cumulant of a compound Poisson sum is μ times the (n+1)-st raw mark moment. -/
theorem cp_cumulant (μ : ℝ) (n : ℕ) : iteratedDeriv (n + 1) (cpCGF w y μ) 0 = μ * markMom w y (n + 1) := by
  rw [iteratedDeriv_succ', deriv_cpCGF, iteratedDeriv_mul_markMGFd, add_comm 1 n]
  show μ * markMGFd w y (n + 1) 0 = _
  rw [markMGFd_zero]

theorem cp_mean (μ : ℝ) : iteratedDeriv 1 (cpCGF w y μ) 0 = μ * markMom w y 1 := cp_cumulant w y μ 0
theorem cp_variance (μ : ℝ) : iteratedDeriv 2 (cpCGF w y μ) 0 = μ * markMom w y 2 := cp_cumulant w y μ 1
theorem cp_third (μ : ℝ) : iteratedDeriv 3 (cpCGF w y μ) 0 = μ * markMom w y 3 := cp_cumulant w y μ 2

/-- Compound Poisson MGF by conditioning on the count: ∑ P(N = n) M_Y(s)^n = exp (μ (M_Y(s) - 1)). -/
theorem cp_mgf (μ s : ℝ) :
    HasSum (fun n : ℕ => pmf μ n * markMGF w y s ^ n) (Real.exp (cpCGF w y μ s)) := by
  convert pmf_hasSum_pgf μ (markMGF w y s) using 1
  · funext n; ring
  · rfl

/-- Wald identity: E[S] = E[N] m1. -/
theorem cp_wald (μ : ℝ) :
    HasSum (fun n : ℕ => pmf μ n * (n * markMom w y 1)) (μ * markMom w y 1) := by
  convert (pmf_hasSum_mean μ).mul_right (markMom w y 1) using 1
  funext n; ring

/-- Law of total variance: E[N (m2 - m1²)] + Var(N m1) = μ m2. -/
theorem cp_total_variance (μ : ℝ) :
    HasSum (fun n : ℕ => pmf μ n * (n * (markMom w y 2 - markMom w y 1 ^ 2) +
      ((n : ℝ) * markMom w y 1 - μ * markMom w y 1) ^ 2)) (μ * markMom w y 2) := by
  convert ((pmf_hasSum_mean μ).mul_left (markMom w y 2 - markMom w y 1 ^ 2)).add
    ((pmf_hasSum_var μ).mul_left (markMom w y 1 ^ 2)) using 1
  · funext n; ring
  · ring

variable {w}

theorem markVar_eq (hw : IsProbVec w) :
    ∑ i, w i * (y i - markMom w y 1) ^ 2 = markMom w y 2 - markMom w y 1 ^ 2 := by
  have e : ∀ i, w i * (y i - markMom w y 1) ^ 2 =
      w i * y i ^ 2 - 2 * markMom w y 1 * (w i * y i ^ 1) + markMom w y 1 ^ 2 * w i := fun i => by ring
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    hw.sum_eq_one]
  unfold markMom; ring

/-- Jensen / Cauchy-Schwarz for the mark law: m1² ≤ m2. -/
theorem markMom_sq_le (hw : IsProbVec w) : markMom w y 1 ^ 2 ≤ markMom w y 2 := by
  have : 0 ≤ ∑ i, w i * (y i - markMom w y 1) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hw.nonneg i) (sq_nonneg _)
  rw [markVar_eq y hw] at this; linarith

/-- Compound Poisson index of dispersion m2 / m1 is at least m1. -/
theorem cp_dispersion_ge (hw : IsProbVec w) (h1 : 0 < markMom w y 1) (μ : ℝ) (hμ : μ ≠ 0) :
    markMom w y 1 ≤ (μ * markMom w y 2) / (μ * markMom w y 1) := by
  rw [mul_div_mul_left _ _ hμ, le_div_iff₀ h1]
  nlinarith [markMom_sq_le y hw]

theorem cp_overdispersed (h1 : 0 < markMom w y 1) (μ : ℝ) (hμ : μ ≠ 0) :
    1 < (μ * markMom w y 2) / (μ * markMom w y 1) ↔ markMom w y 1 < markMom w y 2 := by
  rw [mul_div_mul_left _ _ hμ, one_lt_div h1]

/-- Integer-valued marks y i ≥ 1 give a dispersion index at least one. -/
theorem cp_dispersion_ge_one (hw : IsProbVec w) (hy : ∀ i, 1 ≤ y i) (h1 : 0 < markMom w y 1) (μ : ℝ)
    (hμ : μ ≠ 0) : 1 ≤ (μ * markMom w y 2) / (μ * markMom w y 1) := by
  rw [mul_div_mul_left _ _ hμ, one_le_div h1]
  unfold markMom
  apply sum_le_sum; intro i _
  have := hw.nonneg i
  have hyi := hy i
  have : y i ^ 1 ≤ y i ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left this (hw.nonneg i)

end Compound

/-! ## 4. Campbell's theorem and the Laplace functional on a finite site space -/

section Campbell

variable {m : ℕ} (lam f g : Fin m → ℝ)

/-- First-order Campbell formula: E[∑ f(x) N(x)] = ∑ f(x) λ(x). -/
theorem campbell_mean : ∑ x, f x * (∑' n : ℕ, (n : ℝ) * pmf (lam x) n) = ∑ x, f x * lam x := by
  simp_rw [pmf_mean]

/-- Second-order Campbell formula: Var(∑ f(x) N(x)) = ∑ f(x)² λ(x) for independent sites. -/
theorem campbell_var :
    ∑ x, f x ^ 2 * (∑' n : ℕ, ((n : ℝ) - lam x) ^ 2 * pmf (lam x) n) = ∑ x, f x ^ 2 * lam x := by
  simp_rw [pmf_var]

/-- Laplace transform of a single Poisson count. -/
theorem pmf_laplace (μ c : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-(c * n)) * pmf μ n) (Real.exp (-((1 - Real.exp (-c)) * μ))) := by
  convert pmf_hasSum_mgf μ (-c) using 1
  · funext n; ring_nf
  · congr 1; ring

/-- Laplace functional of a Poisson process with intensity λ on finitely many sites. -/
def laplaceFn (f : Fin m → ℝ) : ℝ := Real.exp (-∑ x, (1 - Real.exp (-f x)) * lam x)

/-- The Laplace functional is the product of the site Laplace transforms. -/
theorem laplaceFn_eq_prod :
    ∏ x, (∑' n : ℕ, Real.exp (-(f x * n)) * pmf (lam x) n) = laplaceFn lam f := by
  simp_rw [(pmf_laplace _ _).tsum_eq]
  rw [laplaceFn, ← Real.exp_sum, ← sum_neg_distrib]

theorem laplaceFn_pos : 0 < laplaceFn lam f := Real.exp_pos _

theorem laplaceFn_le_one {lam f : Fin m → ℝ} (hl : ∀ x, 0 ≤ lam x) (hf : ∀ x, 0 ≤ f x) :
    laplaceFn lam f ≤ 1 := by
  rw [laplaceFn, Real.exp_le_one_iff, neg_nonpos]
  apply sum_nonneg; intro x _
  have : Real.exp (-f x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hf x])
  exact mul_nonneg (by linarith) (hl x)

theorem laplaceFn_zero : laplaceFn lam 0 = 1 := by simp [laplaceFn]

/-- Monotonicity: larger test functions give smaller Laplace functionals. -/
theorem laplaceFn_anti {lam f g : Fin m → ℝ} (hl : ∀ x, 0 ≤ lam x) (hfg : ∀ x, f x ≤ g x) :
    laplaceFn lam g ≤ laplaceFn lam f := by
  unfold laplaceFn
  apply Real.exp_le_exp.2
  rw [neg_le_neg_iff]
  apply sum_le_sum; intro x _
  have : Real.exp (-g x) ≤ Real.exp (-f x) := Real.exp_le_exp.2 (by linarith [hfg x])
  exact mul_le_mul_of_nonneg_right (by linarith) (hl x)

/-- Superposition in Laplace form: L_{λ₁ + λ₂} = L_{λ₁} L_{λ₂}. -/
theorem laplaceFn_add_intensity (lam₁ lam₂ : Fin m → ℝ) :
    laplaceFn (lam₁ + lam₂) f = laplaceFn lam₁ f * laplaceFn lam₂ f := by
  unfold laplaceFn
  rw [← Real.exp_add]; congr 1
  simp only [Pi.add_apply, mul_add, sum_add_distrib, neg_add]

/-- Laplace functional of c · 1_A. -/
theorem laplaceFn_indicator (A : Finset (Fin m)) (c : ℝ) :
    laplaceFn lam (fun x => if x ∈ A then c else 0) = Real.exp (-((1 - Real.exp (-c)) * ∑ x ∈ A, lam x)) := by
  unfold laplaceFn
  congr 2
  rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ A)]
  have h2 : ∑ x ∈ univ.filter (fun x => x ∉ A), (1 - Real.exp (-(if x ∈ A then c else 0))) * lam x = 0 := by
    apply sum_eq_zero; intro x hx
    simp only [mem_filter] at hx
    simp [hx.2]
  rw [h2, add_zero, filter_mem_eq_inter, univ_inter]
  apply sum_congr rfl; intro x hx; simp [hx]

/-- Void probability recovered from the Laplace functional as c → ∞. -/
theorem laplaceFn_void_limit (A : Finset (Fin m)) :
    Tendsto (fun c => laplaceFn lam (fun x => if x ∈ A then c else 0)) atTop
      (𝓝 (Real.exp (-∑ x ∈ A, lam x))) := by
  simp_rw [laplaceFn_indicator]
  have h : Tendsto (fun c : ℝ => Real.exp (-c)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 : Tendsto (fun c : ℝ => -((1 - Real.exp (-c)) * ∑ x ∈ A, lam x)) atTop
      (𝓝 (-((1 - 0) * ∑ x ∈ A, lam x))) :=
    ((tendsto_const_nhds.sub h).mul_const _).neg
  rw [sub_zero, one_mul] at h2
  exact (Real.continuous_exp.tendsto _).comp h2

/-- The void probability of A is the product of the site void probabilities. -/
theorem void_prob_prod (A : Finset (Fin m)) :
    ∏ x ∈ A, pmf (lam x) 0 = Real.exp (-∑ x ∈ A, lam x) := by
  simp_rw [pmf_zero]; rw [← Real.exp_sum, sum_neg_distrib]

/-- Cumulant functional log E exp (θ ∑ f(x) N(x)). -/
def campbellK (θ : ℝ) : ℝ := ∑ x, lam x * (Real.exp (θ * f x) - 1)

theorem campbellK_eq_sum_cgf (θ : ℝ) : campbellK lam f θ = ∑ x, poisCGF (lam x) (θ * f x) := rfl

theorem campbellK_eq_log_mgf (θ : ℝ) :
    campbellK lam f θ = Real.log (∏ x, ∑' n : ℕ, Real.exp (θ * f x * n) * pmf (lam x) n) := by
  simp_rw [(pmf_hasSum_mgf _ _).tsum_eq]
  rw [← Real.exp_sum, Real.log_exp]
  unfold campbellK; apply sum_congr rfl; intro x _; ring

theorem hasDerivAt_campbellK (θ : ℝ) :
    HasDerivAt (campbellK lam f) (∑ x, lam x * f x * Real.exp (θ * f x)) θ := by
  have h : HasDerivAt (campbellK lam f)
      (∑ x, lam x * (Real.exp (θ * f x) * (1 * f x))) θ :=
    HasDerivAt.fun_sum fun x _ => ((((hasDerivAt_id' θ).mul_const (f x)).exp).sub_const 1).const_mul (lam x)
  convert h using 1
  apply sum_congr rfl; intro x _; ring

theorem hasDerivAt_campbellK_deriv (θ : ℝ) :
    HasDerivAt (fun θ => ∑ x, lam x * f x * Real.exp (θ * f x)) (∑ x, lam x * f x ^ 2 * Real.exp (θ * f x)) θ := by
  have h : HasDerivAt (fun θ => ∑ x, lam x * f x * Real.exp (θ * f x))
      (∑ x, lam x * f x * (Real.exp (θ * f x) * (1 * f x))) θ :=
    HasDerivAt.fun_sum fun x _ => (((hasDerivAt_id' θ).mul_const (f x)).exp).const_mul (lam x * f x)
  convert h using 1
  apply sum_congr rfl; intro x _; ring

/-- Campbell's first-order formula from the cumulant functional. -/
theorem campbell_first_cumulant : deriv (campbellK lam f) 0 = ∑ x, f x * lam x := by
  rw [(hasDerivAt_campbellK lam f 0).deriv]
  apply sum_congr rfl; intro x _; simp; ring

/-- Campbell's second-order formula: the second cumulant is ∑ f² λ. -/
theorem campbell_second_cumulant : deriv (deriv (campbellK lam f)) 0 = ∑ x, f x ^ 2 * lam x := by
  have e : deriv (campbellK lam f) = fun θ => ∑ x, lam x * f x * Real.exp (θ * f x) := by
    funext θ; exact (hasDerivAt_campbellK lam f θ).deriv
  rw [e, (hasDerivAt_campbellK_deriv lam f 0).deriv]
  apply sum_congr rfl; intro x _; simp; ring

/-- Covariance by polarization: Cov(∑ f N, ∑ g N) = ∑ f g λ. -/
theorem campbell_cov :
    ((∑ x, (f x + g x) ^ 2 * lam x) - (∑ x, f x ^ 2 * lam x) - (∑ x, g x ^ 2 * lam x)) / 2 =
      ∑ x, f x * g x * lam x := by
  rw [← sum_sub_distrib, ← sum_sub_distrib, sum_div]
  apply sum_congr rfl; intro x _; ring

theorem campbell_var_nonneg {lam : Fin m → ℝ} (hl : ∀ x, 0 ≤ lam x) (f : Fin m → ℝ) :
    0 ≤ ∑ x, f x ^ 2 * lam x :=
  sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hl x)

end Campbell

/-! ## 5. Renewal theory and the inspection paradox -/

section RenewalMoments

variable {m1 m2 : ℝ}

/-- Mean equilibrium residual life E[X²] / (2 E[X]). -/
def resMean (m1 m2 : ℝ) : ℝ := m2 / (2 * m1)

/-- Mean length of the interval covering a typical inspection time, E[X²] / E[X]. -/
def spread (m1 m2 : ℝ) : ℝ := m2 / m1

/-- Squared coefficient of variation (E[X²] - E[X]²) / E[X]². -/
def cvSq (m1 m2 : ℝ) : ℝ := (m2 - m1 ^ 2) / m1 ^ 2

theorem m2_eq_cv (h : m1 ≠ 0) : m2 = m1 ^ 2 * (1 + cvSq m1 m2) := by
  unfold cvSq; field_simp; ring

theorem resMean_eq_cv (h : m1 ≠ 0) : resMean m1 m2 = m1 / 2 * (1 + cvSq m1 m2) := by
  unfold resMean cvSq; field_simp; ring

theorem spread_eq_cv (h : m1 ≠ 0) : spread m1 m2 = m1 * (1 + cvSq m1 m2) := by
  unfold spread cvSq; field_simp; ring

theorem spread_eq_two_resMean (h : m1 ≠ 0) : spread m1 m2 = 2 * resMean m1 m2 := by
  unfold spread resMean; field_simp

theorem cvSq_nonneg (hv : m1 ^ 2 ≤ m2) : 0 ≤ cvSq m1 m2 := by
  unfold cvSq; apply div_nonneg <;> nlinarith

/-- Mean residual life is at least half the mean interval. -/
theorem resMean_ge (h : 0 < m1) (hv : m1 ^ 2 ≤ m2) : m1 / 2 ≤ resMean m1 m2 := by
  unfold resMean; rw [le_div_iff₀ (by positivity)]; nlinarith

theorem resMean_eq_half_iff (h : 0 < m1) : resMean m1 m2 = m1 / 2 ↔ m2 = m1 ^ 2 := by
  unfold resMean
  rw [div_eq_iff (by positivity)]
  constructor <;> intro h' <;> nlinarith

/-- Inspection paradox: the inspected interval is at least as long as a typical one. -/
theorem spread_ge (h : 0 < m1) (hv : m1 ^ 2 ≤ m2) : m1 ≤ spread m1 m2 := by
  unfold spread; rw [le_div_iff₀ h]; nlinarith

/-- Strict inspection paradox exactly when the inter-arrival variance is positive. -/
theorem spread_gt_iff (h : 0 < m1) : m1 < spread m1 m2 ↔ m1 ^ 2 < m2 := by
  unfold spread; rw [lt_div_iff₀ h]; constructor <;> intro h' <;> nlinarith

theorem resMean_eq_mean_iff (h : 0 < m1) : resMean m1 m2 = m1 ↔ cvSq m1 m2 = 1 := by
  rw [resMean_eq_cv h.ne']
  constructor
  · intro h'; have : m1 / 2 * (1 + cvSq m1 m2) = m1 / 2 * 2 := by rw [h']; ring
    have h2 : m1 / 2 ≠ 0 := by positivity
    have := mul_left_cancel₀ h2 this; linarith
  · intro h'; rw [h']; ring

/-- Elementary renewal rate for deterministic inter-arrivals: N(t) / t → 1 / μ. -/
theorem renewal_rate_deterministic {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ => (⌊t / μ⌋₊ : ℝ) / t) atTop (𝓝 (1 / μ)) := by
  have h1 : Tendsto (fun t : ℝ => t / μ) atTop atTop := tendsto_id.atTop_div_const hμ
  have h2 := (tendsto_nat_floor_div_atTop.comp h1).mul_const (1 / μ)
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : t ≠ 0 := ht.ne'
  have hμ' : μ ≠ 0 := hμ.ne'
  simp only [Function.comp]
  field_simp

/-- Renewal-reward rate for deterministic cycles: total reward / t → R / μ. -/
theorem renewal_reward_deterministic {μ : ℝ} (hμ : 0 < μ) (R : ℝ) :
    Tendsto (fun t : ℝ => (⌊t / μ⌋₊ : ℝ) * R / t) atTop (𝓝 (R / μ)) := by
  have h := (renewal_rate_deterministic hμ).mul_const R
  rw [show 1 / μ * R = R / μ by ring] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  ring

/-- Asymptotic renewal variance rate σ² / μ³. -/
def renewalVarRate (σ2 μ : ℝ) : ℝ := σ2 / μ ^ 3

/-- Asymptotic Fano factor of a renewal process: variance rate over mean rate. -/
def renewalFano (σ2 μ : ℝ) : ℝ := renewalVarRate σ2 μ / (1 / μ)

theorem renewalFano_eq (hμ : μ ≠ 0) (σ2 : ℝ) : renewalFano σ2 μ = σ2 / μ ^ 2 := by
  unfold renewalFano renewalVarRate; field_simp

theorem renewalFano_eq_cvSq (hμ : m1 ≠ 0) : renewalFano (m2 - m1 ^ 2) m1 = cvSq m1 m2 := by
  rw [renewalFano_eq hμ]; rfl

theorem renewalFano_lt_one_iff {σ2 μ : ℝ} (hμ : 0 < μ) : renewalFano σ2 μ < 1 ↔ σ2 < μ ^ 2 := by
  rw [renewalFano_eq hμ.ne', div_lt_one (by positivity)]

theorem renewalFano_eq_one_iff {σ2 μ : ℝ} (hμ : 0 < μ) : renewalFano σ2 μ = 1 ↔ σ2 = μ ^ 2 := by
  rw [renewalFano_eq hμ.ne', div_eq_one_iff_eq (by positivity)]

theorem renewalFano_gt_one_iff {σ2 μ : ℝ} (hμ : 0 < μ) : 1 < renewalFano σ2 μ ↔ μ ^ 2 < σ2 := by
  rw [renewalFano_eq hμ.ne', one_lt_div (by positivity)]

end RenewalMoments

section DiscreteRenewal

variable {m : ℕ} {w : Fin m → ℝ} (x : Fin m → ℝ)

/-- Mean of a finite inter-arrival law. -/
def ia1 (w x : Fin m → ℝ) : ℝ := ∑ i, w i * x i

/-- Second moment of a finite inter-arrival law. -/
def ia2 (w x : Fin m → ℝ) : ℝ := ∑ i, w i * x i ^ 2

theorem ia_var_eq (hw : IsProbVec w) : ∑ i, w i * (x i - ia1 w x) ^ 2 = ia2 w x - ia1 w x ^ 2 := by
  have e : ∀ i, w i * (x i - ia1 w x) ^ 2 = w i * x i ^ 2 - 2 * ia1 w x * (w i * x i) + ia1 w x ^ 2 * w i :=
    fun i => by ring
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hw.sum_eq_one]
  unfold ia1 ia2; ring

theorem ia_sq_le (hw : IsProbVec w) : ia1 w x ^ 2 ≤ ia2 w x := by
  have : 0 ≤ ∑ i, w i * (x i - ia1 w x) ^ 2 := sum_nonneg fun i _ => mul_nonneg (hw.nonneg i) (sq_nonneg _)
  rw [ia_var_eq x hw] at this; linarith

theorem ia1_pos (hw : IsProbVec w) (hx : ∀ i, 0 < x i) : 0 < ia1 w x := by
  obtain ⟨k, hk⟩ := hw.exists_pos
  exact sum_pos' (fun i _ => mul_nonneg (hw.nonneg i) (hx i).le) ⟨k, mem_univ _, mul_pos hk (hx k)⟩

/-- Zero variance iff the law is deterministic on its support. -/
theorem ia_var_zero_iff (hw : IsProbVec w) :
    ia2 w x = ia1 w x ^ 2 ↔ ∀ i, w i = 0 ∨ x i = ia1 w x := by
  rw [← sub_eq_zero, ← ia_var_eq x hw,
    sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw.nonneg i) (sq_nonneg _)]
  simp only [mem_univ, true_implies, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero]

theorem discrete_resMean_ge (hw : IsProbVec w) (hx : ∀ i, 0 < x i) :
    ia1 w x / 2 ≤ resMean (ia1 w x) (ia2 w x) :=
  resMean_ge (ia1_pos x hw hx) (ia_sq_le x hw)

/-- Equality in the residual-life bound holds iff inter-arrivals are deterministic. -/
theorem discrete_resMean_eq_half_iff (hw : IsProbVec w) (hx : ∀ i, 0 < x i) :
    resMean (ia1 w x) (ia2 w x) = ia1 w x / 2 ↔ ∀ i, w i = 0 ∨ x i = ia1 w x := by
  rw [resMean_eq_half_iff (ia1_pos x hw hx), ia_var_zero_iff x hw]

theorem discrete_inspection_paradox (hw : IsProbVec w) (hx : ∀ i, 0 < x i) :
    ia1 w x ≤ spread (ia1 w x) (ia2 w x) :=
  spread_ge (ia1_pos x hw hx) (ia_sq_le x hw)

/-- Size-biased weights w i x i / μ form a probability vector (law of the inspected interval). -/
theorem sizeBiased_prob (hw : IsProbVec w) (hx : ∀ i, 0 < x i) :
    IsProbVec (fun i => w i * x i / ia1 w x) := by
  have hμ := ia1_pos x hw hx
  refine ⟨fun i => div_nonneg (mul_nonneg (hw.nonneg i) (hx i).le) hμ.le, ?_⟩
  rw [← sum_div]; exact div_self hμ.ne'

theorem sizeBiased_mean (w : Fin m → ℝ) :
    ∑ i, (w i * x i / ia1 w x) * x i = spread (ia1 w x) (ia2 w x) := by
  unfold spread ia2
  rw [sum_div]; apply sum_congr rfl; intro i _; ring

/-- The equilibrium density (1 - F(s)) / μ integrates to one: ∑ w i ∫₀^{x i} 1/μ = 1. -/
theorem eq_density_total (hw : IsProbVec w) (hx : ∀ i, 0 < x i) :
    ∑ i, w i * (∫ _ in (0 : ℝ)..x i, 1 / ia1 w x) = 1 := by
  have hμ := (ia1_pos x hw hx).ne'
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have : ∑ i, w i * (x i * (1 / ia1 w x)) = (∑ i, w i * x i) * (1 / ia1 w x) := by
    rw [sum_mul]; apply sum_congr rfl; intro i _; ring
  rw [this]; exact mul_one_div_cancel hμ

/-- Mean of the equilibrium residual life: ∑ w i ∫₀^{x i} s / μ ds = E[X²] / (2 μ). -/
theorem eq_density_mean (w : Fin m → ℝ) :
    ∑ i, w i * (∫ s in (0 : ℝ)..x i, s / ia1 w x) = resMean (ia1 w x) (ia2 w x) := by
  simp only [intervalIntegral.integral_div, integral_id]
  unfold resMean ia2
  rw [sum_div]; apply sum_congr rfl; intro i _; ring

end DiscreteRenewal

/-! ### Exponential and Erlang inter-arrivals -/

section Erlang

variable {lam : ℝ}

/-- Survival function of the exponential law. -/
def expSurv (lam t : ℝ) : ℝ := Real.exp (-lam * t)

theorem expSurv_memoryless (lam s t : ℝ) : expSurv lam (t + s) = expSurv lam t * expSurv lam s := by
  unfold expSurv; rw [← Real.exp_add]; ring_nf

theorem expSurv_conditional (lam s t : ℝ) : expSurv lam (t + s) / expSurv lam t = expSurv lam s := by
  rw [expSurv_memoryless]; unfold expSurv
  rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- The exponential hazard rate is constant. -/
theorem exp_hazard (lam t : ℝ) : erlangPDF 0 lam t / expSurv lam t = lam := by
  rw [erlangPDF_eq]; unfold expSurv
  field_simp
  simp

theorem expSurv_integral (hl : 0 < lam) : ∫ t in Set.Ioi (0 : ℝ), expSurv lam t = 1 / lam := by
  unfold expSurv
  rw [integral_exp_mul_Ioi (neg_lt_zero.2 hl) 0]; simp

/-- Moments of the Erlang(n + 1, lam) law: ∫ t^j f = (n + j)! / (n! lam^j). -/
theorem erlang_moment (n j : ℕ) (hl : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ j * erlangPDF n lam t =
      ((n + j).factorial : ℝ) / ((n.factorial : ℝ) * lam ^ j) := by
  have e : ∀ t : ℝ, t ^ j * erlangPDF n lam t = lam ^ (n + 1) / n.factorial *
      (t ^ (((n + j + 1 : ℕ) : ℝ) - 1) * Real.exp (-(lam * t))) := by
    intro t
    rw [show (((n + j + 1 : ℕ) : ℝ) - 1) = ((n + j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      erlangPDF_eq, neg_mul]
    ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hl]
  have hg : Real.Gamma ((n + j + 1 : ℕ) : ℝ) = ((n + j).factorial : ℝ) := by
    rw [show ((n + j + 1 : ℕ) : ℝ) = ((n + j : ℕ) : ℝ) + 1 by push_cast; ring]
    exact Real.Gamma_nat_eq_factorial _
  rw [hg, Real.rpow_natCast, div_pow, one_pow]
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : lam ≠ 0 := hl.ne'
  field_simp
  ring

theorem erlang_total (n : ℕ) (hl : 0 < lam) : ∫ t in Set.Ioi (0 : ℝ), erlangPDF n lam t = 1 := by
  have := erlang_moment n 0 hl
  simp only [pow_zero, one_mul, add_zero, mul_one] at this
  rw [this, div_self (by positivity)]

/-- Erlang(k, lam) mean k / lam (with k = n + 1). -/
theorem erlang_mean (n : ℕ) (hl : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), t * erlangPDF n lam t = ((n : ℝ) + 1) / lam := by
  have := erlang_moment n 1 hl
  simp only [pow_one] at this
  rw [this, Nat.factorial_succ]; push_cast
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem erlang_second (n : ℕ) (hl : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * erlangPDF n lam t = ((n : ℝ) + 1) * ((n : ℝ) + 2) / lam ^ 2 := by
  rw [erlang_moment n 2 hl, show n + 2 = n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Erlang(k, lam) variance k / lam². -/
theorem erlang_var (n : ℕ) (hl : 0 < lam) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * erlangPDF n lam t) - (∫ t in Set.Ioi (0 : ℝ), t * erlangPDF n lam t) ^ 2 =
      ((n : ℝ) + 1) / lam ^ 2 := by
  rw [erlang_second n hl, erlang_mean n hl]
  field_simp; ring

/-- Erlang(k) squared coefficient of variation 1 / k. -/
theorem erlang_cvSq (n : ℕ) (hl : 0 < lam) :
    cvSq (((n : ℝ) + 1) / lam) (((n : ℝ) + 1) * ((n : ℝ) + 2) / lam ^ 2) = 1 / ((n : ℝ) + 1) := by
  unfold cvSq; field_simp; ring

/-- Erlang(k) mean residual life (k + 1) / (2 lam). -/
theorem erlang_resMean (n : ℕ) (hl : 0 < lam) :
    resMean (((n : ℝ) + 1) / lam) (((n : ℝ) + 1) * ((n : ℝ) + 2) / lam ^ 2) = ((n : ℝ) + 2) / (2 * lam) := by
  unfold resMean; field_simp

/-- Exponential inter-arrivals: the mean residual life equals the mean (memorylessness). -/
theorem exp_resMean (hl : 0 < lam) : resMean (1 / lam) (2 / lam ^ 2) = 1 / lam := by
  unfold resMean; field_simp

theorem exp_moments (hl : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), t * erlangPDF 0 lam t = 1 / lam ∧
      ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * erlangPDF 0 lam t = 2 / lam ^ 2 := by
  constructor
  · simpa using erlang_mean 0 hl
  · rw [erlang_second 0 hl]; norm_num

theorem exp_cvSq (hl : 0 < lam) : cvSq (1 / lam) (2 / lam ^ 2) = 1 := by
  unfold cvSq; field_simp; ring

theorem exp_renewalFano (hl : 0 < lam) : renewalFano (1 / lam ^ 2) (1 / lam) = 1 := by
  rw [renewalFano_eq (by positivity)]; field_simp

/-- Erlang(k) renewal processes are sub-Poisson: Fano factor 1 / k. -/
theorem erlang_renewalFano (n : ℕ) (hl : 0 < lam) :
    renewalFano (((n : ℝ) + 1) / lam ^ 2) (((n : ℝ) + 1) / lam) = 1 / ((n : ℝ) + 1) := by
  rw [renewalFano_eq (by positivity)]; field_simp

theorem erlang_regular (n : ℕ) (hl : 0 < lam) :
    renewalFano (((n : ℝ) + 2) / lam ^ 2) (((n : ℝ) + 2) / lam) < 1 := by
  rw [renewalFano_eq (by positivity), div_lt_one (by positivity)]
  rw [div_pow, div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith

end Erlang

/-! ## 6. Linear Hawkes processes with exponential kernel -/

section Hawkes

variable {μ α β n : ℝ}

/-- Branching ratio of the kernel α e^{-β t}. -/
def branchRatio (α β : ℝ) : ℝ := α / β

theorem branchRatio_integral (hβ : 0 < β) :
    ∫ t in Set.Ioi (0 : ℝ), α * Real.exp (-β * t) = branchRatio α β := by
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hβ) 0]
  unfold branchRatio; simp; ring

theorem branchRatio_nonneg (hα : 0 ≤ α) (hβ : 0 < β) : 0 ≤ branchRatio α β := div_nonneg hα hβ.le

/-- Subcriticality n < 1 is exactly α < β. -/
theorem branchRatio_lt_one_iff (hβ : 0 < β) : branchRatio α β < 1 ↔ α < β := div_lt_one hβ

/-- Stationary mean intensity μ / (1 - n). -/
def hawkesRate (μ n : ℝ) : ℝ := μ / (1 - n)

theorem hawkesRate_fixed_point (hn : n < 1) : hawkesRate μ n = μ + n * hawkesRate μ n := by
  unfold hawkesRate
  have : 1 - n ≠ 0 := by linarith
  field_simp; ring

theorem hawkesRate_unique (hn : n < 1) {l : ℝ} (hl : l = μ + n * l) : l = hawkesRate μ n := by
  unfold hawkesRate
  have : 1 - n ≠ 0 := by linarith
  rw [eq_div_iff this]; linarith

theorem hawkesRate_pos (hμ : 0 < μ) (hn : n < 1) : 0 < hawkesRate μ n :=
  div_pos hμ (by linarith)

theorem hawkesRate_ge (hμ : 0 ≤ μ) (h0 : 0 ≤ n) (hn : n < 1) : μ ≤ hawkesRate μ n := by
  unfold hawkesRate; rw [le_div_iff₀ (by linarith)]; nlinarith

theorem hawkesRate_zero (μ : ℝ) : hawkesRate μ 0 = μ := by simp [hawkesRate]

theorem hawkesRate_strictMono_mu (hn : n < 1) : StrictMono (fun μ => hawkesRate μ n) := by
  intro a b hab
  exact div_lt_div_of_pos_right hab (by linarith)

theorem hawkesRate_strictMono_n (hμ : 0 < μ) {n₁ n₂ : ℝ} (h12 : n₁ < n₂) (h2 : n₂ < 1) :
    hawkesRate μ n₁ < hawkesRate μ n₂ := by
  unfold hawkesRate
  exact div_lt_div_of_pos_left hμ (by linarith) (by linarith)

/-- The stationary rate blows up as the branching ratio approaches one. -/
theorem hawkesRate_blowup (hμ : 0 < μ) : Tendsto (fun n => hawkesRate μ n) (𝓝[<] 1) atTop := by
  have hc : Tendsto (fun n : ℝ => 1 - n) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto (fun n : ℝ => 1 - n) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun n : ℝ => 1 - n) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc
      (by filter_upwards [self_mem_nhdsWithin] with n hn; exact Set.mem_Ioi.2 (sub_pos.2 (Set.mem_Iio.1 hn)))
  have h2 := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop hμ
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  simp [hawkesRate, div_eq_mul_inv]

/-- Galton-Watson cluster: expected cluster size ∑ n^k = 1 / (1 - n). -/
theorem cluster_size (h0 : 0 ≤ n) (hn : n < 1) : HasSum (fun k : ℕ => n ^ k) (1 / (1 - n)) := by
  rw [one_div]; exact hasSum_geometric_of_lt_one h0 hn

/-- Expected number of descendants of an immigrant: n / (1 - n). -/
theorem cluster_offspring (h0 : 0 ≤ n) (hn : n < 1) :
    HasSum (fun k : ℕ => n ^ (k + 1)) (n / (1 - n)) := by
  have := (cluster_size h0 hn).mul_left n
  convert this using 1
  · funext k; ring
  · ring

theorem hawkesRate_eq_cluster (μ n : ℝ) : hawkesRate μ n = μ * (1 / (1 - n)) := by
  unfold hawkesRate; ring

/-- Variance of the total cluster size for Poisson(n) offspring. -/
def clusterVar (n : ℝ) : ℝ := n / (1 - n) ^ 3

/-- Total progeny variance recursion V = n V + Var(offspring) E[S]² with Var(offspring) = n. -/
theorem clusterVar_recursion (hn : n < 1) :
    clusterVar n = n * clusterVar n + n * (1 / (1 - n)) ^ 2 := by
  unfold clusterVar
  have : 1 - n ≠ 0 := by linarith
  field_simp; ring

theorem clusterVar_unique (hn : n < 1) {V : ℝ} (hV : V = n * V + n * (1 / (1 - n)) ^ 2) :
    V = clusterVar n := by
  unfold clusterVar
  have h : 1 - n ≠ 0 := by linarith
  have h2 : V * (1 - n) = n * (1 / (1 - n)) ^ 2 := by linarith
  rw [eq_div_iff (pow_ne_zero 3 h)]
  field_simp at h2 ⊢
  nlinarith [h2]

/-- Asymptotic variance rate of the Hawkes count: Var(N(t)) / t → μ / (1 - n)³. -/
def hawkesVarRate (μ n : ℝ) : ℝ := μ / (1 - n) ^ 3

theorem hawkesVarRate_eq (hn : n < 1) : hawkesVarRate μ n = hawkesRate μ n / (1 - n) ^ 2 := by
  unfold hawkesVarRate hawkesRate
  have : 1 - n ≠ 0 := by linarith
  field_simp

/-- Poisson cluster form: the variance rate is μ E[S²] with E[S²] = Var(S) + E[S]². -/
theorem hawkesVarRate_cluster (hn : n < 1) :
    hawkesVarRate μ n = μ * (clusterVar n + (1 / (1 - n)) ^ 2) := by
  unfold hawkesVarRate clusterVar
  have : 1 - n ≠ 0 := by linarith
  field_simp; ring

/-- Asymptotic Fano factor of a Hawkes process. -/
def hawkesFano (μ n : ℝ) : ℝ := hawkesVarRate μ n / hawkesRate μ n

theorem hawkesFano_eq (hμ : μ ≠ 0) (hn : n < 1) : hawkesFano μ n = 1 / (1 - n) ^ 2 := by
  unfold hawkesFano hawkesVarRate hawkesRate
  have : 1 - n ≠ 0 := by linarith
  field_simp

theorem hawkesFano_ge_one (hμ : μ ≠ 0) (h0 : 0 ≤ n) (hn : n < 1) : 1 ≤ hawkesFano μ n := by
  rw [hawkesFano_eq hμ hn, le_div_iff₀ (by nlinarith)]; nlinarith

/-- Clustering: strict overdispersion exactly when the branching ratio is positive. -/
theorem hawkesFano_gt_one_iff (hμ : μ ≠ 0) (h0 : 0 ≤ n) (hn : n < 1) : 1 < hawkesFano μ n ↔ 0 < n := by
  rw [hawkesFano_eq hμ hn, lt_div_iff₀ (by nlinarith)]
  constructor
  · intro h; by_contra h'; have : n = 0 := le_antisymm (not_lt.1 h') h0; subst this; norm_num at h
  · intro h; nlinarith

theorem hawkesFano_zero (hμ : μ ≠ 0) : hawkesFano μ 0 = 1 := by
  rw [hawkesFano_eq hμ (by norm_num)]; norm_num

/-- Exponential-kernel Markov recursion for the excitation state R. -/
def hawkesR (β : ℝ) (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => Real.exp (-β * (t (i + 1) - t i)) * (1 + hawkesR β t i)

/-- The recursion computes the excitation sum R(t_i) = ∑_{j < i} e^{-β (t_i - t_j)}. -/
theorem hawkesR_eq_sum (β : ℝ) (t : ℕ → ℝ) (i : ℕ) :
    hawkesR β t i = ∑ j ∈ range i, Real.exp (-β * (t i - t j)) := by
  induction i with
  | zero => simp [hawkesR]
  | succ i ih =>
    rw [hawkesR, ih, sum_range_succ, mul_add, mul_one, mul_sum, add_comm]
    congr 1
    apply sum_congr rfl; intro j _; rw [← Real.exp_add]; congr 1; ring

theorem hawkesR_nonneg (β : ℝ) (t : ℕ → ℝ) (i : ℕ) : 0 ≤ hawkesR β t i := by
  rw [hawkesR_eq_sum]; exact sum_nonneg fun j _ => (Real.exp_pos _).le

theorem hawkesR_le (hβ : 0 ≤ β) {t : ℕ → ℝ} (ht : Monotone t) (i : ℕ) : hawkesR β t i ≤ i := by
  rw [hawkesR_eq_sum]
  have : ∑ j ∈ range i, Real.exp (-β * (t i - t j)) ≤ ∑ j ∈ range i, (1 : ℝ) := by
    apply sum_le_sum; intro j hj
    have hji : t j ≤ t i := ht (mem_range.mp hj).le
    exact Real.exp_le_one_iff.2 (by nlinarith)
  simpa using this

/-- Conditional intensity at the i-th event. -/
def hawkesIntensity (μ α β : ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ := μ + α * hawkesR β t i

theorem hawkesIntensity_ge (hα : 0 ≤ α) (t : ℕ → ℝ) (i : ℕ) : μ ≤ hawkesIntensity μ α β t i := by
  unfold hawkesIntensity; nlinarith [hawkesR_nonneg β t i]

theorem hawkesIntensity_pos (hμ : 0 < μ) (hα : 0 ≤ α) (t : ℕ → ℝ) (i : ℕ) :
    0 < hawkesIntensity μ α β t i := lt_of_lt_of_le hμ (hawkesIntensity_ge hα t i)

/-- Integral of one kernel response: ∫_a^T α e^{-β (s - a)} ds = (α / β) (1 - e^{-β (T - a)}). -/
theorem kernel_integral (hβ : β ≠ 0) (a T : ℝ) :
    ∫ s in a..T, α * Real.exp (-β * (s - a)) = α / β * (1 - Real.exp (-β * (T - a))) := by
  have hd : ∀ s ∈ Set.uIcc a T, HasDerivAt (fun s => -(α / β) * Real.exp (-β * (s - a)))
      (α * Real.exp (-β * (s - a))) s := by
    intro s _
    have h := ((((hasDerivAt_id' s).sub_const a).const_mul (-β)).exp).const_mul (-(α / β))
    convert h using 1
    have : α / β * β = α := div_mul_cancel₀ α hβ
    linear_combination (-Real.exp (-β * (s - a))) * this
  have hc : Continuous (fun s => α * Real.exp (-β * (s - a))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero]; ring

/-- Compensator of the exponential Hawkes process on [0, T]. -/
def hawkesCompensator (μ α β T : ℝ) (t : ℕ → ℝ) (N : ℕ) : ℝ :=
  μ * T + α / β * ∑ i ∈ range N, (1 - Real.exp (-β * (T - t i)))

theorem hawkesCompensator_eq_integral (hβ : β ≠ 0) (T : ℝ) (t : ℕ → ℝ) (N : ℕ) :
    μ * T + ∑ i ∈ range N, ∫ s in t i..T, α * Real.exp (-β * (s - t i)) = hawkesCompensator μ α β T t N := by
  unfold hawkesCompensator
  rw [mul_sum]; congr 1
  apply sum_congr rfl; intro i _; exact kernel_integral hβ _ _

/-- Ogata log-likelihood of the exponential Hawkes process. -/
def hawkesLogLik (μ α β T : ℝ) (t : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, Real.log (hawkesIntensity μ α β t i) - hawkesCompensator μ α β T t N

theorem hawkesLogLik_formula (μ α β T : ℝ) (t : ℕ → ℝ) (N : ℕ) :
    hawkesLogLik μ α β T t N = ∑ i ∈ range N, Real.log (μ + α * hawkesR β t i) - μ * T -
      α / β * ∑ i ∈ range N, (1 - Real.exp (-β * (T - t i))) := by
  unfold hawkesLogLik hawkesCompensator hawkesIntensity; ring

/-- Without excitation the Hawkes likelihood is the Poisson likelihood. -/
theorem hawkesLogLik_no_excitation (μ β T : ℝ) (t : ℕ → ℝ) (N : ℕ) :
    hawkesLogLik μ 0 β T t N = hppLogLik N T μ := by
  simp [hawkesLogLik, hawkesCompensator, hawkesIntensity, hppLogLik]

theorem excitation_nonneg (hα : 0 ≤ α) (hβ : 0 < β) {T : ℝ} {t : ℕ → ℝ} {N : ℕ}
    (hT : ∀ i ∈ range N, t i ≤ T) : 0 ≤ α / β * ∑ i ∈ range N, (1 - Real.exp (-β * (T - t i))) := by
  apply mul_nonneg (div_nonneg hα hβ.le)
  apply sum_nonneg; intro i hi
  have := hT i hi
  have : Real.exp (-β * (T - t i)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  linarith

/-- The compensated excitation is at most n N(T). -/
theorem excitation_le (hα : 0 ≤ α) (hβ : 0 < β) (T : ℝ) (t : ℕ → ℝ) (N : ℕ) :
    α / β * ∑ i ∈ range N, (1 - Real.exp (-β * (T - t i))) ≤ branchRatio α β * N := by
  unfold branchRatio
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hα hβ.le)
  have : ∑ i ∈ range N, (1 - Real.exp (-β * (T - t i))) ≤ ∑ i ∈ range N, (1 : ℝ) :=
    sum_le_sum fun i _ => by linarith [Real.exp_pos (-β * (T - t i))]
  simpa using this

theorem hawkesCompensator_ge (hα : 0 ≤ α) (hβ : 0 < β) {T : ℝ} {t : ℕ → ℝ} {N : ℕ}
    (hT : ∀ i ∈ range N, t i ≤ T) : μ * T ≤ hawkesCompensator μ α β T t N := by
  unfold hawkesCompensator; linarith [excitation_nonneg hα hβ hT]

theorem hawkesCompensator_le (hα : 0 ≤ α) (hβ : 0 < β) (T : ℝ) (t : ℕ → ℝ) (N : ℕ) :
    hawkesCompensator μ α β T t N ≤ μ * T + branchRatio α β * N := by
  unfold hawkesCompensator; linarith [excitation_le hα hβ T t N]

end Hawkes

/-! ## 7. Verified numerical examples -/

theorem ex_void : poisPMF 2 3 0 = Real.exp (-6) := by rw [poisPMF_void]; norm_num

theorem ex_ratio : poisPMF 2 3 1 = 6 * poisPMF 2 3 0 := by rw [poisPMF_succ]; norm_num

theorem ex_mean_var : ∑' k : ℕ, (k : ℝ) * poisPMF 2 3 k = 6 ∧
    ∑' k : ℕ, ((k : ℝ) - 2 * 3) ^ 2 * poisPMF 2 3 k = 6 := by
  rw [poisPMF_mean, poisPMF_var]; norm_num

theorem ex_mle : hppLogLik 10 5 1 < hppLogLik 10 5 2 := by
  have := hpp_mle_strict (n := 10) (T := 5) (lam := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at this ⊢; exact this

theorem ex_fisher : HasSum (fun k : ℕ => (k : ℝ) / 2 ^ 2 * pmf (2 * 5) k) (5 / 2) :=
  hpp_fisher (by norm_num)

theorem ex_mle_var : HasSum (fun k : ℕ => ((k : ℝ) / 5 - 2) ^ 2 * pmf (2 * 5) k) (2 / 5) :=
  hpp_mle_var (by norm_num)

theorem ex_superpose (t : ℝ) (n : ℕ) : pconv (poisPMF 2 t) (poisPMF 3 t) n = poisPMF 5 t n := by
  rw [poisPMF_superpose]; norm_num

theorem ex_thin (k d : ℕ) : thinJoint 6 (1 / 3) k d = pmf 2 k * pmf 4 d := by
  rw [thinJoint_eq]; norm_num

/-- Two-point weights (1/2, 1/2). -/
def halfW : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem halfW_prob : IsProbVec halfW :=
  ⟨fun k => by fin_cases k <;> norm_num [halfW], by norm_num [halfW, Fin.sum_univ_two]⟩

theorem ex_compound :
    markMom halfW ![1, 2] 1 = 3 / 2 ∧ markMom halfW ![1, 2] 2 = 5 / 2 ∧
      (4 * markMom halfW ![1, 2] 2) / (4 * markMom halfW ![1, 2] 1) = 5 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [markMom, halfW, Fin.sum_univ_two]

theorem ex_compound_overdispersed : 1 < (4 * markMom halfW ![1, 2] 2) / (4 * markMom halfW ![1, 2] 1) := by
  rw [ex_compound.2.2]; norm_num

theorem ex_two_point :
    ia1 halfW ![1, 3] = 2 ∧ ia2 halfW ![1, 3] = 5 ∧ resMean 2 5 = 5 / 4 ∧ spread 2 5 = 5 / 2 ∧
      cvSq 2 5 = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [ia1, ia2, halfW, Fin.sum_univ_two, resMean, spread, cvSq]

theorem ex_two_point_paradox : (2 : ℝ) < spread 2 5 := by norm_num [spread]

theorem ex_uniform : resMean 1 (4 / 3) = 2 / 3 ∧ spread 1 (4 / 3) = 4 / 3 ∧ cvSq 1 (4 / 3) = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [resMean, spread, cvSq]

theorem ex_erlang2 : resMean ((((1 : ℕ) : ℝ) + 1) / 1) ((((1 : ℕ) : ℝ) + 1) * (((1 : ℕ) : ℝ) + 2) / 1 ^ 2) = 3 / 2 := by
  rw [erlang_resMean 1 one_pos]; norm_num

theorem ex_erlang2_mean : ∫ t in Set.Ioi (0 : ℝ), t * erlangPDF 1 1 t = 2 := by
  rw [erlang_mean 1 one_pos]; norm_num

theorem ex_hawkes :
    branchRatio (1 / 2) 1 = 1 / 2 ∧ hawkesRate 1 (1 / 2) = 2 ∧ (1 : ℝ) / (1 - 1 / 2) = 2 ∧
      hawkesFano 1 (1 / 2) = 4 ∧ hawkesVarRate 1 (1 / 2) = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [branchRatio, hawkesRate, hawkesFano, hawkesVarRate]

theorem ex_hawkes_cluster : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
  have := cluster_size (n := 1 / 2) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

theorem ex_exponential_cdf (t : ℝ) : ∫ s in (0 : ℝ)..t, erlangPDF 0 1 s = 1 - Real.exp (-t) := by
  rw [exponential_cdf]; ring_nf

end

end StatKit.PointProcesses
