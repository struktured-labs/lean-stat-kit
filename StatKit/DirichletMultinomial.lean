import Mathlib
import StatKit.BetaBernoulli

/-!
# StatKit.DirichletMultinomial: exact Dirichlet-categorical (Dirichlet-multinomial) conjugacy

Model.  `K` categories `Fin K`, parameter `θ` in the open simplex
`{θ | θₖ > 0, Σ θₖ = 1}`, prior `Dir(α)` (`αₖ > 0`) with density
`dirPDFReal α θ = 𝟙_simplex(θ) · ∏ θₖ^(αₖ-1) / B(α)`, `B(α) = ∏ Γ(αₖ) / Γ(Σ αₖ)` (`dirNorm`).
A dataset is `d : List (Fin K)`, likelihood `lik θ d = ∏ᵢ θ_{dᵢ}`, counts `cₖ = d.count k`.

Level achieved (stated exactly).
* Hyperparameter level, any field: sequential = batch, sufficiency, permutation invariance,
  posterior mean, Pólya-urn sequence probability; exact-ℚ examples.
* Density level, unconditional, pointwise on all of `ℝ^K`:
  `dirPDFReal α θ * lik θ d = evidence α d * dirPDFReal (α + c) θ`, `evidence = B(α+c)/B(α)`
  (`dirPDFReal_mul_lik`, kernel form `dirKernel_mul_lik`).
* Measure level, relative to an ARBITRARY base measure `ν` on `Fin K → ℝ`
  (`prior ν α = ν.withDensity (Dir(α) density)`, posterior defined by Bayes' rule):
  - unconditional: posterior = normalized `prior ν (α + c)` (`posterior_eq_normalize`), hence
    sufficiency, permutation invariance and sequential = batch for the posterior MEASURE;
  - under the hypothesis `IsDirichletBase ν` (every Dirichlet density integrates to 1 w.r.t. `ν`,
    i.e. the Dirichlet integral): posterior = `prior ν (α + c)` exactly (`posterior_eq_prior`),
    marginal likelihood = `B(α+c)/B(α)` (`marginal_eq`), posterior mean
    `(αₖ + cₖ)/(Σα + n)` (`posterior_mean`), predictive `P(next = k | d)` = the same
    (`predictive_eq`, `predictive_eq_posterior_mean`), consistency
    (`posterior_mean_sub_freq_tendsto_zero`).
  - every `K = n + 1 ≥ 1`: `IsDirichletBase (dirBase n)` is PROVED (`isDirichletBase_dirBase`), the
    Dirichlet integral `∫_simplex ∏ θₖ^(αₖ-1) = ∏ Γ(αₖ)/Γ(Σαₖ)` (induction on `K`: Tonelli + the
    scaled Beta integral, `lintegral_sliceKernel`), for `dirBase n` = Lebesgue on `ℝⁿ` pushed to
    the simplex by `x ↦ (x, 1 - Σx)`.  Hence UNCONDITIONAL exact conjugacy for the Dirichlet measure
    `dirichlet α`: `posterior_eq_dirichlet`, `marginal_eq_dirichlet`, `posterior_mean_dirichlet`,
    `predictive_eq_dirichlet`, `posterior_mean_sub_freq_tendsto_zero_dirichlet`, `ex_uniform3_dirichlet`.
  - `K = 2`: `IsDirichletBase ν₂` is also PROVED for `ν₂ = Lebesgue pushed by x ↦ (x, 1-x)`
    (`isDirichletBase_two`), and the posterior is the pushforward of
    `StatKit.BetaBernoulli.posterior` (`posterior_two`); hyperparameter, mean, density and evidence
    bridges `batch_toFin2`, `mean_toFin2`, `dirPDFReal_emb2`, `evidence_toFin2`.

Headlines.  `sequential_eq_batch`, `batch_perm`, `batch_eq_of_counts`, `mean_batch`,
`dirPDFReal_mul_lik`, `evidence_eq_polya`, `evidence_snoc`, `posterior_eq_normalize`,
`posterior_eq_prior`, `marginal_eq`, `posterior_eq_of_counts`, `posterior_perm`,
`posterior_append`, `integral_prior_coord`, `posterior_mean`, `predictive_eq`,
`mean_sub_freq_tendsto_zero`, `posterior_two`, `isDirichletBase_two`, `isDirichletBase_dirBase`,
`posterior_eq_dirichlet`, `marginal_eq_dirichlet`, `posterior_mean_dirichlet`, `predictive_eq_dirichlet`; examples `ex_uniform3`
(Dir(1,1,1), data 0,2,2,1,2 ↦ Dir(2,2,4), mean (1/4,1/4,1/2)), `ex_jeffreys4`, `ex_order`,
`ex_polya` / `ex_evidence` (sequence probability 1/420), `ex_two`, `ex_uniform3_measure`,
`ex_uniform3_dirichlet` (hypothesis-free), `ex_dirichlet3_prob`.

Not covered.
* The count-level Dirichlet-multinomial pmf (multinomial coefficient × `B(α+c)/B(α)`) and its
  normalization over all count vectors; only the sequence-level marginal is proved.
* Improper priors (some `αₖ = 0`), boundary points of the simplex, concentration rates,
  floating-point evaluation of `Γ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace StatKit.DirichletMultinomial

variable {K : ℕ}

/-! ## 1. Datasets, counts, hyperparameter updates (any field) -/

/-- Category counts `c k = #{i | d i = k}`. -/
def counts (d : List (Fin K)) : Fin K → ℕ := fun k => d.count k

theorem counts_cons (x : Fin K) (d : List (Fin K)) (k : Fin K) :
    counts (x :: d) k = counts d k + if x = k then 1 else 0 := by
  simp [counts, List.count_cons, beq_iff_eq]

theorem sum_counts (d : List (Fin K)) : ∑ k, counts d k = d.length := by
  induction d with
  | nil => simp [counts]
  | cons x d ih =>
    simp only [counts_cons, Finset.sum_add_distrib, ih, List.length_cons]
    simp

theorem counts_append (d₁ d₂ : List (Fin K)) (k : Fin K) :
    counts (d₁ ++ d₂) k = counts d₁ k + counts d₂ k := by
  simp [counts, List.count_append]

theorem counts_perm {d d' : List (Fin K)} (h : d.Perm d') : counts d = counts d' := by
  funext k; exact h.count_eq k

section Hyper

variable {𝕜 : Type*} [Field 𝕜]

/-- One-observation update: category `x` gets `+1`. -/
def update (α : Fin K → 𝕜) (x : Fin K) : Fin K → 𝕜 := fun k => if x = k then α k + 1 else α k

/-- Batch update `α ↦ α + c`. -/
def batch (α : Fin K → 𝕜) (d : List (Fin K)) : Fin K → 𝕜 := fun k => α k + (counts d k : 𝕜)

/-- Sequential update: fold `update` over the data in order. -/
def sequential (α : Fin K → 𝕜) (d : List (Fin K)) : Fin K → 𝕜 := d.foldl update α

/-- Total concentration `Σ αₖ`. -/
def total (α : Fin K → 𝕜) : 𝕜 := ∑ k, α k

/-- Mean of `Dir(α)`, coordinate `k`: `αₖ / Σ α`. -/
def mean (α : Fin K → 𝕜) (k : Fin K) : 𝕜 := α k / total α

theorem update_eq_batch (α : Fin K → 𝕜) (x : Fin K) : update α x = batch α [x] := by
  funext k; by_cases h : x = k <;> simp [update, batch, counts, h]

theorem batch_append (α : Fin K → 𝕜) (d₁ d₂ : List (Fin K)) :
    batch (batch α d₁) d₂ = batch α (d₁ ++ d₂) := by
  funext k; simp only [batch, counts_append]; push_cast; ring

theorem sequential_eq_batch (α : Fin K → 𝕜) (d : List (Fin K)) : sequential α d = batch α d := by
  induction d generalizing α with
  | nil => funext k; simp [sequential, batch, counts]
  | cons x d ih =>
    simp only [sequential, List.foldl_cons] at ih ⊢
    rw [ih, update_eq_batch, batch_append]; rfl

theorem batch_perm (α : Fin K → 𝕜) {d d' : List (Fin K)} (h : d.Perm d') :
    batch α d = batch α d' := by
  unfold batch; rw [counts_perm h]

theorem sequential_perm (α : Fin K → 𝕜) {d d' : List (Fin K)} (h : d.Perm d') :
    sequential α d = sequential α d' := by
  rw [sequential_eq_batch, sequential_eq_batch, batch_perm α h]

theorem batch_eq_of_counts (α : Fin K → 𝕜) {d d' : List (Fin K)} (h : counts d = counts d') :
    batch α d = batch α d' := by
  unfold batch; rw [h]

theorem total_batch (α : Fin K → 𝕜) (d : List (Fin K)) :
    total (batch α d) = total α + d.length := by
  simp only [total, batch, Finset.sum_add_distrib]
  rw [← sum_counts d]; push_cast; rfl

theorem mean_batch (α : Fin K → 𝕜) (d : List (Fin K)) (k : Fin K) :
    mean (batch α d) k = (α k + counts d k) / (total α + d.length) := by
  rw [mean, total_batch]; rfl

/-- Pólya-urn (sequential) form of the Dirichlet-multinomial sequence probability:
`P(x₁) · P(x₂ | x₁) ⋯`, each factor a current posterior mean. -/
def polya (α : Fin K → 𝕜) : List (Fin K) → 𝕜
  | [] => 1
  | x :: d => mean α x * polya (update α x) d

end Hyper

/-! ### Exact-ℚ dataset-to-posterior examples -/

/-- Dir(1,1,1), data `0,2,2,1,2`: posterior Dir(2,2,4), mean `(1/4, 1/4, 1/2)`. -/
theorem ex_uniform3 :
    batch (![1, 1, 1] : Fin 3 → ℚ) [0, 2, 2, 1, 2] = ![2, 2, 4] ∧
      sequential (![1, 1, 1] : Fin 3 → ℚ) [0, 2, 2, 1, 2] = ![2, 2, 4] ∧
      (fun k => mean (batch (![1, 1, 1] : Fin 3 → ℚ) [0, 2, 2, 1, 2]) k) = ![1/4, 1/4, 1/2] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;>
    simp [batch, sequential, update, mean, total, counts, Fin.sum_univ_three] <;> norm_num

/-- Dir(1/2,1/2,1/2,1/2) (Jeffreys, K=4), data `3,3,0`: posterior Dir(3/2,1/2,1/2,5/2). -/
theorem ex_jeffreys4 :
    batch (![1/2, 1/2, 1/2, 1/2] : Fin 4 → ℚ) [3, 3, 0] = ![3/2, 1/2, 1/2, 5/2] ∧
      mean (batch (![1/2, 1/2, 1/2, 1/2] : Fin 4 → ℚ) [3, 3, 0]) 3 = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · funext k; fin_cases k <;> simp [batch, counts] <;> norm_num
  · simp [batch, mean, total, counts, Fin.sum_univ_four]; norm_num

/-- Order does not matter. -/
theorem ex_order :
    sequential (![1, 1, 1] : Fin 3 → ℚ) [0, 2, 2, 1, 2] =
      sequential (![1, 1, 1] : Fin 3 → ℚ) [2, 1, 2, 0, 2] := by
  funext k; fin_cases k <;> simp [sequential, update]

/-- Pólya-urn sequence probability: Dir(1,1,1), data `0,2,2,1,2` has probability `1/420`. -/
theorem ex_polya : polya (![1, 1, 1] : Fin 3 → ℚ) [0, 2, 2, 1, 2] = 1 / 420 := by
  simp [polya, mean, update, total, Fin.sum_univ_three]; norm_num


/-! ## 2. Likelihood, Dirichlet density, density-level conjugacy (over ℝ) -/

/-- Categorical likelihood of a dataset at parameter `θ`: `∏ᵢ θ_{dᵢ}`. -/
noncomputable def lik (θ : Fin K → ℝ) (d : List (Fin K)) : ℝ := (d.map θ).prod

theorem lik_eq (θ : Fin K → ℝ) (d : List (Fin K)) : lik θ d = ∏ k, θ k ^ counts d k := by
  induction d with
  | nil => simp [lik, counts]
  | cons x d ih =>
    simp only [lik, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    simp only [counts_cons, pow_add, Finset.prod_mul_distrib, Finset.prod_pow_boole,
      Finset.mem_univ, ite_true]
    ring

theorem measurable_lik (d : List (Fin K)) : Measurable fun θ : Fin K → ℝ => lik θ d := by
  simp_rw [lik_eq]; fun_prop

/-- The open probability simplex `{θ | θₖ > 0, Σ θₖ = 1}`. -/
def simplex : Set (Fin K → ℝ) := {θ | (∀ k, 0 < θ k) ∧ ∑ k, θ k = 1}

theorem measurableSet_simplex : MeasurableSet (simplex : Set (Fin K → ℝ)) := by
  have h1 : MeasurableSet {θ : Fin K → ℝ | ∀ k, 0 < θ k} := by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun k => measurableSet_lt measurable_const (measurable_pi_apply k)
  have h2 : MeasurableSet {θ : Fin K → ℝ | ∑ k, θ k = 1} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  exact h1.inter h2

/-- Multivariate Beta function `B(α) = ∏ Γ(αₖ) / Γ(Σ αₖ)` (the Dirichlet normalizer). -/
noncomputable def dirNorm (α : Fin K → ℝ) : ℝ := (∏ k, Real.Gamma (α k)) / Real.Gamma (∑ k, α k)

/-- Unnormalized Dirichlet kernel `∏ θₖ^(αₖ - 1)`. -/
noncomputable def dirKernel (α θ : Fin K → ℝ) : ℝ := ∏ k, θ k ^ (α k - 1)

open Classical in
/-- Dirichlet density `𝟙_simplex(θ) · ∏ θₖ^(αₖ-1) / B(α)` (w.r.t. a base measure on the simplex). -/
noncomputable def dirPDFReal (α θ : Fin K → ℝ) : ℝ :=
  if θ ∈ simplex then dirKernel α θ / dirNorm α else 0

variable [NeZero K]

theorem total_pos {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) : 0 < ∑ k, α k :=
  Finset.sum_pos (fun k _ => hα k) Finset.univ_nonempty

theorem dirNorm_pos {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) : 0 < dirNorm α :=
  div_pos (Finset.prod_pos fun k _ => Real.Gamma_pos_of_pos (hα k))
    (Real.Gamma_pos_of_pos (total_pos hα))

theorem dirPDFReal_nonneg {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (θ : Fin K → ℝ) :
    0 ≤ dirPDFReal α θ := by
  unfold dirPDFReal
  split_ifs with h
  · exact div_nonneg (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (h.1 k).le _)
      (dirNorm_pos hα).le
  · exact le_rfl

omit [NeZero K] in
theorem measurable_dirPDFReal (α : Fin K → ℝ) : Measurable (dirPDFReal α) := by
  unfold dirPDFReal dirKernel
  exact Measurable.ite measurableSet_simplex (by fun_prop) measurable_const

omit [NeZero K] in
theorem batch_pos {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (d : List (Fin K)) :
    ∀ k, 0 < batch α d k := fun k => by unfold batch; have := hα k; positivity

/-- Evidence ratio `B(α + c) / B(α)`: the Dirichlet-multinomial probability of a sequence with
counts `c`. -/
noncomputable def evidence (α : Fin K → ℝ) (d : List (Fin K)) : ℝ := dirNorm (batch α d) / dirNorm α

theorem evidence_pos {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (d : List (Fin K)) : 0 < evidence α d :=
  div_pos (dirNorm_pos (batch_pos hα d)) (dirNorm_pos hα)

/-- **Density-level conjugacy**, pointwise on all of `ℝ^K`:
`Dir(α)` density × `∏ θₖ^{cₖ}` = evidence × `Dir(α + c)` density. -/
theorem dirPDFReal_mul_lik {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (d : List (Fin K))
    (θ : Fin K → ℝ) :
    dirPDFReal α θ * lik θ d = evidence α d * dirPDFReal (batch α d) θ := by
  have hB := (dirNorm_pos hα).ne'
  have hB' := (dirNorm_pos (batch_pos hα d)).ne'
  unfold dirPDFReal evidence
  split_ifs with h
  · have hk : dirKernel (batch α d) θ = dirKernel α θ * lik θ d := by
      rw [lik_eq, dirKernel, dirKernel, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [batch, show α k + (counts d k : ℝ) - 1 = (α k - 1) + counts d k by ring,
        Real.rpow_add_natCast (h.1 k).ne']
    rw [hk]; field_simp
  · simp

omit [NeZero K] in
/-- Kernel form (no normalizers): `∏ θₖ^(αₖ-1) · ∏ θₖ^{cₖ} = ∏ θₖ^(αₖ+cₖ-1)` on the simplex. -/
theorem dirKernel_mul_lik {α θ : Fin K → ℝ} (hθ : θ ∈ simplex) (d : List (Fin K)) :
    dirKernel α θ * lik θ d = dirKernel (batch α d) θ := by
  rw [lik_eq, dirKernel, dirKernel, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [batch, show α k + (counts d k : ℝ) - 1 = (α k - 1) + counts d k by ring,
    Real.rpow_add_natCast (hθ.1 k).ne']

/-! ### Normalizer recursion, Pólya urn, predictive -/

/-- `B(α + e_k) = (αₖ / Σα) · B(α)`. -/
theorem dirNorm_batch_single {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (k : Fin K) :
    dirNorm (batch α [k]) = mean α k * dirNorm α := by
  have hT := total_pos hα
  have hG : ∀ j, Real.Gamma (batch α [k] j) = Real.Gamma (α j) * (if k = j then α j else 1) := by
    intro j
    by_cases h : k = j
    · subst h; simp [batch, counts, Real.Gamma_add_one (hα k).ne', mul_comm]
    · simp [batch, counts, h]
  have hS : ∑ j, batch α [k] j = (∑ j, α j) + 1 := by
    have := total_batch α [k]; simpa [total] using this
  unfold dirNorm mean total
  rw [Finset.prod_congr rfl fun j _ => hG j, Finset.prod_mul_distrib, Finset.prod_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rw [hS, Real.Gamma_add_one hT.ne']
  have := (Real.Gamma_pos_of_pos hT).ne'
  field_simp

/-- Chain rule for the evidence: appending one observation multiplies by the current posterior mean. -/
theorem evidence_snoc {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (d : List (Fin K)) (k : Fin K) :
    evidence α (d ++ [k]) = evidence α d * mean (batch α d) k := by
  have hB := (dirNorm_pos hα).ne'
  unfold evidence
  rw [← batch_append, dirNorm_batch_single (batch_pos hα d)]
  ring

theorem evidence_cons {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (x : Fin K) (d : List (Fin K)) :
    evidence α (x :: d) = mean α x * evidence (update α x) d := by
  have hB := (dirNorm_pos hα).ne'
  have hx := (dirNorm_pos (batch_pos hα [x])).ne'
  have hm : mean α x ≠ 0 := (div_pos (hα x) (total_pos hα)).ne'
  unfold evidence
  rw [update_eq_batch, batch_append, dirNorm_batch_single hα]
  simp only [List.singleton_append]
  field_simp

/-- **Dirichlet-multinomial = Pólya urn**: `B(α + c)/B(α)` equals the sequential product of
posterior means. -/
theorem evidence_eq_polya {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (d : List (Fin K)) :
    evidence α d = polya α d := by
  induction d generalizing α with
  | nil =>
    have h0 : batch α [] = α := by funext k; simp [batch, counts]
    simp [evidence, polya, h0, (dirNorm_pos hα).ne']
  | cons x d ih =>
    rw [evidence_cons hα, polya, ih (by rw [update_eq_batch]; exact batch_pos hα [x])]

/-- Exact Dirichlet-multinomial sequence probability: Dir(1,1,1), data `0,2,2,1,2`:
`B(2,2,4)/B(1,1,1) = 1/420`. -/
theorem ex_evidence : evidence (![1, 1, 1] : Fin 3 → ℝ) [0, 2, 2, 1, 2] = 1 / 420 := by
  rw [evidence_eq_polya (by intro k; fin_cases k <;> simp)]
  simp [polya, mean, update, total, Fin.sum_univ_three]; norm_num


/-! ## 3. Posterior as a measure, relative to a base measure `ν` on `ℝ^K`

Mathlib has no Dirichlet measure.  We take any base measure `ν` on `Fin K → ℝ` and set
`prior ν α = ν.withDensity (Dir(α) density)`.  Bayes' rule is applied verbatim.  Everything that
needs the Dirichlet integral `∫ Dir(β) dν = 1` takes it as the explicit hypothesis
`IsDirichletBase ν`; for `K = 2` it is PROVED for `ν₂ = Lebesgue pushed to θ = (x, 1-x)`
(`isDirichletBase_two`). -/

/-- Dirichlet prior relative to the base measure `ν`. -/
noncomputable def prior (ν : Measure (Fin K → ℝ)) (α : Fin K → ℝ) : Measure (Fin K → ℝ) :=
  ν.withDensity fun θ => ENNReal.ofReal (dirPDFReal α θ)

/-- Marginal likelihood `∫⁻ lik θ d ∂prior`. -/
noncomputable def marginal (ν : Measure (Fin K → ℝ)) (α : Fin K → ℝ) (d : List (Fin K)) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal (lik θ d) ∂(prior ν α)

/-- Bayes' rule: posterior = normalized `prior × likelihood`. -/
noncomputable def posterior (ν : Measure (Fin K → ℝ)) (α : Fin K → ℝ) (d : List (Fin K)) :
    Measure (Fin K → ℝ) :=
  (marginal ν α d)⁻¹ • (prior ν α).withDensity (fun θ => ENNReal.ofReal (lik θ d))

/-- `ν` normalizes every Dirichlet density (the Dirichlet integral holds w.r.t. `ν`). -/
def IsDirichletBase (ν : Measure (Fin K → ℝ)) : Prop :=
  ∀ β : Fin K → ℝ, (∀ k, 0 < β k) → IsProbabilityMeasure (prior ν β)

variable {ν : Measure (Fin K → ℝ)}

theorem prior_withDensity_lik {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (d : List (Fin K)) :
    (prior ν α).withDensity (fun θ => ENNReal.ofReal (lik θ d)) =
      ENNReal.ofReal (evidence α d) • prior ν (batch α d) := by
  have hm : Measurable fun θ => ENNReal.ofReal (dirPDFReal α θ) :=
    (measurable_dirPDFReal α).ennreal_ofReal
  have hl : Measurable fun θ => ENNReal.ofReal (lik θ d) := (measurable_lik d).ennreal_ofReal
  have hm' : Measurable fun θ => ENNReal.ofReal (dirPDFReal (batch α d) θ) :=
    (measurable_dirPDFReal _).ennreal_ofReal
  rw [prior, ← withDensity_mul _ hm hl, prior, ← withDensity_smul _ hm']
  congr 1
  funext θ
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (dirPDFReal_nonneg hα θ), dirPDFReal_mul_lik hα,
    ENNReal.ofReal_mul (evidence_pos hα d).le]

/-- Marginal likelihood = evidence × mass of the updated (unnormalized-by-ν) prior. -/
theorem marginal_eq_mul {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (d : List (Fin K)) :
    marginal ν α d = ENNReal.ofReal (evidence α d) * prior ν (batch α d) univ := by
  have key := congrArg (fun μ : Measure (Fin K → ℝ) => μ univ) (prior_withDensity_lik (ν := ν) hα d)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.smul_apply,
    smul_eq_mul] at key
  rw [marginal, key]

/-- **Conjugacy for an arbitrary base measure (unconditional).** The Bayes posterior is the
normalized `Dir(α + c)` measure. -/
theorem posterior_eq_normalize {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (d : List (Fin K)) :
    posterior ν α d = (prior ν (batch α d) univ)⁻¹ • prior ν (batch α d) := by
  have hE0 : ENNReal.ofReal (evidence α d) ≠ 0 := (ENNReal.ofReal_pos.2 (evidence_pos hα d)).ne'
  have hEt : ENNReal.ofReal (evidence α d) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [posterior, marginal_eq_mul hα, prior_withDensity_lik hα, smul_smul,
    ENNReal.mul_inv (Or.inl hE0) (Or.inl hEt), mul_comm (ENNReal.ofReal _)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hE0 hEt, mul_one]

/-- **Conjugacy (headline).** If `ν` normalizes Dirichlet densities, the Bayes posterior of the
`Dir(α)` prior given categorical data with counts `c` is exactly `Dir(α + c)`. -/
theorem posterior_eq_prior (hν : IsDirichletBase ν) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    (d : List (Fin K)) : posterior ν α d = prior ν (batch α d) := by
  have := hν _ (batch_pos hα d)
  rw [posterior_eq_normalize hα, measure_univ, inv_one, one_smul]

/-- Under `IsDirichletBase`, the marginal likelihood is `B(α + c)/B(α)` (Dirichlet-multinomial). -/
theorem marginal_eq (hν : IsDirichletBase ν) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    (d : List (Fin K)) : marginal ν α d = ENNReal.ofReal (evidence α d) := by
  have := hν _ (batch_pos hα d)
  rw [marginal_eq_mul hα, measure_univ, mul_one]

theorem isProbabilityMeasure_posterior (hν : IsDirichletBase ν) {α : Fin K → ℝ}
    (hα : ∀ k, 0 < α k) (d : List (Fin K)) : IsProbabilityMeasure (posterior ν α d) := by
  rw [posterior_eq_prior hν hα]; exact hν _ (batch_pos hα d)

/-- Sufficiency: the posterior depends on the data only through the counts (any `ν`). -/
theorem posterior_eq_of_counts {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) {d d' : List (Fin K)}
    (h : counts d = counts d') : posterior ν α d = posterior ν α d' := by
  rw [posterior_eq_normalize hα, posterior_eq_normalize hα, batch_eq_of_counts α h]

/-- Permutation invariance (any `ν`). -/
theorem posterior_perm {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) {d d' : List (Fin K)}
    (h : d.Perm d') : posterior ν α d = posterior ν α d' :=
  posterior_eq_of_counts hα (counts_perm h)

/-- Sequential = batch at the measure level (any `ν`): updating `Dir(α + c₁)` on `d₂` equals
updating `Dir(α)` on `d₁ ++ d₂`. -/
theorem posterior_append {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (d₁ d₂ : List (Fin K)) :
    posterior ν (batch α d₁) d₂ = posterior ν α (d₁ ++ d₂) := by
  rw [posterior_eq_normalize (batch_pos hα d₁), posterior_eq_normalize hα, batch_append]

/-! ## 4. Posterior mean and posterior predictive -/

/-- Mean of `Dir(β)`, coordinate `k`: `∫ θₖ ∂Dir(β) = βₖ / Σβ`. -/
theorem integral_prior_coord (hν : IsDirichletBase ν) {β : Fin K → ℝ} (hβ : ∀ k, 0 < β k)
    (k : Fin K) : ∫ θ, θ k ∂(prior ν β) = mean β k := by
  have hm : Measurable fun θ => ENNReal.ofReal (dirPDFReal β θ) :=
    (measurable_dirPDFReal β).ennreal_ofReal
  have hnn : 0 ≤ᵐ[prior ν β] fun θ : Fin K → ℝ => θ k := by
    rw [prior, Filter.EventuallyLE, ae_withDensity_iff hm]
    refine Eventually.of_forall fun θ hθ => ?_
    by_contra h
    have hs : θ ∉ simplex := fun hs => h (hs.1 k).le
    exact hθ (by simp [dirPDFReal, hs])
  rw [integral_eq_lintegral_of_nonneg_ae hnn (measurable_pi_apply k).aestronglyMeasurable]
  have h1 : ∫⁻ θ, ENNReal.ofReal (θ k) ∂(prior ν β) = marginal ν β [k] := by
    simp [marginal, lik]
  rw [h1, marginal_eq hν hβ, ENNReal.toReal_ofReal (evidence_pos hβ _).le, evidence,
    dirNorm_batch_single hβ, mul_div_assoc, div_self (dirNorm_pos hβ).ne', mul_one]

/-- **Posterior mean** `(αₖ + cₖ) / (Σα + n)`. -/
theorem posterior_mean (hν : IsDirichletBase ν) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    (d : List (Fin K)) (k : Fin K) :
    ∫ θ, θ k ∂(posterior ν α d) = (α k + counts d k) / (total α + d.length) := by
  rw [posterior_eq_prior hν hα, integral_prior_coord hν (batch_pos hα d), mean_batch]

/-- Posterior predictive `P(next = k | d)` as a ratio of marginal likelihoods. -/
noncomputable def predictive (ν : Measure (Fin K → ℝ)) (α : Fin K → ℝ) (d : List (Fin K))
    (k : Fin K) : ℝ :=
  (marginal ν α (d ++ [k])).toReal / (marginal ν α d).toReal

theorem predictive_eq (hν : IsDirichletBase ν) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    (d : List (Fin K)) (k : Fin K) :
    predictive ν α d k = (α k + counts d k) / (total α + d.length) := by
  rw [predictive, marginal_eq hν hα, marginal_eq hν hα,
    ENNReal.toReal_ofReal (evidence_pos hα _).le, ENNReal.toReal_ofReal (evidence_pos hα _).le,
    evidence_snoc hα, mul_div_cancel_left₀ _ (evidence_pos hα d).ne', mean_batch]

/-- The predictive probability of category `k` equals the posterior mean of `θₖ`. -/
theorem predictive_eq_posterior_mean (hν : IsDirichletBase ν) {α : Fin K → ℝ}
    (hα : ∀ k, 0 < α k) (d : List (Fin K)) (k : Fin K) :
    predictive ν α d k = ∫ θ, θ k ∂(posterior ν α d) := by
  rw [predictive_eq hν hα, posterior_mean hν hα]

/-! ## 5. Consistency of the posterior mean -/

omit [NeZero K] in
theorem abs_mean_sub_freq_le {a A : ℝ} (ha : 0 < a) (haA : a ≤ A) (s n : ℕ) (hs : s ≤ n) :
    |(a + s) / (A + n) - (s : ℝ) / n| ≤ A / (A + n) := by
  have hA0 : 0 < A := lt_of_lt_of_le ha haA
  have hA : 0 < A + n := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : s = 0 := by omega
    simp only [Nat.cast_zero, add_zero, div_zero, sub_zero]
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right haA hA0.le
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsn : (s : ℝ) ≤ n := by exact_mod_cast hs
    have hs0 : (0 : ℝ) ≤ s := by positivity
    rw [div_sub_div _ _ hA.ne' hn'.ne', abs_div,
      abs_of_pos (show (0 : ℝ) < (A + n) * n by positivity), div_le_div_iff₀ (by positivity) hA]
    have : |(a + s) * n - (A + n) * s| ≤ A * n := by
      rw [abs_le]; constructor <;> nlinarith
    calc |(a + s) * n - (A + n) * s| * (A + n)
        ≤ A * n * (A + n) := by gcongr
      _ = A * ((A + n) * n) := by ring

omit [NeZero K] in
/-- **Consistency (hyperparameter form).** For any count sequence `c n ≤ n`, the Dirichlet
posterior mean of category `k` minus the empirical frequency tends to 0. -/
theorem mean_sub_freq_tendsto_zero {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) (k : Fin K)
    (c : ℕ → ℕ) (hc : ∀ n, c n ≤ n) :
    Tendsto (fun n : ℕ => (α k + c n) / (total α + n) - (c n : ℝ) / n) atTop (𝓝 0) := by
  have hle : α k ≤ total α :=
    Finset.single_le_sum (fun j _ => (hα j).le) (Finset.mem_univ k)
  refine squeeze_zero_norm (fun n => abs_mean_sub_freq_le (hα k) hle (c n) n (hc n)) ?_
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

/-- Same for a data stream at the measure level: the posterior mean of `θₖ` after the first `n`
observations minus the running frequency of `k` tends to 0. -/
theorem posterior_mean_sub_freq_tendsto_zero (hν : IsDirichletBase ν) {α : Fin K → ℝ}
    (hα : ∀ k, 0 < α k) (x : ℕ → Fin K) (k : Fin K) :
    Tendsto (fun n : ℕ => (∫ θ, θ k ∂(posterior ν α ((List.range n).map x))) -
      (counts ((List.range n).map x) k : ℝ) / n) atTop (𝓝 0) := by
  have := mean_sub_freq_tendsto_zero hα k (fun n => counts ((List.range n).map x) k)
    (fun n => by
      simpa [counts] using List.count_le_length (a := k) (l := (List.range n).map x))
  refine this.congr fun n => ?_
  rw [posterior_mean hν hα]; simp


/-! ## 6. Bridge: `K = 2` is exactly Beta-Bernoulli (`StatKit.BetaBernoulli`) -/

section Two

open StatKit.BetaBernoulli (Params)

/-- Encode a Bernoulli observation as a category: success ↦ 0, failure ↦ 1. -/
def toFin2 (b : Bool) : Fin 2 := if b then 0 else 1

theorem counts_toFin2 (d : List Bool) :
    counts (d.map toFin2) 0 = d.count true ∧ counts (d.map toFin2) 1 = d.count false := by
  induction d with
  | nil => simp [counts]
  | cons x d ih =>
    simp only [List.map_cons, counts_cons, List.count_cons, ih.1, ih.2]
    cases x <;> simp [toFin2]

/-- Hyperparameter bridge: the Dirichlet batch update on encoded data is the Beta update. -/
theorem batch_toFin2 {𝕜 : Type*} [Field 𝕜] (p : Params 𝕜) (d : List Bool) :
    batch ![p.a, p.b] (d.map toFin2) =
      ![(StatKit.BetaBernoulli.batch p d).a, (StatKit.BetaBernoulli.batch p d).b] := by
  funext k
  fin_cases k <;> simp [batch, StatKit.BetaBernoulli.batch, (counts_toFin2 d).1, (counts_toFin2 d).2]

theorem mean_toFin2 {𝕜 : Type*} [Field 𝕜] (p : Params 𝕜) :
    mean ![p.a, p.b] 0 = StatKit.BetaBernoulli.mean p := by
  simp [mean, total, StatKit.BetaBernoulli.mean, Fin.sum_univ_two]

theorem dirNorm_two (a b : ℝ) : dirNorm ![a, b] = beta a b := by
  simp [dirNorm, beta, Fin.prod_univ_two, Fin.sum_univ_two]

/-- Evidence bridge: `B(a+s, b+f)/B(a,b)` is the Beta-Bernoulli evidence. -/
theorem evidence_toFin2 (a b : ℝ) (d : List Bool) :
    evidence ![a, b] (d.map toFin2) =
      StatKit.BetaBernoulli.evidence a b (d.count true) (d.count false) := by
  have h := batch_toFin2 (⟨a, b⟩ : Params ℝ) d
  simp only [StatKit.BetaBernoulli.batch] at h
  rw [evidence, h, dirNorm_two, dirNorm_two, StatKit.BetaBernoulli.evidence]

/-- Embedding of `[0,1]`-parameters into the 2-simplex: `x ↦ (x, 1 - x)`. -/
def emb2 (x : ℝ) : Fin 2 → ℝ := ![x, 1 - x]

theorem measurable_emb2 : Measurable emb2 := by
  refine measurable_pi_iff.2 fun k => ?_
  fin_cases k
  · exact measurable_id
  · exact measurable_const.sub measurable_id

theorem emb2_mem_simplex_iff (x : ℝ) : emb2 x ∈ simplex ↔ 0 < x ∧ x < 1 := by
  simp [emb2, simplex, Fin.forall_fin_two, Fin.sum_univ_two]

/-- Density bridge: on the embedded segment, the Dirichlet(a,b) density is the Beta(a,b) density. -/
theorem dirPDFReal_emb2 (a b x : ℝ) : dirPDFReal ![a, b] (emb2 x) = betaPDFReal a b x := by
  unfold dirPDFReal betaPDFReal
  split_ifs with h1 h2 h2
  · rw [dirNorm_two]
    simp [dirKernel, emb2, Fin.prod_univ_two]
    ring
  · exact absurd ((emb2_mem_simplex_iff x).1 h1) h2
  · exact absurd ((emb2_mem_simplex_iff x).2 h2) h1
  · rfl

/-- The base measure for `K = 2`: Lebesgue measure pushed to the 2-simplex. -/
noncomputable def ν₂ : Measure (Fin 2 → ℝ) := (volume : Measure ℝ).map emb2

/-- For `K = 2` the Dirichlet prior is the pushforward of `Beta(a, b)`. -/
theorem prior_two (a b : ℝ) : prior ν₂ ![a, b] = (betaMeasure a b).map emb2 := by
  ext s hs
  rw [prior, withDensity_apply _ hs, ν₂,
    setLIntegral_map hs (measurable_dirPDFReal _).ennreal_ofReal measurable_emb2,
    Measure.map_apply measurable_emb2 hs, betaMeasure, withDensity_apply _ (measurable_emb2 hs)]
  simp_rw [dirPDFReal_emb2]
  rfl

/-- **The Dirichlet integral for `K = 2`** (proved, via Mathlib's Beta normalization). -/
theorem isDirichletBase_two : IsDirichletBase ν₂ := by
  intro β hβ
  have hβ2 : β = ![β 0, β 1] := by funext k; fin_cases k <;> rfl
  rw [hβ2, prior_two]
  have := isProbabilityMeasureBeta (hβ 0) (hβ 1)
  exact (Measure.isProbabilityMeasure_map_iff measurable_emb2.aemeasurable).2 this

/-- **K = 2 measure-level bridge.** The Dirichlet-categorical posterior on encoded Bernoulli data
is the pushforward of the Beta-Bernoulli posterior (`StatKit.BetaBernoulli.posterior`), i.e. of
`Beta(a + s, b + (n - s))`. -/
theorem posterior_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : List Bool) :
    posterior ν₂ ![a, b] (d.map toFin2) = (StatKit.BetaBernoulli.posterior a b d).map emb2 := by
  have hα : ∀ k, 0 < (![a, b] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> simpa
  have h := batch_toFin2 (⟨a, b⟩ : Params ℝ) d
  simp only [StatKit.BetaBernoulli.batch] at h
  rw [posterior_eq_prior isDirichletBase_two hα, h, prior_two,
    StatKit.BetaBernoulli.posterior_eq_betaMeasure ha hb, ← StatKit.BetaBernoulli.count_false_eq]

/-- `K = 2` example: Dir(1,1) prior, data 1,0,1,1 (encoded 0,1,0,0) has posterior mean of the
success coordinate `2/3`, matching `StatKit.BetaBernoulli.ex_uniform_measure`. -/
theorem ex_two :
    ∫ θ, θ 0 ∂(posterior ν₂ ![1, 1] ([true, false, true, true].map toFin2)) = 2 / 3 := by
  rw [posterior_mean isDirichletBase_two (by intro k; fin_cases k <;> simp)]
  simp [counts, toFin2, total, Fin.sum_univ_two]; norm_num

end Two

/-! ## 7. The Dirichlet integral for every `K ≥ 1` (removes `IsDirichletBase`)

Base measure `dirBase n` on `Fin (n+1) → ℝ`: Lebesgue measure on `ℝⁿ` pushed forward by the chart
`x ↦ (x, 1 - Σ x)` of the simplex.  The Dirichlet integral
`∫_{x>0, Σx<1} ∏ xᵢ^(βᵢ-1) (1-Σx)^(β_n-1) dx = ∏ Γ(βₖ)/Γ(Σβₖ)` is proved by induction on `n`
via the generalized integral `lintegral_sliceKernel` (Tonelli over the last coordinate, then the
scaled Beta integral), giving `isDirichletBase_dirBase : IsDirichletBase (dirBase n)` for all `n`.
-/

/-- Scaled Beta integral `∫₀ᵗ y^(a-1) (t-y)^(c-1) dy = t^(a+c-1) B(a,c)`. -/
theorem lintegral_scaled_beta {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) (ht : 0 < t) :
    ∫⁻ y, (if 0 < y ∧ y < t then ENNReal.ofReal (y ^ (a - 1) * (t - y) ^ (c - 1)) else 0) =
      ENNReal.ofReal (t ^ (a + c - 1) * beta a c) := by
  set f : ℝ → ℝ≥0∞ := fun y =>
    if 0 < y ∧ y < t then ENNReal.ofReal (y ^ (a - 1) * (t - y) ^ (c - 1)) else 0 with hf
  have hfm : Measurable f := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  have hmap : ∫⁻ u, f (t * u) = ENNReal.ofReal |t⁻¹| * ∫⁻ y, f y := by
    rw [← lintegral_map hfm (measurable_const_mul t), Real.map_volume_mul_left ht.ne',
      lintegral_smul_measure, smul_eq_mul]
  have hpt : ∀ u, f (t * u) = ENNReal.ofReal (t ^ (a + c - 2) * beta a c) * betaPDF a c u := by
    intro u
    simp only [hf, betaPDF, betaPDFReal]
    by_cases hu : 0 < u ∧ u < 1
    · have h1 : 0 < t * u ∧ t * u < t := ⟨mul_pos ht hu.1, by nlinarith [hu.2]⟩
      rw [ite_eq_left h1, ite_eq_left hu, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _)
        (beta_pos ha hc).le)]
      congr 1
      have hb := (beta_pos ha hc).ne'
      have e1 : t - t * u = t * (1 - u) := by ring
      rw [e1, Real.mul_rpow ht.le hu.1.le, Real.mul_rpow ht.le (by linarith [hu.2])]
      have e2 : t ^ (a + c - 2) = t ^ (a - 1) * t ^ (c - 1) := by
        rw [← Real.rpow_add ht]; ring_nf
      rw [e2]; field_simp
    · have h1 : ¬ (0 < t * u ∧ t * u < t) := by
        rintro ⟨h1, h2⟩
        exact hu ⟨pos_of_mul_pos_right h1 ht.le, by nlinarith⟩
      rw [ite_eq_right h1, ite_eq_right hu, ENNReal.ofReal_zero, mul_zero]
  have hl : ∫⁻ u, f (t * u) = ENNReal.ofReal (t ^ (a + c - 2) * beta a c) := by
    simp_rw [hpt]; have hbm : Measurable (betaPDF a c) := (measurable_betaPDFReal a c).ennreal_ofReal
    rw [lintegral_const_mul _ hbm, lintegral_betaPDF_eq_one ha hc, mul_one]
  rw [hl, abs_of_pos (inv_pos.2 ht)] at hmap
  have hti : ENNReal.ofReal t * ENNReal.ofReal t⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one]
  calc ∫⁻ y, f y = ENNReal.ofReal t * (ENNReal.ofReal t⁻¹ * ∫⁻ y, f y) := by
        rw [← mul_assoc, hti, one_mul]
    _ = ENNReal.ofReal t * ENNReal.ofReal (t ^ (a + c - 2) * beta a c) := by rw [hmap]
    _ = ENNReal.ofReal (t ^ (a + c - 1) * beta a c) := by
        rw [← ENNReal.ofReal_mul ht.le]; congr 1
        have : t ^ (a + c - 1) = t * t ^ (a + c - 2) := by
          rw [show a + c - 1 = 1 + (a + c - 2) by ring, Real.rpow_add ht, Real.rpow_one]
        rw [this]; ring


/-- Truncated Dirichlet-type integrand on `ℝⁿ` with "slack" exponent `b` and total `t`. -/
noncomputable def sliceKernel {n : ℕ} (a : Fin n → ℝ) (b t : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  if (∀ i, 0 < x i) ∧ ∑ i, x i < t then
    ENNReal.ofReal ((∏ i, x i ^ (a i - 1)) * (t - ∑ i, x i) ^ (b - 1)) else 0

theorem measurable_sliceKernel {n : ℕ} (a : Fin n → ℝ) (b t : ℝ) : Measurable (sliceKernel a b t) := by
  have h1 : MeasurableSet {x : Fin n → ℝ | ∀ i, 0 < x i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_lt measurable_const (measurable_pi_apply k)
  have hs : MeasurableSet {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i < t} :=
    h1.inter (measurableSet_lt
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const)
  have hm : Measurable fun x : Fin n → ℝ =>
      ENNReal.ofReal ((∏ i, x i ^ (a i - 1)) * (t - ∑ i, x i) ^ (b - 1)) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.mul
    · exact Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _
    · exact (measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)).pow_const _
  unfold sliceKernel
  exact Measurable.ite hs hm measurable_const

theorem sliceKernel_eq_zero_of_nonpos {n : ℕ} (a : Fin n → ℝ) (b : ℝ) {t : ℝ} (ht : t ≤ 0)
    (x : Fin n → ℝ) : sliceKernel a b t x = 0 := by
  unfold sliceKernel
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  have : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (h1 i).le
  linarith

theorem sliceKernel_snoc {n : ℕ} (a : Fin (n + 1) → ℝ) (b t : ℝ) (x : Fin n → ℝ) (y : ℝ) :
    sliceKernel a b t (Fin.snoc x y) =
      (if 0 < y then ENNReal.ofReal (y ^ (a (Fin.last n) - 1)) else 0) *
        sliceKernel (fun i => a (Fin.castSucc i)) b (t - y) x := by
  unfold sliceKernel
  simp only [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.forall_fin_succ']
  by_cases hy : 0 < y
  · rw [ite_eq_left hy]
    by_cases hx : (∀ i, 0 < x i) ∧ ∑ i, x i < t - y
    · rw [ite_eq_left hx, ite_eq_left ⟨⟨hx.1, hy⟩, by linarith [hx.2]⟩,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _)]
      congr 1
      rw [show t - (∑ i, x i + y) = t - y - ∑ i, x i by ring]; ring
    · rw [ite_eq_right hx, mul_zero, ite_eq_right]
      rintro ⟨⟨h1, -⟩, h2⟩
      exact hx ⟨h1, by linarith⟩
  · rw [ite_eq_right hy, zero_mul, ite_eq_right]
    rintro ⟨⟨-, h1⟩, -⟩
    exact hy h1

/-- **Generalized Dirichlet integral** (by induction on `n`, Tonelli + scaled Beta integral). -/
theorem lintegral_sliceKernel : ∀ (n : ℕ) (a : Fin n → ℝ) (b t : ℝ), (∀ i, 0 < a i) → 0 < b → 0 < t →
    ∫⁻ x, sliceKernel a b t x =
      ENNReal.ofReal (t ^ (∑ i, a i + b - 1) * ((∏ i, Real.Gamma (a i)) * Real.Gamma b /
        Real.Gamma (∑ i, a i + b)))
  | 0, a, b, t, _, hb, ht => by
    rw [volume_pi, Measure.pi_of_empty (x := isEmptyElim), lintegral_dirac]
    have hg := (Real.Gamma_pos_of_pos hb).ne'
    simp [sliceKernel, ht, hg]
  | n + 1, a, b, t, ha, hb, ht => by
    set a' : Fin n → ℝ := fun i => a (Fin.castSucc i) with ha'
    set al := a (Fin.last n)
    have ha'p : ∀ i, 0 < a' i := fun i => ha _
    have hal : 0 < al := ha _
    set S := ∑ i, a' i
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => (ha'p i).le
    set C := (∏ i, Real.Gamma (a' i)) * Real.Gamma b / Real.Gamma (S + b)
    have hC : 0 ≤ C := (div_pos (mul_pos (Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (ha'p i))
      (Real.Gamma_pos_of_pos hb)) (Real.Gamma_pos_of_pos (by linarith))).le
    have e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    rw [← e.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    rw [Measure.volume_eq_prod, lintegral_prod (fun z => sliceKernel a b t ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm z)) ((measurable_sliceKernel a b t).comp
      (MeasurableEquiv.measurable _)).aemeasurable]
    have hin : ∀ y : ℝ, ∫⁻ x : Fin n → ℝ, sliceKernel a b t ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm (y, x)) =
        (if 0 < y ∧ y < t then ENNReal.ofReal (y ^ (al - 1) * (t - y) ^ ((S + b) - 1)) else 0) *
          ENNReal.ofReal C := by
      intro y
      have hpt : ∀ x : Fin n → ℝ, (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm (y, x) = Fin.snoc x y := by
        intro x
        simp [MeasurableEquiv.piFinSuccAbove, Fin.snocEquiv]
      simp_rw [hpt, sliceKernel_snoc]
      rw [lintegral_const_mul _ (measurable_sliceKernel _ _ _)]
      by_cases hy : 0 < y ∧ y < t
      · rw [ite_eq_left hy.1, ite_eq_left hy, lintegral_sliceKernel n a' b (t - y) ha'p hb (by linarith),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hy.1.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hy.1.le _)
            (Real.rpow_nonneg (by linarith) _))]
        congr 1; ring
      · rw [ite_eq_right hy, zero_mul]
        by_cases h0 : 0 < y
        · have : t - y ≤ 0 := by
            by_contra h; exact hy ⟨h0, by linarith⟩
          simp_rw [sliceKernel_eq_zero_of_nonpos _ _ this]; simp
        · rw [ite_eq_right h0, zero_mul]
    simp_rw [hin]
    rw [lintegral_mul_const _ (by
      refine Measurable.ite ?_ (by fun_prop) measurable_const
      exact (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt measurable_id measurable_const)),
      lintegral_scaled_beta hal (by linarith) ht,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) (beta_pos hal (by linarith)).le)]
    congr 1
    simp only [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, beta]
    have hg : Real.Gamma (S + b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hg2 : Real.Gamma (S + al + b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hg3 : Real.Gamma (al + (S + b)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [show al + (S + b) - 1 = S + al + b - 1 by ring, show al + (S + b) = S + al + b by ring]
    simp only [C, S, a', al]
    have hg' : Real.Gamma (∑ i, a (Fin.castSucc i) + b) ≠ 0 := hg
    field_simp

/-- Chart of the simplex: `x ↦ (x₀, …, x_{n-1}, 1 - Σ x)`. -/
def simplexChart {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.snoc x (1 - ∑ i, x i)

theorem measurable_simplexChart (n : ℕ) : Measurable (simplexChart (n := n)) := by
  refine measurable_pi_iff.2 fun k => ?_
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [simplexChart, Fin.snoc_last]
    exact measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  · simp only [simplexChart, Fin.snoc_castSucc]
    exact measurable_pi_apply i

/-- Base measure on the `(n+1)`-simplex: Lebesgue measure on `ℝⁿ` pushed forward by the chart. -/
noncomputable def dirBase (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  (volume : Measure (Fin n → ℝ)).map simplexChart

theorem dirNorm_castSucc {n : ℕ} (β : Fin (n + 1) → ℝ) :
    dirNorm β = (∏ i : Fin n, Real.Gamma (β (Fin.castSucc i))) * Real.Gamma (β (Fin.last n)) /
      Real.Gamma (∑ i : Fin n, β (Fin.castSucc i) + β (Fin.last n)) := by
  simp only [dirNorm, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]

theorem ofReal_dirPDFReal_chart {n : ℕ} {β : Fin (n + 1) → ℝ} (x : Fin n → ℝ) :
    ENNReal.ofReal (dirPDFReal β (simplexChart x)) =
      sliceKernel (fun i => β (Fin.castSucc i)) (β (Fin.last n)) 1 x * ENNReal.ofReal (dirNorm β)⁻¹ := by
  unfold dirPDFReal sliceKernel
  have hmem : simplexChart x ∈ simplex ↔ (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := by
    simp only [simplex, simplexChart, Set.mem_ofPred_eq, Fin.forall_fin_succ', Fin.snoc_castSucc,
      Fin.snoc_last, Fin.sum_univ_castSucc, sub_pos]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by ring⟩
  by_cases h : (∀ i, 0 < x i) ∧ ∑ i, x i < 1
  · rw [ite_eq_left (hmem.2 h), ite_eq_left h]
    have hk : dirKernel β (simplexChart x) =
        (∏ i, x i ^ (β (Fin.castSucc i) - 1)) * (1 - ∑ i, x i) ^ (β (Fin.last n) - 1) := by
      simp only [dirKernel, simplexChart, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hk0 : 0 ≤ dirKernel β (simplexChart x) := by
      rw [hk]
      exact mul_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (h.1 i).le _)
        (Real.rpow_nonneg (by linarith [h.2]) _)
    rw [div_eq_mul_inv, ← hk]
    by_cases hd : 0 ≤ (dirNorm β)⁻¹
    · rw [ENNReal.ofReal_mul hk0]
    · have hd : (dirNorm β)⁻¹ < 0 := lt_of_not_ge hd
      rw [ENNReal.ofReal_of_nonpos hd.le, mul_zero,
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk0 hd.le)]
  · rw [ite_eq_right (fun hm => h (hmem.1 hm)), ite_eq_right h, zero_mul, ENNReal.ofReal_zero]

/-- **The Dirichlet integral, all `K = n + 1 ≥ 1`.** Every Dirichlet density integrates to `1`
against `dirBase n`, i.e. `∫_{simplex} ∏ θₖ^(βₖ-1) dθ = ∏ Γ(βₖ) / Γ(Σ βₖ)`. -/
theorem isDirichletBase_dirBase (n : ℕ) : IsDirichletBase (dirBase n) := by
  intro β hβ
  constructor
  rw [prior, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, dirBase,
    lintegral_map (measurable_dirPDFReal β).ennreal_ofReal (measurable_simplexChart n)]
  simp_rw [ofReal_dirPDFReal_chart]
  rw [lintegral_mul_const _ (measurable_sliceKernel _ _ _),
    lintegral_sliceKernel n _ _ 1 (fun i => hβ _) (hβ _) one_pos, Real.one_rpow, one_mul,
    ← dirNorm_castSucc, ← ENNReal.ofReal_mul (dirNorm_pos hβ).le,
    mul_inv_cancel₀ (dirNorm_pos hβ).ne', ENNReal.ofReal_one]


/-- The Dirichlet distribution `Dir(α)` on `Fin (n+1) → ℝ` (supported on the open simplex). -/
noncomputable def dirichlet {n : ℕ} (α : Fin (n + 1) → ℝ) : Measure (Fin (n + 1) → ℝ) :=
  prior (dirBase n) α

theorem isProbabilityMeasure_dirichlet {n : ℕ} {α : Fin (n + 1) → ℝ} (hα : ∀ k, 0 < α k) :
    IsProbabilityMeasure (dirichlet α) :=
  isDirichletBase_dirBase n α hα

/-- **Exact Dirichlet-categorical conjugacy, unconditional, every `K = n + 1`.** -/
theorem posterior_eq_dirichlet {n : ℕ} {α : Fin (n + 1) → ℝ} (hα : ∀ k, 0 < α k)
    (d : List (Fin (n + 1))) : posterior (dirBase n) α d = dirichlet (batch α d) :=
  posterior_eq_prior (isDirichletBase_dirBase n) hα d

/-- Marginal likelihood `B(α + c)/B(α)`, unconditional. -/
theorem marginal_eq_dirichlet {n : ℕ} {α : Fin (n + 1) → ℝ} (hα : ∀ k, 0 < α k)
    (d : List (Fin (n + 1))) : marginal (dirBase n) α d = ENNReal.ofReal (evidence α d) :=
  marginal_eq (isDirichletBase_dirBase n) hα d

theorem isProbabilityMeasure_posterior_dirichlet {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα : ∀ k, 0 < α k) (d : List (Fin (n + 1))) :
    IsProbabilityMeasure (posterior (dirBase n) α d) :=
  isProbabilityMeasure_posterior (isDirichletBase_dirBase n) hα d

/-- `E[θₖ] = αₖ / Σα` under `Dir(α)`, unconditional. -/
theorem integral_dirichlet_coord {n : ℕ} {α : Fin (n + 1) → ℝ} (hα : ∀ k, 0 < α k)
    (k : Fin (n + 1)) : ∫ θ, θ k ∂(dirichlet α) = mean α k :=
  integral_prior_coord (isDirichletBase_dirBase n) hα k

/-- Posterior mean `(αₖ + cₖ)/(Σα + n)`, unconditional. -/
theorem posterior_mean_dirichlet {n : ℕ} {α : Fin (n + 1) → ℝ} (hα : ∀ k, 0 < α k)
    (d : List (Fin (n + 1))) (k : Fin (n + 1)) :
    ∫ θ, θ k ∂(posterior (dirBase n) α d) = (α k + counts d k) / (total α + d.length) :=
  posterior_mean (isDirichletBase_dirBase n) hα d k

/-- Predictive `P(next = k | d) = (αₖ + cₖ)/(Σα + n)`, unconditional. -/
theorem predictive_eq_dirichlet {n : ℕ} {α : Fin (n + 1) → ℝ} (hα : ∀ k, 0 < α k)
    (d : List (Fin (n + 1))) (k : Fin (n + 1)) :
    predictive (dirBase n) α d k = (α k + counts d k) / (total α + d.length) :=
  predictive_eq (isDirichletBase_dirBase n) hα d k

/-- Consistency of the posterior mean, unconditional. -/
theorem posterior_mean_sub_freq_tendsto_zero_dirichlet {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα : ∀ k, 0 < α k) (x : ℕ → Fin (n + 1)) (k : Fin (n + 1)) :
    Tendsto (fun N : ℕ => (∫ θ, θ k ∂(posterior (dirBase n) α ((List.range N).map x))) -
      (counts ((List.range N).map x) k : ℝ) / N) atTop (𝓝 0) :=
  posterior_mean_sub_freq_tendsto_zero (isDirichletBase_dirBase n) hα x k

/-- Concrete `K = 3` instance of the Dirichlet integral: `∫_{simplex} θ₀ θ₁ θ₂² dθ` normalizes
`Dir(2,2,3)`, i.e. `Dir(2,2,3)` is a probability measure. -/
theorem ex_dirichlet3_prob : IsProbabilityMeasure (dirichlet (![2, 2, 3] : Fin 3 → ℝ)) :=
  isProbabilityMeasure_dirichlet (by intro k; fin_cases k <;> norm_num)

/-! ## 8. Measure-level examples (any base measure normalizing Dirichlet densities) -/

/-- Dir(1,1,1), data `0,2,2,1,2`: the Bayes posterior is `Dir(2,2,4)`, the posterior means are
`(1/4, 1/4, 1/2)`, and the predictive `P(next = 2)` is `1/2`. -/
theorem ex_uniform3_measure (ν : Measure (Fin 3 → ℝ)) (hν : IsDirichletBase ν) :
    posterior ν ![1, 1, 1] [0, 2, 2, 1, 2] = prior ν ![2, 2, 4] ∧
      ∫ θ, θ 0 ∂(posterior ν ![1, 1, 1] [0, 2, 2, 1, 2]) = 1 / 4 ∧
      ∫ θ, θ 1 ∂(posterior ν ![1, 1, 1] [0, 2, 2, 1, 2]) = 1 / 4 ∧
      ∫ θ, θ 2 ∂(posterior ν ![1, 1, 1] [0, 2, 2, 1, 2]) = 1 / 2 ∧
      predictive ν ![1, 1, 1] [0, 2, 2, 1, 2] 2 = 1 / 2 := by
  have hα : ∀ k, 0 < (![1, 1, 1] : Fin 3 → ℝ) k := by intro k; fin_cases k <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [posterior_eq_prior hν hα]; congr 1
    funext k; fin_cases k <;> simp [batch, counts] <;> norm_num
  all_goals first
    | (rw [posterior_mean hν hα]; simp [counts, total, Fin.sum_univ_three]; norm_num)
    | (rw [predictive_eq hν hα]; simp [counts, total, Fin.sum_univ_three]; norm_num)

/-- The same example with NO hypothesis: the actual Dirichlet measures on the 3-simplex. -/
theorem ex_uniform3_dirichlet :
    posterior (dirBase 2) ![1, 1, 1] [0, 2, 2, 1, 2] = dirichlet ![2, 2, 4] ∧
      ∫ θ, θ 0 ∂(posterior (dirBase 2) ![1, 1, 1] [0, 2, 2, 1, 2]) = 1 / 4 ∧
      ∫ θ, θ 1 ∂(posterior (dirBase 2) ![1, 1, 1] [0, 2, 2, 1, 2]) = 1 / 4 ∧
      ∫ θ, θ 2 ∂(posterior (dirBase 2) ![1, 1, 1] [0, 2, 2, 1, 2]) = 1 / 2 ∧
      predictive (dirBase 2) ![1, 1, 1] [0, 2, 2, 1, 2] 2 = 1 / 2 :=
  ex_uniform3_measure (dirBase 2) (isDirichletBase_dirBase 2)

end StatKit.DirichletMultinomial
