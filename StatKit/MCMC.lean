import StatKit.InformationTheory

/-!
# StatKit.MCMC: finite-state Markov chains, Metropolis-Hastings, Gibbs, Dobrushin contraction

Finite state spaces `[Fintype α] [DecidableEq α]`, reusing `IsPMF`, `IsMarkovKernel`,
`pushforward`, `tvDist` from `StatKit.InformationTheory`.
* Kernel algebra: `idKernel`, `compKernel` (`(PQ)(x,z) = ∑ y P x y Q y z`), associativity,
  `pushforward_comp`, `iterKernel P n` (`Pⁿ`), `iterKernel_succ_left` (`Pⁿ⁺¹ = P Pⁿ`).
* `IsStationary P π` (`πP = π`), preserved by `Pⁿ`; `DetailedBalance P π`
  (`π x P x y = π y P y x`), `detailedBalance_stationary`, `detailedBalance_iter`.
* Metropolis-Hastings `mhKernel π q` with zero-guarded acceptance `mhAccept`:
  `mhKernel_isMarkovKernel` (no strict positivity), exact `mhKernel_detailedBalance` under
  support symmetry, `mhKernel_stationary`; random-walk Metropolis `mhAccept_symm`
  (`min 1 (π y / π x)`) and the independence sampler `mhAccept_indep` (importance-weight ratio).
* Two-coordinate Gibbs on `α × β`: `gibbsXKernel`, `gibbsYKernel` are Markov, reversible and
  `π`-invariant; the systematic sweep `gibbsSweep` is Markov and `π`-invariant.
* Dobrushin: `dobrushin_contraction` (`TV(μP, νP) ≤ ρ TV(μ, ν)` when all row TVs `≤ ρ`),
  geometric convergence `tv_iter_le` (`TV(μPⁿ, π) ≤ ρⁿ TV(μ, π) ≤ ρⁿ`), and uniqueness of the
  stationary pmf when `ρ < 1`.
* Example: target `(1/3, 2/3)` on `Bool` with the flip proposal: exact kernel `mhEx_eq`,
  Dobrushin coefficient `1/2`, `TV(μPⁿ, π) ≤ (1/2)ⁿ`, tightness at `n = 1`, and the uniform pmf
  is not stationary.

Not covered: general state spaces, spectral gaps, mixing-time lower bounds, MCMC CLTs.
-/

namespace StatKit.MCMC
open Finset StatKit.InformationTheory

set_option linter.unusedSectionVars false

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]

/-! ### Kernel algebra -/

/-- Identity kernel. -/
def idKernel (x y : α) : ℝ := if x = y then 1 else 0

/-- Kernel composition `(P Q)(x, z) = ∑ y, P x y * Q y z`. -/
def compKernel (P : α → β → ℝ) (Q : β → γ → ℝ) (x : α) (z : γ) : ℝ := ∑ y, P x y * Q y z

theorem idKernel_isMarkovKernel : IsMarkovKernel (idKernel : α → α → ℝ) :=
  ⟨fun x y => by unfold idKernel; split_ifs <;> norm_num, fun x => by simp [idKernel]⟩

theorem compKernel_isMarkovKernel {P : α → β → ℝ} {Q : β → γ → ℝ} (hP : IsMarkovKernel P)
    (hQ : IsMarkovKernel Q) : IsMarkovKernel (compKernel P Q) := by
  refine ⟨fun x z => sum_nonneg fun y _ => mul_nonneg (hP.1 x y) (hQ.1 y z), fun x => ?_⟩
  unfold compKernel; rw [sum_comm]; simp_rw [← mul_sum, hQ.2, mul_one, hP.2]

theorem pushforward_comp (P : α → β → ℝ) (Q : β → γ → ℝ) (μ : α → ℝ) :
    pushforward (compKernel P Q) μ = pushforward Q (pushforward P μ) := by
  funext z
  unfold pushforward compKernel
  simp_rw [mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem pushforward_id (μ : α → ℝ) : pushforward idKernel μ = μ := by
  funext y; simp [pushforward, idKernel]

theorem compKernel_id (P : α → β → ℝ) : compKernel P idKernel = P := by
  funext x z; simp [compKernel, idKernel]

theorem id_compKernel (P : α → β → ℝ) : compKernel idKernel P = P := by
  funext x z; simp [compKernel, idKernel]

theorem compKernel_assoc {δ : Type*} (P : α → β → ℝ) (Q : β → γ → ℝ) (R : γ → δ → ℝ) :
    compKernel (compKernel P Q) R = compKernel P (compKernel Q R) := by
  funext x w
  unfold compKernel
  simp_rw [sum_mul, mul_sum, mul_assoc]
  exact sum_comm

/-- `n`-step transition kernel `Pⁿ`. -/
def iterKernel (P : α → α → ℝ) : ℕ → α → α → ℝ
  | 0 => idKernel
  | n + 1 => compKernel (iterKernel P n) P

theorem iterKernel_zero (P : α → α → ℝ) : iterKernel P 0 = idKernel := rfl

theorem iterKernel_succ (P : α → α → ℝ) (n : ℕ) :
    iterKernel P (n + 1) = compKernel (iterKernel P n) P := rfl

theorem iterKernel_one (P : α → α → ℝ) : iterKernel P 1 = P := by
  rw [iterKernel_succ, iterKernel_zero, id_compKernel]

theorem iterKernel_succ_left (P : α → α → ℝ) (n : ℕ) :
    iterKernel P (n + 1) = compKernel P (iterKernel P n) := by
  induction n with
  | zero => rw [iterKernel_one, iterKernel_zero, compKernel_id]
  | succ n ih => rw [iterKernel_succ, ih, compKernel_assoc, ← iterKernel_succ, ← ih]

theorem iterKernel_isMarkovKernel {P : α → α → ℝ} (hP : IsMarkovKernel P) (n : ℕ) :
    IsMarkovKernel (iterKernel P n) := by
  induction n with
  | zero => exact idKernel_isMarkovKernel
  | succ n ih => exact compKernel_isMarkovKernel ih hP

theorem pushforward_iter_succ (P : α → α → ℝ) (n : ℕ) (μ : α → ℝ) :
    pushforward (iterKernel P (n + 1)) μ = pushforward P (pushforward (iterKernel P n) μ) :=
  pushforward_comp _ _ _

theorem iter_isPMF {P : α → α → ℝ} (hP : IsMarkovKernel P) {μ : α → ℝ} (hμ : IsPMF μ) (n : ℕ) :
    IsPMF (pushforward (iterKernel P n) μ) :=
  pushforward_isPMF (iterKernel_isMarkovKernel hP n) hμ

/-! ### Stationarity and detailed balance -/

/-- `π` is stationary for `P`: `π P = π`. -/
def IsStationary (P : α → α → ℝ) (π : α → ℝ) : Prop := pushforward P π = π

/-- Detailed balance (reversibility) of `P` with respect to `π`. -/
def DetailedBalance {σ : Type*} (P : σ → σ → ℝ) (π : σ → ℝ) : Prop :=
  ∀ x y, π x * P x y = π y * P y x

theorem IsStationary.comp {P Q : α → α → ℝ} {π : α → ℝ} (hP : IsStationary P π)
    (hQ : IsStationary Q π) : IsStationary (compKernel P Q) π := by
  unfold IsStationary at *; rw [pushforward_comp, hP, hQ]

theorem IsStationary.iter {P : α → α → ℝ} {π : α → ℝ} (h : IsStationary P π) (n : ℕ) :
    IsStationary (iterKernel P n) π := by
  induction n with
  | zero => exact pushforward_id π
  | succ n ih => unfold IsStationary at *; rw [pushforward_iter_succ, ih, h]

/-- Detailed balance implies stationarity. -/
theorem detailedBalance_stationary {P : α → α → ℝ} {π : α → ℝ} (hP : IsMarkovKernel P)
    (hdb : DetailedBalance P π) : IsStationary P π := by
  funext y
  unfold pushforward
  simp_rw [hdb _ y, ← mul_sum, hP.2, mul_one]

/-- Adjoint relation for products of `π`-reversible kernels. -/
theorem detailedBalance_comp_adj {P Q : α → α → ℝ} {π : α → ℝ} (hP : DetailedBalance P π)
    (hQ : DetailedBalance Q π) (x z : α) :
    π x * compKernel P Q x z = π z * compKernel Q P z x := by
  unfold compKernel
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  linear_combination Q y z * hP x y + P y x * hQ y z

/-- `Pⁿ` is `π`-reversible whenever `P` is. -/
theorem detailedBalance_iter {P : α → α → ℝ} {π : α → ℝ} (h : DetailedBalance P π) (n : ℕ) :
    DetailedBalance (iterKernel P n) π := by
  induction n with
  | zero => intro x y; unfold iterKernel idKernel; by_cases hxy : x = y
            · subst hxy; rfl
            · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), mul_zero, mul_zero]
  | succ n ih =>
    intro x z
    show π x * compKernel (iterKernel P n) P x z = π z * iterKernel P (n + 1) z x
    rw [detailedBalance_comp_adj ih h, ← iterKernel_succ_left]

/-! ### Metropolis-Hastings -/

/-- MH acceptance probability (zero-guarded). -/
noncomputable def mhAccept (π : α → ℝ) (q : α → α → ℝ) (x y : α) : ℝ :=
  if π x * q x y = 0 then 0 else min 1 ((π y * q y x) / (π x * q x y))

/-- Metropolis-Hastings kernel: propose with `q`, accept with `mhAccept`, else stay. -/
noncomputable def mhKernel (π : α → ℝ) (q : α → α → ℝ) (x y : α) : ℝ :=
  if x = y then 1 - ∑ z ∈ univ.erase x, q x z * mhAccept π q x z else q x y * mhAccept π q x y

theorem mhAccept_nonneg {π : α → ℝ} {q : α → α → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (hq : ∀ x y, 0 ≤ q x y) (x y : α) : 0 ≤ mhAccept π q x y := by
  unfold mhAccept; split_ifs
  · exact le_rfl
  · exact le_min zero_le_one (div_nonneg (mul_nonneg (hπ y) (hq y x)) (mul_nonneg (hπ x) (hq x y)))

theorem mhAccept_le_one (π : α → ℝ) (q : α → α → ℝ) (x y : α) : mhAccept π q x y ≤ 1 := by
  unfold mhAccept; split_ifs
  · exact zero_le_one
  · exact min_le_left _ _

theorem mh_reject_sum_le {π : α → ℝ} {q : α → α → ℝ} (hq : IsMarkovKernel q) (x : α) :
    ∑ z ∈ univ.erase x, q x z * mhAccept π q x z ≤ 1 :=
  calc ∑ z ∈ univ.erase x, q x z * mhAccept π q x z ≤ ∑ z ∈ univ.erase x, q x z :=
        sum_le_sum fun z _ => mul_le_of_le_one_right (hq.1 x z) (mhAccept_le_one π q x z)
    _ ≤ ∑ z, q x z := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun z _ _ => hq.1 x z
    _ = 1 := hq.2 x

theorem mhKernel_diag (π : α → ℝ) (q : α → α → ℝ) (x : α) :
    mhKernel π q x x = 1 - ∑ z ∈ univ.erase x, q x z * mhAccept π q x z := ite_eq_left rfl

theorem mhKernel_offdiag (π : α → ℝ) (q : α → α → ℝ) {x y : α} (h : x ≠ y) :
    mhKernel π q x y = q x y * mhAccept π q x y := ite_eq_right h

/-- The MH kernel is a Markov kernel (no strict positivity needed). -/
theorem mhKernel_isMarkovKernel {π : α → ℝ} {q : α → α → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (hq : IsMarkovKernel q) : IsMarkovKernel (mhKernel π q) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · by_cases h : x = y
    · subst h; rw [mhKernel_diag]; linarith [mh_reject_sum_le (π := π) hq x]
    · rw [mhKernel_offdiag _ _ h]; exact mul_nonneg (hq.1 x y) (mhAccept_nonneg hπ hq.1 x y)
  · have hs : ∑ z ∈ univ.erase x, mhKernel π q x z = ∑ z ∈ univ.erase x, q x z * mhAccept π q x z :=
      sum_congr rfl fun z hz => mhKernel_offdiag _ _ (ne_of_mem_erase hz).symm
    rw [← add_sum_erase _ _ (mem_univ x), hs, mhKernel_diag]; ring

theorem mul_min_div {a b : ℝ} (ha : 0 < a) : a * min 1 (b / a) = min a b := by
  rw [mul_min_of_nonneg _ _ ha.le, mul_one, mul_div_cancel₀ _ ha.ne']

/-- **Exact detailed balance** of the MH kernel under support symmetry. -/
theorem mhKernel_detailedBalance {π : α → ℝ} {q : α → α → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (hq : IsMarkovKernel q) (hsupp : ∀ x y, π x * q x y = 0 ↔ π y * q y x = 0) :
    DetailedBalance (mhKernel π q) π := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; rfl
  rw [mhKernel_offdiag _ _ hxy, mhKernel_offdiag _ _ (Ne.symm hxy), ← mul_assoc, ← mul_assoc]
  unfold mhAccept
  by_cases h0 : π x * q x y = 0
  · rw [ite_eq_left h0, ite_eq_left ((hsupp x y).1 h0)]; simp
  · have h1 : π y * q y x ≠ 0 := fun h => h0 ((hsupp x y).2 h)
    rw [ite_eq_right h0, ite_eq_right h1]
    have ha : 0 < π x * q x y := lt_of_le_of_ne (mul_nonneg (hπ x) (hq.1 x y)) (Ne.symm h0)
    have hb : 0 < π y * q y x := lt_of_le_of_ne (mul_nonneg (hπ y) (hq.1 y x)) (Ne.symm h1)
    rw [mul_min_div ha, mul_min_div hb, min_comm]

/-- The MH kernel leaves its target invariant. -/
theorem mhKernel_stationary {π : α → ℝ} {q : α → α → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (hq : IsMarkovKernel q) (hsupp : ∀ x y, π x * q x y = 0 ↔ π y * q y x = 0) :
    IsStationary (mhKernel π q) π :=
  detailedBalance_stationary (mhKernel_isMarkovKernel hπ hq) (mhKernel_detailedBalance hπ hq hsupp)

/-- Support symmetry from a positive target and a proposal with symmetric support. -/
theorem supp_symm_of_pos {π : α → ℝ} {q : α → α → ℝ} (hπ : ∀ x, 0 < π x)
    (hq : ∀ x y, q x y = 0 ↔ q y x = 0) (x y : α) : π x * q x y = 0 ↔ π y * q y x = 0 := by
  rw [mul_eq_zero, mul_eq_zero, hq x y]
  simp [(hπ x).ne', (hπ y).ne']

/-- Random-walk Metropolis: symmetric proposal gives acceptance `min 1 (π y / π x)`. -/
theorem mhAccept_symm {π : α → ℝ} {q : α → α → ℝ} (hsym : ∀ x y, q x y = q y x) {x y : α}
    (hx : 0 < π x) (hxy : 0 < q x y) : mhAccept π q x y = min 1 (π y / π x) := by
  unfold mhAccept
  rw [ite_eq_right (mul_pos hx hxy).ne', hsym y x, mul_div_mul_right _ _ hxy.ne']

/-- Independence sampler `q x y = g y`: acceptance is the importance-weight ratio. -/
theorem mhAccept_indep {π g : α → ℝ} (hg : ∀ y, 0 < g y) {x y : α} (hx : 0 < π x) :
    mhAccept π (fun _ y => g y) x y = min 1 ((π y / g y) / (π x / g x)) := by
  unfold mhAccept
  rw [ite_eq_right (mul_pos hx (hg y)).ne']
  congr 1
  have := hg x; have := hg y
  field_simp

/-! ### Two-coordinate Gibbs sampler on `α × β` -/

/-- Marginal of the first coordinate. -/
def margX (π : α × β → ℝ) (x : α) : ℝ := ∑ y, π (x, y)

/-- Marginal of the second coordinate. -/
def margY (π : α × β → ℝ) (y : β) : ℝ := ∑ x, π (x, y)

/-- Gibbs update of `x` from `π(x' | y)`. -/
noncomputable def gibbsXKernel (π : α × β → ℝ) (p p' : α × β) : ℝ :=
  if p'.2 = p.2 then π (p'.1, p.2) / margY π p.2 else 0

/-- Gibbs update of `y` from `π(y' | x)`. -/
noncomputable def gibbsYKernel (π : α × β → ℝ) (p p' : α × β) : ℝ :=
  if p'.1 = p.1 then π (p.1, p'.2) / margX π p.1 else 0

/-- Systematic-scan Gibbs sweep: update `x`, then `y`. -/
noncomputable def gibbsSweep (π : α × β → ℝ) : α × β → α × β → ℝ :=
  compKernel (gibbsXKernel π) (gibbsYKernel π)

theorem gibbsXKernel_isMarkovKernel {π : α × β → ℝ} (hπ : ∀ p, 0 ≤ π p)
    (hY : ∀ y, 0 < margY π y) : IsMarkovKernel (gibbsXKernel π) := by
  refine ⟨fun p p' => ?_, fun p => ?_⟩
  · unfold gibbsXKernel; split_ifs
    · exact div_nonneg (hπ _) (hY _).le
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    simp only [gibbsXKernel, sum_ite_eq', mem_univ, ite_true]
    rw [← sum_div]; exact div_self (hY _).ne'

theorem gibbsYKernel_isMarkovKernel {π : α × β → ℝ} (hπ : ∀ p, 0 ≤ π p)
    (hX : ∀ x, 0 < margX π x) : IsMarkovKernel (gibbsYKernel π) := by
  refine ⟨fun p p' => ?_, fun p => ?_⟩
  · unfold gibbsYKernel; split_ifs
    · exact div_nonneg (hπ _) (hX _).le
    · exact le_rfl
  · rw [Fintype.sum_prod_type, sum_comm]
    simp only [gibbsYKernel, sum_ite_eq', mem_univ, ite_true]
    rw [← sum_div]; exact div_self (hX _).ne'

theorem gibbsXKernel_detailedBalance (π : α × β → ℝ) : DetailedBalance (gibbsXKernel π) π := by
  rintro ⟨x, y⟩ ⟨x', y'⟩
  unfold gibbsXKernel; dsimp only
  by_cases h : y' = y
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]

theorem gibbsYKernel_detailedBalance (π : α × β → ℝ) : DetailedBalance (gibbsYKernel π) π := by
  rintro ⟨x, y⟩ ⟨x', y'⟩
  unfold gibbsYKernel; dsimp only
  by_cases h : x' = x
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]

theorem gibbsXKernel_stationary {π : α × β → ℝ} (hπ : ∀ p, 0 ≤ π p)
    (hY : ∀ y, 0 < margY π y) : IsStationary (gibbsXKernel π) π :=
  detailedBalance_stationary (gibbsXKernel_isMarkovKernel hπ hY) (gibbsXKernel_detailedBalance π)

theorem gibbsYKernel_stationary {π : α × β → ℝ} (hπ : ∀ p, 0 ≤ π p)
    (hX : ∀ x, 0 < margX π x) : IsStationary (gibbsYKernel π) π :=
  detailedBalance_stationary (gibbsYKernel_isMarkovKernel hπ hX) (gibbsYKernel_detailedBalance π)

theorem gibbsSweep_isMarkovKernel {π : α × β → ℝ} (hπ : ∀ p, 0 ≤ π p)
    (hX : ∀ x, 0 < margX π x) (hY : ∀ y, 0 < margY π y) : IsMarkovKernel (gibbsSweep π) :=
  compKernel_isMarkovKernel (gibbsXKernel_isMarkovKernel hπ hY) (gibbsYKernel_isMarkovKernel hπ hX)

/-- The full Gibbs sweep preserves the joint target. -/
theorem gibbsSweep_stationary {π : α × β → ℝ} (hπ : ∀ p, 0 ≤ π p)
    (hX : ∀ x, 0 < margX π x) (hY : ∀ y, 0 < margY π y) : IsStationary (gibbsSweep π) π :=
  (gibbsXKernel_stationary hπ hY).comp (gibbsYKernel_stationary hπ hX)

/-! ### Dobrushin contraction and geometric convergence -/

/-- Positive part of `μ - ν`. -/
noncomputable def dPos (μ ν : α → ℝ) (x : α) : ℝ := max (μ x - ν x) 0

/-- Negative part of `μ - ν`. -/
noncomputable def dNeg (μ ν : α → ℝ) (x : α) : ℝ := max (ν x - μ x) 0

theorem max_parts (a : ℝ) : max a 0 - max (-a) 0 = a ∧ max a 0 + max (-a) 0 = |a| := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -a ≤ 0), abs_of_nonneg h]; constructor <;> ring
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -a), abs_of_nonpos h]; constructor <;> ring

theorem dPos_sub_dNeg (μ ν : α → ℝ) (x : α) : dPos μ ν x - dNeg μ ν x = μ x - ν x := by
  unfold dPos dNeg; rw [show ν x - μ x = -(μ x - ν x) by ring]; exact (max_parts _).1

theorem dPos_add_dNeg (μ ν : α → ℝ) (x : α) : dPos μ ν x + dNeg μ ν x = |μ x - ν x| := by
  unfold dPos dNeg; rw [show ν x - μ x = -(μ x - ν x) by ring]; exact (max_parts _).2

theorem sum_dPos_dNeg {μ ν : α → ℝ} (hμ : IsPMF μ) (hν : IsPMF ν) :
    ∑ x, dPos μ ν x = tvDist μ ν ∧ ∑ x, dNeg μ ν x = tvDist μ ν := by
  have h1 : ∑ x, dPos μ ν x - ∑ x, dNeg μ ν x = 0 := by
    rw [← sum_sub_distrib]; simp_rw [dPos_sub_dNeg]; rw [sum_sub_distrib, hμ.2, hν.2, sub_self]
  have h2 : ∑ x, dPos μ ν x + ∑ x, dNeg μ ν x = 2 * tvDist μ ν := by
    rw [← sum_add_distrib]; simp_rw [dPos_add_dNeg]; unfold tvDist; ring
  constructor <;> linarith

theorem tvDist_eq_zero {p q : α → ℝ} (h : tvDist p q = 0) : p = q := by
  have hs : ∑ x, |p x - q x| = 0 := by unfold tvDist at h; linarith
  funext x
  have := (sum_eq_zero_iff_of_nonneg fun x _ => abs_nonneg (p x - q x)).1 hs x (mem_univ x)
  exact sub_eq_zero.1 (abs_eq_zero.1 this)

/-- **Dobrushin contraction**: if every pair of rows of `P` is within TV `ρ`, then `P`
contracts TV between pmfs by the factor `ρ`. -/
theorem dobrushin_contraction {P : α → α → ℝ} (hP : IsMarkovKernel P) {ρ : ℝ}
    (hρ : ∀ x y, tvDist (P x) (P y) ≤ ρ) {μ ν : α → ℝ} (hμ : IsPMF μ) (hν : IsPMF ν) :
    tvDist (pushforward P μ) (pushforward P ν) ≤ ρ * tvDist μ ν := by
  set T := tvDist μ ν with hT
  obtain ⟨hSp, hSm⟩ := sum_dPos_dNeg hμ hν
  have hT0 : 0 ≤ T := tvDist_nonneg μ ν
  have hp0 : ∀ x, 0 ≤ dPos μ ν x := fun x => le_max_right _ _
  have hm0 : ∀ x, 0 ≤ dNeg μ ν x := fun x => le_max_right _ _
  have hz : ∀ z, T * (pushforward P μ z - pushforward P ν z) =
      ∑ x, ∑ y, dPos μ ν x * dNeg μ ν y * (P x z - P y z) := by
    intro z
    have e1 : pushforward P μ z - pushforward P ν z =
        ∑ x, dPos μ ν x * P x z - ∑ y, dNeg μ ν y * P y z := by
      unfold pushforward; rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sub_mul, ← sub_mul, dPos_sub_dNeg]
    have e2 : ∑ x, ∑ y, dPos μ ν x * dNeg μ ν y * (P x z - P y z) =
        (∑ x, dPos μ ν x * P x z) * (∑ y, dNeg μ ν y) -
          (∑ x, dPos μ ν x) * (∑ y, dNeg μ ν y * P y z) := by
      rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      ring
    rw [e1, e2, hSp, hSm]; ring
  have hb : T * tvDist (pushforward P μ) (pushforward P ν) ≤ T * (ρ * T) :=
    calc T * tvDist (pushforward P μ) (pushforward P ν)
        = (1 / 2) * ∑ z, |∑ x, ∑ y, dPos μ ν x * dNeg μ ν y * (P x z - P y z)| := by
          unfold tvDist
          rw [mul_left_comm, mul_sum]
          congr 1
          refine sum_congr rfl fun z _ => ?_
          rw [← hz z, abs_mul, abs_of_nonneg hT0]
      _ ≤ (1 / 2) * ∑ z, ∑ x, ∑ y, dPos μ ν x * dNeg μ ν y * |P x z - P y z| := by
          gcongr with z
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
            (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun y _ => ?_)))
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 x) (hm0 y))]
      _ = ∑ x, ∑ y, dPos μ ν x * dNeg μ ν y * tvDist (P x) (P y) := by
          unfold tvDist
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [← mul_sum]; ring
      _ ≤ ∑ x, ∑ y, dPos μ ν x * dNeg μ ν y * ρ :=
          sum_le_sum fun x _ => sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hρ x y) (mul_nonneg (hp0 x) (hm0 y))
      _ = T * (ρ * T) := by
          rw [show (∑ x, ∑ y, dPos μ ν x * dNeg μ ν y * ρ) =
              (∑ x, dPos μ ν x) * (∑ y, dNeg μ ν y) * ρ by
                rw [sum_mul_sum, sum_mul]
                exact sum_congr rfl fun x _ => by rw [sum_mul], hSp, hSm]
          ring
  rcases hT0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_left hb hpos
  · rw [← hzero, mul_zero]
    have := tvDist_dpi hP μ ν
    rw [← hT, ← hzero] at this
    exact this

/-- **Geometric convergence to stationarity** under a Dobrushin coefficient `ρ`. -/
theorem tv_iter_le {P : α → α → ℝ} (hP : IsMarkovKernel P) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ x y, tvDist (P x) (P y) ≤ ρ) {π : α → ℝ} (hπ : IsPMF π) (hst : IsStationary P π)
    {μ : α → ℝ} (hμ : IsPMF μ) (n : ℕ) :
    tvDist (pushforward (iterKernel P n) μ) π ≤ ρ ^ n * tvDist μ π := by
  induction n with
  | zero => rw [iterKernel_zero, pushforward_id, pow_zero, one_mul]
  | succ n ih =>
    calc tvDist (pushforward (iterKernel P (n + 1)) μ) π
        = tvDist (pushforward P (pushforward (iterKernel P n) μ)) (pushforward P π) := by
          rw [pushforward_iter_succ, hst]
      _ ≤ ρ * tvDist (pushforward (iterKernel P n) μ) π :=
          dobrushin_contraction hP hρ (iter_isPMF hP hμ n) hπ
      _ ≤ ρ * (ρ ^ n * tvDist μ π) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (n + 1) * tvDist μ π := by ring

theorem tv_iter_le_pow {P : α → α → ℝ} (hP : IsMarkovKernel P) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ x y, tvDist (P x) (P y) ≤ ρ) {π : α → ℝ} (hπ : IsPMF π) (hst : IsStationary P π)
    {μ : α → ℝ} (hμ : IsPMF μ) (n : ℕ) :
    tvDist (pushforward (iterKernel P n) μ) π ≤ ρ ^ n :=
  (tv_iter_le hP hρ0 hρ hπ hst hμ n).trans
    (mul_le_of_le_one_right (pow_nonneg hρ0 n) (tvDist_le_one hμ hπ))

/-- Uniqueness of the stationary pmf when the Dobrushin coefficient is `< 1`. -/
theorem stationary_unique {P : α → α → ℝ} (hP : IsMarkovKernel P) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : ∀ x y, tvDist (P x) (P y) ≤ ρ) {π₁ π₂ : α → ℝ} (h₁ : IsPMF π₁) (h₂ : IsPMF π₂)
    (hs₁ : IsStationary P π₁) (hs₂ : IsStationary P π₂) : π₁ = π₂ := by
  have h := dobrushin_contraction hP hρ h₁ h₂
  rw [hs₁, hs₂] at h
  have h0 := tvDist_nonneg π₁ π₂
  have : tvDist π₁ π₂ ≤ 0 := by nlinarith
  exact tvDist_eq_zero (le_antisymm this h0)

/-! ### Example: two-state Metropolis-Hastings, target `(1/3, 2/3)` -/

/-- Target `π(false) = 1/3`, `π(true) = 2/3`. -/
noncomputable def piEx : Bool → ℝ := bern (2 / 3)

/-- Flip proposal. -/
def flipQ (x y : Bool) : ℝ := if x = y then 0 else 1

/-- The MH chain for `piEx` with the flip proposal. -/
noncomputable def mhEx : Bool → Bool → ℝ := mhKernel piEx flipQ

theorem sum_erase_bool (f : Bool → ℝ) (b : Bool) : ∑ z ∈ univ.erase b, f z = f (!b) := by
  rw [sum_erase_eq_sub (mem_univ b), Fintype.sum_bool]; cases b <;> simp

theorem piEx_isPMF : IsPMF piEx := bern_isPMF (by norm_num) (by norm_num)

theorem flipQ_isMarkovKernel : IsMarkovKernel flipQ :=
  ⟨fun x y => by unfold flipQ; split_ifs <;> norm_num,
   fun x => by cases x <;> simp [flipQ]⟩

/-- Exact kernel: from `false` move w.p. `1`; from `true` move w.p. `1/2`, stay w.p. `1/2`. -/
theorem mhEx_eq : mhEx = fun x y => if x then 1 / 2 else (if y then 1 else 0) := by
  funext x y
  cases x <;> cases y <;>
    simp [mhEx, mhKernel, mhAccept, flipQ, piEx, bern] <;> norm_num

theorem mhEx_isMarkovKernel : IsMarkovKernel mhEx :=
  mhKernel_isMarkovKernel piEx_isPMF.1 flipQ_isMarkovKernel

theorem mhEx_stationary : IsStationary mhEx piEx :=
  mhKernel_stationary piEx_isPMF.1 flipQ_isMarkovKernel fun x y => by
    cases x <;> cases y <;> norm_num [piEx, bern, flipQ]

/-- Dobrushin coefficient `1/2` for the example chain. -/
theorem mhEx_dobrushin (x y : Bool) : tvDist (mhEx x) (mhEx y) ≤ 1 / 2 := by
  rw [mhEx_eq]
  cases x <;> cases y <;> simp [tvDist] <;> norm_num [abs_of_pos]

/-- `TV(μ Pⁿ, π) ≤ (1/2)ⁿ` for every initial pmf. -/
theorem mhEx_tv_le (μ : Bool → ℝ) (hμ : IsPMF μ) (n : ℕ) :
    tvDist (pushforward (iterKernel mhEx n) μ) piEx ≤ (1 / 2) ^ n :=
  tv_iter_le_pow mhEx_isMarkovKernel (by norm_num) mhEx_dobrushin piEx_isPMF mhEx_stationary hμ n

/-- Tightness at `n = 1` from `δ_false`: `TV = 1/3 = (1/2) · TV(δ_false, π)`. -/
theorem mhEx_tight :
    tvDist (pushforward (iterKernel mhEx 1) (bern 0)) piEx = 1 / 3 ∧
      tvDist (bern 0) piEx = 2 / 3 := by
  rw [iterKernel_one, mhEx_eq]
  constructor <;> simp [tvDist, pushforward, piEx, bern] <;> norm_num [abs_of_pos]

/-- The uniform pmf is not stationary for the example chain. -/
theorem uniform_not_stationary : ¬ IsStationary mhEx (bern (1 / 2)) := by
  intro h
  have := congrFun h true
  rw [mhEx_eq] at this
  simp [pushforward, bern] at this
  norm_num at this

end StatKit.MCMC
