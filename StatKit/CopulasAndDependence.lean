import StatKit.RobustStatistics

/-!
# StatKit.CopulasAndDependence: bivariate copulas and measures of dependence

Two-dimensional copulas `C : ℝ → ℝ → ℝ` on the unit square `[0, 1]²`, with every statement exact.

* `IsCopula C`: grounded, uniform margins, 2-increasing (`0 ≤ rectVol C u1 u2 v1 v2`). Monotonicity in
  each coordinate, range `[0, 1]`, the l1 1-Lipschitz bound `|C u2 v2 - C u1 v1| ≤ |u2 - u1| + |v2 - v1|`,
  continuity on `[0, 1]²`, and the Fréchet-Hoeffding bounds `W ≤ C ≤ M`.
* `W`, `M`, `Π` are copulas; convex mixtures, transposes and survival copulas are copulas; the survival
  map is an involution and `W`, `M`, `Π` (and every FGM copula) are self-dual.
* Forward Sklar: `C (F x) (G y)` is a 2-increasing, coordinatewise monotone bivariate CDF with the
  Fréchet bounds `max (F x + G y - 1) 0 ≤ H x y ≤ min (F x) (G y)` and marginals `F`, `G` in the limit.
* Archimedean copulas `ψ (φ u + φ v)` from any generator pair with convex antitone `ψ` (2-increasingness
  from the convex increment inequality), the Farlie-Gumbel-Morgenstern family (exact rectangle volume,
  `θ ∈ [-1, 1]`), and the Clayton family (`θ > 0`) via the Archimedean theorem with the generator
  `φ t = (t^(-θ) - 1)/θ`, `ψ s = (1 + θ s)^(-1/θ)` (convexity of `x ↦ x^p`, `p < 0`, from a monotone
  derivative).
* Concordance order (bottom `W`, top `M`), PQD / NQD, Spearman's `ρ = 12 ∫∫ C - 3`: exact values for
  `M, Π, W, FGM` (`θ/3`), linearity on mixtures, monotonicity, universal bounds `-1 ≤ ρ ≤ 1`, survival
  invariance; FGM Kendall `τ = 2θ/9` from the exact integral `4 ∫∫ C ∂²C - 1`.
* Lower and upper tail dependence coefficients (limits as `u → 0⁺`, `u → 1⁻`): exact values for
  `Π, M, W, FGM`, Clayton `λ_L = 2^(-1/θ)` and `λ_U = 0` (through the derivative of the diagonal at `1`),
  the survival swap `λ_L(C) = λ_U(Ĉ)`, uniqueness and the range `[0, 1]`.
-/

namespace StatKit.CopulasAndDependence

open Set Filter Topology MeasureTheory

noncomputable section

local notation "𝕀" => Set.Icc (0:ℝ) 1

variable {C C1 C2 C3 : ℝ → ℝ → ℝ}

/-! ## The unit interval -/

theorem zero_mem_I : (0:ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩

theorem one_mem_I : (1:ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩

theorem half_mem_I : (1 / 2 : ℝ) ∈ 𝕀 := ⟨by norm_num, by norm_num⟩

theorem one_sub_mem_I {u : ℝ} (hu : u ∈ 𝕀) : 1 - u ∈ 𝕀 :=
  ⟨by linarith [hu.2], by linarith [hu.1]⟩

theorem mul_mem_I {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) : u * v ∈ 𝕀 :=
  ⟨mul_nonneg hu.1 hv.1, by nlinarith [hu.1, hu.2, hv.1, hv.2]⟩

theorem mem_I_of_uIcc {u : ℝ} (hu : u ∈ uIcc (0:ℝ) 1) : u ∈ 𝕀 := by
  rwa [uIcc_of_le zero_le_one] at hu

theorem mem_Ioc_of_ne {u : ℝ} (hu : u ∈ 𝕀) (h : u ≠ 0) : u ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_of_le_of_ne hu.1 (Ne.symm h), hu.2⟩

/-! ## Rectangle volumes and the copula axioms -/

/-- The `C`-volume of the rectangle `[u1, u2] × [v1, v2]`. -/
def rectVol (C : ℝ → ℝ → ℝ) (u1 u2 v1 v2 : ℝ) : ℝ :=
  C u2 v2 - C u2 v1 - C u1 v2 + C u1 v1

theorem rectVol_self_left (C : ℝ → ℝ → ℝ) (u v1 v2 : ℝ) : rectVol C u u v1 v2 = 0 := by
  unfold rectVol; ring

theorem rectVol_self_right (C : ℝ → ℝ → ℝ) (u1 u2 v : ℝ) : rectVol C u1 u2 v v = 0 := by
  unfold rectVol; ring

theorem rectVol_add_left (C : ℝ → ℝ → ℝ) (u1 u2 u3 v1 v2 : ℝ) :
    rectVol C u1 u3 v1 v2 = rectVol C u1 u2 v1 v2 + rectVol C u2 u3 v1 v2 := by
  unfold rectVol; ring

theorem rectVol_add_right (C : ℝ → ℝ → ℝ) (u1 u2 v1 v2 v3 : ℝ) :
    rectVol C u1 u2 v1 v3 = rectVol C u1 u2 v1 v2 + rectVol C u1 u2 v2 v3 := by
  unfold rectVol; ring

theorem rectVol_swap (C : ℝ → ℝ → ℝ) (u1 u2 v1 v2 : ℝ) :
    rectVol (fun u v => C v u) u1 u2 v1 v2 = rectVol C v1 v2 u1 u2 := by
  unfold rectVol; ring

/-- A bivariate copula: grounded, with uniform margins and 2-increasing on `[0, 1]²`. -/
structure IsCopula (C : ℝ → ℝ → ℝ) : Prop where
  zero_left : ∀ v ∈ 𝕀, C 0 v = 0
  zero_right : ∀ u ∈ 𝕀, C u 0 = 0
  one_right : ∀ u ∈ 𝕀, C u 1 = u
  one_left : ∀ v ∈ 𝕀, C 1 v = v
  rectVol_nonneg : ∀ u1 ∈ 𝕀, ∀ u2 ∈ 𝕀, ∀ v1 ∈ 𝕀, ∀ v2 ∈ 𝕀, u1 ≤ u2 → v1 ≤ v2 →
    0 ≤ rectVol C u1 u2 v1 v2

/-- The lower Fréchet-Hoeffding bound (countermonotonic copula). -/
def copulaW (u v : ℝ) : ℝ := max (u + v - 1) 0

/-- The upper Fréchet-Hoeffding bound (comonotonic copula). -/
def copulaM (u v : ℝ) : ℝ := min u v

/-- The independence copula. -/
def copulaPi (u v : ℝ) : ℝ := u * v

/-! ## Fundamental properties of copulas -/

namespace IsCopula

theorem mono_left (h : IsCopula C) {u1 u2 v : ℝ} (hu1 : u1 ∈ 𝕀) (hu2 : u2 ∈ 𝕀) (hv : v ∈ 𝕀)
    (hle : u1 ≤ u2) : C u1 v ≤ C u2 v := by
  have := h.rectVol_nonneg u1 hu1 u2 hu2 0 zero_mem_I v hv hle hv.1
  simp only [rectVol, h.zero_right u1 hu1, h.zero_right u2 hu2] at this
  linarith

theorem mono_right (h : IsCopula C) {u v1 v2 : ℝ} (hu : u ∈ 𝕀) (hv1 : v1 ∈ 𝕀) (hv2 : v2 ∈ 𝕀)
    (hle : v1 ≤ v2) : C u v1 ≤ C u v2 := by
  have := h.rectVol_nonneg 0 zero_mem_I u hu v1 hv1 v2 hv2 hu.1 hle
  simp only [rectVol, h.zero_left v1 hv1, h.zero_left v2 hv2] at this
  linarith

theorem sub_le_left (h : IsCopula C) {u1 u2 v : ℝ} (hu1 : u1 ∈ 𝕀) (hu2 : u2 ∈ 𝕀) (hv : v ∈ 𝕀)
    (hle : u1 ≤ u2) : C u2 v - C u1 v ≤ u2 - u1 := by
  have := h.rectVol_nonneg u1 hu1 u2 hu2 v hv 1 one_mem_I hle hv.2
  simp only [rectVol, h.one_right u1 hu1, h.one_right u2 hu2] at this
  linarith

theorem sub_le_right (h : IsCopula C) {u v1 v2 : ℝ} (hu : u ∈ 𝕀) (hv1 : v1 ∈ 𝕀) (hv2 : v2 ∈ 𝕀)
    (hle : v1 ≤ v2) : C u v2 - C u v1 ≤ v2 - v1 := by
  have := h.rectVol_nonneg u hu 1 one_mem_I v1 hv1 v2 hv2 hu.2 hle
  simp only [rectVol, h.one_left v1 hv1, h.one_left v2 hv2] at this
  linarith

theorem nonneg (h : IsCopula C) {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) : 0 ≤ C u v := by
  have := h.mono_left zero_mem_I hu hv hu.1
  rwa [h.zero_left v hv] at this

theorem le_left (h : IsCopula C) {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) : C u v ≤ u := by
  have := h.mono_right hu hv one_mem_I hv.2
  rwa [h.one_right u hu] at this

theorem le_right (h : IsCopula C) {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) : C u v ≤ v := by
  have := h.mono_left hu one_mem_I hv hu.2
  rwa [h.one_left v hv] at this

theorem le_one (h : IsCopula C) {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) : C u v ≤ 1 :=
  (h.le_left hu hv).trans hu.2

theorem mem_I (h : IsCopula C) {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) : C u v ∈ 𝕀 :=
  ⟨h.nonneg hu hv, h.le_one hu hv⟩

theorem one_one (h : IsCopula C) : C 1 1 = 1 := h.one_left 1 one_mem_I

theorem zero_zero (h : IsCopula C) : C 0 0 = 0 := h.zero_left 0 zero_mem_I

theorem abs_sub_le_left (h : IsCopula C) {u1 u2 v : ℝ} (hu1 : u1 ∈ 𝕀) (hu2 : u2 ∈ 𝕀)
    (hv : v ∈ 𝕀) : |C u2 v - C u1 v| ≤ |u2 - u1| := by
  rcases le_total u1 u2 with hle | hle
  · have a := h.mono_left hu1 hu2 hv hle
    have b := h.sub_le_left hu1 hu2 hv hle
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact b
  · have a := h.mono_left hu2 hu1 hv hle
    have b := h.sub_le_left hu2 hu1 hv hle
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

theorem abs_sub_le_right (h : IsCopula C) {u v1 v2 : ℝ} (hu : u ∈ 𝕀) (hv1 : v1 ∈ 𝕀)
    (hv2 : v2 ∈ 𝕀) : |C u v2 - C u v1| ≤ |v2 - v1| := by
  rcases le_total v1 v2 with hle | hle
  · have a := h.mono_right hu hv1 hv2 hle
    have b := h.sub_le_right hu hv1 hv2 hle
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact b
  · have a := h.mono_right hu hv2 hv1 hle
    have b := h.sub_le_right hu hv2 hv1 hle
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- Every copula is 1-Lipschitz for the l1 distance on `[0, 1]²`. -/
theorem lipschitz (h : IsCopula C) {u1 u2 v1 v2 : ℝ} (hu1 : u1 ∈ 𝕀) (hu2 : u2 ∈ 𝕀)
    (hv1 : v1 ∈ 𝕀) (hv2 : v2 ∈ 𝕀) : |C u2 v2 - C u1 v1| ≤ |u2 - u1| + |v2 - v1| := by
  calc |C u2 v2 - C u1 v1| = |(C u2 v2 - C u1 v2) + (C u1 v2 - C u1 v1)| := by ring_nf
    _ ≤ |C u2 v2 - C u1 v2| + |C u1 v2 - C u1 v1| := abs_add_le _ _
    _ ≤ |u2 - u1| + |v2 - v1| :=
        add_le_add (h.abs_sub_le_left hu1 hu2 hv2) (h.abs_sub_le_right hu1 hv1 hv2)

/-- Every copula is continuous on the closed unit square. -/
theorem continuousOn (h : IsCopula C) :
    ContinuousOn (fun p : ℝ × ℝ => C p.1 p.2) (𝕀 ×ˢ 𝕀) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε / 2, by positivity, fun a ha hab => ?_⟩
  rw [Prod.dist_eq] at hab
  have h1 : dist a.1 b.1 < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hab
  have h2 : dist a.2 b.2 < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hab
  rw [Real.dist_eq] at h1 h2 ⊢
  have := h.lipschitz hb.1 ha.1 hb.2 ha.2
  linarith

theorem continuousOn_left (h : IsCopula C) {v : ℝ} (hv : v ∈ 𝕀) :
    ContinuousOn (fun u => C u v) 𝕀 := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε, hε, fun a ha hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  exact lt_of_le_of_lt (h.abs_sub_le_left hb ha hv) hab

theorem continuousOn_right (h : IsCopula C) {u : ℝ} (hu : u ∈ 𝕀) :
    ContinuousOn (fun v => C u v) 𝕀 := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε, hε, fun a ha hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  exact lt_of_le_of_lt (h.abs_sub_le_right hu hb ha) hab

/-- Upper Fréchet-Hoeffding bound. -/
theorem le_copulaM (h : IsCopula C) {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) :
    C u v ≤ copulaM u v :=
  le_min (h.le_left hu hv) (h.le_right hu hv)

/-- Lower Fréchet-Hoeffding bound. -/
theorem copulaW_le (h : IsCopula C) {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) :
    copulaW u v ≤ C u v := by
  have := h.rectVol_nonneg u hu 1 one_mem_I v hv 1 one_mem_I hu.2 hv.2
  simp only [rectVol, h.one_right u hu, h.one_left v hv, h.one_one] at this
  exact max_le (by linarith) (h.nonneg hu hv)

/-- The Fréchet-Hoeffding sandwich `W ≤ C ≤ M`. -/
theorem frechet (h : IsCopula C) {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) :
    copulaW u v ≤ C u v ∧ C u v ≤ copulaM u v :=
  ⟨h.copulaW_le hu hv, h.le_copulaM hu hv⟩

theorem diag_le (h : IsCopula C) {u : ℝ} (hu : u ∈ 𝕀) : C u u ≤ u := h.le_left hu hu

theorem two_mul_sub_one_le_diag (h : IsCopula C) {u : ℝ} (hu : u ∈ 𝕀) : 2 * u - 1 ≤ C u u := by
  have := h.copulaW_le hu hu
  have h2 : u + u - 1 ≤ copulaW u u := le_max_left _ _
  linarith

end IsCopula

/-! ## The three basic copulas -/

theorem isCopula_copulaPi : IsCopula copulaPi where
  zero_left v _ := by simp [copulaPi]
  zero_right u _ := by simp [copulaPi]
  one_right u _ := by simp [copulaPi]
  one_left v _ := by simp [copulaPi]
  rectVol_nonneg u1 _ u2 _ v1 _ v2 _ hu hv := by
    have : rectVol copulaPi u1 u2 v1 v2 = (u2 - u1) * (v2 - v1) := by
      simp only [rectVol, copulaPi]; ring
    rw [this]
    exact mul_nonneg (by linarith) (by linarith)

theorem isCopula_copulaM : IsCopula copulaM where
  zero_left v hv := min_eq_left hv.1
  zero_right u hu := min_eq_right hu.1
  one_right u hu := min_eq_left hu.2
  one_left v hv := min_eq_right hv.2
  rectVol_nonneg u1 _ u2 _ v1 _ v2 _ hu hv := by
    simp only [rectVol, copulaM, min_def]
    split_ifs <;> linarith

theorem isCopula_copulaW : IsCopula copulaW where
  zero_left v hv := by
    unfold copulaW; exact max_eq_right (by linarith [hv.2])
  zero_right u hu := by
    unfold copulaW; exact max_eq_right (by linarith [hu.2])
  one_right u hu := by
    unfold copulaW; rw [max_eq_left (by linarith [hu.1])]; ring
  one_left v hv := by
    unfold copulaW; rw [max_eq_left (by linarith [hv.1])]; ring
  rectVol_nonneg u1 _ u2 _ v1 _ v2 _ hu hv := by
    simp only [rectVol, copulaW, max_def]
    split_ifs <;> linarith

theorem copulaW_le_copulaPi {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) : copulaW u v ≤ copulaPi u v :=
  isCopula_copulaPi.copulaW_le hu hv

theorem copulaPi_le_copulaM {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) : copulaPi u v ≤ copulaM u v :=
  isCopula_copulaPi.le_copulaM hu hv

theorem copulaW_le_copulaM {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) : copulaW u v ≤ copulaM u v :=
  (copulaW_le_copulaPi hu hv).trans (copulaPi_le_copulaM hu hv)

theorem copulaPi_comm (u v : ℝ) : copulaPi u v = copulaPi v u := mul_comm u v

theorem copulaM_comm (u v : ℝ) : copulaM u v = copulaM v u := min_comm u v

theorem copulaW_comm (u v : ℝ) : copulaW u v = copulaW v u := by
  unfold copulaW; rw [add_comm u v]

/-! ## Closure: mixtures, transposes, survival copulas -/

/-- The convex mixture `α C1 + (1 - α) C2`. -/
def mixCopula (α : ℝ) (C1 C2 : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ := α * C1 u v + (1 - α) * C2 u v

theorem mixCopula_eq_smul (α : ℝ) (C1 C2 : ℝ → ℝ → ℝ) :
    mixCopula α C1 C2 = α • C1 + (1 - α) • C2 := by
  funext u v; simp [mixCopula]

theorem rectVol_mix (α : ℝ) (C1 C2 : ℝ → ℝ → ℝ) (u1 u2 v1 v2 : ℝ) :
    rectVol (mixCopula α C1 C2) u1 u2 v1 v2 =
      α * rectVol C1 u1 u2 v1 v2 + (1 - α) * rectVol C2 u1 u2 v1 v2 := by
  simp only [rectVol, mixCopula]; ring

theorem IsCopula.mix (h1 : IsCopula C1) (h2 : IsCopula C2) {α : ℝ} (hα : α ∈ 𝕀) :
    IsCopula (mixCopula α C1 C2) where
  zero_left v hv := by simp [mixCopula, h1.zero_left v hv, h2.zero_left v hv]
  zero_right u hu := by simp [mixCopula, h1.zero_right u hu, h2.zero_right u hu]
  one_right u hu := by simp only [mixCopula, h1.one_right u hu, h2.one_right u hu]; ring
  one_left v hv := by simp only [mixCopula, h1.one_left v hv, h2.one_left v hv]; ring
  rectVol_nonneg u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu hv := by
    rw [rectVol_mix]
    exact add_nonneg (mul_nonneg hα.1 (h1.rectVol_nonneg u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu hv))
      (mul_nonneg (by linarith [hα.2]) (h2.rectVol_nonneg u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu hv))

theorem IsCopula.transpose (h : IsCopula C) : IsCopula (fun u v => C v u) where
  zero_left v hv := h.zero_right v hv
  zero_right u hu := h.zero_left u hu
  one_right u hu := h.one_left u hu
  one_left v hv := h.one_right v hv
  rectVol_nonneg u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu hv := by
    rw [rectVol_swap]
    exact h.rectVol_nonneg v1 hv1 v2 hv2 u1 hu1 u2 hu2 hv hu

/-- The survival copula `Ĉ(u, v) = u + v - 1 + C(1 - u, 1 - v)`. -/
def survivalCopula (C : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ := u + v - 1 + C (1 - u) (1 - v)

theorem rectVol_survival (C : ℝ → ℝ → ℝ) (u1 u2 v1 v2 : ℝ) :
    rectVol (survivalCopula C) u1 u2 v1 v2 = rectVol C (1 - u2) (1 - u1) (1 - v2) (1 - v1) := by
  simp only [rectVol, survivalCopula]; ring

theorem IsCopula.survival (h : IsCopula C) : IsCopula (survivalCopula C) where
  zero_left v hv := by
    simp only [survivalCopula, sub_zero, h.one_left (1 - v) (one_sub_mem_I hv)]; ring
  zero_right u hu := by
    simp only [survivalCopula, sub_zero, h.one_right (1 - u) (one_sub_mem_I hu)]; ring
  one_right u hu := by
    simp only [survivalCopula, sub_self, h.zero_right (1 - u) (one_sub_mem_I hu)]; ring
  one_left v hv := by
    simp only [survivalCopula, sub_self, h.zero_left (1 - v) (one_sub_mem_I hv)]; ring
  rectVol_nonneg u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu hv := by
    rw [rectVol_survival]
    exact h.rectVol_nonneg _ (one_sub_mem_I hu2) _ (one_sub_mem_I hu1) _ (one_sub_mem_I hv2) _
      (one_sub_mem_I hv1) (by linarith) (by linarith)

/-- The survival map is an involution (everywhere, not only on the square). -/
theorem survivalCopula_survivalCopula (C : ℝ → ℝ → ℝ) :
    survivalCopula (survivalCopula C) = C := by
  funext u v; simp only [survivalCopula, sub_sub_cancel]; ring

theorem survivalCopula_copulaPi : survivalCopula copulaPi = copulaPi := by
  funext u v; simp only [survivalCopula, copulaPi]; ring

theorem survivalCopula_copulaM : survivalCopula copulaM = copulaM := by
  funext u v; simp only [survivalCopula, copulaM, min_def]; split_ifs <;> linarith

theorem survivalCopula_copulaW : survivalCopula copulaW = copulaW := by
  funext u v; simp only [survivalCopula, copulaW, max_def]; split_ifs <;> linarith

theorem survivalCopula_mix (α : ℝ) (C1 C2 : ℝ → ℝ → ℝ) :
    survivalCopula (mixCopula α C1 C2) = mixCopula α (survivalCopula C1) (survivalCopula C2) := by
  funext u v; simp only [survivalCopula, mixCopula]; ring

/-! ## Concordance order, PQD and NQD -/

/-- Pointwise (concordance) order on the unit square. -/
def concordanceLe (C1 C2 : ℝ → ℝ → ℝ) : Prop := ∀ u ∈ 𝕀, ∀ v ∈ 𝕀, C1 u v ≤ C2 u v

/-- Positive quadrant dependence: `Π ≤ C`. -/
def IsPQD (C : ℝ → ℝ → ℝ) : Prop := concordanceLe copulaPi C

/-- Negative quadrant dependence: `C ≤ Π`. -/
def IsNQD (C : ℝ → ℝ → ℝ) : Prop := concordanceLe C copulaPi

theorem concordanceLe_refl (C : ℝ → ℝ → ℝ) : concordanceLe C C := fun _ _ _ _ => le_rfl

theorem concordanceLe_trans (h12 : concordanceLe C1 C2) (h23 : concordanceLe C2 C3) :
    concordanceLe C1 C3 := fun u hu v hv => (h12 u hu v hv).trans (h23 u hu v hv)

theorem concordanceLe_antisymm (h12 : concordanceLe C1 C2) (h21 : concordanceLe C2 C1) :
    ∀ u ∈ 𝕀, ∀ v ∈ 𝕀, C1 u v = C2 u v := fun u hu v hv =>
  le_antisymm (h12 u hu v hv) (h21 u hu v hv)

theorem IsCopula.copulaW_concordanceLe (h : IsCopula C) : concordanceLe copulaW C :=
  fun _ hu _ hv => h.copulaW_le hu hv

theorem IsCopula.concordanceLe_copulaM (h : IsCopula C) : concordanceLe C copulaM :=
  fun _ hu _ hv => h.le_copulaM hu hv

theorem concordanceLe_survival (h : concordanceLe C1 C2) :
    concordanceLe (survivalCopula C1) (survivalCopula C2) := fun u hu v hv => by
  simp only [survivalCopula]
  linarith [h (1 - u) (one_sub_mem_I hu) (1 - v) (one_sub_mem_I hv)]

theorem concordanceLe_mix_left {α : ℝ} (hα : α ∈ 𝕀) (h1 : concordanceLe C1 C3)
    (h2 : concordanceLe C2 C3) : concordanceLe (mixCopula α C1 C2) C3 := fun u hu v hv => by
  have a := mul_le_mul_of_nonneg_left (h1 u hu v hv) hα.1
  have b := mul_le_mul_of_nonneg_left (h2 u hu v hv) (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
  simp only [mixCopula]; nlinarith

theorem concordanceLe_mix_right {α : ℝ} (hα : α ∈ 𝕀) (h1 : concordanceLe C3 C1)
    (h2 : concordanceLe C3 C2) : concordanceLe C3 (mixCopula α C1 C2) := fun u hu v hv => by
  have a := mul_le_mul_of_nonneg_left (h1 u hu v hv) hα.1
  have b := mul_le_mul_of_nonneg_left (h2 u hu v hv) (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
  simp only [mixCopula]; nlinarith

theorem isPQD_copulaM : IsPQD copulaM := fun _ hu _ hv => copulaPi_le_copulaM hu hv

theorem isNQD_copulaW : IsNQD copulaW := fun _ hu _ hv => copulaW_le_copulaPi hu hv

theorem isPQD_copulaPi : IsPQD copulaPi := concordanceLe_refl _

theorem isNQD_copulaPi : IsNQD copulaPi := concordanceLe_refl _

theorem IsPQD.survival (h : IsPQD C) : IsPQD (survivalCopula C) := by
  have := concordanceLe_survival h
  rwa [survivalCopula_copulaPi] at this

theorem IsNQD.survival (h : IsNQD C) : IsNQD (survivalCopula C) := by
  have := concordanceLe_survival h
  rwa [survivalCopula_copulaPi] at this

theorem IsPQD.mix {α : ℝ} (hα : α ∈ 𝕀) (h1 : IsPQD C1) (h2 : IsPQD C2) :
    IsPQD (mixCopula α C1 C2) := concordanceLe_mix_right hα h1 h2

theorem not_isPQD_copulaW : ¬ IsPQD copulaW := by
  intro h
  have := h (1 / 2) half_mem_I (1 / 2) half_mem_I
  norm_num [copulaPi, copulaW] at this

/-! ## Forward Sklar theorem -/

/-- The joint distribution function `H x y = C (F x) (G y)` built from a copula and margins. -/
def sklarJoint (C : ℝ → ℝ → ℝ) (F G : ℝ → ℝ) (x y : ℝ) : ℝ := C (F x) (G y)

section Sklar

variable {F G : ℝ → ℝ}

theorem rectVol_sklarJoint (C : ℝ → ℝ → ℝ) (F G : ℝ → ℝ) (x1 x2 y1 y2 : ℝ) :
    rectVol (sklarJoint C F G) x1 x2 y1 y2 = rectVol C (F x1) (F x2) (G y1) (G y2) := rfl

theorem IsCopula.sklar_mono_left (h : IsCopula C) (hF : Monotone F) (hFI : ∀ x, F x ∈ 𝕀)
    (hGI : ∀ y, G y ∈ 𝕀) {x1 x2 : ℝ} (y : ℝ) (hx : x1 ≤ x2) :
    sklarJoint C F G x1 y ≤ sklarJoint C F G x2 y :=
  h.mono_left (hFI x1) (hFI x2) (hGI y) (hF hx)

theorem IsCopula.sklar_mono_right (h : IsCopula C) (hG : Monotone G) (hFI : ∀ x, F x ∈ 𝕀)
    (hGI : ∀ y, G y ∈ 𝕀) (x : ℝ) {y1 y2 : ℝ} (hy : y1 ≤ y2) :
    sklarJoint C F G x y1 ≤ sklarJoint C F G x y2 :=
  h.mono_right (hFI x) (hGI y1) (hGI y2) (hG hy)

/-- `H = C ∘ (F, G)` is 2-increasing: every rectangle has nonnegative `H`-mass. -/
theorem IsCopula.sklar_rectVol_nonneg (h : IsCopula C) (hF : Monotone F) (hG : Monotone G)
    (hFI : ∀ x, F x ∈ 𝕀) (hGI : ∀ y, G y ∈ 𝕀) {x1 x2 y1 y2 : ℝ} (hx : x1 ≤ x2) (hy : y1 ≤ y2) :
    0 ≤ rectVol (sklarJoint C F G) x1 x2 y1 y2 :=
  h.rectVol_nonneg _ (hFI x1) _ (hFI x2) _ (hGI y1) _ (hGI y2) (hF hx) (hG hy)

/-- Fréchet bounds for every bivariate distribution function built by Sklar. -/
theorem IsCopula.sklar_frechet (h : IsCopula C) (hFI : ∀ x, F x ∈ 𝕀) (hGI : ∀ y, G y ∈ 𝕀)
    (x y : ℝ) : max (F x + G y - 1) 0 ≤ sklarJoint C F G x y ∧
      sklarJoint C F G x y ≤ min (F x) (G y) :=
  h.frechet (hFI x) (hGI y)

theorem IsCopula.sklar_mem_I (h : IsCopula C) (hFI : ∀ x, F x ∈ 𝕀) (hGI : ∀ y, G y ∈ 𝕀)
    (x y : ℝ) : sklarJoint C F G x y ∈ 𝕀 :=
  h.mem_I (hFI x) (hGI y)

/-- First marginal: `H x y → F x` as `y → ∞`. -/
theorem IsCopula.sklar_tendsto_marginal_left (h : IsCopula C) (hFI : ∀ x, F x ∈ 𝕀)
    (hGI : ∀ y, G y ∈ 𝕀) (hG1 : Tendsto G atTop (𝓝 1)) (x : ℝ) :
    Tendsto (fun y => sklarJoint C F G x y) atTop (𝓝 (F x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hG1 ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hG1
  simp only [Real.norm_eq_abs]
  have := h.abs_sub_le_right (hFI x) one_mem_I (hGI y)
  rw [h.one_right _ (hFI x)] at this
  exact this

/-- Second marginal: `H x y → G y` as `x → ∞`. -/
theorem IsCopula.sklar_tendsto_marginal_right (h : IsCopula C) (hFI : ∀ x, F x ∈ 𝕀)
    (hGI : ∀ y, G y ∈ 𝕀) (hF1 : Tendsto F atTop (𝓝 1)) (y : ℝ) :
    Tendsto (fun x => sklarJoint C F G x y) atTop (𝓝 (G y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hF1 ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hF1
  simp only [Real.norm_eq_abs]
  have := h.abs_sub_le_left one_mem_I (hFI x) (hGI y)
  rw [h.one_left _ (hGI y)] at this
  exact this

/-- `H x y → 0` as `x → -∞`. -/
theorem IsCopula.sklar_tendsto_atBot_left (h : IsCopula C) (hFI : ∀ x, F x ∈ 𝕀)
    (hGI : ∀ y, G y ∈ 𝕀) (hF0 : Tendsto F atBot (𝓝 0)) (y : ℝ) :
    Tendsto (fun x => sklarJoint C F G x y) atBot (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hF0 ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hF0
  simp only [Real.norm_eq_abs]
  have := h.abs_sub_le_left zero_mem_I (hFI x) (hGI y)
  rw [h.zero_left _ (hGI y)] at this
  exact this

/-- `H x y → 0` as `y → -∞`. -/
theorem IsCopula.sklar_tendsto_atBot_right (h : IsCopula C) (hFI : ∀ x, F x ∈ 𝕀)
    (hGI : ∀ y, G y ∈ 𝕀) (hG0 : Tendsto G atBot (𝓝 0)) (x : ℝ) :
    Tendsto (fun y => sklarJoint C F G x y) atBot (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hG0 ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hG0
  simp only [Real.norm_eq_abs]
  have := h.abs_sub_le_right (hFI x) zero_mem_I (hGI y)
  rw [h.zero_right _ (hFI x)] at this
  exact this

theorem sklarJoint_copulaPi (F G : ℝ → ℝ) (x y : ℝ) :
    sklarJoint copulaPi F G x y = F x * G y := rfl

theorem sklarJoint_copulaM (F G : ℝ → ℝ) (x y : ℝ) :
    sklarJoint copulaM F G x y = min (F x) (G y) := rfl

end Sklar

/-! ## Archimedean copulas -/

/-- Convex increment inequality: for convex `ψ` on `[0, ∞)`, increments of fixed length `d ≥ 0` grow
as the base point moves right. -/
theorem convex_increment_mono {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Ici 0) ψ) {x y d : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hd : 0 ≤ d) : ψ (x + d) - ψ x ≤ ψ (y + d) - ψ y := by
  rcases eq_or_lt_of_le hd with h0 | hdpos
  · subst h0; simp
  rcases eq_or_lt_of_le hxy with h1 | hlt
  · subst h1; exact le_rfl
  have hL : 0 < y + d - x := by linarith
  have hL' : y + d - x ≠ 0 := hL.ne'
  have hxS : x ∈ Ici (0:ℝ) := hx
  have hyS : y + d ∈ Ici (0:ℝ) := by show (0:ℝ) ≤ y + d; linarith
  have ha : 0 ≤ (y - x) / (y + d - x) := div_nonneg (by linarith) hL.le
  have hb : 0 ≤ d / (y + d - x) := div_nonneg hd hL.le
  have hab : (y - x) / (y + d - x) + d / (y + d - x) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hL']; ring
  have hba : d / (y + d - x) + (y - x) / (y + d - x) = 1 := by rw [add_comm]; exact hab
  have e1 := hψ.2 hxS hyS ha hb hab
  have e2 := hψ.2 hxS hyS hb ha hba
  have p1 : ((y - x) / (y + d - x)) • x + (d / (y + d - x)) • (y + d) = x + d := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hL']; ring
  have p2 : (d / (y + d - x)) • x + ((y - x) / (y + d - x)) • (y + d) = y := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hL']; ring
  rw [p1] at e1
  rw [p2] at e2
  simp only [smul_eq_mul] at e1 e2
  have key : (y - x) / (y + d - x) * ψ x + d / (y + d - x) * ψ (y + d) +
      (d / (y + d - x) * ψ x + (y - x) / (y + d - x) * ψ (y + d)) = ψ x + ψ (y + d) := by
    linear_combination (ψ x + ψ (y + d)) * hab
  linarith

/-- An Archimedean generator pair: `φ : (0, 1] → [0, ∞)` antitone with `φ 1 = 0`, and a
nonnegative, antitone, convex quasi-inverse `ψ` on `[0, ∞)` with `ψ (φ u) = u`. -/
structure IsArchGenerator (φ ψ : ℝ → ℝ) : Prop where
  phi_one : φ 1 = 0
  phi_nonneg : ∀ u ∈ Ioc (0:ℝ) 1, 0 ≤ φ u
  phi_anti : AntitoneOn φ (Ioc 0 1)
  psi_phi : ∀ u ∈ Ioc (0:ℝ) 1, ψ (φ u) = u
  psi_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ ψ s
  psi_anti : AntitoneOn ψ (Ici 0)
  psi_convex : ConvexOn ℝ (Ici 0) ψ

/-- The Archimedean copula `ψ (φ u + φ v)` (and `0` on the lower edges). -/
def archCopula (φ ψ : ℝ → ℝ) (u v : ℝ) : ℝ := if u = 0 ∨ v = 0 then 0 else ψ (φ u + φ v)

section Archimedean

variable {φ ψ : ℝ → ℝ}

theorem archCopula_zero_left (φ ψ : ℝ → ℝ) (v : ℝ) : archCopula φ ψ 0 v = 0 := by
  simp [archCopula]

theorem archCopula_zero_right (φ ψ : ℝ → ℝ) (u : ℝ) : archCopula φ ψ u 0 = 0 := by
  simp [archCopula]

theorem archCopula_of_ne (φ ψ : ℝ → ℝ) {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    archCopula φ ψ u v = ψ (φ u + φ v) := by
  simp [archCopula, hu, hv]

theorem archCopula_comm (φ ψ : ℝ → ℝ) (u v : ℝ) : archCopula φ ψ u v = archCopula φ ψ v u := by
  by_cases hu : u = 0
  · rw [hu, archCopula_zero_left, archCopula_zero_right]
  by_cases hv : v = 0
  · rw [hv, archCopula_zero_left, archCopula_zero_right]
  rw [archCopula_of_ne φ ψ hu hv, archCopula_of_ne φ ψ hv hu, add_comm]

theorem IsArchGenerator.psi_zero (g : IsArchGenerator φ ψ) : ψ 0 = 1 := by
  have := g.psi_phi 1 ⟨one_pos, le_rfl⟩
  rwa [g.phi_one] at this

theorem IsArchGenerator.arch_nonneg (g : IsArchGenerator φ ψ) {u v : ℝ} (hu : u ∈ 𝕀)
    (hv : v ∈ 𝕀) : 0 ≤ archCopula φ ψ u v := by
  by_cases h1 : u = 0
  · rw [h1, archCopula_zero_left]
  by_cases h2 : v = 0
  · rw [h2, archCopula_zero_right]
  rw [archCopula_of_ne φ ψ h1 h2]
  exact g.psi_nonneg _ (add_nonneg (g.phi_nonneg u (mem_Ioc_of_ne hu h1))
    (g.phi_nonneg v (mem_Ioc_of_ne hv h2)))

theorem IsArchGenerator.arch_mono_left (g : IsArchGenerator φ ψ) {u1 u2 v : ℝ} (hu1 : u1 ∈ 𝕀)
    (hu2 : u2 ∈ 𝕀) (hv : v ∈ 𝕀) (hle : u1 ≤ u2) : archCopula φ ψ u1 v ≤ archCopula φ ψ u2 v := by
  by_cases h1 : u1 = 0
  · rw [h1, archCopula_zero_left]; exact g.arch_nonneg hu2 hv
  by_cases hv0 : v = 0
  · rw [hv0, archCopula_zero_right, archCopula_zero_right]
  have h2 : u2 ≠ 0 := by intro h; apply h1; linarith [hu1.1]
  have p1 := mem_Ioc_of_ne hu1 h1
  have p2 := mem_Ioc_of_ne hu2 h2
  have pv := mem_Ioc_of_ne hv hv0
  rw [archCopula_of_ne φ ψ h1 hv0, archCopula_of_ne φ ψ h2 hv0]
  have hφ : φ u2 ≤ φ u1 := g.phi_anti p1 p2 hle
  exact g.psi_anti (mem_Ici.2 (add_nonneg (g.phi_nonneg _ p2) (g.phi_nonneg _ pv)))
    (mem_Ici.2 (add_nonneg (g.phi_nonneg _ p1) (g.phi_nonneg _ pv))) (by linarith)

theorem IsArchGenerator.arch_mono_right (g : IsArchGenerator φ ψ) {u v1 v2 : ℝ} (hu : u ∈ 𝕀)
    (hv1 : v1 ∈ 𝕀) (hv2 : v2 ∈ 𝕀) (hle : v1 ≤ v2) : archCopula φ ψ u v1 ≤ archCopula φ ψ u v2 := by
  rw [archCopula_comm φ ψ u v1, archCopula_comm φ ψ u v2]
  exact g.arch_mono_left hv1 hv2 hu hle

/-- **Archimedean copula theorem**: every generator pair yields a copula. The 2-increasing
inequality is exactly the convex increment inequality for `ψ`. -/
theorem IsArchGenerator.isCopula (g : IsArchGenerator φ ψ) : IsCopula (archCopula φ ψ) where
  zero_left v _ := archCopula_zero_left φ ψ v
  zero_right u _ := archCopula_zero_right φ ψ u
  one_right u hu := by
    by_cases h : u = 0
    · rw [h, archCopula_zero_left]
    rw [archCopula_of_ne φ ψ h one_ne_zero, g.phi_one, add_zero, g.psi_phi u (mem_Ioc_of_ne hu h)]
  one_left v hv := by
    by_cases h : v = 0
    · rw [h, archCopula_zero_right]
    rw [archCopula_of_ne φ ψ one_ne_zero h, g.phi_one, zero_add, g.psi_phi v (mem_Ioc_of_ne hv h)]
  rectVol_nonneg u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu hv := by
    by_cases a1 : u1 = 0
    · rw [rectVol, a1, archCopula_zero_left, archCopula_zero_left]
      linarith [g.arch_mono_right hu2 hv1 hv2 hv]
    by_cases b1 : v1 = 0
    · rw [rectVol, b1, archCopula_zero_right, archCopula_zero_right]
      linarith [g.arch_mono_left hu1 hu2 hv2 hu]
    have a2 : u2 ≠ 0 := by intro h; apply a1; linarith [hu1.1]
    have b2 : v2 ≠ 0 := by intro h; apply b1; linarith [hv1.1]
    have p1 := mem_Ioc_of_ne hu1 a1
    have p2 := mem_Ioc_of_ne hu2 a2
    have q1 := mem_Ioc_of_ne hv1 b1
    have q2 := mem_Ioc_of_ne hv2 b2
    rw [rectVol, archCopula_of_ne φ ψ a2 b2, archCopula_of_ne φ ψ a2 b1, archCopula_of_ne φ ψ a1 b2,
      archCopula_of_ne φ ψ a1 b1]
    have hu' : φ u2 ≤ φ u1 := g.phi_anti p1 p2 hu
    have hv' : φ v2 ≤ φ v1 := g.phi_anti q1 q2 hv
    have key := convex_increment_mono g.psi_convex (x := φ u2 + φ v2) (y := φ u1 + φ v2)
      (d := φ v1 - φ v2) (add_nonneg (g.phi_nonneg _ p2) (g.phi_nonneg _ q2)) (by linarith)
      (by linarith)
    rw [show φ u2 + φ v2 + (φ v1 - φ v2) = φ u2 + φ v1 by ring,
      show φ u1 + φ v2 + (φ v1 - φ v2) = φ u1 + φ v1 by ring] at key
    linarith

end Archimedean

/-! ## The Farlie-Gumbel-Morgenstern family -/

/-- FGM copula `u v (1 + θ (1 - u) (1 - v))`. -/
def fgmCopula (θ u v : ℝ) : ℝ := u * v * (1 + θ * (1 - u) * (1 - v))

theorem rectVol_fgm (θ u1 u2 v1 v2 : ℝ) :
    rectVol (fgmCopula θ) u1 u2 v1 v2 =
      (u2 - u1) * (v2 - v1) * (1 + θ * (1 - u1 - u2) * (1 - v1 - v2)) := by
  simp only [rectVol, fgmCopula]; ring

theorem isCopula_fgm {θ : ℝ} (hθ : θ ∈ Icc (-1:ℝ) 1) : IsCopula (fgmCopula θ) where
  zero_left v _ := by simp [fgmCopula]
  zero_right u _ := by simp [fgmCopula]
  one_right u _ := by simp [fgmCopula]
  one_left v _ := by simp [fgmCopula]
  rectVol_nonneg u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu hv := by
    rw [rectVol_fgm]
    have ha : |1 - u1 - u2| ≤ 1 :=
      abs_le.2 ⟨by linarith [hu1.2, hu2.2], by linarith [hu1.1, hu2.1]⟩
    have hb : |1 - v1 - v2| ≤ 1 :=
      abs_le.2 ⟨by linarith [hv1.2, hv2.2], by linarith [hv1.1, hv2.1]⟩
    have ht : |θ| ≤ 1 := abs_le.2 hθ
    have hp : |θ * (1 - u1 - u2) * (1 - v1 - v2)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      calc |θ| * |1 - u1 - u2| * |1 - v1 - v2| ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    have := neg_abs_le (θ * (1 - u1 - u2) * (1 - v1 - v2))
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

theorem fgmCopula_zero : fgmCopula 0 = copulaPi := by
  funext u v; simp [fgmCopula, copulaPi]

theorem fgmCopula_comm (θ u v : ℝ) : fgmCopula θ u v = fgmCopula θ v u := by
  unfold fgmCopula; ring

theorem survivalCopula_fgm (θ : ℝ) : survivalCopula (fgmCopula θ) = fgmCopula θ := by
  funext u v; simp only [survivalCopula, fgmCopula]; ring

theorem fgm_sub_copulaPi (θ u v : ℝ) :
    fgmCopula θ u v - copulaPi u v = θ * (u * v * ((1 - u) * (1 - v))) := by
  unfold fgmCopula copulaPi; ring

theorem square_weight_nonneg {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) :
    0 ≤ u * v * ((1 - u) * (1 - v)) :=
  mul_nonneg (mul_nonneg hu.1 hv.1) (mul_nonneg (by linarith [hu.2]) (by linarith [hv.2]))

theorem fgm_mono_theta {θ1 θ2 : ℝ} (h : θ1 ≤ θ2) : concordanceLe (fgmCopula θ1) (fgmCopula θ2) :=
  fun u hu v hv => by
    have e1 := fgm_sub_copulaPi θ1 u v
    have e2 := fgm_sub_copulaPi θ2 u v
    have := mul_le_mul_of_nonneg_right h (square_weight_nonneg hu hv)
    linarith

theorem fgm_isPQD_iff (θ : ℝ) : IsPQD (fgmCopula θ) ↔ 0 ≤ θ := by
  constructor
  · intro h
    have := h (1 / 2) half_mem_I (1 / 2) half_mem_I
    norm_num [copulaPi, fgmCopula] at this
    linarith
  · intro h
    have := fgm_mono_theta h
    rwa [fgmCopula_zero] at this

theorem fgm_isNQD_iff (θ : ℝ) : IsNQD (fgmCopula θ) ↔ θ ≤ 0 := by
  constructor
  · intro h
    have := h (1 / 2) half_mem_I (1 / 2) half_mem_I
    norm_num [copulaPi, fgmCopula] at this
    linarith
  · intro h
    have := fgm_mono_theta h
    rwa [fgmCopula_zero] at this

theorem fgm_abs_sub_copulaPi_le (θ : ℝ) {u v : ℝ} (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) :
    |fgmCopula θ u v - copulaPi u v| ≤ |θ| / 16 := by
  rw [fgm_sub_copulaPi, abs_mul]
  have a : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have b : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
  have a0 : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (by linarith [hu.2])
  have b0 : 0 ≤ v * (1 - v) := mul_nonneg hv.1 (by linarith [hv.2])
  have e : u * v * ((1 - u) * (1 - v)) = (u * (1 - u)) * (v * (1 - v)) := by ring
  rw [e, abs_of_nonneg (mul_nonneg a0 b0)]
  calc |θ| * (u * (1 - u) * (v * (1 - v))) ≤ |θ| * (1 / 4 * (1 / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul a b b0 (by norm_num)) (abs_nonneg θ)
    _ = |θ| / 16 := by ring

/-- FGM density `∂²C/∂u∂v = 1 + θ (1 - 2u)(1 - 2v)`. -/
def fgmDensity (θ u v : ℝ) : ℝ := 1 + θ * (1 - 2 * u) * (1 - 2 * v)

theorem fgm_hasDerivAt_v (θ u v : ℝ) :
    HasDerivAt (fun v => fgmCopula θ u v) (u * (1 + θ * (1 - u) * (1 - 2 * v))) v := by
  have h := ((hasDerivAt_id' v).const_mul (u * (1 + θ * (1 - u)))).add
    (((hasDerivAt_id' v).mul (hasDerivAt_id' v)).const_mul (-(θ * u * (1 - u))))
  have e : (fun v => fgmCopula θ u v) =
      fun y => u * (1 + θ * (1 - u)) * y + -(θ * u * (1 - u)) * (y * y) :=
    funext fun y => by simp only [fgmCopula]; ring
  rw [e]
  exact h.congr_deriv (by ring)

/-- The mixed partial derivative of the FGM copula is `fgmDensity`. -/
theorem fgm_hasDerivAt_uv (θ u v : ℝ) :
    HasDerivAt (fun u => u * (1 + θ * (1 - u) * (1 - 2 * v))) (fgmDensity θ u v) u := by
  have h := ((hasDerivAt_id' u).const_mul (1 + θ * (1 - 2 * v))).add
    (((hasDerivAt_id' u).mul (hasDerivAt_id' u)).const_mul (-(θ * (1 - 2 * v))))
  have e : (fun u => u * (1 + θ * (1 - u) * (1 - 2 * v))) =
      fun y => (1 + θ * (1 - 2 * v)) * y + -(θ * (1 - 2 * v)) * (y * y) :=
    funext fun y => by ring
  rw [e]
  exact h.congr_deriv (by simp only [fgmDensity]; ring)

theorem fgmDensity_nonneg {θ u v : ℝ} (hθ : θ ∈ Icc (-1:ℝ) 1) (hu : u ∈ 𝕀) (hv : v ∈ 𝕀) :
    0 ≤ fgmDensity θ u v := by
  have ha : |1 - 2 * u| ≤ 1 := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hb : |1 - 2 * v| ≤ 1 := abs_le.2 ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have ht : |θ| ≤ 1 := abs_le.2 hθ
  have hp : |θ * (1 - 2 * u) * (1 - 2 * v)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    calc |θ| * |1 - 2 * u| * |1 - 2 * v| ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have := neg_abs_le (θ * (1 - 2 * u) * (1 - 2 * v))
  unfold fgmDensity; linarith

/-! ## The Clayton family -/

/-- Clayton copula `(u^(-θ) + v^(-θ) - 1)^(-1/θ)`. -/
def claytonCopula (θ u v : ℝ) : ℝ :=
  if u = 0 ∨ v = 0 then 0 else (u ^ (-θ) + v ^ (-θ) - 1) ^ (-1 / θ)

/-- Clayton generator `φ t = (t^(-θ) - 1)/θ`. -/
def claytonPhi (θ t : ℝ) : ℝ := (t ^ (-θ) - 1) / θ

/-- Clayton inverse generator `ψ s = (1 + θ s)^(-1/θ)`. -/
def claytonPsi (θ s : ℝ) : ℝ := (1 + θ * s) ^ (-1 / θ)

theorem claytonExp_neg {θ : ℝ} (hθ : 0 < θ) : -1 / θ < 0 := div_neg_of_neg_of_pos (by norm_num) hθ

theorem rpow_neg_rpow_inv {θ u : ℝ} (hθ : 0 < θ) (hu : 0 ≤ u) : (u ^ (-θ)) ^ (-1 / θ) = u := by
  have hθ' : θ ≠ 0 := hθ.ne'
  rw [← Real.rpow_mul hu, show -θ * (-1 / θ) = 1 by field_simp, Real.rpow_one]

/-- `x ↦ x^p` is convex on `(0, ∞)` for negative exponents (monotone derivative `p x^(p-1)`). -/
theorem convexOn_rpow_of_neg {p : ℝ} (hp : p < 0) : ConvexOn ℝ (Ioi 0) fun x : ℝ => x ^ p := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
  · exact fun x hx => (Real.continuousAt_rpow_const x p (Or.inl (mem_Ioi.1 hx).ne')).continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx =>
      (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.1 hx).ne')).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    simp only [Real.deriv_rpow_const]
    have : y ^ (p - 1) ≤ x ^ (p - 1) := Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
    exact mul_le_mul_of_nonpos_left this hp.le

theorem claytonPsi_convex {θ : ℝ} (hθ : 0 < θ) : ConvexOn ℝ (Ici 0) (claytonPsi θ) := by
  have hg := convexOn_rpow_of_neg (claytonExp_neg hθ)
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 : (0:ℝ) ≤ x := hx
  have hy0 : (0:ℝ) ≤ y := hy
  have hx' : 1 + θ * x ∈ Ioi (0:ℝ) := mem_Ioi.2 (by nlinarith)
  have hy' : 1 + θ * y ∈ Ioi (0:ℝ) := mem_Ioi.2 (by nlinarith)
  have := hg.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at this ⊢
  have e : 1 + θ * (a * x + b * y) = a * (1 + θ * x) + b * (1 + θ * y) := by
    linear_combination (-1 : ℝ) * hab
  unfold claytonPsi
  rw [e]
  exact this

theorem claytonGenerator {θ : ℝ} (hθ : 0 < θ) : IsArchGenerator (claytonPhi θ) (claytonPsi θ) where
  phi_one := by simp [claytonPhi]
  phi_nonneg u hu := div_nonneg
    (sub_nonneg.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu.1 hu.2 (by linarith))) hθ.le
  phi_anti a ha b hb hab := by
    unfold claytonPhi
    have := Real.rpow_le_rpow_of_nonpos ha.1 hab (by linarith : -θ ≤ 0)
    exact div_le_div_of_nonneg_right (by linarith) hθ.le
  psi_phi u hu := by
    unfold claytonPsi claytonPhi
    have : θ * ((u ^ (-θ) - 1) / θ) = u ^ (-θ) - 1 := by field_simp
    rw [this, show 1 + (u ^ (-θ) - 1) = u ^ (-θ) by ring]
    exact rpow_neg_rpow_inv hθ hu.1.le
  psi_nonneg s hs := Real.rpow_nonneg (by nlinarith) _
  psi_anti a ha b hb hab := by
    unfold claytonPsi
    have ha' : (0:ℝ) ≤ a := ha
    exact Real.rpow_le_rpow_of_nonpos (by nlinarith) (by nlinarith) (claytonExp_neg hθ).le
  psi_convex := claytonPsi_convex hθ

theorem claytonCopula_eq_arch {θ : ℝ} (hθ : 0 < θ) :
    claytonCopula θ = archCopula (claytonPhi θ) (claytonPsi θ) := by
  funext u v
  unfold claytonCopula archCopula claytonPhi claytonPsi
  split_ifs
  · rfl
  · congr 1
    have : θ * ((u ^ (-θ) - 1) / θ + (v ^ (-θ) - 1) / θ) = u ^ (-θ) + v ^ (-θ) - 2 := by
      field_simp; ring
    rw [this]; ring

/-- The Clayton family is a family of copulas (by the Archimedean theorem). -/
theorem isCopula_clayton {θ : ℝ} (hθ : 0 < θ) : IsCopula (claytonCopula θ) := by
  rw [claytonCopula_eq_arch hθ]
  exact (claytonGenerator hθ).isCopula

theorem claytonCopula_of_pos {θ u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    claytonCopula θ u v = (u ^ (-θ) + v ^ (-θ) - 1) ^ (-1 / θ) := by
  simp [claytonCopula, hu.ne', hv.ne']

theorem claytonCopula_comm (θ u v : ℝ) : claytonCopula θ u v = claytonCopula θ v u := by
  unfold claytonCopula
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Or.symm h1) h2
  · exact absurd (Or.symm h2) h1
  · rw [add_comm (u ^ (-θ))]

/-- At `θ = 1` the Clayton copula is the rational function `u v / (u + v - u v)`. -/
theorem claytonCopula_one {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hu1 : u ≤ 1) :
    claytonCopula 1 u v = u * v / (u + v - u * v) := by
  have hd : 0 < u + v - u * v := by nlinarith
  rw [claytonCopula_of_pos hu hv]
  simp only [div_one, Real.rpow_neg_one]
  have hu' := hu.ne'
  have hv' := hv.ne'
  have e : u⁻¹ + v⁻¹ - 1 = (u + v - u * v) / (u * v) := by field_simp; ring
  rw [e, inv_div]

/-- Every Clayton copula is positively quadrant dependent. -/
theorem clayton_isPQD {θ : ℝ} (hθ : 0 < θ) : IsPQD (claytonCopula θ) := by
  intro u hu v hv
  rcases eq_or_lt_of_le hu.1 with h0 | hu0
  · rw [← h0]; simp [copulaPi, claytonCopula]
  rcases eq_or_lt_of_le hv.1 with h0 | hv0
  · rw [← h0]; simp [copulaPi, claytonCopula]
  rw [claytonCopula_of_pos hu0 hv0]
  have ha : 1 ≤ u ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu.2 (by linarith)
  have hb : 1 ≤ v ^ (-θ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv0 hv.2 (by linarith)
  have key : u ^ (-θ) + v ^ (-θ) - 1 ≤ (u * v) ^ (-θ) := by
    rw [Real.mul_rpow hu0.le hv0.le]; nlinarith
  calc copulaPi u v = ((u * v) ^ (-θ)) ^ (-1 / θ) :=
        (rpow_neg_rpow_inv hθ (mul_nonneg hu0.le hv0.le)).symm
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith) key (claytonExp_neg hθ).le

theorem clayton_diag_div {θ u : ℝ} (hθ : 0 < θ) (hu : 0 < u) (hu1 : u ≤ 1) :
    claytonCopula θ u u / u = (2 - u ^ θ) ^ (-1 / θ) := by
  rw [claytonCopula_of_pos hu hu]
  have hpos : 0 < u ^ θ := Real.rpow_pos_of_pos hu θ
  have hle : u ^ θ ≤ 1 := Real.rpow_le_one hu.le hu1 hθ.le
  have hne := hpos.ne'
  have e : u ^ (-θ) + u ^ (-θ) - 1 = u ^ (-θ) * (2 - u ^ θ) := by
    rw [Real.rpow_neg hu.le]; field_simp; ring
  rw [e, Real.mul_rpow (Real.rpow_nonneg hu.le _) (by linarith), rpow_neg_rpow_inv hθ hu.le]
  field_simp

/-! ## Polynomial integrals on the unit interval -/

theorem integral_unit_quartic (f : ℝ → ℝ) (a0 a1 a2 a3 a4 : ℝ)
    (hf : ∀ v, f v = a0 + a1 * v + a2 * v ^ 2 + a3 * v ^ 3 + a4 * v ^ 4) :
    ∫ v in (0:ℝ)..1, f v = a0 + a1 / 2 + a2 / 3 + a3 / 4 + a4 / 5 := by
  have hF : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun v => a0 * v + a1 / 2 * v ^ 2 + a2 / 3 * v ^ 3 + a3 / 4 * v ^ 4 + a4 / 5 * v ^ 5)
      (f x) x := by
    intro x _
    rw [hf x]
    have h := (((((hasDerivAt_id' x).const_mul a0).add ((hasDerivAt_pow 2 x).const_mul (a1 / 2))).add
      ((hasDerivAt_pow 3 x).const_mul (a2 / 3))).add ((hasDerivAt_pow 4 x).const_mul (a3 / 4))).add
      ((hasDerivAt_pow 5 x).const_mul (a4 / 5))
    exact h.congr_deriv (by norm_num; ring)
  have hcont : Continuous f := by
    have : f = fun v => a0 + a1 * v + a2 * v ^ 2 + a3 * v ^ 3 + a4 * v ^ 4 := funext hf
    rw [this]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
  norm_num

theorem integral_affine (a b c0 c1 : ℝ) :
    ∫ x in a..b, (c0 + c1 * x) = c0 * (b - a) + c1 * ((b ^ 2 - a ^ 2) / 2) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous fun x : ℝ => c1 * x).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-! ## Integrability of copula sections -/

theorem IsCopula.intervalIntegrable_inner (h : IsCopula C) {u : ℝ} (hu : u ∈ 𝕀) :
    IntervalIntegrable (fun v => C u v) volume 0 1 := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro a ha b hb hab
  exact h.mono_right hu ha hb hab

theorem IsCopula.monotoneOn_inner_integral (h : IsCopula C) :
    MonotoneOn (fun u => ∫ v in (0:ℝ)..1, C u v) 𝕀 := by
  intro a ha b hb hab
  exact intervalIntegral.integral_mono_on zero_le_one (h.intervalIntegrable_inner ha)
    (h.intervalIntegrable_inner hb) (fun v hv => h.mono_left ha hb hv hab)

theorem IsCopula.intervalIntegrable_outer (h : IsCopula C) :
    IntervalIntegrable (fun u => ∫ v in (0:ℝ)..1, C u v) volume 0 1 := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact h.monotoneOn_inner_integral

/-! ## Spearman's rho -/

/-- Spearman's rank correlation `ρ_S(C) = 12 ∫∫ C(u, v) du dv - 3`. -/
def spearmanRho (C : ℝ → ℝ → ℝ) : ℝ := 12 * (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, C u v) - 3

/-- Spearman's rho is monotone in the concordance order. -/
theorem spearmanRho_mono (h1 : IsCopula C1) (h2 : IsCopula C2) (hle : concordanceLe C1 C2) :
    spearmanRho C1 ≤ spearmanRho C2 := by
  unfold spearmanRho
  have : (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, C1 u v) ≤ ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, C2 u v :=
    intervalIntegral.integral_mono_on zero_le_one h1.intervalIntegrable_outer
      h2.intervalIntegrable_outer (fun u hu =>
        intervalIntegral.integral_mono_on zero_le_one (h1.intervalIntegrable_inner hu)
          (h2.intervalIntegrable_inner hu) (fun v hv => hle u hu v hv))
  linarith

theorem inner_copulaPi (u : ℝ) : ∫ v in (0:ℝ)..1, copulaPi u v = u / 2 := by
  rw [integral_unit_quartic (fun v => copulaPi u v) 0 u 0 0 0 (fun v => by simp only [copulaPi]; ring)]
  ring

theorem spearmanRho_copulaPi : spearmanRho copulaPi = 0 := by
  unfold spearmanRho
  simp only [inner_copulaPi]
  rw [integral_unit_quartic (fun u => u / 2) 0 (1 / 2) 0 0 0 (fun u => by ring)]
  norm_num

theorem inner_copulaM {u : ℝ} (hu : u ∈ 𝕀) : ∫ v in (0:ℝ)..1, copulaM u v = u - u ^ 2 / 2 := by
  have hc : Continuous (fun v : ℝ => copulaM u v) := continuous_const.min continuous_id
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 u)
    (hc.intervalIntegrable u 1)]
  have e1 : ∫ v in (0:ℝ)..u, copulaM u v = ∫ v in (0:ℝ)..u, v := by
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    rw [uIcc_of_le hu.1] at hv
    exact min_eq_right hv.2
  have e2 : ∫ v in u..1, copulaM u v = ∫ v in u..1, u := by
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    rw [uIcc_of_le hu.2] at hv
    exact min_eq_left hv.1
  rw [e1, e2, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem spearmanRho_copulaM : spearmanRho copulaM = 1 := by
  unfold spearmanRho
  rw [intervalIntegral.integral_congr (a := 0) (b := 1) (g := fun u => u - u ^ 2 / 2)
    (fun u hu => inner_copulaM (mem_I_of_uIcc hu))]
  rw [integral_unit_quartic (fun u => u - u ^ 2 / 2) 0 1 (-1 / 2) 0 0 (fun u => by ring)]
  norm_num

theorem inner_copulaW {u : ℝ} (hu : u ∈ 𝕀) : ∫ v in (0:ℝ)..1, copulaW u v = u ^ 2 / 2 := by
  have hc : Continuous (fun v : ℝ => copulaW u v) :=
    ((continuous_const.add continuous_id).sub continuous_const).max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 - u))
    (hc.intervalIntegrable (1 - u) 1)]
  have e1 : ∫ v in (0:ℝ)..(1 - u), copulaW u v = ∫ v in (0:ℝ)..(1 - u), (0:ℝ) := by
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    rw [uIcc_of_le (by linarith [hu.2])] at hv
    exact max_eq_right (by linarith [hv.2])
  have e2 : ∫ v in (1 - u)..1, copulaW u v = ∫ v in (1 - u)..1, ((u - 1) + 1 * v) := by
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    rw [uIcc_of_le (by linarith [hu.1])] at hv
    simp only [copulaW]
    rw [max_eq_left (by linarith [hv.1])]
    ring
  rw [e1, e2, intervalIntegral.integral_zero, integral_affine]
  ring

theorem spearmanRho_copulaW : spearmanRho copulaW = -1 := by
  unfold spearmanRho
  rw [intervalIntegral.integral_congr (a := 0) (b := 1) (g := fun u => u ^ 2 / 2)
    (fun u hu => inner_copulaW (mem_I_of_uIcc hu))]
  rw [integral_unit_quartic (fun u => u ^ 2 / 2) 0 0 (1 / 2) 0 0 (fun u => by ring)]
  norm_num

theorem inner_fgm (θ u : ℝ) :
    ∫ v in (0:ℝ)..1, fgmCopula θ u v = u * (1 + θ * (1 - u)) / 2 - θ * u * (1 - u) / 3 := by
  rw [integral_unit_quartic (fun v => fgmCopula θ u v) 0 (u * (1 + θ * (1 - u)))
    (-(θ * u * (1 - u))) 0 0 (fun v => by simp only [fgmCopula]; ring)]
  ring

/-- Spearman's rho of the FGM copula is `θ / 3`. -/
theorem spearmanRho_fgm (θ : ℝ) : spearmanRho (fgmCopula θ) = θ / 3 := by
  unfold spearmanRho
  simp only [inner_fgm]
  rw [integral_unit_quartic (fun u => u * (1 + θ * (1 - u)) / 2 - θ * u * (1 - u) / 3) 0
    (1 / 2 + θ / 6) (-(θ / 6)) 0 0 (fun u => by ring)]
  ring

theorem abs_spearmanRho_fgm_le {θ : ℝ} (hθ : θ ∈ Icc (-1:ℝ) 1) :
    |spearmanRho (fgmCopula θ)| ≤ 1 / 3 := by
  rw [spearmanRho_fgm]
  exact abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- Spearman's rho is affine on mixtures. -/
theorem spearmanRho_mix (h1 : IsCopula C1) (h2 : IsCopula C2) (α : ℝ) :
    spearmanRho (mixCopula α C1 C2) = α * spearmanRho C1 + (1 - α) * spearmanRho C2 := by
  unfold spearmanRho
  have hin : ∀ u ∈ uIcc (0:ℝ) 1, ∫ v in (0:ℝ)..1, mixCopula α C1 C2 u v =
      α * (∫ v in (0:ℝ)..1, C1 u v) + (1 - α) * ∫ v in (0:ℝ)..1, C2 u v := by
    intro u hu
    have hu' := mem_I_of_uIcc hu
    simp only [mixCopula]
    rw [intervalIntegral.integral_add ((h1.intervalIntegrable_inner hu').const_mul α)
      ((h2.intervalIntegrable_inner hu').const_mul (1 - α)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_add
    (h1.intervalIntegrable_outer.const_mul α) (h2.intervalIntegrable_outer.const_mul (1 - α)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Survival invariance of Spearman's rho. -/
theorem spearmanRho_survival (h : IsCopula C) : spearmanRho (survivalCopula C) = spearmanRho C := by
  unfold spearmanRho
  have hin : ∀ u ∈ uIcc (0:ℝ) 1, ∫ v in (0:ℝ)..1, survivalCopula C u v =
      ((-1 / 2) + 1 * u) + ∫ v in (0:ℝ)..1, C (1 - u) v := by
    intro u hu
    have hu0 := mem_I_of_uIcc hu
    have hu' := one_sub_mem_I hu0
    have hint : IntervalIntegrable (fun v => C (1 - u) (1 - v)) volume 0 1 := by
      apply AntitoneOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      intro a ha b hb hab
      exact h.mono_right hu' (one_sub_mem_I hb) (one_sub_mem_I ha) (by linarith)
    have e : (fun v => survivalCopula C u v) = fun v => ((u - 1) + 1 * v) + C (1 - u) (1 - v) :=
      funext fun v => by simp only [survivalCopula]; ring
    rw [e, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun v : ℝ => (u - 1) + 1 * v).intervalIntegrable 0 1) hint,
      integral_affine, intervalIntegral.integral_comp_sub_left (fun v => C (1 - u) v) 1]
    simp only [sub_self, sub_zero]
    ring
  rw [intervalIntegral.integral_congr hin]
  have hmono := h.monotoneOn_inner_integral
  have hint2 : IntervalIntegrable (fun u => ∫ v in (0:ℝ)..1, C (1 - u) v) volume 0 1 := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro a ha b hb hab
    exact hmono (one_sub_mem_I hb) (one_sub_mem_I ha) (by linarith)
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun u : ℝ => (-1 / 2) + 1 * u).intervalIntegrable 0 1) hint2,
    integral_affine, intervalIntegral.integral_comp_sub_left (fun u => ∫ v in (0:ℝ)..1, C u v) 1]
  simp only [sub_self, sub_zero]
  ring

/-- Universal upper bound `ρ ≤ 1`. -/
theorem IsCopula.spearmanRho_le_one (h : IsCopula C) : spearmanRho C ≤ 1 := by
  have := spearmanRho_mono h isCopula_copulaM h.concordanceLe_copulaM
  rwa [spearmanRho_copulaM] at this

/-- Universal lower bound `-1 ≤ ρ`. -/
theorem IsCopula.neg_one_le_spearmanRho (h : IsCopula C) : -1 ≤ spearmanRho C := by
  have := spearmanRho_mono isCopula_copulaW h h.copulaW_concordanceLe
  rwa [spearmanRho_copulaW] at this

theorem IsCopula.spearmanRho_mem (h : IsCopula C) : spearmanRho C ∈ Icc (-1:ℝ) 1 :=
  ⟨h.neg_one_le_spearmanRho, h.spearmanRho_le_one⟩

theorem IsCopula.abs_spearmanRho_le (h : IsCopula C) : |spearmanRho C| ≤ 1 :=
  abs_le.2 ⟨h.neg_one_le_spearmanRho, h.spearmanRho_le_one⟩

theorem IsPQD.spearmanRho_nonneg (h : IsCopula C) (hp : IsPQD C) : 0 ≤ spearmanRho C := by
  have := spearmanRho_mono isCopula_copulaPi h hp
  rwa [spearmanRho_copulaPi] at this

theorem IsNQD.spearmanRho_nonpos (h : IsCopula C) (hn : IsNQD C) : spearmanRho C ≤ 0 := by
  have := spearmanRho_mono h isCopula_copulaPi hn
  rwa [spearmanRho_copulaPi] at this

theorem spearmanRho_clayton_nonneg {θ : ℝ} (hθ : 0 < θ) : 0 ≤ spearmanRho (claytonCopula θ) :=
  IsPQD.spearmanRho_nonneg (isCopula_clayton hθ) (clayton_isPQD hθ)

theorem spearmanRho_fgm_mono {θ1 θ2 : ℝ} (h : θ1 ≤ θ2) :
    spearmanRho (fgmCopula θ1) ≤ spearmanRho (fgmCopula θ2) := by
  rw [spearmanRho_fgm, spearmanRho_fgm]; linarith

/-! ## Kendall's tau of the FGM family -/

/-- Kendall's tau integral `4 ∫∫ C c - 1` for a copula with density `c`. -/
def kendallIntegral (C c : ℝ → ℝ → ℝ) : ℝ :=
  4 * (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, C u v * c u v) - 1

/-- Kendall's tau of the FGM copula. -/
def fgmTau (θ : ℝ) : ℝ := 2 * θ / 9

theorem inner_fgm_kendall (θ u : ℝ) :
    ∫ v in (0:ℝ)..1, fgmCopula θ u v * fgmDensity θ u v = u / 2 + θ * u ^ 2 / 6 := by
  rw [integral_unit_quartic (fun v => fgmCopula θ u v * fgmDensity θ u v) 0
    (u * (θ * u - θ - 1) * (2 * θ * u - θ - 1))
    (-(θ * u * (6 * θ * u ^ 2 - 9 * θ * u + 3 * θ - 5 * u + 3)))
    (2 * θ ^ 2 * u * (u - 1) * (2 * u - 1)) 0
    (fun v => by simp only [fgmCopula, fgmDensity]; ring)]
  ring

/-- The exact Kendall integral of the FGM copula equals `2θ/9`. -/
theorem fgm_kendall_integral (θ : ℝ) : kendallIntegral (fgmCopula θ) (fgmDensity θ) = fgmTau θ := by
  unfold kendallIntegral fgmTau
  simp only [inner_fgm_kendall]
  rw [integral_unit_quartic (fun u => u / 2 + θ * u ^ 2 / 6) 0 (1 / 2) (θ / 6) 0 0 (fun u => by ring)]
  ring

theorem abs_fgmTau_le {θ : ℝ} (hθ : θ ∈ Icc (-1:ℝ) 1) : |fgmTau θ| ≤ 2 / 9 := by
  unfold fgmTau
  exact abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- The FGM relation `3τ = 2ρ`. -/
theorem fgm_tau_rho (θ : ℝ) : 3 * fgmTau θ = 2 * spearmanRho (fgmCopula θ) := by
  rw [spearmanRho_fgm]; unfold fgmTau; ring

/-! ## Tail dependence -/

/-- Lower tail dependence coefficient: `C(u, u)/u → λ` as `u → 0⁺`. -/
def HasLowerTailDep (C : ℝ → ℝ → ℝ) (lam : ℝ) : Prop :=
  Tendsto (fun u => C u u / u) (𝓝[>] 0) (𝓝 lam)

/-- Upper tail dependence coefficient: `(1 - 2u + C(u, u))/(1 - u) → λ` as `u → 1⁻`. -/
def HasUpperTailDep (C : ℝ → ℝ → ℝ) (lam : ℝ) : Prop :=
  Tendsto (fun u => (1 - 2 * u + C u u) / (1 - u)) (𝓝[<] 1) (𝓝 lam)

theorem tendsto_within_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) (s : Set ℝ) {l : ℝ}
    (hl : g a = l) : Tendsto g (𝓝[s] a) (𝓝 l) := by
  rw [← hl]; exact (hg.tendsto a).mono_left nhdsWithin_le_nhds

theorem HasLowerTailDep.unique {l1 l2 : ℝ} (h1 : HasLowerTailDep C l1) (h2 : HasLowerTailDep C l2) :
    l1 = l2 := tendsto_nhds_unique h1 h2

theorem HasUpperTailDep.unique {l1 l2 : ℝ} (h1 : HasUpperTailDep C l1) (h2 : HasUpperTailDep C l2) :
    l1 = l2 := tendsto_nhds_unique h1 h2

/-- Tail coefficients of a copula lie in `[0, 1]`. -/
theorem IsCopula.lowerTail_mem (h : IsCopula C) {lam : ℝ} (hl : HasLowerTailDep C lam) : lam ∈ 𝕀 := by
  have hev : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  constructor
  · refine ge_of_tendsto hl (hev.mono fun u hu => ?_)
    exact div_nonneg (h.nonneg ⟨hu.1.le, hu.2.le⟩ ⟨hu.1.le, hu.2.le⟩) hu.1.le
  · refine le_of_tendsto hl (hev.mono fun u hu => ?_)
    exact (div_le_one hu.1).2 (h.diag_le ⟨hu.1.le, hu.2.le⟩)

theorem IsCopula.upperTail_mem (h : IsCopula C) {lam : ℝ} (hl : HasUpperTailDep C lam) : lam ∈ 𝕀 := by
  have hev : ∀ᶠ u in 𝓝[<] (1:ℝ), u ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
  constructor
  · refine ge_of_tendsto hl (hev.mono fun u hu => ?_)
    have := h.two_mul_sub_one_le_diag ⟨hu.1.le, hu.2.le⟩
    exact div_nonneg (by linarith) (by linarith [hu.2])
  · refine le_of_tendsto hl (hev.mono fun u hu => ?_)
    have := h.diag_le ⟨hu.1.le, hu.2.le⟩
    exact (div_le_one (by linarith [hu.2])).2 (by linarith)

theorem tendsto_one_sub_left : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_within_of_continuous (by fun_prop) 1 _ (sub_self (1:ℝ))) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact mem_Ioi.2 (sub_pos.2 (mem_Iio.1 hu))

theorem tendsto_one_sub_right : Tendsto (fun u : ℝ => 1 - u) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_within_of_continuous (by fun_prop) 0 _ (sub_zero (1:ℝ))) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact mem_Iio.2 (sub_lt_self 1 (mem_Ioi.1 hu))

/-- Survival swap: the lower tail of `C` is the upper tail of `Ĉ`. -/
theorem HasLowerTailDep.survival {lam : ℝ} (h : HasLowerTailDep C lam) :
    HasUpperTailDep (survivalCopula C) lam := by
  have := h.comp tendsto_one_sub_left
  unfold HasUpperTailDep
  convert this using 1
  funext u
  simp only [Function.comp_apply, survivalCopula]
  rw [show 1 - 2 * u + (u + u - 1 + C (1 - u) (1 - u)) = C (1 - u) (1 - u) by ring]

/-- Survival swap: the upper tail of `C` is the lower tail of `Ĉ`. -/
theorem HasUpperTailDep.survival {lam : ℝ} (h : HasUpperTailDep C lam) :
    HasLowerTailDep (survivalCopula C) lam := by
  have := h.comp tendsto_one_sub_right
  unfold HasLowerTailDep
  convert this using 1
  funext u
  simp only [Function.comp_apply, survivalCopula, sub_sub_cancel]
  rw [show 1 - 2 * (1 - u) + C (1 - u) (1 - u) = u + u - 1 + C (1 - u) (1 - u) by ring]

theorem hasLowerTailDep_survival_iff {lam : ℝ} :
    HasLowerTailDep (survivalCopula C) lam ↔ HasUpperTailDep C lam := by
  constructor
  · intro h
    have := h.survival
    rwa [survivalCopula_survivalCopula] at this
  · exact HasUpperTailDep.survival

theorem hasUpperTailDep_survival_iff {lam : ℝ} :
    HasUpperTailDep (survivalCopula C) lam ↔ HasLowerTailDep C lam := by
  constructor
  · intro h
    have := h.survival
    rwa [survivalCopula_survivalCopula] at this
  · exact HasLowerTailDep.survival

theorem hasLowerTailDep_copulaPi : HasLowerTailDep copulaPi 0 := by
  refine (tendsto_within_of_continuous (g := fun u : ℝ => u) continuous_id 0 (Ioi 0) rfl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have : u ≠ 0 := (mem_Ioi.1 hu).ne'
  simp only [copulaPi]; field_simp

theorem hasUpperTailDep_copulaPi : HasUpperTailDep copulaPi 0 := by
  refine (tendsto_within_of_continuous (g := fun u : ℝ => 1 - u) (by fun_prop) 1 (Iio 1)
    (sub_self 1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have : 1 - u ≠ 0 := (sub_pos.2 (mem_Iio.1 hu)).ne'
  simp only [copulaPi]; field_simp; ring

theorem hasLowerTailDep_copulaM : HasLowerTailDep copulaM 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have : u ≠ 0 := (mem_Ioi.1 hu).ne'
  simp only [copulaM, min_self]; field_simp

theorem hasUpperTailDep_copulaM : HasUpperTailDep copulaM 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have : 1 - u ≠ 0 := (sub_pos.2 (mem_Iio.1 hu)).ne'
  simp only [copulaM, min_self]
  rw [show 1 - 2 * u + u = 1 - u by ring, div_self this]

theorem hasLowerTailDep_copulaW : HasLowerTailDep copulaW 0 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1 / 2)] with u hu
  simp only [copulaW]
  rw [max_eq_right (by linarith [hu.2]), zero_div]

theorem hasUpperTailDep_copulaW : HasUpperTailDep copulaW 0 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
  simp only [copulaW]
  rw [max_eq_left (by linarith [hu.1]), show 1 - 2 * u + (u + u - 1) = 0 by ring, zero_div]

theorem hasLowerTailDep_fgm (θ : ℝ) : HasLowerTailDep (fgmCopula θ) 0 := by
  refine (tendsto_within_of_continuous (g := fun u : ℝ => u * (1 + θ * (1 - u) * (1 - u)))
    (by fun_prop) 0 (Ioi 0) (by ring)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have : u ≠ 0 := (mem_Ioi.1 hu).ne'
  simp only [fgmCopula]; field_simp

theorem hasUpperTailDep_fgm (θ : ℝ) : HasUpperTailDep (fgmCopula θ) 0 := by
  refine (tendsto_within_of_continuous (g := fun u : ℝ => (1 - u) * (1 + θ * u * u))
    (by fun_prop) 1 (Iio 1) (by ring)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have : 1 - u ≠ 0 := (sub_pos.2 (mem_Iio.1 hu)).ne'
  simp only [fgmCopula]; field_simp; ring

/-- Clayton lower tail dependence `λ_L = 2^(-1/θ)`. -/
theorem hasLowerTailDep_clayton {θ : ℝ} (hθ : 0 < θ) :
    HasLowerTailDep (claytonCopula θ) (2 ^ (-1 / θ)) := by
  have hc : ContinuousAt (fun u : ℝ => (2 - u ^ θ) ^ (-1 / θ)) 0 := by
    have h1 : ContinuousAt (fun u : ℝ => u ^ θ) 0 := Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)
    exact (continuousAt_const.sub h1).rpow_const (Or.inl (by simp [Real.zero_rpow hθ.ne']))
  have ht : Tendsto (fun u : ℝ => (2 - u ^ θ) ^ (-1 / θ)) (𝓝[>] 0) (𝓝 (2 ^ (-1 / θ))) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Real.zero_rpow hθ.ne'] using this
  unfold HasLowerTailDep
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
  exact (clayton_diag_div hθ hu.1 hu.2.le).symm

theorem clayton_lowerTail_pos (θ : ℝ) : 0 < (2:ℝ) ^ (-1 / θ) :=
  Real.rpow_pos_of_pos two_pos _

theorem clayton_hasDerivAt_diag {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (fun u : ℝ => (2 * u ^ (-θ) - 1) ^ (-1 / θ)) 2 1 := by
  have h1 : HasDerivAt (fun u : ℝ => u ^ (-θ)) (-θ * (1:ℝ) ^ (-θ - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have h2 := (h1.const_mul 2).sub_const 1
  have h3 := h2.rpow_const (p := -1 / θ) (Or.inl (by norm_num))
  convert h3 using 1
  have hθ' : θ ≠ 0 := hθ.ne'
  rw [Real.one_rpow, Real.one_rpow, show (2:ℝ) * 1 - 1 = 1 by norm_num, Real.one_rpow]
  field_simp

/-- Clayton has no upper tail dependence: `λ_U = 0`. -/
theorem hasUpperTailDep_clayton {θ : ℝ} (hθ : 0 < θ) : HasUpperTailDep (claytonCopula θ) 0 := by
  have hd := clayton_hasDerivAt_diag hθ
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hs := hd.mono_left (nhdsWithin_mono (1:ℝ) (s := Iio 1) (t := {1}ᶜ)
    (fun x hx => (mem_Iio.1 hx).ne))
  have hlim := (tendsto_const_nhds (x := (2:ℝ))).sub hs
  rw [sub_self] at hlim
  unfold HasUpperTailDep
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with u hu
  have hu0 : 0 < u := hu.1
  have h1 : u - 1 ≠ 0 := sub_ne_zero.2 (ne_of_lt hu.2)
  have h2 : 1 - u ≠ 0 := sub_ne_zero.2 (ne_of_gt hu.2)
  rw [slope_def_field, claytonCopula_of_pos hu0 hu0]
  simp only [Real.one_rpow, mul_one, show (2:ℝ) - 1 = 1 by norm_num]
  rw [show u ^ (-θ) + u ^ (-θ) - 1 = 2 * u ^ (-θ) - 1 by ring]
  field_simp
  ring

theorem hasUpperTailDep_survival_clayton {θ : ℝ} (hθ : 0 < θ) :
    HasUpperTailDep (survivalCopula (claytonCopula θ)) (2 ^ (-1 / θ)) :=
  (hasLowerTailDep_clayton hθ).survival

theorem hasLowerTailDep_survival_clayton {θ : ℝ} (hθ : 0 < θ) :
    HasLowerTailDep (survivalCopula (claytonCopula θ)) 0 :=
  (hasUpperTailDep_clayton hθ).survival

theorem not_hasLowerTailDep_clayton_zero {θ : ℝ} (hθ : 0 < θ) :
    ¬ HasLowerTailDep (claytonCopula θ) 0 := fun h =>
  (clayton_lowerTail_pos θ).ne' ((hasLowerTailDep_clayton hθ).unique h)

/-! ## Concrete verified examples -/

theorem ex_frechet_half_third :
    copulaW (1 / 2) (1 / 3) = 0 ∧ copulaPi (1 / 2) (1 / 3) = 1 / 6 ∧
      copulaM (1 / 2) (1 / 3) = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [copulaW, copulaPi, copulaM, max_def, min_def]

theorem ex_frechet_chain :
    copulaW (1 / 2) (1 / 3) ≤ copulaPi (1 / 2) (1 / 3) ∧
      copulaPi (1 / 2) (1 / 3) ≤ copulaM (1 / 2) (1 / 3) := by
  obtain ⟨h1, h2, h3⟩ := ex_frechet_half_third
  rw [h1, h2, h3]; norm_num

theorem ex_fgm_one_rho : spearmanRho (fgmCopula 1) = 1 / 3 := by
  rw [spearmanRho_fgm]

theorem ex_fgm_one_tau : fgmTau 1 = 2 / 9 := by
  unfold fgmTau; norm_num

theorem ex_fgm_one_half : fgmCopula 1 (1 / 2) (1 / 2) = 5 / 16 := by
  norm_num [fgmCopula]

theorem ex_fgm_one_isCopula : IsCopula (fgmCopula 1) := isCopula_fgm ⟨by norm_num, le_rfl⟩

theorem ex_clayton_one_half : claytonCopula 1 (1 / 2) (1 / 2) = 1 / 3 := by
  rw [claytonCopula_one (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem ex_clayton_one_lowerTail : HasLowerTailDep (claytonCopula 1) (1 / 2) := by
  have := hasLowerTailDep_clayton (θ := 1) one_pos
  rwa [show (2:ℝ) ^ (-1 / 1 : ℝ) = 1 / 2 by rw [div_one, Real.rpow_neg_one]; norm_num] at this

theorem ex_clayton_one_upperTail : HasUpperTailDep (claytonCopula 1) 0 :=
  hasUpperTailDep_clayton one_pos

theorem ex_mix_isCopula : IsCopula (mixCopula (1 / 2) copulaM copulaPi) :=
  isCopula_copulaM.mix isCopula_copulaPi half_mem_I

theorem ex_mix_isPQD : IsPQD (mixCopula (1 / 2) copulaM copulaPi) :=
  IsPQD.mix half_mem_I isPQD_copulaM isPQD_copulaPi

theorem ex_mix_rho : spearmanRho (mixCopula (1 / 2) copulaM copulaPi) = 1 / 2 := by
  rw [spearmanRho_mix isCopula_copulaM isCopula_copulaPi, spearmanRho_copulaM, spearmanRho_copulaPi]
  norm_num

end

end StatKit.CopulasAndDependence
