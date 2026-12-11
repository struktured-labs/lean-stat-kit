/- NEGATIVE PROBE (must FAIL to compile): wrong information-theory claims.
   True: Pinsker holds with constant 2 and FAILS with 4 (KL(Bern 1/2 ‖ Bern 3/4) = ½ log(4/3)
   ≈ 0.144 < 4 · (1/4)² = 0.25); TV never increases under a Markov kernel; KL ≥ 0; TV ≤ 1;
   KL tensorizes linearly in n. Each claim below is intentionally false. -/
import StatKit.InformationTheory
open StatKit.InformationTheory

/-- Wrong Pinsker constant 4 on `Bern(1/2)` vs `Bern(3/4)` (`0.25 ≤ 0.144` is false). -/
theorem wrong_pinsker_four :
    4 * tvDist (bern (1 / 2)) (bern (3 / 4)) ^ 2 ≤ klDiv (bern (1 / 2)) (bern (3 / 4)) := by
  have h := pinsker (bern_isPMF (p := 1 / 2) (by norm_num) (by norm_num))
    (bern_isPMF (p := 3 / 4) (by norm_num) (by norm_num)) (bern_absCont (by norm_num) (by norm_num))
  rw [tvDist_bern] at h ⊢
  norm_num at h ⊢
  linarith

/-- Reversed DPI: a Markov kernel strictly increases TV (false: the identity kernel). -/
theorem wrong_dpi_reversed {α β : Type*} [Fintype α] [Fintype β] {K : α → β → ℝ}
    (hK : IsMarkovKernel K) (p q : α → ℝ) :
    tvDist p q < tvDist (pushforward K p) (pushforward K q) := by
  have := tvDist_dpi hK p q
  linarith [tvDist_nonneg p q]

/-- Negative KL divergence (false: Gibbs). -/
theorem wrong_kl_negative {α : Type*} [Fintype α] {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (hpq : AbsCont p q) : klDiv p q < 0 := by
  have := klDiv_nonneg hp hq hpq
  linarith [tvDist_nonneg p q, pinsker hp hq hpq]

/-- TV exceeding 1 (false). -/
theorem wrong_tv_gt_one {α : Type*} [Fintype α] {p q : α → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    1 < tvDist p q := by
  have := tvDist_le_one hp hq
  linarith [tvDist_nonneg p q, hellingerSq_le_tv hp hq]

/-- Wrong tensorization `KL(p^⊗n ‖ q^⊗n) = n² KL` at `n = 2`, `Bern(1/2)` vs `Bern(3/4)`. -/
theorem wrong_kl_iid_sq :
    klDiv (iidPMF 2 (bern (1 / 2))) (iidPMF 2 (bern (3 / 4))) =
      (2 : ℝ) ^ 2 * klDiv (bern (1 / 2)) (bern (3 / 4)) := by
  rw [klDiv_iid (bern_isPMF (by norm_num) (by norm_num)) (bern_absCont (by norm_num) (by norm_num))]
  have := pinsker_constant_four_fails
  rw [tvDist_bern] at this
  norm_num at this ⊢
  linarith
