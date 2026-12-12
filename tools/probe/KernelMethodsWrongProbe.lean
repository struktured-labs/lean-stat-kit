/- NEGATIVE PROBE (must FAIL to compile): wrong kernel-method claims.
   True: the biased MMD^2 between x = ((0,0),(2,0)) and y = ((4,0),(4,0)) under the linear kernel
   is exactly 9 (and MMD^2 is never negative for a symmetric PSD kernel); the kernel distance of
   (3,4) and (1,0) is 20 (never negative); adding a nonzero orthogonal component strictly
   INCREASES the ridge objective; Cauchy-Schwarz gives 3^2 = 9 <= 25 * 1.
   Each claim below is intentionally false. -/
import StatKit.KernelMethods
open StatKit.KernelMethods

/-- MMD^2 on the concrete samples equals 4 (false: it is 9). -/
theorem wrong_mmd_value : mmdSq linKernel exX exY = 4 := by
  rw [ex_mmd]

/-- MMD^2 on the concrete samples is negative (false: it is 9 >= 0). -/
theorem wrong_mmd_neg : mmdSq linKernel exX exY < 0 := by
  rw [ex_mmd]

/-- Negative linear-kernel distance between (3,4) and (1,0) (false: it is 20). -/
theorem wrong_kdist_neg : kernelDistSq linKernel (![3, 4] : Fin 2 → ℝ) ![1, 0] < 0 := by
  rw [ex_kdist]

/-- Adding a nonzero orthogonal component strictly decreases the ridge objective
(false: it strictly increases it by lam * |w_perp|^2). -/
theorem wrong_krr_decrease {d n : ℕ} (φ : Fin n → Fin d → ℝ) (y : Fin n → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (a : Fin n → ℝ) {wp : Fin d → ℝ} (hp : ∀ i, dot wp (φ i) = 0)
    (hw : wp ≠ 0) :
    krrObj φ y lam ((∑ i, a i • φ i) + wp) < krrObj φ y lam (∑ i, a i • φ i) :=
  krrObj_span_lt φ y hlam a hp hw

/-- Cauchy-Schwarz violated on (3,4), (1,0) (false: 9 <= 25). -/
theorem wrong_cauchy_schwarz : (3 : ℝ) ^ 2 > 25 * 1 := by
  norm_num
