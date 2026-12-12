/- NEGATIVE PROBE (must FAIL to compile): wrong spatial-statistics claims.
   True values: the spherical model at u = 1/2 is 11/16; the variogram is conditionally negative
   definite (contrast (1, -1) under C2 (1/2) gives -1); simple kriging with rho = 1/2 has variance
   3/4 < 1 and ordinary kriging 1 > 3/4; two-site OK at r = rho = 1/2 has variance 3/4; on the
   complete graph K4 Moran's I = -1/3 and Geary's C = 1; on the alternating 4-cycle I = -1 and
   C = 3/2; under CSR K(2) = 4 pi, L(2) = 2 and the pair correlation is 1.
   Each claim below is intentionally false. -/
import StatKit.SpatialStatistics
open StatKit.SpatialStatistics

/-- Wrong spherical value (true 11/16). -/
theorem wrong_sph_half : sph (1 / 2) = 3 / 4 := by
  rw [sph_half]
  norm_num

/-- Wrong CND sign: a contrast with positive variogram quadratic form (true value -1). -/
theorem wrong_cnd_sign :
    0 < ∑ i, ∑ j, (![1, -1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) j * vgMat (C2 (1 / 2)) i j := by
  rw [cnd_identity _ _ (by simp [Fin.sum_univ_two]), quad_C2]
  norm_num

/-- Wrong: simple kriging gives no variance reduction (true 3/4 < 1). -/
theorem wrong_sk_no_reduction : krigMSE C1 (fun _ => 1 / 2) 1 (fun _ => 1 / 2) = 1 := by
  rw [sk1_variance]
  norm_num

/-- Wrong ordering: ordinary kriging beats simple kriging (true OK 1 >= SK 3/4). -/
theorem wrong_ok_lt_sk :
    krigMSE C1 (fun _ => 1 / 2) 1 (fun _ => 1) < krigMSE C1 (fun _ => 1 / 2) 1 (fun _ => 1 / 2) := by
  rw [ex_sk1, ex_ok1]
  norm_num

/-- Wrong two-site ordinary kriging variance (true 3/4). -/
theorem wrong_ok2 : krigMSE (C2 (1 / 2)) ![1 / 2, 1 / 2] 1 (ok2w (1 / 2) (1 / 2) (1 / 2)) = 2 / 3 := by
  rw [ex_ok2]
  norm_num

/-- Wrong Moran's I on the complete graph (true -1/(n - 1) = -1/3). -/
theorem wrong_moran_K4 : moranI (completeW (n := 4)) alt4 = 0 := by
  rw [ex_moranI_K4]
  norm_num

/-- Wrong Geary's C on the complete graph (true 1). -/
theorem wrong_geary_K4 : gearyC (completeW (n := 4)) alt4 = 0 := by
  rw [ex_gearyC_K4]
  norm_num

/-- Wrong sign of Moran's I on the alternating 4-cycle (true -1). -/
theorem wrong_moran_cycle4 : moranI cycle4W alt4 = 1 := by
  rw [ex_moranI_cycle4]
  norm_num

/-- Wrong Geary's C on the alternating 4-cycle (true 3/2). -/
theorem wrong_geary_cycle4 : gearyC cycle4W alt4 = 1 / 2 := by
  rw [ex_gearyC_cycle4]
  norm_num

/-- Wrong Ripley K under CSR: linear 2 pi r (true pi r^2 = 4 pi). -/
theorem wrong_kCSR_two : kCSR 2 = 2 * Real.pi := by
  rw [kCSR_two]
  norm_num

/-- Wrong Besag L under CSR (true L(2) = 2). -/
theorem wrong_besagL_two : besagL kCSR 2 = 4 := by
  rw [besagL_CSR_two]
  norm_num
