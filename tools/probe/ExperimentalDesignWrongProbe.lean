/- NEGATIVE PROBE (must FAIL to compile): wrong design-of-experiments claims.
   True values: the 2 × 2 CRD ((1, 3), (5, 7)) has SST = 20 = 16 + 4 and F = 8; the 2 × 2 RCBD
   ((1, 4), (3, 8)) has SSE = 1 and relative efficiency 6 > 1; in the 2^2 factorial
   sum_x chi_A(x)^2 = 4; the 2^(3-1) fraction I = ABC has 4 runs and aliases A with BC (not AB);
   the 50/50 endpoint design for linear regression has tr M^{-1} = 2 and d(1) = 2; for quadratic
   regression det M(1/2) = 1/8 < 4/27 and tr M^{-1} is 8 at w = 1/2 and 9 at w = 1/3.
   Each claim below is intentionally false. -/
import StatKit.ExperimentalDesign
open StatKit.ExperimentalDesign

/-- Wrong ANOVA decomposition (true 20 = 16 + 4). -/
theorem wrong_crd_decomp : sst exCRD = ssb exCRD + ssw exCRD + 1 := by
  rw [ex_crd_sst, ex_crd_ssb, ex_crd_ssw]
  norm_num

/-- Wrong F ratio (true 8). -/
theorem wrong_crd_F : fRatio exCRD = 4 := by
  rw [ex_crd_F]
  norm_num

/-- Wrong RCBD residual SS (true 1). -/
theorem wrong_rcbd_sse : sse exRCBD = 2 := by
  rw [ex_rcbd_sse]
  norm_num

/-- Wrong relative efficiency (true 6). -/
theorem wrong_relEff : relEff 2 2 (msbl exRCBD) (mse exRCBD) = 3 := by
  rw [ex_rcbd_relEff]
  norm_num

/-- Wrong: blocking loses efficiency here (true RE = 6 > 1). -/
theorem wrong_relEff_lt : relEff 2 2 (msbl exRCBD) (mse exRCBD) < 1 := by
  rw [ex_rcbd_relEff]
  norm_num

/-- Wrong orthogonality: a main effect orthogonal to itself (true 2^2 = 4). -/
theorem wrong_orth : ∑ x : Fin 2 → Bool, chi {0} x * chi {0} x = 0 := by
  rw [sum_chi_mul]
  norm_num

/-- Wrong aliasing: under I = ABC the main effect A is aliased with AB (true: with BC). -/
theorem wrong_alias : ∀ x ∈ halfFrac wordABC, chi {0} x = chi {0, 1} x :=
  (alias_iff wordABC {0} {0, 1} (by decide)).2 (by decide)

/-- Wrong half-fraction size (true 2^(3-1) = 4). -/
theorem wrong_half_card : (halfFrac wordABC).card = 8 := by
  rw [ex_half_card]

/-- Wrong A-criterion for the linear D-optimal design (true 2). -/
theorem wrong_lin_trace : ((infoLin twoPtX (twoPtW (1 / 2)))⁻¹).trace = 1 := by
  rw [ex_lin_trace]
  norm_num

/-- Wrong G-criterion at the support point x = 1 (true 2). -/
theorem wrong_lin_d : dLin twoPtX (twoPtW (1 / 2)) 1 = 1 := by
  rw [ex_lin_d_one]
  norm_num

/-- Wrong D-optimality: the A-optimal weight w = 1/2 attains det 4/27 (true 1/8). -/
theorem wrong_quad_D : (infoQ symX (symW (1 / 2))).det = 4 / 27 := by
  rw [ex_quad_det_half]
  norm_num

/-- Wrong A-criteria tr = 11 at w = 1/2 and 12 at w = 1/3 (true 8 and 9). -/
theorem wrong_quad_A : ((infoQ symX (symW (1 / 2)))⁻¹).trace = 11 ∧
    ((infoQ symX (symW (1 / 3)))⁻¹).trace = 12 := by
  rw [trace_inv_infoQ_half, trace_inv_infoQ_third]
  norm_num
