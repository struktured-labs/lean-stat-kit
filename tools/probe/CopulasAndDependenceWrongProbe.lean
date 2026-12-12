/- NEGATIVE PROBE (must FAIL to compile): wrong copula and dependence claims.
   True: W(1/2, 1/2) = 0 <= M(1/2, 1/2) = 1/2 (Frechet-Hoeffding order); Spearman's rho of M is 1;
   rho of FGM_1 is 1/3; the Clayton theta = 1 copula at (1/2, 1/2) is (1/4)/(3/4) = 1/3; Clayton
   theta = 1 has lower tail dependence 2^(-1) = 1/2 > 0; FGM Kendall tau at theta = 1 is 2/9;
   W(1/2, 1/3) = max(-1/6, 0) = 0; the mixture (M + Pi)/2 has rho 1/2; FGM has no upper tail
   dependence. Each claim below is intentionally false. -/
import StatKit.CopulasAndDependence
open StatKit.CopulasAndDependence

/-- Reversed Frechet-Hoeffding order (true: W = 0 <= M = 1/2). -/
theorem wrong_M_le_W : copulaM (1 / 2) (1 / 2) ≤ copulaW (1 / 2) (1 / 2) := by
  norm_num [copulaM, copulaW, max_def, min_def]

/-- Comonotone Spearman rho is 1, not 0. -/
theorem wrong_rho_M : spearmanRho copulaM = 0 := by
  rw [spearmanRho_copulaM]
  norm_num

/-- FGM_1 Spearman rho is 1/3, not 1/2. -/
theorem wrong_rho_fgm : spearmanRho (fgmCopula 1) = 1 / 2 := by
  rw [spearmanRho_fgm]
  norm_num

/-- Clayton theta = 1 at (1/2, 1/2) is 1/3, not the independence value 1/4. -/
theorem wrong_clayton_half : claytonCopula 1 (1 / 2) (1 / 2) = 1 / 4 := by
  rw [claytonCopula_one (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Clayton theta = 1 has lower tail dependence 1/2, not 0. -/
theorem wrong_clayton_lower_tail : HasLowerTailDep (claytonCopula 1) 0 := by
  convert ex_clayton_one_lowerTail using 1
  norm_num

/-- FGM_1 Kendall tau is 2/9, not 1/3. -/
theorem wrong_fgm_tau : fgmTau 1 = 1 / 3 := by
  unfold fgmTau
  norm_num

/-- W(1/2, 1/3) = 0, not the independence value 1/6. -/
theorem wrong_W_value : copulaW (1 / 2) (1 / 3) = 1 / 6 := by
  norm_num [copulaW, max_def]

/-- The mixture (M + Pi)/2 has rho 1/2, not 1. -/
theorem wrong_mix_rho : spearmanRho (mixCopula (1 / 2) copulaM copulaPi) = 1 := by
  rw [ex_mix_rho]
  norm_num

/-- FGM has upper tail dependence 0, not 1/2. -/
theorem wrong_fgm_upper_tail : HasUpperTailDep (fgmCopula 1) (1 / 2) := by
  convert hasUpperTailDep_fgm 1 using 1
  norm_num
