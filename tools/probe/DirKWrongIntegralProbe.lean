/- NEGATIVE PROBE (must FAIL to compile): the hypothesis-free Dirichlet integral / conjugacy for
   K = 3 rejects wrong answers.  True: `∫_{x>0,x₀+x₁<1} (1-x₀-x₁)² dx = Γ(1)Γ(1)Γ(3)/Γ(5) = 1/12`;
   Dir(1,1,1) + data 0,2,2,1,2 ↦ Dir(2,2,4) with mean of θ₂ = 1/2.  Each claim below changes the
   value and must not check. -/
import StatKit.DirichletMultinomial
open MeasureTheory StatKit.DirichletMultinomial

theorem dirichlet_integral_K3 :
    ∫⁻ x, sliceKernel (![1, 1] : Fin 2 → ℝ) 3 1 x = ENNReal.ofReal (1 / 10) := by
  rw [lintegral_sliceKernel 2 _ _ _ (by intro k; fin_cases k <;> norm_num) (by norm_num) one_pos]
  congr 1
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.Gamma_one, Real.one_rpow]
  rw [show (1 : ℝ) + 1 + 3 = 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  norm_num

theorem posterior_K3 :
    posterior (dirBase 2) ![1, 1, 1] [0, 2, 2, 1, 2] = dirichlet ![2, 3, 3] := by
  rw [posterior_eq_dirichlet (by intro k; fin_cases k <;> simp)]; congr 1
  funext k; fin_cases k <;> simp [batch, counts] <;> norm_num

theorem posterior_mean_K3 :
    ∫ θ, θ 2 ∂(posterior (dirBase 2) ![1, 1, 1] [0, 2, 2, 1, 2]) = 1 / 3 := by
  rw [posterior_mean_dirichlet (by intro k; fin_cases k <;> simp)]
  simp [counts, total, Fin.sum_univ_three]; norm_num

