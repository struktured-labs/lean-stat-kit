/- NEGATIVE PROBE (must FAIL to compile): wrong Dirichlet-multinomial posteriors are rejected.
   True: Dir(1,1,1) with data 0,2,2,1,2 gives Dir(2,2,4), means (1/4,1/4,1/2), sequence
   probability 1/420 (see `ex_uniform3`, `ex_evidence`, `ex_uniform3_measure`).
   Each claim below swaps in a wrong parameter, mean, evidence or measure and must not check. -/
import StatKit.DirichletMultinomial
open MeasureTheory StatKit.DirichletMultinomial

theorem wrong_posterior_params :
    batch (![1, 1, 1] : Fin 3 → ℚ) [0, 2, 2, 1, 2] = ![2, 2, 3] := by
  funext k; fin_cases k <;> simp [batch, counts] <;> norm_num

theorem wrong_posterior_mean :
    mean (batch (![1, 1, 1] : Fin 3 → ℚ) [0, 2, 2, 1, 2]) 2 = 1 / 3 := by
  simp [batch, mean, total, counts, Fin.sum_univ_three]; norm_num

theorem wrong_evidence : evidence (![1, 1, 1] : Fin 3 → ℝ) [0, 2, 2, 1, 2] = 1 / 210 := by
  rw [evidence_eq_polya (by intro k; fin_cases k <;> simp)]
  simp [polya, mean, update, total, Fin.sum_univ_three]; norm_num

theorem wrong_posterior_measure (ν : Measure (Fin 3 → ℝ)) (hν : IsDirichletBase ν) :
    posterior ν ![1, 1, 1] [0, 2, 2, 1, 2] = prior ν ![2, 3, 3] := by
  rw [posterior_eq_prior hν (by intro k; fin_cases k <;> simp)]; congr 1
  funext k; fin_cases k <;> simp [batch, counts] <;> norm_num
