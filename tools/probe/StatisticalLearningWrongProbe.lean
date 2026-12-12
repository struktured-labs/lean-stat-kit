/- NEGATIVE PROBE (must FAIL to compile): wrong statistical-learning claims.
   True: the two-point set {(1, 1), (-1, -1)} has empirical Rademacher complexity exactly 1 / 2;
   a singleton has empirical Rademacher complexity 0; the Sauer-Shelah bound for n = 4, d = 2 is
   1 + 4 + 6 = 11; every family on Fin 4 of VC dimension at most 2 has at most 11 members (the
   empty family is one, so "at least 12" is false); and cosh 1 ≤ exp (1 / 2) (Hoeffding/Massart
   constant). Each claim below is intentionally false. -/
import StatKit.StatisticalLearning
open StatKit.StatisticalLearning

/-- Rademacher complexity of the two-point set is zero (false: it is 1 / 2). -/
theorem wrong_exA_rad_zero : empRademacher exA exA_nonempty = 0 := by
  rw [exA_empRademacher]
  norm_num

/-- A singleton has Rademacher complexity one (false: it is 0). -/
theorem wrong_singleton_rad_one :
    empRademacher {(![1, 2] : Fin 2 → ℝ)} (Finset.singleton_nonempty _) = 1 := by
  rw [empRademacher_singleton]
  norm_num

/-- The Sauer-Shelah sum for n = 4, d = 2 is 10 (false: it is 11). -/
theorem wrong_sauer_sum : ∑ k ∈ Finset.range 3, Nat.choose 4 k = 10 := by
  decide

/-- Every VC-dimension-2 family on Fin 4 has at least 12 members (false: at most 11). -/
theorem wrong_sauer_twelve (C : Finset (Finset (Fin 4))) (h : vcDimLe C 2) : 12 ≤ C.card := by
  have := sauer_shelah_example C h
  omega

/-- cosh 1 exceeds exp (1 / 2) (false: Hoeffding's lemma gives cosh 1 ≤ exp (1 / 2)). -/
theorem wrong_cosh_gt : Real.cosh 1 > Real.exp (1 / 2) := by
  have := cosh_one_le_exp_half
  linarith

