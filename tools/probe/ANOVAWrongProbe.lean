/- NEGATIVE PROBE (must FAIL to compile): wrong ANOVA claims.
   True: on the two-group example `F = 144 / 25` and `η² = 48 / 73 ≤ 1`; the table
   `![![1, 3], ![5, 7]]` is additive (`SSInter = 0`); the table `![![1, 3], ![3, 1]]` has
   `SSInter = 4` and is not additive. Each claim below is intentionally false. -/
import StatKit.ANOVA
open StatKit.ANOVA

/-- `F = 5` (false: it is `144 / 25`). -/
theorem wrong_fStat : fStat exX = 5 := by
  rw [ex_fStat]; norm_num

/-- Positive interaction on the additive table (false: it is `0`). -/
theorem wrong_inter_pos : 0 < ssInter exAdd := by
  rw [exAdd_ssInter]; norm_num

/-- Zero interaction on the interaction table (false: it is `4`). -/
theorem wrong_inter_zero : ssInter exInt = 0 := by
  rw [exInt_ssInter]; norm_num

/-- The interaction table is additive (false). -/
theorem wrong_additive :
    ∃ (α : Fin 2 → ℝ) (β : Fin 2 → ℝ), ∀ i j, (![![1, 3], ![3, 1]] : Fin 2 → Fin 2 → ℝ) i j
      = α i + β j := by
  rw [← ssInter_eq_zero_iff _ two_pos two_pos]
  exact exInt_ssInter

/-- `η² > 1` (false: it is `48 / 73`). -/
theorem wrong_etaSq : 1 < etaSq exX := by
  rw [ex_etaSq]; norm_num
