/- NEGATIVE PROBE (must FAIL to compile): wrong Student-t marginals / predictives are rejected.
   True (`ex_std_student_t`): NG(0,1,1,1) + data 1,2,3 gives `μ | d ~ t₅(3/2, 7/20)` and
   `x_new | d ~ t₅(3/2, 7/4)`.  Each claim below changes the degrees of freedom, the scale or the
   location and must not check. -/
import StatKit.NormalInvGamma
open MeasureTheory StatKit.NormalInvGamma

theorem wrong_df :
    (posterior ⟨0, 1, 1, 1⟩ [1, 2, 3]).map Prod.fst = studentT 6 (3 / 2) (7 / 20) := by
  have hp : Valid (⟨0, 1, 1, 1⟩ : Params ℝ) := ⟨one_pos, one_pos, one_pos⟩
  have hb : batch (⟨0, 1, 1, 1⟩ : Params ℝ) [1, 2, 3] = ⟨3 / 2, 4, 5 / 2, 7 / 2⟩ := by
    norm_num [batch, sumSq]
  rw [posterior_map_fst hp, hb]; norm_num

theorem wrong_predictive_scale :
    predictive ⟨0, 1, 1, 1⟩ [1, 2, 3] = studentT 5 (3 / 2) (7 / 20) := by
  have hp : Valid (⟨0, 1, 1, 1⟩ : Params ℝ) := ⟨one_pos, one_pos, one_pos⟩
  have hb : batch (⟨0, 1, 1, 1⟩ : Params ℝ) [1, 2, 3] = ⟨3 / 2, 4, 5 / 2, 7 / 2⟩ := by
    norm_num [batch, sumSq]
  rw [predictive_eq_studentT hp, hb]; norm_num

theorem wrong_location :
    (posterior ⟨0, 1, 1, 1⟩ [1, 2, 3]).map Prod.fst = studentT 5 2 (7 / 20) := by
  have hp : Valid (⟨0, 1, 1, 1⟩ : Params ℝ) := ⟨one_pos, one_pos, one_pos⟩
  have hb : batch (⟨0, 1, 1, 1⟩ : Params ℝ) [1, 2, 3] = ⟨3 / 2, 4, 5 / 2, 7 / 2⟩ := by
    norm_num [batch, sumSq]
  rw [posterior_map_fst hp, hb]; norm_num
