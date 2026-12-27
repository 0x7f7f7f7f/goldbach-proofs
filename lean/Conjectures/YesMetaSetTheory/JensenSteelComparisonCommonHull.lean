import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationHull
import Conjectures.YesMetaSetTheory.JensenSteelComparisonCommonHull.CoverComparisonHull

theorem Conjectures.YesMetaSetTheory.JensenSteelComparisonCommonHull :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let hull := YesMetaZFC.SetTheory.Fc_hull_d I
  let rows := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I
  let edge := M.PairMember I
  ∀ {ω X Y f g Γ C labels keys eval tuples targetKeys targetEval : M.Domain}
    (hw : M.IsOmega ω) (left : M.IsSetInjectionFromTo I f X Y) (right : M.IsSetInjectionFromTo I g X Y)
    (sourceGraph : M.IsSetFunctionFromTo I eval keys X)
    (targetGraph : M.IsSetFunctionFromTo I targetEval targetKeys Y)
    (tupleSpace : YesMetaZFC.SetTheory.Fseq_space_d I ω X tuples) (tableDomain : M.IsCartesianProduct I keys labels tuples)
    (leftRows : rows ω X Y labels eval targetEval f) (rightRows : rows ω X Y labels eval targetEval g)
    (common : ∀ y, M.mem y Γ → (∃ x, edge x y f) ∧ (∃ x, edge x y g))
    (leftFixed : ∀ x, M.mem x C → edge x x f) (rightFixed : ∀ x, M.mem x C → edge x x g),
    ∃ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ edge x y f) ∧
      hull ω X labels eval A H ∧ M.MemberSubset C H ∧
      ∀ a, M.mem a H → ∃ b q, edge a q f ∧ edge b q g := by
  intro M Z
  dsimp only
  intro ω X Y f g Γ C labels keys eval tuples targetKeys targetEval
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_common_hull_l Z
