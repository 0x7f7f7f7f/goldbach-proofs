import YesMetaZFC.SetTheory.FinitaryHullSyntax
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.SetTheory.FunctionImage
import Conjectures.YesMetaSetTheory.JensenSteelGeneratedFinitaryHullImage.LocalCoreGeneratedRowCommutation

theorem Conjectures.YesMetaSetTheory.JensenSteelGeneratedFinitaryHullImage :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let Rows := fun ω X Y T K K' e A B : M.Domain =>
      ∀ {n t s s' p x y}, M.mem n ω → M.mem t T →
    M.IsSetFunctionFromTo I s n A → M.IsSetFunctionFromTo I s' n B →
    (∀ j a b, M.PairMember I j a s → M.PairMember I a b e → M.PairMember I j b s') →
    I.Codes p t s → M.PairMember I p x K → M.PairMember I x y e →
    ∃ q, I.Codes q t s' ∧ M.PairMember I q y K'
  ∀ {ω X Y e T D F K D' K' A B H : M.Domain}
    (arrow : M.IsSetInjectionFromTo I e X Y)
    (sourceGraph : M.IsSetFunctionFromTo I K D X)
    (targetGraph : M.IsSetFunctionFromTo I K' D' Y)
    (tuples : YesMetaZFC.SetTheory.Fseq_space_d I ω X F) (tableDomain : M.IsCartesianProduct I D T F)
    (rows : Rows ω X Y T K K' e H Y)
    (seedImage : YesMetaZFC.SetTheory.Ev_image_d I e A B) (hull : YesMetaZFC.SetTheory.Fc_hull_d I ω X T K A H),
    ∃ J, YesMetaZFC.SetTheory.Ev_image_d I e H J ∧ YesMetaZFC.SetTheory.Fc_hull_d I ω Y T K' B J := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_finitary_hull_iteration_image_on_l
