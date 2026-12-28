import YesMetaZFC.SetTheory.FinitaryHullSyntax
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.SetTheory.FunctionImage
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import Conjectures.YesMetaSetTheory.JensenSteelFunctionalSkolemSublabelHullImage.LocalCoreUniqueSkolemRowTransport

theorem Conjectures.YesMetaSetTheory.JensenSteelFunctionalSkolemSublabelHullImage :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω c d X Y e u u' C V V' All T D D' K K' A B H : M.Domain}
    (arrow : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y e)
    (sourceRule : YesMetaZFC.SetTheory.Internal.Ssk_d I ω c X u C V All D K)
    (targetRule : YesMetaZFC.SetTheory.Internal.Ssk_d I ω d Y u' C V' All D' K')
    (labels : M.MemberSubset T All)
    (subH : M.MemberSubset H X) (baseImage : Row u u' e)
    (functional : ∀ {t a i s y z : M.Domain}, M.mem t T → YesMetaZFC.SetTheory.KPair_d M t a i →
      YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω d Y u' a i s y → YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω d Y u' a i s z → y = z)
    (witnessReflect : ∀ {a i n s s' : M.Domain}, M.mem a C → M.mem i ω →
      M.mem n ω → M.IsSetFunctionFromTo I s n X → M.IsSetFunctionFromTo I s' n Y →
      (∀ j p q, Row j p s → Row p q e → Row j q s') →
      (∃ y, M.mem y Y ∧ YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω d Y u' a i s' y) →
      ∃ x, M.mem x X ∧ YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω c X u a i s x)
    (seedImage : YesMetaZFC.SetTheory.Ev_image_d I e A B) (hull : YesMetaZFC.SetTheory.Fc_hull_d I ω X T K A H),
    ∃ J, YesMetaZFC.SetTheory.Ev_image_d I e H J ∧ YesMetaZFC.SetTheory.Fc_hull_d I ω Y T K' B J := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_skolem_finitary_hull_iteration_image_on_unique_l
