import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.Model.SetTheory.Internal.Theory
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import Conjectures.YesMetaSetTheory.JensenSteelInternalSkolemExistenceReflection.LocalCoreSkolemExistenceReflection

theorem Conjectures.YesMetaSetTheory.JensenSteelInternalSkolemExistenceReflection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω c d X R Y S e u u' C : M.Domain}
    (hω : M.IsOmega ω)
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (arrow : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y e)
    (codes : YesMetaZFC.SetTheory.Internal.Scode_d I ω C) (baseImage : Row u u' e),
    ∀ {a i n s s' : M.Domain}, M.mem a C → M.mem i ω →
      M.mem n ω → M.IsSetFunctionFromTo I s n X → M.IsSetFunctionFromTo I s' n Y →
      (∀ j p q, Row j p s → Row p q e → Row j q s') →
      (∃ y, M.mem y Y ∧ YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω d Y u' a i s' y) →
      ∃ x, M.mem x X ∧ YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω c X u a i s x := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_skolem_witness_exists_reflect_l
