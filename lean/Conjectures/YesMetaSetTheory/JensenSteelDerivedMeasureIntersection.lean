import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure
import Conjectures.YesMetaSetTheory.JensenSteelDerivedMeasureIntersection.DerivedIntersection

theorem Conjectures.YesMetaSetTheory.JensenSteelDerivedMeasureIntersection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω N V A B π D D' a U ν F : M.Domain}
    (hw : M.IsOmega ω) (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N A V B π)
    (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N)
    (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν N)
    (lengthFixed : entry ν ν π) (indexFixed : ∀ i, M.mem i ν → entry i i π)
    (space : entry D D' π) (seed : M.mem a D')
    (derived : YesMetaZFC.SetTheory.LargeCardinal.Ed_filter_d I π a D U)
    (family : YesMetaZFC.SetTheory.InnerModel.Fn0_d ν U F),
    ∃ C C', M.mem C N ∧ entry C C' π ∧ M.mem a C' ∧ M.mem C U ∧
      ∀ x, M.mem x C ↔ M.mem x D ∧ ∀ i T, entry i T F → M.mem x T := by
  intro M Z
  dsimp only
  intro ω N V A B π D D' a U ν F hw Ntrans Vtrans emb rud closed lengthFixed indexFixed space seed derived family
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_derived_intersection_l Z hw Ntrans Vtrans emb rud closed
    lengthFixed indexFixed space seed derived family
