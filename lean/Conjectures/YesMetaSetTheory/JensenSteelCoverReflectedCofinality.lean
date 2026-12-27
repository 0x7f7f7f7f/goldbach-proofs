import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure
import Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedCofinality.CoverReflectedCofinality

theorem Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedCofinality :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω N V A B π H ν κ κ' η η' : M.Domain}
      (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
      (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N A V B π) (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I N π κ κ')
      (hull : M.IsRangeOf I H π)
      (contains : ∀ a, (a = ν ∨ M.mem a ν) → M.mem a H) (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν H)
      (image : entry η η' π) (cf : M.IsCofinality I ν η),
      M.IsCofinality I ν η' ∧
        (∀ y, M.mem y η' → ∃ x z, M.mem x η ∧ entry x z π ∧ M.mem y z) ∧
        ∃ s t, M.IsCofinalOrdinalSequence I s ν η ∧ M.IsCofinalOrdinalSequence I t ν η' ∧
          entry s t π ∧
          ∀ i y, entry i y t ↔ ∃ x, entry i x s ∧ entry x y π := by
  intro M Z
  dsimp only
  intro ω N V A B π H ν κ κ' η η'
  intro hw tn tv emb crit hull contains closed image cf
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_reflected_ambient_cofinality_l Z
    hw tn tv emb crit hull contains closed image cf
