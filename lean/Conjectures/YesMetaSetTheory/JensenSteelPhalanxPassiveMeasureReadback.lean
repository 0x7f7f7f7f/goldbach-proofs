import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxPassiveMeasureReadback.PhalanxMeasurePassiveReadback

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxPassiveMeasureReadback :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let familyOn := YesMetaZFC.SetTheory.LargeCardinal.Em_source_d (M := M)
  ∀ {ω κ ℓ P τ C E ν F Y X A row : M.Domain} (hw : M.IsOmega ω)
    (oτ : M.IsOrdinal τ) (lev : YesMetaZFC.SetTheory.InnerModel.Ja_value_d P τ C)
    (eC : M.mem E C) (trace : ∀ p, M.mem p C → (M.mem p P ↔ M.mem p A))
    (κC : M.mem κ C) (rel : M.IsSetRelation I F) (family : familyOn ω κ ℓ Y F)
    (native : ∀ a T, (∃ r, entry ν r E ∧ YesMetaZFC.SetTheory.KPair_d M r a T) ↔
      ∃ U, entry a U F ∧ M.mem T U)
    (rowP : M.mem row P) (tag : YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row ν κ F)
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ X Y),
    M.mem F C ∧ M.mem row C ∧ M.mem row A ∧ familyOn ω κ ℓ X F := by
  intro M Z
  dsimp only
  intro ω κ ℓ P τ C E ν F Y X A row hw oτ lev eC trace κC rel family native rowP tag agree
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_measure_passive_total_l Z
    hw oτ lev eC trace κC rel family native rowP tag agree
