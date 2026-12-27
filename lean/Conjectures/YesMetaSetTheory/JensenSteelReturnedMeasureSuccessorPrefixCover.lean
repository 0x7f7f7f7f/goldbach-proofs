import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureUltrapowerCover
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import Conjectures.YesMetaSetTheory.JensenSteelReturnedMeasureSuccessorPrefixCover.PhalanxMeasureSuccessorPrefix

theorem Conjectures.YesMetaSetTheory.JensenSteelReturnedMeasureSuccessorPrefixCover :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let node := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω κ ν A α β K N R J X S L Y T U c G p C Q F : M.Domain}
    (owner : node ω κ K N R) (source : node ω κ J X S) (target : node ω κ L Y T)
    (oα : M.IsOrdinal α) (full : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α N)
    (acc : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp A α)
    (hβ : M.mem β α) (short : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A β X)
    (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d ν X)
    (next : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z N κ ν)
    (lim : M.IsLimitOrdinal κ)
    (measure : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_normal_measure_d N κ U)
    (raw : YesMetaZFC.SetTheory.InnerModel.Dj_raw_d κ X U S c G p C Q)
    (collapse : YesMetaZFC.SetTheory.Wc_iso_d C Q Y F),
    (let ne : Nonempty {x // M.mem x N} := ⟨⟨κ, owner.cardinal_mem⟩⟩
     ∃ (νN : M.mem ν N) (XN : M.mem X N),
       YesMetaZFC.SetTheory.H_d
         (YesMetaZFC.SetTheory.Internal.rt_pair_l owner.transitive ne Z.1 (owner.algebra_l Kp).pair)
         ⟨ν, νN⟩ ⟨X, XN⟩) ∧
    M.MemberSubset X Y ∧ ∀ B, M.mem B N → M.MemberSubset B κ →
      ∃ f q, M.mem f X ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d κ X f ∧
        entry f q p ∧ entry q B F := by
  intro M Z
  dsimp only
  intro ω κ ν A α β K N R J X S L Y T U c G p C Q F
  intro owner source target oα full acc hβ short height next lim measure raw collapse
  exact ⟨YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_successor_prefix_is_hereditary_l
      Z owner source oα full acc hβ short height next,
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_returned_measure_prefix_cover_l
      Z owner source target oα full acc hβ short height next lim measure raw collapse⟩
