import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure
import YesMetaZFC.SetTheory.Card.Cofinality.Basic
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.Model.SetTheory.Source.CollectionBasis
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerHeightRud.CollapsingUltrapowerHeight
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerHeightRud.PowerCollapsingUltrapowerHeight

theorem Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerHeightRud :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω μ μ' K X R N V A B π κ κ' L slots F ν γ Γ c d Y S j Ω : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R)
    (sourceCode : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (targetCode : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (actual : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω μ L F c d j)
    (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N A V B π)
    (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I N π κ κ')
    (πμ : entry μ μ' π) (supports : M.MemberSubset L μ') (slotV : M.MemberSubset slots V)
    (derived : YesMetaZFC.SetTheory.LargeCardinal.Es_family_d I π μ L slots F)
    (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N)
    (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν N) (νκ : M.mem ν κ)
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_subset_d ω μ X N)
    (cf : M.IsCofinality I ν γ) (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X F)
    (image : entry γ Γ j) (reg : M.IsRegularCardinal I Ω) (γΩ : M.mem γ Ω)
    (indices : ∀ a, M.mem a X → M.IsOrdinal a →
      ∃ f, M.mem f X ∧ YesMetaZFC.SetTheory.Internal.Sc_index_d γ a f),
    let heightBound := M.mem Γ Ω ∧ ∃ height, M.IsOrdinal height ∧
      (∀ a, M.mem a height ↔ M.mem a Y ∧ M.IsOrdinal a) ∧ M.MemberSubset height Ω
    (∀ (smallPools : ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧ M.IsInfiniteCardinal I ω χ ∧
      M.CardinalLessOrEqual I L χ ∧ M.CardinalLessOrEqual I G χ ∧
      ∀ n D f, M.mem n ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d μ n D → M.mem f X →
        YesMetaZFC.SetTheory.InnerModel.Fn0_d D b f → M.mem f G), heightBound) ∧
    (∀ {θ P χ : M.Domain} (μ'Ω : M.mem μ' Ω)
      (har : M.IsHartogsNumber I Ω χ) (inf : M.IsInfiniteCardinal I ω θ)
      (pow : M.IsPowerSetOf P θ) (card : M.IsCardinalOf I χ P)
      (small : M.CardinalLessOrEqual I μ θ), heightBound) := by
  intro M Z
  dsimp only
  intro ω μ μ' K X R N V A B π κ κ' L slots F ν γ Γ c d Y S j Ω
  intro source sourceCode targetCode actual Ntrans Vtrans emb crit πμ supports slotV derived
  intro rud closed νκ agree cf family image reg γΩ indices
  refine ⟨?_, ?_⟩
  · intro smallPools
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_collapsing_ultrapower_height_l Z source sourceCode
      targetCode actual Ntrans Vtrans emb crit πμ supports slotV derived rud closed νκ agree cf family
      image reg γΩ indices smallPools
  · intro θ P χ μ'Ω har inf pow card small
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_power_collapsing_ultrapower_height_l Z source sourceCode
      targetCode actual Ntrans Vtrans emb crit πμ supports μ'Ω slotV derived rud closed νκ agree cf family
      image reg γΩ indices har inf pow card small
