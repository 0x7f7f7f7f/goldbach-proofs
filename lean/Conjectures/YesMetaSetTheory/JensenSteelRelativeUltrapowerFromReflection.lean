import Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerCardinalBound.RelativeUltrapowerCofinality
import Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerFromReflection.CollapsingIterationCofinality
import Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerFromReflection.RelativeReflectionHullClosure
import Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerFromReflection.RelativeUltrapowerFromReflection

theorem Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerFromReflection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ μ' K X R N V A B π H κ κ' L slots F ν γ Γ c d Y S j σ Ω
      W Rw cw i γw : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R)
    (sourceCode : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (wTrans : M.TransitiveSet W) (wCode : YesMetaZFC.SetTheory.Internal.Smem_d I cw W Rw)
    (iteration : YesMetaZFC.SetTheory.Internal.Smap_d I ω cw c W X i)
    (wImage : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d γw γ i)
    (wCofinality : M.IsCofinality I ν γw)
    (continuous : ∀ b, M.mem b γ → ∃ a z, M.mem a γw ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a z i ∧ M.mem b z)
    (targetCode : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (actual : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω μ L F c d j)
    (nTrans : M.TransitiveSet N) (vTrans : M.TransitiveSet V)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N A V B π)
    (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I N π κ κ')
    (hull : M.IsRangeOf I H π)
    (hullInputs : M.mem ν σ → YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν H ∧
      ∀ a, (a = ν ∨ M.mem a ν) → M.mem a H)
    (πμ : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V)
    (derived : YesMetaZFC.SetTheory.LargeCardinal.Es_family_d I π μ L slots F)
    (algebra : YesMetaZFC.SetTheory.Internal.Sc_algebra_d N)
    (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N)
    (oσ : M.IsOrdinal σ) (μσ : M.mem μ σ)
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_subset_d ω μ X N)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X F)
    (image : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d γ Γ j)
    (reg : M.IsRegularCardinal I Ω) (γΩ : M.mem γ Ω)
    (smallPools : ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧ M.IsInfiniteCardinal I ω χ ∧
      M.CardinalLessOrEqual I L χ ∧ M.CardinalLessOrEqual I G χ ∧
      ∀ n D f, M.mem n ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d μ n D → M.mem f X →
        YesMetaZFC.SetTheory.InnerModel.Fn0_d D b f → M.mem f G),
    (M.IsCofinality I ν γ ∧ ∀ s, M.IsCofinalOrdinalSequence I s ν γw →
      ∃ t, M.IsCofinalOrdinalSequence I t ν γ ∧
        ∀ ξ y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ y t ↔
          ∃ x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ x s ∧
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y i) ∧
    (M.mem ν σ → YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν N ∧ M.mem ν κ) ∧
    M.mem Γ Ω := by
  intro M Z
  dsimp only
  intro ω μ μ' K X R N V A B π H κ κ' L slots F ν γ Γ c d Y S j σ Ω W Rw cw i γw
  intro source sourceCode wTrans wCode iteration wImage wCofinality continuous targetCode actual
  intro nTrans vTrans emb crit hull hullInputs πμ supports slotV derived algebra rud oσ μσ
  intro agree family image reg γΩ smallPools
  have liftSequence (s : M.Domain) (seq : M.IsCofinalOrdinalSequence
      (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) s ν γw) :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_collapsing_iteration_ambient_cofinality_l Z
      source.omega wTrans source.transitive wCode sourceCode iteration wImage wCofinality seq continuous
  obtain ⟨s, seq⟩ := wCofinality.hasCofinalSequence
  refine ⟨⟨(liftSequence s seq).1, fun s seq => (liftSequence s seq).2⟩, ?_, ?_⟩
  · intro low
    obtain ⟨closed, contains⟩ := hullInputs low
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_relative_reflected_hull_closure_l Z
      source.omega nTrans vTrans emb crit hull wCofinality.isCardinal.1 contains closed
  · exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_relative_hull_ultrapower_cardinal_bound_l Z
      source sourceCode wTrans wCode iteration wImage wCofinality continuous targetCode actual
      nTrans vTrans emb crit hull hullInputs πμ supports slotV derived algebra rud oσ μσ
      agree family image reg γΩ smallPools
