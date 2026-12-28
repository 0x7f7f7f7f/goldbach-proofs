import Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedRootStability.PhalanxCoverAppendStability
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import Conjectures.YesMetaSetTheory.JensenSteelRootAndSuccessorExchangeMeasurability.PhalanxStabilityAppendedExchangeRows

theorem Conjectures.YesMetaSetTheory.JensenSteelRootAndSuccessorExchangeMeasurability :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω a s t T Q G E L D L' Ebar Wbar κ W R c ν
      N V A B π H critPoint critImage κ' : M.Domain}
    (maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a T Q G D)
    (appended : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_appended_exchanges_d Z t s Q E L L' Ebar Wbar κ)
    (cRow : Row a c Q) (tw : M.TransitiveSet W) (cw : YesMetaZFC.SetTheory.Internal.Smem_d I c W R)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N A V B π) (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I N π critPoint critImage)
    (hull : M.IsRangeOf I H π)
    (contains : ∀ x, (x = ν ∨ M.mem x ν) → M.mem x H)
    (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν H)
    (tbar : M.TransitiveSet Wbar) (abar : YesMetaZFC.SetTheory.Internal.Sc_algebra_d Wbar) (aw : YesMetaZFC.SetTheory.Internal.Sc_algebra_d W)
    (weaselImage : Row Wbar W π) (cutImage : Row κ κ' π)
    (stable : ∀ μ (μW : M.mem μ W), M.mem μ κ' → M.IsCofinality I ν μ →
      ¬ YesMetaZFC.SetTheory.LargeCardinal.Measurable_d (YesMetaZFC.SetTheory.Internal.rt_pair_l tw ⟨⟨μ, μW⟩⟩ Z.1 aw.pair) ⟨μ, μW⟩),
    ∀ i cut η, Row i cut L' →
      ((i = a ∧ M.IsCofinality I ν η ∧
        ∃ δ, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z W η δ ∧ (δ = cut ∨ M.mem δ cut)) ∨
      (∃ d P S j γ Γ η₀ δ κleg K FamLen F,
        Row i d Q ∧ M.TransitiveSet P ∧ YesMetaZFC.SetTheory.Internal.Smem_d I d P S ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_map_d G a i j ∧
        YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K W R ∧ YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ FamLen W F ∧
        YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ FamLen W F ∧ YesMetaZFC.SetTheory.LargeCardinal.Ea_atoms_d ω κ FamLen F ∧
        YesMetaZFC.SetTheory.LargeCardinal.En_source_d ω κ FamLen W F ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_positive_d ω κ W F ∧
        M.IsOrdinal FamLen ∧ M.mem κ FamLen ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ FamLen F c d j ∧ Row κ κleg j ∧
        Row γ Γ j ∧ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d W η₀ γ ∧
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d P η Γ ∧
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z P η δ ∧
        (δ = cut ∨ M.mem δ cut) ∧ M.IsCofinality I ν η₀)) →
      ∃ ηWbar : M.mem η Wbar,
        ¬ YesMetaZFC.SetTheory.LargeCardinal.Measurable_d (YesMetaZFC.SetTheory.Internal.rt_pair_l tbar ⟨⟨η, ηWbar⟩⟩ Z.1 abar.pair) ⟨η, ηWbar⟩ := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_all_appended_measurable_excluded_ultra_l
