import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit
import Conjectures.YesMetaSetTheory.JensenSteelLeftComparisonSuccessor.CoverComparisonTerminalPrefixAgreement

theorem Conjectures.YesMetaSetTheory.JensenSteelLeftComparisonSuccessor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  ∀ {ω a β T Q G E A K N L D c s i T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀ : M.Domain}
    (comparison : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (before : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_restriction_d s T Q G E A K N L D T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀)
    (left : YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω c s T₀ Q₀ G₀ E₀)
    (maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a T Q G D)
    (step : YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω T Q G E i s)
    (sources : ∀ node code, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d node code Q → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω code)
    (hs : M.mem s β) (ha : M.mem a s) (succ : M.SuccessorOf s i),
    ∃ v T₁ Q₁ G₁ E₁ v' T₂ Q₂ G₂ E₂ A₂ K₂ N₂ L₂ D₂ k b j p,
      YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω c v T₁ Q₁ G₁ E₁ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_extension_d s i k T₀ Q₀ G₀ E₀ v T₁ Q₁ G₁ E₁ ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a v' T₂ Q₂ G₂ E₂ A₂ K₂ N₂ L₂ D₂ ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_restriction_d v' T Q G E A K N L D T₂ Q₂ G₂ E₂ A₂ K₂ N₂ L₂ D₂ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_extension_d s i k T₀ Q₀ G₀ E₀ v' T₂ Q₂ G₂ E₂ ∧
      v = v' ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s b Q₁ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s b Q₂ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d G₁ k s j ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G₂ k s j ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E₁ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E₂ ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω T₂ Q₂ G₂ E₂ i s := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_comparison_left_tree_extension_l
