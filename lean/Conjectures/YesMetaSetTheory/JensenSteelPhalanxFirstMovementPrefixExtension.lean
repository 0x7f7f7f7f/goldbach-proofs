import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstMovementPrefixExtension.CoverComparisonCriticalExtension

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstMovementPrefixExtension :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let Restricts := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_restriction_d (M := M)
  let Pred := YesMetaZFC.SetTheory.LargeCardinal.It_pred_d (M := M)
  let Extends := YesMetaZFC.SetTheory.LargeCardinal.It_extension_d (M := M)
  ∀ {a β T Q G E A K N L D s i k U Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀ : M.Domain},
    Restricts s T Q G E A K N L D U Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀ →
    Tables a β T Q G E A K N L D →
    M.mem s β → M.mem a s → M.SuccessorOf s i → Pred T k s →
    ∃ v V Q₁ G₁ E₁ A₁ K₁ N₁ L₁ D₁,
      Tables a v V Q₁ G₁ E₁ A₁ K₁ N₁ L₁ D₁ ∧
      Restricts v T Q G E A K N L D V Q₁ G₁ E₁ A₁ K₁ N₁ L₁ D₁ ∧
      Pred V k s ∧ Extends s i k U Q₀ G₀ E₀ v V Q₁ G₁ E₁ := by
  intro M Z
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_restriction_d.extend_through_successor_l M Z
