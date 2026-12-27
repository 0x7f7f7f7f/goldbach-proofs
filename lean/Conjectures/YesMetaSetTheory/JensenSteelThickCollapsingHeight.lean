import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickHullCollapse
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreRootStability.LocalCoreRootStability
import Conjectures.YesMetaSetTheory.JensenSteelThickCollapsingHeight.ThickCollapsingTrace
import Conjectures.YesMetaSetTheory.JensenSteelThickCollapsingHeight.ThickCollapsingHeight

theorem Conjectures.YesMetaSetTheory.JensenSteelThickCollapsingHeight :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l V
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let heightOf := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let thick := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I
  let strongThick := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I
  let hull := YesMetaZFC.SetTheory.Fc_hull_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let inIntersection := fun (ω X T K U x : M.Domain) =>
    M.mem x X ∧ ∀ A, M.mem A U → ∀ H, hull ω X T K A H → M.mem x H
  ∀ {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω)
    (regularΩ : M.IsRegularCardinal I Ω) (regularτ : M.IsRegularCardinal I τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : heightOf Ω X)
    (top : thick X Ω τ allowed X) (baseThick : thick X Ω τ allowed base)
    (src : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ J X R)
    (largest : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_largest_cardinal_d Z X γ)
    (model : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (graph : M.IsSetFunctionFromTo I K D X)
    (skolem : YesMetaZFC.SetTheory.Internal.Ssk_d I ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember I a x K₀ → M.PairMember I a x K),
    ∃ U Q Γ H B F j e R', (∀ A, M.mem A U ↔ thick X Ω τ allowed A) ∧
      (∀ x, M.mem x Q ↔ inIntersection ω X T K U x) ∧
      strongThick Ω τ allowed Γ ∧ M.MemberSubset Γ base ∧
      hull ω X T K Γ H ∧ (∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q)) ∧
      M.TransitiveSet B ∧ YesMetaZFC.SetTheory.Mc_iso_d Q B F ∧
      (∀ x y, M.PairMember I y x j ↔ entry x y F) ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I e B R' ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω e c B X j ∧ heightOf Ω B ∧
      ∀ B' F', M.TransitiveSet B' → YesMetaZFC.SetTheory.Mc_iso_d Q B' F' → (B = B' ∧ F = F') := by
  intro M V
  dsimp only
  intro ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ
  intro hω regularΩ regularτ ωΩ τΩ height top baseThick src largest model graph skolem labels rows
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_collapsing_height_l V
    hω regularΩ regularτ ωΩ τΩ height top baseThick src largest model graph skolem labels rows
