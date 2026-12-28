import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNames
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootCanonicalCopyRepresentative.CoverEarlyRootCanonicalRepresentativeRows

theorem Conjectures.YesMetaSetTheory.JensenSteelEarlyRootCanonicalCopyRepresentative :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω κ κ' K K' K₀ K₁ X R Y S N T N' T' c d b b' π σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α γ L P c₀ R₀ ρ u₀ u₁
      m D v f a i a' i' v' g h x y : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R) (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K' Y S)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (root : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y π)
    (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X π κ κ')
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₀ N T) (owner' : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₁ N' T')
    (mn : YesMetaZFC.SetTheory.Internal.Smem_d I b N T) (mn' : YesMetaZFC.SetTheory.Internal.Smem_d I b' N' T') (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω b b' N N' σ)
    (κfixed : Row κ κ σ) (low : ∀ x, M.mem x κ → Row x x σ)
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ X N) (agree' : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ Y N')
    (length : Row ℓ ℓ' σ) (fF : Row F F' σ)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ X F) (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ' Y F')
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p₀ T₀ S₀ q C W)
    (system' : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀')
    (limit' : YesMetaZFC.SetTheory.Internal.Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (oa : M.IsOrdinal α) (hx : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α X)
    (og : M.IsOrdinal γ) (order : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A γ X L)
    (sx : YesMetaZFC.SetTheory.Internal.Spred_d I c₀ X A R₀) (projectum : YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d Kp ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : Row u₀ u₁ π)
    (hm : M.mem m ω) (hv : YesMetaZFC.SetTheory.InnerModel.Fn0_d m ℓ v) (ds : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ m D)
    (aX : M.mem a X) (iX : M.mem i X)
    (ff : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_skolem_graph_d Kp D A X L u₀ a i f)
    (rep : YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q v f x)
    (vv : Row v v' σ) (aa : Row a a' π) (ii : Row i i' π)
    (gg : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_skolem_graph_d Kp D B Y P u₁ a' i' g)
    (fg : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_root_rep_d π D Y f g)
    (hh : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_skolem_graph_d Kp D B Y P u₁ a' i' h)
    (fh : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_root_rep_d π D Y f h)
    (repH : YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q' v' h y),
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_skolem_match_d Kp ω κ ℓ X Y A B L P u₀ u₁ q q' π σ x y := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_early_skolem_match_of_canonical_rows_l
