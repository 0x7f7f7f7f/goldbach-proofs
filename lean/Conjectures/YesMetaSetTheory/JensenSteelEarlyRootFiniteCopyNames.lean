import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNames
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel
import YesMetaZFC.Model.SetTheory.Internal.Theory
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootFiniteCopyNames.CoverEarlyRootExistentialNameProducer

theorem Conjectures.YesMetaSetTheory.JensenSteelEarlyRootFiniteCopyNames :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ u₀ u₁ H y : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R) (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K' Y S)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (root : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y π)
    (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X π κ κ')
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₀ N T) (owner' : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₁ N' T')
    (mn : YesMetaZFC.SetTheory.Internal.Smem_d I b N T) (mn' : YesMetaZFC.SetTheory.Internal.Smem_d I b' N' T') (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω b b' N N' σ)
    (length : Row ℓ ℓ' σ)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ X F) (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ' Y F')
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p₀ T₀ S₀ q C W)
    (system' : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀')
    (limit' : YesMetaZFC.SetTheory.Internal.Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (oa : M.IsOrdinal α) (hx : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α X)
    (ob : M.IsOrdinal β) (hy : YesMetaZFC.SetTheory.InnerModel.Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d B δ Y P)
    (sx : YesMetaZFC.SetTheory.Internal.Spred_d I c₀ X A R₀) (sy : YesMetaZFC.SetTheory.Internal.Spred_d I d₀ Y B S₁)
    (skolem : YesMetaZFC.SetTheory.InnerModel.Spred_s1map_d I c₀ R₀ d₀ S₁ π sx.1 sy.1)
    (uu : Row u₀ u₁ π)
    (value : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_skolem_value_d Kp ω κ ℓ X A L u₀ q H)
    (copies : ∀ n D v f a i a' i' v' g,
    M.mem n ω → YesMetaZFC.SetTheory.InnerModel.Fn0_d n ℓ v → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D →
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_skolem_graph_d Kp D A X L u₀ a i f → YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q v f H →
    Row a a' π → Row i i' π → Row v v' σ →
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_skolem_graph_d Kp D B Y P u₁ a' i' g →
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_root_rep_d π D Y f g → YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q' v' g y),
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_skolem_match_d Kp ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H y := by
  intro M Z Kp I Row ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W' A B α β γ δ L P c₀ d₀ R₀ S₁ u₀ u₁ H y source target mx my root crit owner owner' mn mn' map length family family' system limit system' limit' oa hx ob hy og hl od hp sx sy skolem uu value copies
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_early_skolem_match_of_value_copy_l Z
    source target mx my root crit owner owner' mn mn' map length family family'
    system limit system' limit' oa hx ob hy og hl od hp sx sy skolem uu ⟨value, copies⟩
