import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift.CoverEarlyRootAtoms
import Conjectures.YesMetaSetTheory.StackingRegularCoveringSelectedCollapse.RegularCoveringCollapseQueries
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemAtoms.CoverEarlyRootSkolem
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemAtoms.CoverEarlyRootSkolemTruth
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemAtoms.CoverEarlyRootSkolemAtoms

theorem Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemAtoms :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let value := YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d k
  let graph := fun (D A X L u a i f : M.Domain) =>
    YesMetaZFC.SetTheory.InnerModel.Fn0_d D X f ∧
      ∀ s x, entry s x f ↔ M.mem s D ∧ M.mem x X ∧ value A X L u a i s x
  ∀ {ω κ κ' K K' K₀ K₁ X R Y S N T N' T' c d b b' π σ n D
      L' F F' t t' U V A B α β γ δ L P c₀ d₀ R₀ S₀ ρ
      u₀ u₁ a a' i i' q q' j j' : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R)
    (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K' Y S)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (root : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y π)
    (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X π κ κ')
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₀ N T)
    (owner' : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K₁ N' T')
    (mn : YesMetaZFC.SetTheory.Internal.Smem_d I b N T)
    (mn' : YesMetaZFC.SetTheory.Internal.Smem_d I b' N' T')
    (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω b b' N N' σ)
    (κfixed : entry κ κ σ) (low : ∀ x, M.mem x κ → entry x x σ)
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ X N)
    (agree' : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ Y N')
    (hn : M.mem n ω) (space : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D)
    (fF : entry F F' σ) (tσ : entry t t' σ)
    (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L' N' F')
    (tU : entry t U F) (tV : entry t' V F')
    (ultra : YesMetaZFC.SetTheory.FilterZF.Sf_ultra_d X D U)
    (ultra' : YesMetaZFC.SetTheory.FilterZF.Sf_ultra_d Y D V)
    (oa : M.IsOrdinal α) (hx : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α X)
    (ob : M.IsOrdinal β) (hy : YesMetaZFC.SetTheory.InnerModel.Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d B δ Y P)
    (sx : YesMetaZFC.SetTheory.Internal.Spred_d I c₀ X A R₀)
    (sy : YesMetaZFC.SetTheory.Internal.Spred_d I d₀ Y B S₀)
    (skolem : YesMetaZFC.SetTheory.InnerModel.Spred_s1map_d I c₀ R₀ d₀ S₀ π sx.1 sy.1)
    (projectum : YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d k ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : entry u₀ u₁ π) (aa : entry a a' π) (ii : entry i i' π)
    (qq : entry q q' π) (jj : entry j j' π)
    (ftotal : ∀ s, M.mem s D → ∃ x, M.mem x X ∧ value A X L u₀ a i s x)
    (gtotal : ∀ s, M.mem s D → ∃ y, M.mem y X ∧ value A X L u₀ q j s y),
    ∃ f g f' g', graph D A X L u₀ a i f ∧ graph D A X L u₀ q j g ∧
      graph D B Y P u₁ a' i' f' ∧ graph D B Y P u₁ q' j' g' ∧
      (YesMetaZFC.SetTheory.Internal.Rp_eq_d X U f g ↔ YesMetaZFC.SetTheory.Internal.Rp_eq_d Y V f' g') ∧
      (YesMetaZFC.SetTheory.Internal.Rp_rel_d I X U R f g ↔ YesMetaZFC.SetTheory.Internal.Rp_rel_d I Y V S f' g') := by
  intro M Z
  dsimp only
  intro ω κ κ' K K' K₀ K₁ X R Y S N T N' T' c d b b' π σ n D
    L' F F' t t' U V A B α β γ δ L P c₀ d₀ R₀ S₀ ρ u₀ u₁ a a' i i' q q' j j'
  intro source target mx my root crit owner owner' mn mn' map κfixed low agree agree' hn space
    fF tσ family' tU tV ultra ultra' oa hx ob hy og hl od hp sx sy skolem projectum lt uu aa ii qq jj ftotal gtotal
  obtain ⟨f, g, f', g', hf, hg, hf', hg', eq, mem⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_early_root_skolem_atoms_l Z
      source target mx my root crit owner owner' mn mn' map κfixed low agree agree' hn space
      fF tσ family' tU tV ultra ultra' oa hx ob hy og hl od hp sx sy skolem projectum lt uu aa ii qq jj ftotal gtotal
  exact ⟨f, g, f', g', ⟨hf.function, hf.value⟩, ⟨hg.function, hg.value⟩,
    ⟨hf'.function, hf'.value⟩, ⟨hg'.function, hg'.value⟩, eq, mem⟩
