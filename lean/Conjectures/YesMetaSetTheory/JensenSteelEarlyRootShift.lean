import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift.CoverEarlyRootRepresentative
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift.CoverEarlyRootAtoms
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift.CoverEarlyRootQuotient

theorem Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let fn := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let rep := YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d (M := M)
  ∀ {ω κ κ' K K' K₀ K₁ X R Y S N T N' T' c d b b' π σ L L' F F'
      J O B A p H V q C W J' O' B' A' p' H' V' q' C' W' : M.Domain}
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
    (length : entry L L' σ) (fF : entry F F' σ)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
    (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L' Y F')
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ L X R F J O B A p H V)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A p H V q C W)
    (system' : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ L' Y S F' J' O' B' A' p' H' V')
    (limit' : YesMetaZFC.SetTheory.Internal.Di_limit_d A' p' H' V' q' C' W'),
    ∃ k, M.IsSetInjectionFromTo I k C C' ∧
      (∀ E H E' H', entry E E' k → entry H H' k → (entry E H W ↔ entry E' H' W')) ∧
      (∀ E E', entry E E' k ↔ M.mem E C ∧
        ∃ a f, rep q a f E ∧ ∃ n, M.mem n ω ∧ ∃ D a' g,
          fn n L a ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D ∧ fn D X f ∧
          entry a a' σ ∧
          (M.mem g Y ∧ ∃ F₀, M.mem F₀ Y ∧ ∃ B₀, M.mem B₀ Y ∧ ∃ D₀, M.mem D₀ Y ∧
            entry f F₀ π ∧ M.MemberSubset D D₀ ∧ fn D₀ B₀ F₀ ∧
            YesMetaZFC.SetTheory.InnerModel.Res0_d g F₀ D B₀) ∧
          rep q' a' g E') ∧
      (YesMetaZFC.SetTheory.Wf_rel_d C' W' → YesMetaZFC.SetTheory.Wf_rel_d C W) := by
  intro M Z
  dsimp only
  intro ω κ κ' K K' K₀ K₁ X R Y S N T N' T' c d b b' π σ L L' F F'
    J O B A p H V q C W J' O' B' A' p' H' V' q' C' W'
  intro source target mx my root crit owner owner' mn mn' map κfixed low agree agree' length fF
    family family' system limit system' limit'
  simpa only [YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_root_value_d,
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_root_rep_d,
    YesMetaZFC.SetTheory.Structure.MemberSubset] using
    (YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_early_root_shift_l Z
      source target mx my root crit owner owner' mn mn' map κfixed low agree agree' length fF
      family family' system limit system' limit')
