import Conjectures.YesMetaSetTheory.JensenSteelStackSequenceComparisonAndUnion
import Conjectures.YesMetaSetTheory.JensenSteelStackCutpointPassivePrefix.StackCutpointCollapse

theorem Conjectures.YesMetaSetTheory.JensenSteelStackCutpointPassivePrefix :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let elementary := YesMetaZFC.SetTheory.Internal.Smap_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let triple := YesMetaZFC.SetTheory.InnerModel.Rd_triple_d (M := M)
  let quad := YesMetaZFC.SetTheory.InnerModel.Rd_quad_d (M := M)
  let passiveCut := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d (M := M)
  let indexed := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_indexed_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let trace := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  ∀ {ω H U c d R S j D₀ C₀ G₀ E₀ δ₀ D C G E δ F a X : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (src : membership c H R) (dst : membership d U S) (map : elementary ω c d H U j)
    (dd : entry D₀ D j) (cc : entry C₀ C j) (gg : entry G₀ G j)
    (ee : entry E₀ E j) (de : entry δ₀ δ j)
    (trD : M.TransitiveSet D) (cD : M.mem C D)
    (passive : passiveCut G δ E)
    (cofinal : ∀ γ, M.mem γ δ → ∃ r Y η P A,
      M.mem r C ∧ quad r Y η P A ∧ M.mem γ η ∧ M.mem η δ ∧ passiveCut E η P)
    (condense : ∀ {r Y η P A}, M.mem r C₀ → quad r Y η P A → M.mem η δ₀ →
      passiveCut F η P)
    (oa : M.IsOrdinal a) (lev : level G₀ a X) (ordinalHeight : height δ₀ X)
    (indexedG : indexed G₀) (indexedF : indexed F),
    passiveCut G₀ δ₀ E₀ ∧ passiveCut F δ₀ E₀ ∧
      (∀ i κ B p, M.mem i δ₀ → triple p i κ B → (M.mem p G₀ ↔ M.mem p F)) ∧
      level E₀ a X ∧ level F a X ∧
      ∃ T, trace G₀ X T ∧ trace E₀ X T ∧ trace F X T := by
  intro M Z
  dsimp only
  intro ω H U c d R S j D₀ C₀ G₀ E₀ δ₀ D C G E δ F a X
  intro hw th tu src dst map dd cc gg ee de trD cD passive cofinal condense
  intro oa lev ordinalHeight indexedG indexedF
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_cutpoint_prefix_of_cofinal_collapse_l Z
    hw th tu src dst map dd cc gg ee de trD cD passive cofinal condense oa lev ordinalHeight indexedG indexedF
