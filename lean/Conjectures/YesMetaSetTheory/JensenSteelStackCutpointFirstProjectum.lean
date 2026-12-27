import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectum
import Conjectures.YesMetaSetTheory.JensenSteelStackCutpointFirstProjectum.StackCutpointFirstProjectum

theorem Conjectures.YesMetaSetTheory.JensenSteelStackCutpointFirstProjectum :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k
  let predicate := YesMetaZFC.SetTheory.Internal.Spred_d I
  let elementary := YesMetaZFC.SetTheory.Internal.Smap_d I
  let jensen := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let isCollapse := YesMetaZFC.SetTheory.Mc_iso_d (M := M)
  let firstProjectum := YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d k
  let sigmaOneProgram := YesMetaZFC.SetTheory.Internal.Ss1_formula_d I
  let query := YesMetaZFC.SetTheory.Internal.Ssk_wit_d I
  ∀ {ω A U d T E w W ξ ρ : M.Domain}
    (hw : M.IsOmega ω) (tu : M.TransitiveSet U) (dst : predicate d U A T)
    (ow : M.IsOrdinal w) (hW : jensen E w W) (inside : M.MemberSubset W U)
    (oξ : M.IsOrdinal ξ) (natBelow : M.MemberSubset ω ξ) (projectum : firstProjectum ω d U ρ)
    (collapse : ∀ {S a n G r b s u i : M.Domain}, M.mem ρ ξ → ¬ M.mem S U →
      sigmaOneProgram ω a n G r → M.mem b ω → M.IsSetFunctionFromTo I s b U →
      M.mem u U → M.mem i ω →
      (∀ x, M.mem x S ↔ M.mem x ρ ∧ query ω d U u a i s x) →
      ∃ D β B H F j c R, M.mem β w ∧ jensen D β B ∧
        (∀ x, M.mem x B → (M.mem x D ↔ M.mem x E)) ∧ isCollapse H B F ∧
        (∀ x y, entry y x j ↔ entry x y F) ∧
        predicate c B D R ∧ elementary ω c d B U j ∧
        M.MemberSubset ξ H ∧ M.mem u H ∧ M.mem s H),
    M.MemberSubset ξ ρ := by
  intro M Z
  dsimp only
  intro ω A U d T E w W ξ ρ
  intro hw tu dst ow hW inside oξ natBelow projectum collapse
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_cutpoint_first_projectum_bound_l Z
    hw tu dst ow hW inside oξ natBelow projectum collapse
