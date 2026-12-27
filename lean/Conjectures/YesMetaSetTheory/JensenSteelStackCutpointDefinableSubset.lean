import YesMetaZFC.Model.SetTheory.Relations.BoundedRelativization
import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth
import Conjectures.YesMetaSetTheory.JensenSteelStackCutpointDefinableSubset.StackCutpointProjection

theorem Conjectures.YesMetaSetTheory.JensenSteelStackCutpointDefinableSubset :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let predicate := YesMetaZFC.SetTheory.Internal.Spred_d I
  let elementary := YesMetaZFC.SetTheory.Internal.Smap_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let collapse := YesMetaZFC.SetTheory.Mc_iso_d (M := M)
  ∀ {ω E w W D b B H U A F j c R d T δ S : M.Domain}
    (hw : M.IsOmega ω) (ow : M.IsOrdinal w) (hW : level E w W)
    (bw : M.mem b w) (hB : level D b B)
    (agree : ∀ x, M.mem x B → (M.mem x D ↔ M.mem x E))
    (iso : collapse H B F) (inverse : ∀ x y, entry y x j ↔ entry x y F)
    (src : predicate c B D R) (dst : predicate d U A T)
    (map : elementary ω c d B U j)
    (hull : M.MemberSubset H U) (oδ : M.IsOrdinal δ)
    (δH : M.mem δ H) (covered : M.MemberSubset δ H)
    {n : Nat} {p : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 (n + 1)}
    (cp : p.FreeClosed)
    (η : YesMetaZFC.SetTheory.Env
      (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := T) dst.1.2.1) n)
    (inside : ∀ i, M.mem (η.bound i).val H)
    (read : ∀ x, M.mem x S ↔ ∃ hx : M.mem x δ,
      YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
        (η.push ⟨x, hull x (covered x hx)⟩) p),
    M.mem S W := by
  intro M Z
  dsimp only
  intro ω E w W D b B H U A F j c R d T δ S
  intro hw ow hW bw hB agree iso inverse src dst map hull oδ δH covered n p cp η inside read
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_cutpoint_formula_mem_l Z
    hw ow hW bw hB agree iso inverse src dst map hull oδ δH covered cp η inside read
