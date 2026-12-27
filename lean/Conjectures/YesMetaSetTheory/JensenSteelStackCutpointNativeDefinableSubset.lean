import YesMetaZFC.Model.SetTheory.Embedding.FiniteTruthTable
import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth
import Conjectures.YesMetaSetTheory.JensenSteelStackCutpointNativeDefinableSubset.StackCutpointNativeProjection

theorem Conjectures.YesMetaSetTheory.JensenSteelStackCutpointNativeDefinableSubset :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let predicate := YesMetaZFC.SetTheory.Internal.Spred_d I
  let elementary := YesMetaZFC.SetTheory.Internal.Smap_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let collapse := YesMetaZFC.SetTheory.Mc_iso_d (M := M)
  let isProgram := YesMetaZFC.SetTheory.Internal.Sfm_d I
  let varBound := YesMetaZFC.SetTheory.Internal.Sbound_d I
  let update := YesMetaZFC.SetTheory.Internal.Senv_update_d I
  let sat := YesMetaZFC.SetTheory.Internal.Ssat_d I
  ∀ {ω E w W D b B H U A F j c R d T δ S m n G r i s Q : M.Domain}
    (hw : M.IsOmega ω) (ow : M.IsOrdinal w) (hW : level E w W)
    (bw : M.mem b w) (hB : level D b B)
    (agree : ∀ x, M.mem x B → (M.mem x D ↔ M.mem x E))
    (iso : collapse H B F) (inverse : ∀ x y, entry y x j ↔ entry x y F)
    (src : predicate c B D R) (dst : predicate d U A T)
    (map : elementary ω c d B U j)
    (oδ : M.IsOrdinal δ) (δH : M.mem δ H) (covered : M.MemberSubset δ H)
    (mω : M.mem m ω) (program : isProgram ω n G) (bound : varBound G m)
    (hr : M.mem r n) (im : M.mem i m)
    (space : M.IsFunctionSpace I Q m U) (sf : M.IsSetFunctionFromTo I s m U)
    (inside : ∀ a y, entry a y s → M.mem y H)
    (read : ∀ x, M.mem x S ↔ M.mem x δ ∧
      ∃ g, update s i x g ∧ sat U T Q G n r g),
    M.mem S W := by
  intro M Z
  dsimp only
  intro ω E w W D b B H U A F j c R d T δ S m n G r i s Q
  intro hw ow hW bw hB agree iso inverse src dst map oδ δH covered mω program bound
  intro hr im space sf inside read
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_cutpoint_native_formula_mem_l Z
    hw ow hW bw hB agree iso inverse src dst map oδ δH covered mω program bound hr im space sf inside read
