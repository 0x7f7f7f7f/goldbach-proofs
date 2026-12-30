import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix
import Conjectures.YesMetaSetTheory.JensenSteelStackLimitCarrier.StackLimitCarrier
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCofinalityTrace
import Conjectures.YesMetaSetTheory.SharpMomegaBoundedSequenceGraph.IndexedTreeCut

/-! # 禁用外部共尾数传到并栈的实际临界点

Jensen–Steel 4.19(b) 的点态条款。这里只读取实际活动行的临界点编码，
不把度量、首次行为或截点误当作扩张子临界点；也不证明 4.19(a) 的
栈高度共尾数下界。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}}

/-- 原树中的一个真实活动行。`criticalPoint` 同时是所选序列行与实际载荷的
临界点；`payloadExtender` 或是完整扩张子，或是它在有限支撑上的同一片段。
特别地，本谓词不声明单独的度量、首次行为或截点具有该临界点。 -/
def Js_stack_active_critical_row_d
    (Z : M.Models ZF)
    (ω constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      stage index rowCode criticalPoint extenderCode : M.Domain) : Prop :=
  ∃ successor predecessor sourceCode targetCode carrierCode mapCode payloadCode
      payloadLength payloadExtender ownerSet,
    M.mem successor constructionLength ∧
    M.SuccessorOf successor stage ∧
    It_pred_d treeOrder predecessor successor ∧
    Rd_entry_d stage sourceCode modelTable ∧
    Rd_entry_d predecessor targetCode modelTable ∧
    Rd_entry_d successor carrierCode modelTable ∧
    It_map_d mapTable predecessor successor mapCode ∧
    Rd_entry_d stage payloadCode moveTable ∧
    It_payload_d payloadCode criticalPoint payloadLength payloadExtender ∧
    It_active_d Z ω sourceCode targetCode carrierCode mapCode payloadCode ∧
    Rd_entry_d stage ownerSet ownerTable ∧
    Rd_entry_d stage rowCode rowTable ∧
    M.mem rowCode ownerSet ∧
    Rd_triple_d rowCode index criticalPoint extenderCode ∧
    M.IsOrdinal index ∧
    ((payloadLength = index ∧ payloadExtender = extenderCode) ∨
      (M.mem payloadLength index ∧ ∀ argument value,
        Rd_entry_d argument value payloadExtender ↔
          (∃ finiteLength, M.mem finiteLength ω ∧
            Fn0_d finiteLength payloadLength argument) ∧
          Rd_entry_d argument value extenderCode))

variable (Z : M.Models ZF)

/-- 并栈中的任意实际序列行都能回到某个原候选的被动序列。行索引先由
`rowBelow` 落入栈高度，再用该高度处的原候选回升读法恢复同一行。 -/
theoremₛ js_stack_archive_row_recovers_candidate_l
    {candidateSet stackSequence stackHeight : M.Domain}
    (rowBelow : ∀ rowCode, M.mem rowCode stackSequence →
      Je_seq_index_below_d rowCode stackHeight)
    (recover : ∀ heightIndex, M.mem heightIndex stackHeight →
      ∃ candidateCode carrier height passive top,
        M.mem candidateCode candidateSet ∧
        Rd_quad_d candidateCode carrier height passive top ∧
        M.mem heightIndex height ∧
        ∀ rowIndex criticalPoint extenderCode rowCode,
          Rd_triple_d rowCode rowIndex criticalPoint extenderCode →
          (rowIndex = heightIndex ∨ M.mem rowIndex heightIndex) →
          (M.mem rowCode stackSequence ↔ M.mem rowCode passive))
    {rowCode rowIndex criticalPoint extenderCode : M.Domain}
    (stackMember : M.mem rowCode stackSequence)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    ∃ candidateCode carrier height passive top,
      M.mem candidateCode candidateSet ∧
      Rd_quad_d candidateCode carrier height passive top ∧
      M.mem rowIndex height ∧ M.mem rowCode passive := by
  obtain_dep ⟨lowerIndex, belowHeight, _, _, lowerTag⟩ :=
    rowBelow rowCode stackMember
  have rowIndexBelow : M.mem rowIndex stackHeight :=
    (lowerTag.unique_l rowTag).1 ▸ belowHeight
  obtain_dep ⟨candidateCode, carrier, height, passive, top,
    candidateMember, candidateData, indexBelowHeight, read⟩ :=
    recover rowIndex rowIndexBelow
  refine ⟨candidateCode, carrier, height, passive, top,
    candidateMember, candidateData, indexBelowHeight, ?_⟩
  exact (read rowIndex criticalPoint extenderCode rowCode rowTag (Or.inl rfl)).mp
    stackMember

/-- `{τ}`-maximal 构造对真实活动行的禁用条件，传到并栈序列的相应临界点。
继承只使用实际行码、临界点码和完整扩张子码，不把有限支撑片段当成新行。 -/
theoremₛ js_stack_archive_critical_avoids_ambient_cofinality_l
    {ω constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      candidateSet stackSequence stackHeight τ : M.Domain}
    (rowBelow : ∀ rowCode, M.mem rowCode stackSequence →
      Je_seq_index_below_d rowCode stackHeight)
    (recover : ∀ heightIndex, M.mem heightIndex stackHeight →
      ∃ candidateCode carrier height passive top,
        M.mem candidateCode candidateSet ∧
        Rd_quad_d candidateCode carrier height passive top ∧
        M.mem heightIndex height ∧
        ∀ rowIndex criticalPoint extenderCode rowCode,
          Rd_triple_d rowCode rowIndex criticalPoint extenderCode →
          (rowIndex = heightIndex ∨ M.mem rowIndex heightIndex) →
          (M.mem rowCode stackSequence ↔ M.mem rowCode passive))
    (activeRows : ∀ {candidateCode carrier height passive top},
      M.mem candidateCode candidateSet →
      Rd_quad_d candidateCode carrier height passive top →
      ∀ rowCode rowIndex criticalPoint extenderCode,
        M.mem rowCode passive →
        Rd_triple_d rowCode rowIndex criticalPoint extenderCode →
        ∃ stage,
          Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
            mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
            extenderCode)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode},
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
        mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
        extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint)
    {rowCode rowIndex criticalPoint extenderCode : M.Domain}
    (stackMember : M.mem rowCode stackSequence)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint := by
  obtain_dep ⟨candidateCode, carrier, height, passive, top,
    candidateMember, candidateData, _, rowMember⟩ :=
    js_stack_archive_row_recovers_candidate_l rowBelow recover stackMember rowTag
  obtain_dep ⟨stage, active⟩ :=
    activeRows candidateMember candidateData rowCode rowIndex criticalPoint
      extenderCode rowMember rowTag
  exact forbidden active

section TauAmbient

variable {carrier : M.Domain} (carrierTransitive : M.TransitiveSet carrier)
  (carrierNonempty : Nonempty {x // M.mem x carrier})
  (carrierPair : ∀ a b, M.mem a carrier → M.mem b carrier →
    ∃ pairCode, M.mem pairCode carrier ∧ Pair_d M pairCode a b)


/-- 对同一个环境共尾数为 `τ` 的高度，`S(R)` 内部算出的共尾数不是并栈
任何实际扩张子行的临界点。内部共尾数先向上变为环境共尾数，再与原构造
的禁用条件相撞。这是 4.15(b) 的点态实际条款，不依赖 4.19(a)。 -/
theoremₛ js_stack_forbidden_critical_points_on_tau_ambient_l
    {ω constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      candidateSet stackSequence stackHeight τ traceSet : M.Domain}
    (inside : M.MemberSubset stackHeight carrier)
    (rowBelow : ∀ rowCode, M.mem rowCode stackSequence →
      Je_seq_index_below_d rowCode stackHeight)
    (recover : ∀ heightIndex, M.mem heightIndex stackHeight →
      ∃ candidateCode carrierCode height passive top,
        M.mem candidateCode candidateSet ∧
        Rd_quad_d candidateCode carrierCode height passive top ∧
        M.mem heightIndex height ∧
        ∀ rowIndex criticalPoint extenderCode rowCode,
          Rd_triple_d rowCode rowIndex criticalPoint extenderCode →
          (rowIndex = heightIndex ∨ M.mem rowIndex heightIndex) →
          (M.mem rowCode stackSequence ↔ M.mem rowCode passive))
    (activeRows : ∀ {candidateCode candidateCarrier height passive top},
      M.mem candidateCode candidateSet →
      Rd_quad_d candidateCode candidateCarrier height passive top →
      ∀ rowCode rowIndex criticalPoint extenderCode,
        M.mem rowCode passive →
        Rd_triple_d rowCode rowIndex criticalPoint extenderCode →
        ∃ stage,
          Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
            mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
            extenderCode)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode},
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
        mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
        extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint)
    (relativeExists : ∀ heightPoint (heightBelow : M.mem heightPoint stackHeight),
      M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ heightPoint →
      ∃ internalCofinality : (rt_model_l carrier carrierNonempty).Domain,
        (rt_model_l carrier carrierNonempty).IsCofinality (rt_pair_l carrierTransitive carrierNonempty Z.1 carrierPair) internalCofinality ⟨heightPoint, inside heightPoint heightBelow⟩)
    (traceSpec : ∀ heightPoint, M.mem heightPoint traceSet →
      M.mem heightPoint stackHeight ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ heightPoint) :
    ∀ heightPoint (traceMember : M.mem heightPoint traceSet),
      ∃ internalCofinality : (rt_model_l carrier carrierNonempty).Domain,
        (rt_model_l carrier carrierNonempty).IsCofinality (rt_pair_l carrierTransitive carrierNonempty Z.1 carrierPair) internalCofinality
          ⟨heightPoint, inside heightPoint (traceSpec heightPoint traceMember).1⟩ ∧
        ¬ ∃ rowCode rowIndex extenderCode,
          M.mem rowCode stackSequence ∧
          Rd_triple_d rowCode rowIndex internalCofinality.val extenderCode := by
  intro heightPoint traceMember
  obtain ⟨heightBelow, ambient⟩ := traceSpec heightPoint traceMember
  obtain ⟨internalCofinality, relative⟩ :=
    relativeExists heightPoint heightBelow ambient
  refine ⟨internalCofinality, relative, ?_⟩
  rintro ⟨rowCode, rowIndex, extenderCode, stackMember, rowTag⟩
  have ambientCritical :=
    stack_cofinality_has_ambient_cofinality_l Z carrierTransitive carrierNonempty
      carrierPair relative ambient
  exact js_stack_archive_critical_avoids_ambient_cofinality_l Z rowBelow recover
    activeRows forbidden stackMember rowTag ambientCritical

end TauAmbient

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
