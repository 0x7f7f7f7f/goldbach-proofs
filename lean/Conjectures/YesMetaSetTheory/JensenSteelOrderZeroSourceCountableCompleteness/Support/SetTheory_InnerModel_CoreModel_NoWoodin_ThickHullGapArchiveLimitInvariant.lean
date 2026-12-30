import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapArchivePrefixInvariant

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)
variable (hE : Extensional M)

structure Js_thick_gap_archive_prefix_d
    (I : kpair_convention_l.Interpretation M)
    (ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      rowFamily graphFamily initial : M.Domain) : Prop where
  limit : M.IsLimitOrdinal length
  function : Fn0_d length rowFamily initial
  decode : ∀ α row, Rd_entry_d α row initial →
    ∃ stage G H B,
      Js_thick_gap_archive_row_d I ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily row stage G H B ∧
      M.mem stage length ∧
      M.mem G graphFamily ∧ M.mem H graphFamily ∧ M.mem B graphFamily ∧
      M.SuccessorOf stage α
  nested : ∀ α β rowα rowβ stageα Gα Hα Bα stageβ Gβ Hβ Bβ,
      M.mem α β →
      Rd_entry_d α rowα initial → Rd_entry_d β rowβ initial →
      Js_thick_gap_row_d rowα stageα Gα Hα Bα →
      Js_thick_gap_row_d rowβ stageβ Gβ Hβ Bβ →
      M.mem stageα stageβ ∧
      M.MemberSubset Gα Gβ ∧
      M.MemberSubset Hα Hβ ∧
      M.MemberSubset Bα Bβ

include V in
theoremₛ js_thick_gap_archive_limit_seed_archive_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      rowFamily graphFamily initial : M.Domain}
    (initialSegment : Js_thick_gap_archive_prefix_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily rowFamily graphFamily initial) :
    ∃ G H B,
      Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
        seedFamily hullFamily gapFamily G H B ∧
      (∀ i x, Rd_entry_d i x G ↔
        ∃ α row stage Gη Hη Bη,
          Rd_entry_d α row initial ∧
          Js_thick_gap_row_d row stage Gη Hη Bη ∧
          M.mem Gη graphFamily ∧ Rd_entry_d i x Gη) ∧
      (∀ i x, Rd_entry_d i x H ↔
        ∃ α row stage Gη Hη Bη,
          Rd_entry_d α row initial ∧
          Js_thick_gap_row_d row stage Gη Hη Bη ∧
          M.mem Hη graphFamily ∧ Rd_entry_d i x Hη) ∧
      ∀ i x, Rd_entry_d i x B ↔
        ∃ α row stage Gη Hη Bη,
          Rd_entry_d α row initial ∧
          Js_thick_gap_row_d row stage Gη Hη Bη ∧
          M.mem Bη graphFamily ∧ Rd_entry_d i x Bη := by
  let chain : Js_thick_gap_history_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      length length seedFamily hullFamily gapFamily rowFamily graphFamily initial := {
    indexLimit := initialSegment.limit
    function := initialSegment.function
    decode := by
      intro α row hrow
      obtain ⟨stage, G, H, B, hFull, hStage, hG, hH, hB, _⟩ :=
        initialSegment.decode α row hrow
      exact ⟨stage, G, H, B, hFull.code, hStage, hG, hH, hB,
        hFull.archive.history⟩
    extendsHistory := by
      intro α β rowα rowβ stageα Gα Hα Bα stageβ Gβ Hβ Bβ hαβ
        hrowα hrowβ codeα codeβ
      exact initialSegment.nested α β rowα rowβ stageα Gα Hα Bα stageβ Gβ Hβ Bβ
        hαβ hrowα hrowβ codeα codeβ
    cofinal := by
      intro x hx
      obtain ⟨row, hrow⟩ := ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) initialSegment.function).2.1 x).mp hx
      obtain ⟨stage, G, H, B, hFull, _, _, _, _, hSuccessor⟩ :=
        initialSegment.decode x row hrow
      exact ⟨x, row, stage, G, H, B, hrow, hFull.code,
        hSuccessor.predecessor_mem⟩ }
  obtain ⟨G, H, B, history, readG, readH, readB⟩ :=
    js_thick_gap_history_limit_l V chain initialSegment.limit
  have hiOrdinal : ∀ i A, Rd_entry_d i A G → M.IsOrdinal i := by
    intro i A row
    exact history.lengthOrdinal.mem
      ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.seeds).input_mem_of_pairMember row)
  refine ⟨G, H, B, ⟨history, ?_⟩, readG, readH, readB⟩
  intro i A rowA
  obtain ⟨α, rowα, stageα, Gα, Hα, Bα, hrowα, codeα, _, hAα⟩ :=
    (readG i A).mp rowA
  have hα : M.mem α length :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) initialSegment.function).input_mem_of_pairMember hrowα
  obtain ⟨β, hβ, αβ⟩ := initialSegment.limit.2.2 α hα
  obtain ⟨rowβ, hrowβ⟩ := ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) initialSegment.function).2.1 β).mp hβ
  obtain ⟨stageβ, Gβ, Hβ, Bβ, hFullβ, _, hGβ, _, _, _⟩ :=
    initialSegment.decode β rowβ hrowβ
  have nestedαβ := initialSegment.nested α β rowα rowβ stageα Gα Hα Bα
    stageβ Gβ Hβ Bβ αβ hrowα hrowβ codeα hFullβ.code
  have hAβ : Rd_entry_d i A Gβ :=
    js_rd_entry_subset_l nestedαβ.2.1 hAα
  rcases hFullβ.archive.step i A hAβ with hZero |
      ⟨j, C, hSuccessor, hC, hAC⟩ | ⟨hLimit, hIntersection⟩
  · exact Or.inl hZero
  · exact Or.inr (Or.inl ⟨j, C, hSuccessor,
      (readG j C).mpr ⟨β, rowβ, stageβ, Gβ, Hβ, Bβ, hrowβ,
        hFullβ.code, hGβ, hC⟩, hAC⟩)
  · refine Or.inr (Or.inr ⟨hLimit, fun x => ?_⟩)
    constructor
    · intro hx
      refine ⟨((hIntersection x).mp hx).1, ?_⟩
      intro j C hj hrow
      obtain ⟨γ, rowγ, stageγ, Gγ, Hγ, Bγ, hrowγ, codeγ, _, hCγ⟩ :=
        (readG j C).mp hrow
      have hγ : M.mem γ length :=
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) initialSegment.function).input_mem_of_pairMember hrowγ
      obtain ⟨η, hη, βη, γη⟩ :=
        js_limit_above_two_l V.1 initialSegment.limit hβ hγ
      obtain ⟨rowη, hrowη⟩ := ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) initialSegment.function).2.1 η).mp hη
      obtain ⟨stageη, Gη, Hη, Bη, hFullη, _, _, _, _, _⟩ :=
        initialSegment.decode η rowη hrowη
      have nestedβη := initialSegment.nested β η rowβ rowη stageβ Gβ Hβ Bβ
        stageη Gη Hη Bη βη hrowβ hrowη hFullβ.code hFullη.code
      have nestedγη := initialSegment.nested γ η rowγ rowη stageγ Gγ Hγ Bγ
        stageη Gη Hη Bη γη hrowγ hrowη codeγ hFullη.code
      have hAη : Rd_entry_d i A Gη :=
        js_rd_entry_subset_l nestedβη.2.1 hAβ
      have hCη : Rd_entry_d j C Gη :=
        js_rd_entry_subset_l nestedγη.2.1 hCγ
      rcases hFullη.archive.step i A hAη with hZeroη |
          ⟨_, _, hSuccessorη, _, _⟩ | ⟨_, hIntersectionη⟩
      · obtain ⟨y, hy⟩ := hLimit.2.1
        exact (hZeroη y hy).elim
      · exact (js_thick_gap_successor_not_limit_l V
          (hiOrdinal i A rowA) hSuccessorη hLimit).elim
      · exact ((hIntersectionη x).mp hx).2 j C hj hCη
    · rintro ⟨hxδ, hall⟩
      apply (hIntersection x).mpr
      refine ⟨hxδ, ?_⟩
      intro j C hj hCβ
      exact hall j C hj ((readG j C).mpr
        ⟨β, rowβ, stageβ, Gβ, Hβ, Bβ, hrowβ, hFullβ.code, hGβ, hCβ⟩)

include V in
theoremₛ js_thick_gap_archive_limit_next_invariant_l
    {ω Ω δ κ τ X allowed T D K Q g length successor
      seedFamily hullFamily gapFamily rowFamily graphFamily initial zero baseRow
      : M.Domain}
    (initialSegment : Js_thick_gap_archive_prefix_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily rowFamily graphFamily initial)
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ) (lengthκ : M.mem length κ)
    (δX : M.MemberSubset δ X) (hΩ : M.IsOrdinal Ω) (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (hSuccessorOrdinal : M.IsOrdinal successor) (hSuccessor : M.SuccessorOf successor length)
    (seedRange : ∀ A, M.MemberSubset A δ → M.mem A seedFamily)
    (hullRange : ∀ J, M.MemberSubset J X → M.mem J hullFamily)
    (gapRange : M.MemberSubset Ω gapFamily) :
    ∃ newRow,
      Js_thick_gap_archive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily zero baseRow initial newRow ∧
      Js_thick_gap_archive_next_invariant_d V Ω Q δ zero baseRow initial newRow := by
  obtain ⟨G, H, B, archive, readG, readH, readB⟩ :=
    js_thick_gap_archive_limit_seed_archive_l V initialSegment
  obtain ⟨newRow, G', H', B', A, J, c, hNew, readG', readH', readB', readA, _⟩ :=
    js_thick_gap_archive_limit_row_l V archive hω hcf regular ωκ τκ lengthκ
      initialSegment.limit δX hΩ gΩ bounded graph hSuccessorOrdinal hSuccessor
      seedRange hullRange gapRange
  have hInitial : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) initial length :=
    ⟨initialSegment.limit.1, (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) initialSegment.function).1,
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) initialSegment.function).2.1⟩
  have hExtendsFull : ∀ α rowα, M.mem α length →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial →
      Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily rowα newRow := by
    intro α rowα _ hPair
    obtain ⟨stageα, Gα, Hα, Bα, hFullα, hStageα, hGα, hHα, hBα, _⟩ :=
      initialSegment.decode α rowα hPair
    refine ⟨stageα, Gα, Hα, Bα, successor, G', H', B', hFullα, hNew,
      (hSuccessor stageα).mpr (Or.inl hStageα), ?_, ?_, ?_⟩
    · intro i x hx
      exact (readG' i x).mpr (Or.inl ((readG i x).mpr
        ⟨α, rowα, stageα, Gα, Hα, Bα, hPair, hFullα.code, hGα, hx⟩))
    · intro i x hx
      exact (readH' i x).mpr (Or.inl ((readH i x).mpr
        ⟨α, rowα, stageα, Gα, Hα, Bα, hPair, hFullα.code, hHα, hx⟩))
    · intro i x hx
      exact (readB' i x).mpr (Or.inl ((readB i x).mpr
        ⟨α, rowα, stageα, Gα, Hα, Bα, hPair, hFullα.code, hBα, hx⟩))
  have seedColumns : ∀ i x, Rd_entry_d i x G ↔
      ∃ α rowα stageα Gα Hα Bα,
        M.mem α length ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial ∧
        Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Gα := by
    intro i x
    rw [readG i x]
    constructor
    · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hrowα, codeα, _, hx⟩
      exact ⟨α, rowα, stageα, Gα, Hα, Bα,
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) initialSegment.function).input_mem_of_pairMember hrowα,
        hrowα, codeα, hx⟩
    · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, _, hrowα, codeα, hx⟩
      obtain ⟨stageη, Gη, Hη, Bη, hFullη, _, hGη, _, _, _⟩ :=
        initialSegment.decode α rowα hrowα
      obtain ⟨rfl, rfl, rfl, rfl⟩ := js_thick_gap_row_unique_l hFullη.code codeα
      exact ⟨α, rowα, stageη, Gη, Hη, Bη, hrowα, hFullη.code, hGη, hx⟩
  have hullColumns : ∀ i x, Rd_entry_d i x H ↔
      ∃ α rowα stageα Gα Hα Bα,
        M.mem α length ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial ∧
        Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Hα := by
    intro i x
    rw [readH i x]
    constructor
    · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hrowα, codeα, _, hx⟩
      exact ⟨α, rowα, stageα, Gα, Hα, Bα,
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) initialSegment.function).input_mem_of_pairMember hrowα,
        hrowα, codeα, hx⟩
    · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, _, hrowα, codeα, hx⟩
      obtain ⟨stageη, Gη, Hη, Bη, hFullη, _, _, hHη, _, _⟩ :=
        initialSegment.decode α rowα hrowα
      obtain ⟨rfl, rfl, rfl, rfl⟩ := js_thick_gap_row_unique_l hFullη.code codeα
      exact ⟨α, rowα, stageη, Gη, Hη, Bη, hrowα, hFullη.code, hHη, hx⟩
  have gapColumns : ∀ i x, Rd_entry_d i x B ↔
      ∃ α rowα stageα Gα Hα Bα,
        M.mem α length ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial ∧
        Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Bα := by
    intro i x
    rw [readB i x]
    constructor
    · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hrowα, codeα, _, hx⟩
      exact ⟨α, rowα, stageα, Gα, Hα, Bα,
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) initialSegment.function).input_mem_of_pairMember hrowα,
        hrowα, codeα, hx⟩
    · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, _, hrowα, codeα, hx⟩
      obtain ⟨stageη, Gη, Hη, Bη, hFullη, _, _, _, hBη, _⟩ :=
        initialSegment.decode α rowα hrowα
      obtain ⟨rfl, rfl, rfl, rfl⟩ := js_thick_gap_row_unique_l hFullη.code codeα
      exact ⟨α, rowα, stageη, Gη, Hη, Bη, hrowα, hFullη.code, hBη, hx⟩
  have hFullNext : Js_thick_gap_archive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily zero baseRow initial newRow := by
    refine ⟨length, successor, G', H', B', hInitial, hSuccessor, hNew, ?_,
      hExtendsFull, ?_⟩
    · intro hEmpty
      obtain ⟨x, hx⟩ := initialSegment.limit.2.1
      exact (hEmpty x hx).elim
    · intro _
      exact ⟨G, H, B, A, J, c, archive, readG', readH', readB', readA,
        seedColumns, hullColumns, gapColumns⟩
  have hEncoded := js_thick_gap_archive_next_encoded_of_full_l V hFullNext
  have hLeast : Js_thick_gap_archive_row_least_gap_d Ω Q newRow successor length G' H' B' :=
    js_thick_gap_archive_row_least_gap_of_row_l V hNew hSuccessor.predecessor_mem
  have hInvariant : Js_thick_gap_archive_next_invariant_d V Ω Q δ zero baseRow
      initial newRow := by
    refine ⟨hEncoded, ?_⟩
    intro len stage seeds hulls gaps hSequence _ hCode
    obtain ⟨rfl, rfl, rfl, rfl⟩ := js_thick_gap_row_unique_l hCode hNew.code
    have hLengthEq : len = length := (ZFC.models_zf_l V).1.eq_of_same_members len length
      (fun x => (hSequence.2.2 x).trans (hInitial.2.2 x).symm)
    subst len
    exact hLeast
  exact ⟨newRow, hFullNext, hInvariant⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
