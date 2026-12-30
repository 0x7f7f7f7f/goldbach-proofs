import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapArchiveSuccessorDecode

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)
variable (hE : Extensional M)

/-- 一个实际档案行及其对象层行值域和历史图值域。 -/
set_predicate Js_thick_gap_archive_bounded_row_code_d /
    js_thick_gap_archive_bounded_row_code_m
    (row stage G H B rowFamily graphFamily) in M using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) :=
  ⟪Js_thick_gap_archive_row_code_d(row, stage, G, H, B) ∧
    row ∈ rowFamily ∧ G ∈ graphFamily ∧ H ∈ graphFamily ∧ B ∈ graphFamily⟫

set_predicate Js_thick_gap_archive_next_bounds_d /
    js_thick_gap_archive_next_bounds_m
    (rowFamily graphFamily initial nextRow) in M using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))), hE :=
  ⟪∃ length stage seeds hulls gaps,
      Formula.satisfies_isSequenceOfLength_iff(initial, length) ∧
      KP.succ0_sat_l(stage, length) ∧
      Js_thick_gap_archive_bounded_row_code_d(nextRow, stage, seeds, hulls, gaps,
        rowFamily, graphFamily)⟫

def Js_thick_gap_archive_next_bounded_encoded_d
    (δ zero baseRow rowFamily graphFamily initial nextRow : M.Domain) : Prop :=
  Js_thick_gap_archive_next_encoded_d V δ zero baseRow initial nextRow ∧
    Js_thick_gap_archive_next_bounds_d V rowFamily graphFamily initial nextRow

/-- 固定参数依次为 δ、零行索引、初始行、行值域和历史图值域。 -/
noncomputable def js_thick_gap_archive_next_bounded_encoded_s : BinarySchema 5 := {
  code := closedₛ ((.conj
    (js_thick_gap_archive_next_encoded_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest)
    (js_thick_gap_archive_next_bounds_m (.bound 5) (.bound 6) (.bound 1) .newest)) :
    Formula 1 7) }

theoremₛ js_thick_gap_archive_next_bounded_encoded_s_denote_l
    (ρ : Env M 5) (initial nextRow : M.Domain) :
    js_thick_gap_archive_next_bounded_encoded_s.denote ρ initial nextRow ↔
      Js_thick_gap_archive_next_bounded_encoded_d V (ρ.bound 0) (ρ.bound 1)
        (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) initial nextRow := by
  simp only [js_thick_gap_archive_next_bounded_encoded_s, schema_read,
    Js_thick_gap_archive_next_bounded_encoded_d, Formula.satisfies_conj_iff,
    js_thick_gap_archive_next_encoded_sat_l V (ZFC.models_zf_l V).1,
    js_thick_gap_archive_next_bounds_sat_l V (ZFC.models_zf_l V).1,
    Definitional.Term.eval_newest]
  rfl

/-- 固定见证数据上的纯证明记录。 -/
structure Js_thick_gap_archive_recursive_next_at_d
    (I : kpair_convention_l.Interpretation M)
    (ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow initial nextRow length stage seeds hulls gaps
      : M.Domain) : Prop where
  sequence : M.IsSequenceOfLength I initial length
  successor : M.SuccessorOf stage length
  row : Js_thick_gap_archive_row_d I ω Ω δ τ X allowed T K Q g
    seedFamily hullFamily gapFamily nextRow stage seeds hulls gaps
  rowBound : M.mem nextRow rowFamily
  seedBound : M.mem seeds graphFamily
  hullBound : M.mem hulls graphFamily
  gapBound : M.mem gaps graphFamily
  full : Js_thick_gap_archive_next_d I ω Ω δ τ X allowed T K Q g
    seedFamily hullFamily gapFamily zero baseRow initial nextRow

/-- 完整语义转移的存在见证数据；消费者在固定见证处读取证明记录。 -/
def Js_thick_gap_archive_recursive_next_d
    (I : kpair_convention_l.Interpretation M)
    (ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow initial nextRow : M.Domain) : Prop :=
  ∃ length stage seeds hulls gaps,
    Js_thick_gap_archive_recursive_next_at_d I ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily rowFamily graphFamily zero baseRow initial nextRow
      length stage seeds hulls gaps

include V in
/-- 每个实际完整递归转移都满足有界编码投影。 -/
theoremₛ js_thick_gap_archive_recursive_next_bounded_encoded_l
    {ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow initial nextRow : M.Domain}
    (hNextExist : Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily rowFamily graphFamily zero baseRow initial nextRow) :
    Js_thick_gap_archive_next_bounded_encoded_d V δ zero baseRow rowFamily graphFamily
      initial nextRow := by
  obtain ⟨len, stage, G, H, B, hNext⟩ := hNextExist
  refine ⟨js_thick_gap_archive_next_encoded_of_full_l V hNext.full, ?_⟩
  exact ⟨len, stage, G, H, B, hNext.sequence, hNext.successor,
    hNext.row.code,
    hNext.rowBound, hNext.seedBound, hNext.hullBound, hNext.gapBound⟩

include V in
/-- 若 `index < length` 且 `stage = index⁺`，则 `stage ≤ length`。
    该界只使用序数结构和后继公理，不调用任何全局行解码器。 -/
theoremₛ js_thick_gap_archive_successor_stage_bound_l
    {length : M.Domain} (hLength : M.IsOrdinal length) :
    ∀ index stage, M.mem index length → M.SuccessorOf stage index →
      M.mem stage length ∨ stage = length := by
  intro index stage hIndex hStage
  have hStageOrdinal := KP.successor_isOrdinal (ZF.modelsKP (ZFC.models_zf_l V)) (hLength.mem hIndex) hStage
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) hStageOrdinal hLength with same | below | above
  · exact Or.inr same
  · exact Or.inl below
  · rcases (hStage length).mp above with belowIndex | sameMembers
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) index
        ((hLength.mem hIndex).transitive length belowIndex index hIndex)).elim
    · have eq := V.1.eq_of_same_members length index sameMembers
      subst index
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) length hIndex).elim

include V in
/-- 从单张内部递归图的实际限制恢复完整有界档案行。 -/
theoremₛ js_thick_gap_archive_recursive_bounded_rows_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow F : M.Domain}
    (hLength : M.IsOrdinal length)
    (hF : M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (fun initial nextRow => Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X
        allowed T K Q g seedFamily hullFamily gapFamily rowFamily graphFamily
        zero baseRow initial nextRow) F length) :
    Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily rowFamily graphFamily F := by
  have hFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F length rowFamily := by
    refine ⟨hF.1.2.1, hF.1.2.2, ?_⟩
    intro i hi
    obtain_dep ⟨row, hrow⟩ := (hF.1.2.2 i).mp hi
    obtain ⟨initial, hRestriction, hNextExist⟩ := hF.2 i hi row hrow
    obtain ⟨_, _, _, _, _, hNext⟩ := hNextExist
    exact ⟨row, hNext.rowBound, hrow⟩
  refine {
    ordinal := hLength
    function := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hFunction
    decode := ?_
    nested := ?_ }
  · intro α row hrow
    have hα : M.mem α length := (hF.1.2.2 α).mpr ⟨row, hrow⟩
    obtain ⟨initial, hRestriction, hNextExist⟩ := hF.2 α hα row hrow
    obtain ⟨len, stage, G, H, B, hNext⟩ := hNextExist
    have hPrefix := hF.1.restriction hα hRestriction
    have hLen : len = α := (ZFC.models_zf_l V).1.eq_of_same_members _ _
      (fun x => (hNext.sequence.2.2 x).trans (hPrefix.2.2 x).symm)
    have hSucc : M.SuccessorOf stage α := hLen ▸ hNext.successor
    have hStageBound := js_thick_gap_archive_successor_stage_bound_l V hLength
      α stage hα hSucc
    exact ⟨stage, G, H, B, hNext.row, hStageBound,
      hNext.seedBound, hNext.hullBound, hNext.gapBound, hSucc⟩
  · intro α β rowα rowβ stageα Gα Hα Bα stageβ Gβ Hβ Bβ hαβ
      hrowα hrowβ codeα codeβ
    have hβ : M.mem β length := (hF.1.2.2 β).mpr ⟨rowβ, hrowβ⟩
    obtain ⟨initial, hRestriction, hNextExist⟩ := hF.2 β hβ rowβ hrowβ
    obtain ⟨_, _, _, _, _, hNext⟩ := hNextExist
    have hPrefix := hF.1.restriction hβ hRestriction
    obtain ⟨len, _, _, _, _, hSequence, _, _, _, hExtends, _⟩ := hNext.full
    have hLen : len = β := (ZFC.models_zf_l V).1.eq_of_same_members _ _
      (fun x => (hSequence.2.2 x).trans (hPrefix.2.2 x).symm)
    have hrowαInitial : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial :=
      (hRestriction.2 α rowα).mpr ⟨hLen.symm ▸ hαβ, hrowα⟩
    exact js_thick_gap_archive_row_extends_decode_l V
      (hExtends α rowα (hLen.symm ▸ hαβ) hrowαInitial) codeα codeβ

include V in
/-- Round 85 的有界追加输出重新打包为完整递归转移证书。 -/
theoremₛ js_thick_gap_archive_recursive_next_of_bounded_append_l
    {ω Ω δ τ X allowed T K Q g length successor seedFamily hullFamily gapFamily
      rowFamily graphFamily rows newRow appended zero baseRow : M.Domain}
    (collection : Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      length seedFamily hullFamily gapFamily rowFamily graphFamily rows)
    (readRows : ∀ i x, Rd_entry_d i x appended ↔
      Rd_entry_d i x rows ∨ (i = length ∧ x = newRow))
    (hAppended : Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      successor seedFamily hullFamily gapFamily rowFamily graphFamily appended)
    (hFullNext : Js_thick_gap_archive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily zero baseRow rows newRow) :
    Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily rowFamily graphFamily zero baseRow rows newRow := by
  have full := hFullNext
  obtain ⟨len, stage, G, H, B, hInitial, hSuccessor, hNew, _, _, _⟩ := full
  have hLen : len = length := (ZFC.models_zf_l V).1.eq_of_same_members _ _
    (fun x => (hInitial.2.2 x).trans
      ((js_thick_gap_archive_bounded_rows_sequence_l V collection).2.2 x).symm)
  subst len
  have hEntry : Rd_entry_d length newRow appended :=
    (readRows length newRow).mpr (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨stage', G', H', B', hNew', _, hG', hH', hB', _⟩ :=
    hAppended.decode length newRow hEntry
  obtain ⟨stageEq, seedEq, hullEq, gapEq⟩ := js_thick_gap_archive_row_unique_l hNew' hNew
  subst stage'
  subst G'
  subst H'
  subst B' 
  have hRowBound : M.mem newRow rowFamily :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hAppended.function).output_mem_of_pairMember hEntry
  exact ⟨length, stage, G, H, B, {
    sequence := hInitial
    successor := hSuccessor
    row := hNew
    rowBound := hRowBound
    seedBound := hG'
    hullBound := hH'
    gapBound := hB'
    full := hFullNext }⟩

include V in
/-- 实际后继限制生产器。先由单图限制恢复有界行，再调用 Round 85 的后继构造。 -/
theoremₛ js_thick_gap_archive_recursive_successor_l
    {ω Ω δ κ τ X allowed T D K U Q g length successor previous
      seedFamily hullFamily gapFamily rowFamily graphFamily rows
      G H B base baseHull oldCode zero baseRow : M.Domain}
    (hPrefix : M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (fun initial nextRow => Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X
        allowed T K Q g seedFamily hullFamily gapFamily rowFamily graphFamily
        zero baseRow initial nextRow) rows length)
    (oldRow : Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily oldCode length G H B)
    (oldEntry : Rd_entry_d previous oldCode rows)
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (δX : M.MemberSubset δ X) (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed X)
    (limit : M.IsLimitOrdinal Ω) (ΩX : M.MemberSubset Ω X)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hLengthSuccessor : M.SuccessorOf length previous)
    (hSuccessorOrdinal : M.IsOrdinal successor) (hSuccessor : M.SuccessorOf successor length)
    (baseRowEntry : Rd_entry_d previous base G)
    (baseHullRow : Rd_entry_d previous baseHull H)
    (seedRange : ∀ A, M.MemberSubset A δ → M.mem A seedFamily)
    (hullRange : ∀ J, M.MemberSubset J X → M.mem J hullFamily)
    (gapRange : M.MemberSubset Ω gapFamily)
    (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (cofinal : ∀ A J, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A → Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y)
    (rowRange : ∀ row stage seeds hulls gaps,
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily row stage seeds hulls gaps →
      M.mem row rowFamily)
    (seedGraphRange : ∀ stage seeds hulls gaps,
      Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g stage
        seedFamily hullFamily gapFamily seeds hulls gaps →
      M.mem seeds graphFamily)
    (hullGraphRange : ∀ stage seeds hulls gaps,
      Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g stage
        seedFamily hullFamily gapFamily seeds hulls gaps →
      M.mem hulls graphFamily)
    (gapGraphRange : ∀ stage seeds hulls gaps,
      Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g stage
        seedFamily hullFamily gapFamily seeds hulls gaps →
      M.mem gaps graphFamily) :
    ∃ newRow appended,
      (∀ i x, Rd_entry_d i x appended ↔
        Rd_entry_d i x rows ∨ (i = length ∧ x = newRow)) ∧
      Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        successor seedFamily hullFamily gapFamily rowFamily graphFamily appended ∧
      Js_thick_gap_archive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily zero baseRow rows newRow ∧
      Js_thick_gap_archive_next_invariant_d V Ω Q δ zero baseRow rows newRow ∧
      Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily rowFamily graphFamily zero baseRow rows newRow := by
  have collection := js_thick_gap_archive_recursive_bounded_rows_l V hPrefix.1.1 hPrefix
  obtain ⟨newRow, appended, readRows, hAppended, hFullNext, hInvariant⟩ :=
    js_thick_gap_archive_bounded_rows_successor_l V collection oldRow oldEntry
      hω hcf regular ωΩ τΩ Ωκ δX top limit ΩX graph thickSpec defSpec
      hLengthSuccessor hSuccessorOrdinal hSuccessor baseRowEntry baseHullRow
      seedRange hullRange gapRange gΩ bounded cofinal rowRange seedGraphRange
      hullGraphRange gapGraphRange
  have hRecursiveNext := js_thick_gap_archive_recursive_next_of_bounded_append_l V
    collection readRows hAppended hFullNext
  exact ⟨newRow, appended, readRows, hAppended, hFullNext, hInvariant, hRecursiveNext⟩

include V in
/-- 实际极限限制生产器。先由单图限制恢复有界行，再调用 Round 85 的极限构造。 -/
theoremₛ js_thick_gap_archive_recursive_limit_l
    {ω Ω δ κ τ X allowed T D K Q g length successor
      seedFamily hullFamily gapFamily rowFamily graphFamily rows zero baseRow : M.Domain}
    (hPrefix : M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (fun initial nextRow => Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X
        allowed T K Q g seedFamily hullFamily gapFamily rowFamily graphFamily
        zero baseRow initial nextRow) rows length)
    (hLimit : M.IsLimitOrdinal length)
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ) (lengthκ : M.mem length κ)
    (δX : M.MemberSubset δ X) (hΩ : M.IsOrdinal Ω) (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (hSuccessorOrdinal : M.IsOrdinal successor) (hSuccessor : M.SuccessorOf successor length)
    (seedRange : ∀ A, M.MemberSubset A δ → M.mem A seedFamily)
    (hullRange : ∀ J, M.MemberSubset J X → M.mem J hullFamily)
    (gapRange : M.MemberSubset Ω gapFamily)
    (rowRange : ∀ row stage seeds hulls gaps,
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily row stage seeds hulls gaps →
      M.mem row rowFamily)
    (seedGraphRange : ∀ stage seeds hulls gaps,
      Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g stage
        seedFamily hullFamily gapFamily seeds hulls gaps →
      M.mem seeds graphFamily)
    (hullGraphRange : ∀ stage seeds hulls gaps,
      Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g stage
        seedFamily hullFamily gapFamily seeds hulls gaps →
      M.mem hulls graphFamily)
    (gapGraphRange : ∀ stage seeds hulls gaps,
      Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g stage
        seedFamily hullFamily gapFamily seeds hulls gaps →
      M.mem gaps graphFamily) :
    ∃ newRow appended,
      (∀ i x, Rd_entry_d i x appended ↔
        Rd_entry_d i x rows ∨ (i = length ∧ x = newRow)) ∧
      Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        successor seedFamily hullFamily gapFamily rowFamily graphFamily appended ∧
      Js_thick_gap_archive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily zero baseRow rows newRow ∧
      Js_thick_gap_archive_next_invariant_d V Ω Q δ zero baseRow rows newRow ∧
      Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily rowFamily graphFamily zero baseRow rows newRow := by
  have collection := js_thick_gap_archive_recursive_bounded_rows_l V hPrefix.1.1 hPrefix
  obtain ⟨newRow, appended, readRows, hAppended, hFullNext, hInvariant⟩ :=
    js_thick_gap_archive_bounded_rows_limit_l V collection hLimit hω hcf regular
      ωκ τκ lengthκ δX hΩ gΩ bounded graph hSuccessorOrdinal hSuccessor
      seedRange hullRange gapRange rowRange seedGraphRange hullGraphRange gapGraphRange
  have hRecursiveNext := js_thick_gap_archive_recursive_next_of_bounded_append_l V
    collection readRows hAppended hFullNext
  exact ⟨newRow, appended, readRows, hAppended, hFullNext, hInvariant, hRecursiveNext⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
