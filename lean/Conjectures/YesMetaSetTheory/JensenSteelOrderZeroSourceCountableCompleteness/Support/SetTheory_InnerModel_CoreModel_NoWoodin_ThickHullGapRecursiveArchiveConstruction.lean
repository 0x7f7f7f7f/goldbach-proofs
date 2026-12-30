import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapRecursivePrefixDecoding

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)
variable (hE : Extensional M)

def js_thick_gap_archive_recursive_bounded_env
    (δ zero baseRow rowFamily graphFamily : M.Domain) : Env M 5 :=
  ⟨fun i => [δ, zero, baseRow, rowFamily, graphFamily].get i, fun _ => graphFamily⟩

private theoremₛ js_thick_gap_archive_recursive_bounded_read_l
    (δ zero baseRow rowFamily graphFamily initial nextRow : M.Domain) :
    js_thick_gap_archive_next_bounded_encoded_s.denote
      (js_thick_gap_archive_recursive_bounded_env δ zero baseRow rowFamily graphFamily)
      initial nextRow ↔
    Js_thick_gap_archive_next_bounded_encoded_d V δ zero baseRow rowFamily graphFamily
      initial nextRow := by
  let ρ := js_thick_gap_archive_recursive_bounded_env δ zero baseRow rowFamily graphFamily
  have read := js_thick_gap_archive_next_bounded_encoded_s_denote_l V ρ initial nextRow
  have h0 : ρ.bound 0 = δ := by rfl
  have h1 : ρ.bound 1 = zero := by rfl
  have h2 : ρ.bound 2 = baseRow := by rfl
  have h3 : ρ.bound 3 = rowFamily := by rfl
  have h4 : ρ.bound 4 = graphFamily := by rfl
  rw [h0, h1, h2, h3, h4] at read
  exact read

include V in
theoremₛ js_thick_gap_archive_bounded_rows_of_bounded_encoded_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow F : M.Domain}
    (hLength : M.IsOrdinal length)
    (hF : M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (js_thick_gap_archive_next_bounded_encoded_s.denote
        (js_thick_gap_archive_recursive_bounded_env δ zero baseRow rowFamily graphFamily))
      F length)
    (rowReflect : ∀ row stage G H B,
      Js_thick_gap_archive_row_code_d row stage G H B →
      M.mem row rowFamily →
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily row stage G H B) :
    Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily rowFamily graphFamily F := by
  let ρ := js_thick_gap_archive_recursive_bounded_env δ zero baseRow rowFamily graphFamily
  have read initial nextRow :
      js_thick_gap_archive_next_bounded_encoded_s.denote ρ initial nextRow ↔
        Js_thick_gap_archive_next_bounded_encoded_d V δ zero baseRow rowFamily graphFamily
          initial nextRow :=
    js_thick_gap_archive_recursive_bounded_read_l V δ zero baseRow rowFamily graphFamily
      initial nextRow
  have hFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) F length rowFamily := by
    refine ⟨hF.1.2.1, hF.1.2.2, ?_⟩
    intro i hi
    obtain ⟨row, hrow⟩ := (hF.1.2.2 i).mp hi
    obtain ⟨initial, hRestriction, hNext⟩ := hF.2 i hi row hrow
    obtain ⟨_, hBounds⟩ := (read initial row).mp hNext
    obtain ⟨len', stage', G', H', B', hSeq', hSucc', hCode',
        hRowBound, hG', hH', hB'⟩ := hBounds
    exact ⟨row, hRowBound, hrow⟩
  refine {
    ordinal := hLength
    function := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hFunction
    decode := ?_
    nested := ?_ }
  · intro α row hrow
    have hα : M.mem α length := (hF.1.2.2 α).mpr ⟨row, hrow⟩
    obtain ⟨initial, hRestriction, hNext⟩ := hF.2 α hα row hrow
    obtain ⟨hEncoded, hBounds⟩ := (read initial row).mp hNext
    obtain ⟨len', stage', G', H', B', hSeq', hSucc', hCode',
        hRowBound, hG', hH', hB'⟩ := hBounds
    obtain ⟨len, stage, G, H, B, hSeq, hSucc, hCode, hZero, hExtends, hLimit⟩ :=
      hEncoded
    have hLen' : len' = len := (ZFC.models_zf_l V).1.eq_of_same_members _ _
      (fun x => (hSeq'.2.2 x).trans (hSeq.2.2 x).symm)
    subst len'
    obtain ⟨hStageEq, hSeedEq, hHullEq, hGapEq⟩ :=
      js_thick_gap_row_unique_l hCode' hCode
    subst stage'
    subst G'
    subst H'
    subst B'
    have hPrefix := hF.1.restriction hα hRestriction
    have hLen : len = α := (ZFC.models_zf_l V).1.eq_of_same_members _ _
      (fun x => (hSeq.2.2 x).trans (hPrefix.2.2 x).symm)
    have hSuccα : M.SuccessorOf stage α := hLen ▸ hSucc
    have hFull := rowReflect row stage G H B hCode hRowBound
    exact ⟨stage, G, H, B, hFull,
      js_thick_gap_archive_successor_stage_bound_l V hLength α stage hα hSuccα,
      hG', hH', hB', hSuccα⟩
  · intro α β rowα rowβ stageα Gα Hα Bα stageβ Gβ Hβ Bβ hαβ
      hrowα hrowβ codeα codeβ
    have hβ : M.mem β length := (hF.1.2.2 β).mpr ⟨rowβ, hrowβ⟩
    obtain ⟨initial, hRestriction, hNext⟩ := hF.2 β hβ rowβ hrowβ
    obtain ⟨hEncoded, _⟩ := (read initial rowβ).mp hNext
    obtain ⟨len, stage, seeds, hulls, gaps, hSeq, hSucc, hCode,
        hZero, hExtends, hLimit⟩ := hEncoded
    have hPrefix := hF.1.restriction hβ hRestriction
    have hLen : len = β := (ZFC.models_zf_l V).1.eq_of_same_members _ _
      (fun x => (hSeq.2.2 x).trans (hPrefix.2.2 x).symm)
    have hrowαInitial : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial :=
      (hRestriction.2 α rowα).mpr ⟨hLen.symm ▸ hαβ, hrowα⟩
    obtain ⟨sα, gα, hα, bα, sβ, gβ, hβ, bβ, codeα', codeβ',
        hStage, hSeeds, hHulls, hGaps⟩ :=
      hExtends α rowα (hLen.symm ▸ hαβ) hrowαInitial
    have hRowαBound : M.mem rowα rowFamily :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hFunction)).output_mem_of_pairMember hrowα
    have hRowβBound : M.mem rowβ rowFamily :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hFunction)).output_mem_of_pairMember hrowβ
    have hFullα := rowReflect rowα sα gα hα bα codeα' hRowαBound
    have hFullβ := rowReflect rowβ sβ gβ hβ bβ codeβ' hRowβBound
    exact js_thick_gap_archive_row_extends_decode_l V
      ⟨sα, gα, hα, bα, sβ, gβ, hβ, bβ, hFullα, hFullβ,
        hStage, hSeeds, hHulls, hGaps⟩ codeα codeβ

include V in
theoremₛ js_thick_gap_archive_recursive_next_of_bounded_encoded_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow initial nextRow : M.Domain}
    (hPrefix : M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (js_thick_gap_archive_next_bounded_encoded_s.denote
        (js_thick_gap_archive_recursive_bounded_env δ zero baseRow rowFamily graphFamily))
      initial length)
    (hNext : Js_thick_gap_archive_next_bounded_encoded_d V δ zero baseRow
      rowFamily graphFamily initial nextRow)
    (rowReflect : ∀ row stage G H B,
      Js_thick_gap_archive_row_code_d row stage G H B →
      M.mem row rowFamily →
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily row stage G H B) :
    Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily rowFamily graphFamily zero baseRow initial nextRow := by
  let ρ := js_thick_gap_archive_recursive_bounded_env δ zero baseRow rowFamily graphFamily
  have read initial nextRow :
      js_thick_gap_archive_next_bounded_encoded_s.denote ρ initial nextRow ↔
        Js_thick_gap_archive_next_bounded_encoded_d V δ zero baseRow rowFamily graphFamily
          initial nextRow :=
    js_thick_gap_archive_recursive_bounded_read_l V δ zero baseRow rowFamily graphFamily
      initial nextRow
  have hCollection := js_thick_gap_archive_bounded_rows_of_bounded_encoded_l V
    hPrefix.1.1 hPrefix rowReflect
  obtain ⟨hEncoded, hBounds⟩ := hNext
  obtain ⟨len', stage', seeds', hulls', gaps', hSeq', hSucc', hCode',
      hRowBound, hSeedBound, hHullBound, hGapBound⟩ := hBounds
  obtain ⟨len, stage, seeds, hulls, gaps, hSeq, hSucc, hCode,
      hZero, hExtends, hLimit⟩ := hEncoded
  have hLen' : len' = len := (ZFC.models_zf_l V).1.eq_of_same_members _ _
    (fun x => (hSeq'.2.2 x).trans (hSeq.2.2 x).symm)
  subst len'
  obtain ⟨hStageEq, hSeedEq, hHullEq, hGapEq⟩ :=
    js_thick_gap_row_unique_l hCode' hCode
  subst stage'
  subst seeds'
  subst hulls'
  subst gaps'
  have hFull := rowReflect nextRow stage seeds hulls gaps hCode hRowBound
  have hLen : len = length := (ZFC.models_zf_l V).1.eq_of_same_members _ _
    (fun x => (hSeq.2.2 x).trans (hPrefix.1.2.2 x).symm)
  subst len
  refine ⟨length, stage, seeds, hulls, gaps, {
    sequence := hSeq
    successor := hSucc
    row := hFull
    rowBound := hRowBound
    seedBound := hSeedBound
    hullBound := hHullBound
    gapBound := hGapBound
    full := ?_ }⟩
  refine ⟨length, stage, seeds, hulls, gaps, hSeq, hSucc, hFull, hZero, ?_, ?_⟩
  · intro α rowα hα hPair
    obtain ⟨stageα, Gα, Hα, Bα, stageη, Gη, Hη, Bη, codeα, codeη,
        hStage, hSeeds, hHulls, hGaps⟩ := hExtends α rowα hα hPair
    have hRowαBound : M.mem rowα rowFamily :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hCollection.function).output_mem_of_pairMember hPair
    have hFullα := rowReflect rowα stageα Gα Hα Bα codeα hRowαBound
    obtain ⟨hStageEq, hSeedsEq, hHullsEq, hGapsEq⟩ := js_thick_gap_row_unique_l codeη hCode
    subst stageη
    subst Gη
    subst Hη
    subst Bη
    exact ⟨stageα, Gα, Hα, Bα, stage, seeds, hulls, gaps, hFullα, hFull,
      hStage, hSeeds, hHulls, hGaps⟩
  · intro hLimitOrdinal
    have hPrefixStructure := js_thick_gap_archive_bounded_rows_prefix_l V
      hCollection hLimitOrdinal
    obtain ⟨oldG, oldH, oldB, oldArchive, readG, readH, readB⟩ :=
      js_thick_gap_archive_limit_seed_archive_l V hPrefixStructure
    obtain ⟨oldSeeds, oldHulls, oldGaps, A, J, c, readG', readH', readB',
        readA, seedColumns, hullColumns, gapColumns⟩ :=
      hLimit ((js_thick_gap_limit_ordinal_iff_l).mpr hLimitOrdinal)
    have oldGExt : ∀ i x, Rd_entry_d i x oldSeeds ↔ Rd_entry_d i x oldG := by
      intro i x
      rw [seedColumns i x, readG i x]
      constructor
      · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hPair, codeα, hx⟩
        obtain ⟨stageη, Gη, Hη, Bη, hFullη, hStageη, hGη, hHη, hBη, hSuccη⟩ :=
          hCollection.decode α rowα hPair
        obtain ⟨hStageEq, hSeedEq, hHullEq, hGapEq⟩ :=
          js_thick_gap_row_unique_l hFullη.code codeα
        subst stageα
        subst Gα
        subst Hα
        subst Bα
        exact ⟨α, rowα, stageη, Gη, Hη, Bη, hPair, hFullη.code, hGη, hx⟩
      · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hPair, codeα, hGα, hx⟩
        have hα : M.mem α length :=
          (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hCollection.function).input_mem_of_pairMember hPair
        exact ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hPair, codeα, hx⟩
    have oldHExt : ∀ i x, Rd_entry_d i x oldHulls ↔ Rd_entry_d i x oldH := by
      intro i x
      rw [hullColumns i x, readH i x]
      constructor
      · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hPair, codeα, hx⟩
        obtain ⟨stageη, Gη, Hη, Bη, hFullη, hStageη, hGη, hHη, hBη, hSuccη⟩ :=
          hCollection.decode α rowα hPair
        obtain ⟨hStageEq, hSeedEq, hHullEq, hGapEq⟩ :=
          js_thick_gap_row_unique_l hFullη.code codeα
        subst stageα
        subst Gα
        subst Hα
        subst Bα
        exact ⟨α, rowα, stageη, Gη, Hη, Bη, hPair, hFullη.code, hHη, hx⟩
      · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hPair, codeα, hHα, hx⟩
        have hα : M.mem α length :=
          (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hCollection.function).input_mem_of_pairMember hPair
        exact ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hPair, codeα, hx⟩
    have oldBExt : ∀ i x, Rd_entry_d i x oldGaps ↔ Rd_entry_d i x oldB := by
      intro i x
      rw [gapColumns i x, readB i x]
      constructor
      · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hPair, codeα, hx⟩
        obtain ⟨stageη, Gη, Hη, Bη, hFullη, hStageη, hGη, hHη, hBη, hSuccη⟩ :=
          hCollection.decode α rowα hPair
        obtain ⟨hStageEq, hSeedEq, hHullEq, hGapEq⟩ :=
          js_thick_gap_row_unique_l hFullη.code codeα
        subst stageα
        subst Gα
        subst Hα
        subst Bα
        exact ⟨α, rowα, stageη, Gη, Hη, Bη, hPair, hFullη.code, hBη, hx⟩
      · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hPair, codeα, hBα, hx⟩
        have hα : M.mem α length :=
          (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hCollection.function).input_mem_of_pairMember hPair
        exact ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hPair, codeα, hx⟩
    have readA' : ∀ x, M.mem x A ↔ M.mem x δ ∧
        ∀ i C, Rd_entry_d i C oldG → M.mem x C := by
      intro x
      constructor
      · intro hx
        obtain ⟨hxδ, hall⟩ := (readA x).mp hx
        refine ⟨hxδ, ?_⟩
        intro i C hC
        exact hall i C ((oldGExt i C).mpr hC)
      · intro hx
        apply (readA x).mpr
        refine ⟨hx.1, ?_⟩
        intro i C hC
        exact hx.2 i C ((oldGExt i C).mp hC)
    refine ⟨oldG, oldH, oldB, A, J, c, oldArchive, ?_, ?_, ?_, readA',
      (fun i x => (oldGExt i x).symm.trans (seedColumns i x)),
      (fun i x => (oldHExt i x).symm.trans (hullColumns i x)),
      (fun i x => (oldBExt i x).symm.trans (gapColumns i x))⟩
    · intro i x
      rw [readG' i x, oldGExt i x]
    · intro i x
      rw [readH' i x, oldHExt i x]
    · intro i x
      rw [readB' i x, oldBExt i x]

include V in
theoremₛ js_thick_gap_archive_recursive_of_bounded_encoded_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow F : M.Domain}
    (hLength : M.IsOrdinal length)
    (hF : M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (js_thick_gap_archive_next_bounded_encoded_s.denote
        (js_thick_gap_archive_recursive_bounded_env δ zero baseRow rowFamily graphFamily))
      F length)
    (rowReflect : ∀ row stage G H B,
      Js_thick_gap_archive_row_code_d row stage G H B →
      M.mem row rowFamily →
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily row stage G H B) :
    M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (fun initial nextRow => Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X
        allowed T K Q g seedFamily hullFamily gapFamily rowFamily graphFamily
        zero baseRow initial nextRow) F length := by
  let ρ := js_thick_gap_archive_recursive_bounded_env δ zero baseRow rowFamily graphFamily
  have read initial nextRow :
      js_thick_gap_archive_next_bounded_encoded_s.denote ρ initial nextRow ↔
        Js_thick_gap_archive_next_bounded_encoded_d V δ zero baseRow rowFamily graphFamily
          initial nextRow :=
    js_thick_gap_archive_recursive_bounded_read_l V δ zero baseRow rowFamily graphFamily
      initial nextRow
  refine ⟨hF.1, ?_⟩
  intro i hi row hrow
  obtain ⟨initial, hRestriction, hNext⟩ := hF.2 i hi row hrow
  have hPrefix : M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (js_thick_gap_archive_next_bounded_encoded_s.denote ρ) initial i := by
    refine ⟨hF.1.restriction hi hRestriction, ?_⟩
    intro j hj x hx
    obtain ⟨s, hs, hnext⟩ :=
      hF.2 j (hF.1.1.transitive i hi j hj) x ((hRestriction.2 j x).mp hx).2
    have hsInitial : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s initial j :=
      ⟨hs.left, fun k y => by
        constructor
        · intro hks
          obtain ⟨hkj, hkF⟩ := (hs.2 k y).mp hks
          have hki : M.mem k i := (hF.1.1.mem hi).transitive j hj k hkj
          exact ⟨hkj, (hRestriction.2 k y).mpr ⟨hki, hkF⟩⟩
        · rintro ⟨hkj, hky⟩
          obtain ⟨hki, hkF⟩ := (hRestriction.2 k y).mp hky
          exact (hs.2 k y).mpr ⟨hkj, hkF⟩⟩
    exact ⟨s, hsInitial, hnext⟩
  have hSemanticNext := js_thick_gap_archive_recursive_next_of_bounded_encoded_l V
    hPrefix ((read initial row).mp hNext) rowReflect
  exact ⟨initial, hRestriction, hSemanticNext⟩

include V in
theoremₛ js_thick_gap_archive_recursive_zero_l
    {ω Ω δ τ X allowed T K Q g zero one seedFamily hullFamily gapFamily
      rowFamily graphFamily initial baseRow G H B : M.Domain}
    (hEmpty : ∀ x, ¬ M.mem x zero)
    (hOne : M.SuccessorOf one zero)
    (hBaseRow : Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily baseRow one G H B)
    (hInitial : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) initial zero)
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
    Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily rowFamily graphFamily zero baseRow initial baseRow := by
  have hRowBound := rowRange baseRow one G H B hBaseRow
  have hSeedBound := seedGraphRange one G H B hBaseRow.archive
  have hHullBound := hullGraphRange one G H B hBaseRow.archive
  have hGapBound := gapGraphRange one G H B hBaseRow.archive
  refine ⟨zero, one, G, H, B, {
    sequence := hInitial
    successor := hOne
    row := hBaseRow
    rowBound := hRowBound
    seedBound := hSeedBound
    hullBound := hHullBound
    gapBound := hGapBound
    full := ?_ }⟩
  refine ⟨zero, one, G, H, B, hInitial, hOne, hBaseRow, ?_, ?_, ?_⟩
  · intro _
    rfl
  · intro α _ hα
    exact (hEmpty α hα).elim
  · intro hLim
    obtain ⟨x, hx⟩ := hLim.2.1
    exact (hEmpty x hx).elim

include V in
theoremₛ js_thick_gap_archive_recursive_construction_consumer_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow F : M.Domain}
    (hLength : M.IsOrdinal length)
    (hF : M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (fun initial nextRow => Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X
        allowed T K Q g seedFamily hullFamily gapFamily rowFamily graphFamily
        zero baseRow initial nextRow) F length) :
    Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily rowFamily graphFamily F ∧
    Js_thick_gap_archive_prefix_invariant_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω Q length F ∧
    (∀ i j rowᵢ rowⱼ, M.mem i j → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i rowᵢ F →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j rowⱼ F →
      Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily rowᵢ rowⱼ) ∧
    (∀ i j rowᵢ rowⱼ, M.mem i j → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i rowᵢ F →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j rowⱼ F →
      ∃ stageᵢ Gᵢ Hᵢ Bᵢ stageⱼ Gⱼ Hⱼ Bⱼ,
        Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
          seedFamily hullFamily gapFamily rowᵢ stageᵢ Gᵢ Hᵢ Bᵢ ∧
        Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
          seedFamily hullFamily gapFamily rowⱼ stageⱼ Gⱼ Hⱼ Bⱼ ∧
        (∀ Aᵢ Aⱼ, Rd_entry_d i Aᵢ Gᵢ → Rd_entry_d j Aⱼ Gⱼ →
          M.MemberSubset Aⱼ Aᵢ) ∧
        (∀ bᵢ bⱼ, Rd_entry_d i bᵢ Bᵢ → Rd_entry_d j bⱼ Bⱼ →
          M.mem bᵢ bⱼ)) := by
  have hRows := js_thick_gap_archive_recursive_bounded_rows_l V hLength hF
  refine ⟨hRows, ?_, ?_, ?_⟩
  · intro i row hrow
    obtain ⟨stage, G, H, B, hFull, hStageBound, hG, hH, hB, hSucc⟩ :=
      hRows.decode i row hrow
    obtain ⟨hCode, A, J, c, hA, hJ, hc, cΩ, cJ, cOutside, cFirst⟩ :=
      js_thick_gap_archive_row_least_gap_of_row_l V hFull hSucc.predecessor_mem
    exact ⟨stage, G, H, B, A, J, c, hCode, hSucc,
      hA, hJ, hc, cΩ, cJ, cOutside, cFirst⟩
  · intro i j rowᵢ rowⱼ hij hrowᵢ hrowⱼ
    obtain ⟨stageᵢ, Gᵢ, Hᵢ, Bᵢ, hFullᵢ, hStageᵢ, hGᵢ, hHᵢ, hBᵢ, hSuccᵢ⟩ :=
      hRows.decode i rowᵢ hrowᵢ
    obtain ⟨stageⱼ, Gⱼ, Hⱼ, Bⱼ, hFullⱼ, hStageⱼ, hGⱼ, hHⱼ, hBⱼ, hSuccⱼ⟩ :=
      hRows.decode j rowⱼ hrowⱼ
    have hNested := hRows.nested i j rowᵢ rowⱼ stageᵢ Gᵢ Hᵢ Bᵢ stageⱼ Gⱼ Hⱼ Bⱼ
      hij hrowᵢ hrowⱼ hFullᵢ.code hFullⱼ.code
    exact ⟨stageᵢ, Gᵢ, Hᵢ, Bᵢ, stageⱼ, Gⱼ, Hⱼ, Bⱼ, hFullᵢ, hFullⱼ, hNested.1,
      fun i x hx => js_rd_entry_subset_l hNested.2.1 hx,
      fun i x hx => js_rd_entry_subset_l hNested.2.2.1 hx,
      fun i x hx => js_rd_entry_subset_l hNested.2.2.2 hx⟩
  · intro i j rowᵢ rowⱼ hij hrowᵢ hrowⱼ
    obtain ⟨stageᵢ, Gᵢ, Hᵢ, Bᵢ, hFullᵢ, hStageᵢ, hGᵢ, hHᵢ, hBᵢ, hSuccᵢ⟩ :=
      hRows.decode i rowᵢ hrowᵢ
    obtain ⟨stageⱼ, Gⱼ, Hⱼ, Bⱼ, hFullⱼ, hStageⱼ, hGⱼ, hHⱼ, hBⱼ, hSuccⱼ⟩ :=
      hRows.decode j rowⱼ hrowⱼ
    have hNested := hRows.nested i j rowᵢ rowⱼ stageᵢ Gᵢ Hᵢ Bᵢ stageⱼ Gⱼ Hⱼ Bⱼ
      hij hrowᵢ hrowⱼ hFullᵢ.code hFullⱼ.code
    refine ⟨stageᵢ, Gᵢ, Hᵢ, Bᵢ, stageⱼ, Gⱼ, Hⱼ, Bⱼ, hFullᵢ, hFullⱼ, ?_, ?_⟩
    · intro Aᵢ Aⱼ hAᵢ hAⱼ
      exact js_thick_gap_seed_archive_decreasing_l V hFullⱼ.archive i j Aᵢ Aⱼ hij
        (js_rd_entry_subset_l hNested.2.1 hAᵢ) hAⱼ
    · intro bᵢ bⱼ hbᵢ hbⱼ
      exact hFullⱼ.archive.history.increasing i j bᵢ bⱼ hij
        (js_rd_entry_subset_l hNested.2.2.2 hbᵢ) hbⱼ

include V in
theoremₛ js_thick_gap_archive_recursive_construction_l
    (CM : M.Models ZFC)
    {ω Ω δ κ τ X allowed T D K U Q g length zero one baseRow
      seedFamily hullFamily gapFamily rowFamily graphFamily G₀ H₀ B₀ : M.Domain}
    (hω : M.IsOmega ω) (hLength : M.IsOrdinal length) (hκ : M.IsOrdinal κ)
    (lengthκ : M.mem length κ) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (δX : M.MemberSubset δ X) (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed X)
    (limitΩ : M.IsLimitOrdinal Ω) (ΩX : M.MemberSubset Ω X)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hEmptyZero : ∀ x, ¬ M.mem x zero)
    (hOne : M.SuccessorOf one zero)
    (hBaseRow : Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily baseRow one G₀ H₀ B₀)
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
      M.mem gaps graphFamily)
    (rowReflect : ∀ row stage seeds hulls gaps,
      Js_thick_gap_archive_row_code_d row stage seeds hulls gaps →
      M.mem row rowFamily →
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily row stage seeds hulls gaps) :
    ∃ F,
      M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
        (fun initial nextRow => Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X
          allowed T K Q g seedFamily hullFamily gapFamily rowFamily graphFamily
          zero baseRow initial nextRow) F length ∧
      Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
        seedFamily hullFamily gapFamily rowFamily graphFamily F ∧
      Js_thick_gap_archive_prefix_invariant_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω Q length F ∧
      (∀ i j rowᵢ rowⱼ, M.mem i j → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i rowᵢ F →
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j rowⱼ F →
        Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
          seedFamily hullFamily gapFamily rowᵢ rowⱼ) ∧
      (∀ i j rowᵢ rowⱼ, M.mem i j → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i rowᵢ F →
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j rowⱼ F →
        ∃ stageᵢ Gᵢ Hᵢ Bᵢ stageⱼ Gⱼ Hⱼ Bⱼ,
          Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
            seedFamily hullFamily gapFamily rowᵢ stageᵢ Gᵢ Hᵢ Bᵢ ∧
          Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
            seedFamily hullFamily gapFamily rowⱼ stageⱼ Gⱼ Hⱼ Bⱼ ∧
          (∀ Aᵢ Aⱼ, Rd_entry_d i Aᵢ Gᵢ → Rd_entry_d j Aⱼ Gⱼ →
            M.MemberSubset Aⱼ Aᵢ) ∧
          (∀ bᵢ bⱼ, Rd_entry_d i bᵢ Bᵢ → Rd_entry_d j bⱼ Bⱼ →
            M.mem bᵢ bⱼ)) := by
  let ρ := js_thick_gap_archive_recursive_bounded_env δ zero baseRow rowFamily graphFamily
  have read initial nextRow :
      js_thick_gap_archive_next_bounded_encoded_s.denote ρ initial nextRow ↔
        Js_thick_gap_archive_next_bounded_encoded_d V δ zero baseRow rowFamily graphFamily
          initial nextRow :=
    js_thick_gap_archive_recursive_bounded_read_l V δ zero baseRow rowFamily graphFamily
      initial nextRow
  have ωκ : M.mem ω κ := Ωκ ω ωΩ
  have τκ : M.mem τ κ := Ωκ τ τΩ
  have stepφ : ∀ i initial, M.mem i length →
      M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (js_thick_gap_archive_next_bounded_encoded_s.denote ρ)
        initial i →
      ∃ nextRow, js_thick_gap_archive_next_bounded_encoded_s.denote ρ initial nextRow := by
    intro i initial hi hPrefix
    have hCollection := js_thick_gap_archive_bounded_rows_of_bounded_encoded_l V
      hPrefix.1.1 hPrefix rowReflect
    rcases js_thick_gap_ordinal_cases_l (ZFC.models_zf_l V) hPrefix.1.1 with hZero |
        ⟨previous, hLengthSuccessor⟩ | hLimit
    · have hiZero : i = zero := (ZFC.models_zf_l V).1.eq_of_same_members _ _ (fun x => by
        constructor
        · intro hx
          exact (hZero x hx).elim
        · intro hx
          exact (hEmptyZero x hx).elim)
      subst i
      have hRecursiveNext := js_thick_gap_archive_recursive_zero_l V hEmptyZero hOne
        hBaseRow hPrefix.1 rowRange seedGraphRange hullGraphRange gapGraphRange
      exact ⟨baseRow,
        (read initial baseRow).mpr
          (js_thick_gap_archive_recursive_next_bounded_encoded_l V hRecursiveNext)⟩
    · obtain ⟨oldCode, hOldEntry⟩ := (hPrefix.1.2.2 previous).mp
        hLengthSuccessor.predecessor_mem
      obtain ⟨stage, G, H, B, hOldRow, hStageBound, hG, hH, hB, hOldSucc⟩ :=
        hCollection.decode previous oldCode hOldEntry
      have hStageEq : stage = i := Structure.SuccessorOf.eq (ZFC.models_zf_l V).1 hOldSucc hLengthSuccessor
      subst stage
      obtain ⟨base, hBase⟩ := hOldRow.archive.history.seeds.2.1 previous
        hLengthSuccessor.predecessor_mem
      obtain ⟨baseHull, hBaseHull⟩ := hOldRow.archive.history.hulls.2.1 previous
        hLengthSuccessor.predecessor_mem
      obtainₛ successor, hSuccessor := ⟪succₛ(i)⟫ via (ZFC.models_zf_l V)
      have hSuccessorOrdinal := KP.successor_isOrdinal (ZF.modelsKP (ZFC.models_zf_l V)) hPrefix.1.1 hSuccessor
      obtain ⟨newRow, appended, readRows, hAppended, hFullNext, hInvariant⟩ :=
        js_thick_gap_archive_bounded_rows_successor_l V hCollection hOldRow hOldEntry
          hω hcf regular ωΩ τΩ Ωκ δX top limitΩ ΩX graph thickSpec defSpec
          hLengthSuccessor hSuccessorOrdinal hSuccessor hBase.2 hBaseHull.2
          seedRange hullRange gapRange gΩ bounded cofinal rowRange seedGraphRange
          hullGraphRange gapGraphRange
      have hRecursiveNext := js_thick_gap_archive_recursive_next_of_bounded_append_l V
        hCollection readRows hAppended hFullNext
      exact ⟨newRow,
        (read initial newRow).mpr
          (js_thick_gap_archive_recursive_next_bounded_encoded_l V hRecursiveNext)⟩
    · obtainₛ successor, hSuccessor := ⟪succₛ(i)⟫ via (ZFC.models_zf_l V)
      have hSuccessorOrdinal := KP.successor_isOrdinal (ZF.modelsKP (ZFC.models_zf_l V)) hPrefix.1.1 hSuccessor
      have hiκ : M.mem i κ := hκ.transitive length lengthκ i hi
      obtain ⟨newRow, appended, readRows, hAppended, hFullNext, hInvariant⟩ :=
        js_thick_gap_archive_bounded_rows_limit_l V hCollection hLimit
          hω hcf regular ωκ τκ hiκ δX limitΩ.1 gΩ bounded graph
          hSuccessorOrdinal hSuccessor seedRange hullRange gapRange rowRange
          seedGraphRange hullGraphRange gapGraphRange
      have hRecursiveNext := js_thick_gap_archive_recursive_next_of_bounded_append_l V
        hCollection readRows hAppended hFullNext
      exact ⟨newRow,
        (read initial newRow).mpr
          (js_thick_gap_archive_recursive_next_bounded_encoded_l V hRecursiveNext)⟩
  obtain ⟨F, hF⟩ := ZFC.transfinite_dependent_choice_l
    (I := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))) CM hω hLength js_thick_gap_archive_next_bounded_encoded_s ρ stepφ
  have hSemanticF := js_thick_gap_archive_recursive_of_bounded_encoded_l V hLength hF rowReflect
  have hConsumer :=
    js_thick_gap_archive_recursive_construction_consumer_l V hLength hSemanticF
  exact ⟨F, And.intro hSemanticF hConsumer⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
