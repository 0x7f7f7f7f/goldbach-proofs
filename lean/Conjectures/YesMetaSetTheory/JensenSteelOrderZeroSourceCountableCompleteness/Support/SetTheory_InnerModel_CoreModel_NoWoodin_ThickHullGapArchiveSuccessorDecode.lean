import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapArchiveLimitInvariant

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

structure Js_thick_gap_archive_bounded_rows_d
    (I : kpair_convention_l.Interpretation M)
    (ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      rowFamily graphFamily rows : M.Domain) : Prop where
  ordinal : M.IsOrdinal length
  function : Fn0_d length rowFamily rows
  decode : ∀ α row, Rd_entry_d α row rows →
    ∃ stage G H B,
      Js_thick_gap_archive_row_d I ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily row stage G H B ∧
      (M.mem stage length ∨ stage = length) ∧
      M.mem G graphFamily ∧ M.mem H graphFamily ∧ M.mem B graphFamily ∧
      M.SuccessorOf stage α
  nested : ∀ α β rowα rowβ stageα Gα Hα Bα stageβ Gβ Hβ Bβ,
      M.mem α β →
      Rd_entry_d α rowα rows → Rd_entry_d β rowβ rows →
      Js_thick_gap_row_d rowα stageα Gα Hα Bα →
      Js_thick_gap_row_d rowβ stageβ Gβ Hβ Bβ →
      M.mem stageα stageβ ∧
      M.MemberSubset Gα Gβ ∧
      M.MemberSubset Hα Hβ ∧
      M.MemberSubset Bα Bβ

include V in
theoremₛ js_thick_gap_archive_bounded_rows_sequence_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      rowFamily graphFamily rows : M.Domain}
    (collection : Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      length seedFamily hullFamily gapFamily rowFamily graphFamily rows) :
    M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rows length := by
  exact ⟨collection.ordinal, (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) collection.function).1,
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) collection.function).2.1⟩

include V in
theoremₛ js_thick_gap_archive_bounded_rows_prefix_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      rowFamily graphFamily rows : M.Domain}
    (collection : Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      length seedFamily hullFamily gapFamily rowFamily graphFamily rows)
    (hLimit : M.IsLimitOrdinal length) :
    Js_thick_gap_archive_prefix_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily rowFamily graphFamily rows := by
  refine ⟨hLimit, collection.function, ?_, collection.nested⟩
  intro α row hrow
  obtain ⟨stage, G, H, B, hFull, hStageLe, hG, hH, hB, hSucc⟩ :=
    collection.decode α row hrow
  refine ⟨stage, G, H, B, hFull, ?_, hG, hH, hB, hSucc⟩
  rcases hStageLe with hStage | hStageEq
  · exact hStage
  · subst stage
    exact (js_thick_gap_successor_not_limit_l V hLimit.1 hSucc hLimit).elim

include V in
theoremₛ js_thick_gap_archive_row_extends_decode_l
    {I : kpair_convention_l.Interpretation M}
    {ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily : M.Domain}
    {earlier later stage₁ G₁ H₁ B₁ stage₂ G₂ H₂ B₂ : M.Domain}
    (h : Js_thick_gap_archive_row_extends_d I ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily earlier later)
    (code₁ : Js_thick_gap_row_d earlier stage₁ G₁ H₁ B₁)
    (code₂ : Js_thick_gap_row_d later stage₂ G₂ H₂ B₂) :
    M.mem stage₁ stage₂ ∧
    M.MemberSubset G₁ G₂ ∧
    M.MemberSubset H₁ H₂ ∧
    M.MemberSubset B₁ B₂ := by
  obtain ⟨s₁, g₁, h₁, b₁, s₂, g₂, h₂, b₂, row₁, row₂,
    hStage, hSeeds, hHulls, hGaps⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := js_thick_gap_row_unique_l row₁.code code₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ := js_thick_gap_row_unique_l row₂.code code₂
  refine ⟨hStage, ?_, ?_, ?_⟩
  · intro p hp
    obtain_dep ⟨a, ha, b, hb, hpair⟩ := row₁.archive.history.seeds.1 p hp
    obtain_dep ⟨q, hq, hqG⟩ := hSeeds a b ⟨p, hpair, hp⟩
    exact kpair_unique_l M (ZFC.models_zf_l V).1 hq hpair ▸ hqG
  · intro p hp
    obtain_dep ⟨a, ha, b, hb, hpair⟩ := row₁.archive.history.hulls.1 p hp
    obtain_dep ⟨q, hq, hqH⟩ := hHulls a b ⟨p, hpair, hp⟩
    exact kpair_unique_l M (ZFC.models_zf_l V).1 hq hpair ▸ hqH
  · intro p hp
    obtain_dep ⟨a, ha, b, hb, hpair⟩ := row₁.archive.history.gaps.1 p hp
    obtain_dep ⟨q, hq, hqB⟩ := hGaps a b ⟨p, hpair, hp⟩
    exact kpair_unique_l M (ZFC.models_zf_l V).1 hq hpair ▸ hqB

include V in
theoremₛ js_thick_gap_archive_bounded_rows_append_l
    {ω Ω δ τ X allowed T K Q g length successor
      seedFamily hullFamily gapFamily rowFamily graphFamily rows : M.Domain}
    (collection : Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      length seedFamily hullFamily gapFamily rowFamily graphFamily rows)
    (hSuccessorOrdinal : M.IsOrdinal successor)
    (hSuccessor : M.SuccessorOf successor length)
    (newRow stage G H B : M.Domain)
    (hNew : Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily newRow stage G H B)
    (hStage : M.SuccessorOf stage length)
    (hG : M.mem G graphFamily) (hH : M.mem H graphFamily) (hB : M.mem B graphFamily)
    (hNewRow : M.mem newRow rowFamily)
    (hExtends : ∀ α rowα, M.mem α length → Rd_entry_d α rowα rows →
      Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily rowα newRow) :
    ∃ appended,
      (∀ i x, Rd_entry_d i x appended ↔
        Rd_entry_d i x rows ∨ (i = length ∧ x = newRow)) ∧
      Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        successor seedFamily hullFamily gapFamily rowFamily graphFamily appended := by
  obtain ⟨appended, hAppended, read⟩ :=
    js_thick_gap_graph_append_l (ZF.modelsKP (ZFC.models_zf_l V)) collection.ordinal collection.function
      hSuccessorOrdinal hSuccessor hNewRow
  have hStageEq : stage = successor := Structure.SuccessorOf.eq (ZFC.models_zf_l V).1 hStage hSuccessor
  refine ⟨appended, read, ?_⟩
  refine {
    ordinal := hSuccessorOrdinal
    function := hAppended
    decode := ?_
    nested := ?_ }
  · intro α row hrow
    rcases (read α row).mp hrow with hold | ⟨hα, hrowEq⟩
    · obtain ⟨stageα, Gα, Hα, Bα, hFullα, hStageαLe, hGα, hHα, hBα, hSuccα⟩ :=
        collection.decode α row hold
      have hStageα : M.mem stageα successor := by
        rcases hStageαLe with hStageα | hStageαEq
        · exact (hSuccessor stageα).mpr (Or.inl hStageα)
        · subst stageα
          exact hSuccessor.predecessor_mem
      exact ⟨stageα, Gα, Hα, Bα, hFullα, Or.inl hStageα,
        hGα, hHα, hBα, hSuccα⟩
    · subst row
      subst α
      exact ⟨stage, G, H, B, hNew, Or.inr hStageEq, hG, hH, hB, hStage⟩
  · intro α β rowα rowβ stageα Gα Hα Bα stageβ Gβ Hβ Bβ hαβ
      hrowα hrowβ codeα codeβ
    rcases (read α rowα).mp hrowα with holdα | ⟨hα, hrowαEq⟩
    · rcases (read β rowβ).mp hrowβ with holdβ | ⟨hβ, hrowβEq⟩
      · exact collection.nested α β rowα rowβ stageα Gα Hα Bα stageβ Gβ Hβ Bβ
          hαβ holdα holdβ codeα codeβ
      · subst rowβ
        exact js_thick_gap_archive_row_extends_decode_l V
          (hExtends α rowα
            ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) collection.function).input_mem_of_pairMember holdα)
            holdα)
          codeα codeβ
    · rcases (read β rowβ).mp hrowβ with holdβ | ⟨hβ, hrowβEq⟩
      · subst rowα
        have hβlength : M.mem β length :=
          (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) collection.function).input_mem_of_pairMember holdβ
        have hlengthβ : M.mem length β := hα ▸ hαβ
        have hlengthlength : M.mem length length :=
          collection.ordinal.transitive β hβlength length hlengthβ
        exact (collection.ordinal.wellOrder.linear.irrefl length
          hlengthlength hlengthlength).elim
      · subst rowα
        subst rowβ
        subst α
        subst β
        exact (collection.ordinal.wellOrder.linear.irrefl length hαβ hαβ).elim

theoremₛ js_thick_gap_archive_bounded_rows_successor_extension_l
    {ω Ω δ κ τ X allowed T D K U Q g length successor previous
      seedFamily hullFamily gapFamily rowFamily graphFamily rows
      G H B base baseHull oldCode zero baseRow : M.Domain}
    (collection : Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      length seedFamily hullFamily gapFamily rowFamily graphFamily rows)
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
    ∃ newRow G' H' B' Γ J c,
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily newRow successor G' H' B' ∧
      (∀ α rowα, M.mem α length → Rd_entry_d α rowα rows →
        Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
          seedFamily hullFamily gapFamily rowα newRow) ∧
      (∀ i x, Rd_entry_d i x G' ↔ Rd_entry_d i x G ∨ (i = length ∧ x = Γ)) ∧
      (∀ i x, Rd_entry_d i x H' ↔ Rd_entry_d i x H ∨ (i = length ∧ x = J)) ∧
      (∀ i x, Rd_entry_d i x B' ↔ Rd_entry_d i x B ∨ (i = length ∧ x = c)) ∧
      Js_thick_gap_archive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily zero baseRow rows newRow ∧
      Js_thick_gap_archive_next_invariant_d V Ω Q δ zero baseRow rows newRow ∧
      M.mem newRow rowFamily ∧
      M.mem G' graphFamily ∧ M.mem H' graphFamily ∧ M.mem B' graphFamily := by
  obtain ⟨newRow, G', H', B', Γ, J, c, hNew, hExtendsOld, readG, readH, readB,
    _Γbase, _JbaseHull⟩ :=
    js_thick_gap_archive_successor_row_l V oldRow hω hcf regular ωΩ τΩ Ωκ δX top
      limit ΩX graph thickSpec defSpec hLengthSuccessor hSuccessorOrdinal hSuccessor
      baseRowEntry baseHullRow seedRange hullRange gapRange gΩ bounded cofinal
  have hExtendsAll : ∀ α rowα, M.mem α length → Rd_entry_d α rowα rows →
      Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily rowα newRow := by
    intro α rowα hα hrowα
    rcases (hLengthSuccessor α).mp hα with hαprevious | hαEq
    · obtain ⟨stageα, Gα, Hα, Bα, hFullα, _, _, _, _, _⟩ :=
        collection.decode α rowα hrowα
      have hNested := collection.nested α previous rowα oldCode stageα Gα Hα Bα
        length G H B hαprevious hrowα oldEntry hFullα.code oldRow.code
      have hToOld : Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
          seedFamily hullFamily gapFamily rowα oldCode :=
        ⟨stageα, Gα, Hα, Bα, length, G, H, B, hFullα, oldRow, hNested.1,
          fun i x hx => js_rd_entry_subset_l hNested.2.1 hx,
          fun i x hx => js_rd_entry_subset_l hNested.2.2.1 hx,
          fun i x hx => js_rd_entry_subset_l hNested.2.2.2 hx⟩
      exact js_thick_gap_archive_row_extends_trans_l hToOld hExtendsOld
    · have hαPrevious : α = previous := (ZFC.models_zf_l V).1.eq_of_same_members α previous hαEq
      subst α
      have hRow : rowα = oldCode :=
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) collection.function).1.2 previous rowα oldCode hrowα oldEntry
      exact hRow.symm ▸ hExtendsOld
  have hInitial : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rows length :=
    js_thick_gap_archive_bounded_rows_sequence_l V collection
  have hFullNext : Js_thick_gap_archive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily zero baseRow rows newRow := by
    refine ⟨length, successor, G', H', B', hInitial, hSuccessor, hNew, ?_,
      hExtendsAll, ?_⟩
    · intro hEmpty
      exact (hEmpty previous hLengthSuccessor.predecessor_mem).elim
    · intro hLimit
      exact (js_thick_gap_successor_not_limit_l V collection.ordinal hLengthSuccessor
        hLimit).elim
  have hEncoded := js_thick_gap_archive_next_encoded_of_full_l V hFullNext
  have hLeast : Js_thick_gap_archive_row_least_gap_d Ω Q newRow successor length G' H' B' :=
    js_thick_gap_archive_row_least_gap_of_row_l V hNew hSuccessor.predecessor_mem
  have hInvariant : Js_thick_gap_archive_next_invariant_d V Ω Q δ zero baseRow rows newRow := by
    refine ⟨hEncoded, ?_⟩
    intro len stage seeds hulls gaps hSequence hStage hCode
    obtain ⟨rfl, rfl, rfl, rfl⟩ := js_thick_gap_row_unique_l hCode hNew.code
    have hLengthEq : len = length := (ZFC.models_zf_l V).1.eq_of_same_members len length
      (fun x => (hSequence.2.2 x).trans (hInitial.2.2 x).symm)
    subst len
    exact hLeast
  exact ⟨newRow, G', H', B', Γ, J, c, hNew, hExtendsAll, readG, readH, readB,
    hFullNext, hInvariant,
    rowRange newRow successor G' H' B' hNew,
    seedGraphRange successor G' H' B' hNew.archive,
    hullGraphRange successor G' H' B' hNew.archive,
    gapGraphRange successor G' H' B' hNew.archive⟩

theoremₛ js_thick_gap_archive_bounded_rows_successor_l
    {ω Ω δ κ τ X allowed T D K U Q g length successor previous
      seedFamily hullFamily gapFamily rowFamily graphFamily rows
      G H B base baseHull oldCode zero baseRow : M.Domain}
    (collection : Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      length seedFamily hullFamily gapFamily rowFamily graphFamily rows)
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
      Js_thick_gap_archive_next_invariant_d V Ω Q δ zero baseRow rows newRow := by
  obtain ⟨newRow, G', H', B', Γ, J, c, hNew, hExtends, _readG, _readH, _readB,
    hFullNext, hInvariant, hNewRow, hG', hH', hB'⟩ :=
    js_thick_gap_archive_bounded_rows_successor_extension_l V collection oldRow oldEntry
      hω hcf regular ωΩ τΩ Ωκ δX top limit ΩX graph thickSpec defSpec
      hLengthSuccessor hSuccessorOrdinal hSuccessor baseRowEntry baseHullRow
      seedRange hullRange gapRange gΩ bounded cofinal rowRange seedGraphRange
      hullGraphRange gapGraphRange
  obtain ⟨appended, readRows, hAppended⟩ :=
    js_thick_gap_archive_bounded_rows_append_l V collection hSuccessorOrdinal hSuccessor
      newRow successor G' H' B' hNew hSuccessor hG' hH' hB' hNewRow hExtends
  exact ⟨newRow, appended, readRows, hAppended, hFullNext, hInvariant⟩

theoremₛ js_thick_gap_archive_bounded_rows_limit_l
    {ω Ω δ κ τ X allowed T D K Q g length successor
      seedFamily hullFamily gapFamily rowFamily graphFamily rows zero baseRow : M.Domain}
    (collection : Js_thick_gap_archive_bounded_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      length seedFamily hullFamily gapFamily rowFamily graphFamily rows)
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
      Js_thick_gap_archive_next_invariant_d V Ω Q δ zero baseRow rows newRow := by
  have hPrefix : Js_thick_gap_archive_prefix_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily rowFamily graphFamily rows :=
    js_thick_gap_archive_bounded_rows_prefix_l V collection hLimit
  obtain ⟨newRow, hFullNext, hInvariant⟩ :=
    js_thick_gap_archive_limit_next_invariant_l V hPrefix hω hcf regular ωκ τκ lengthκ
      δX hΩ gΩ bounded graph hSuccessorOrdinal hSuccessor seedRange hullRange gapRange
  have hFullNextKeep := hFullNext
  obtain ⟨len, stage, G, H, B, hInitial, hStage, hNew, _hZero, hExtends, _hLimitColumns⟩ :=
    hFullNext
  have hLengthEq : len = length := (ZFC.models_zf_l V).1.eq_of_same_members len length
    (fun x => (hInitial.2.2 x).trans
      ((js_thick_gap_archive_bounded_rows_sequence_l V collection).2.2 x).symm)
  subst len
  obtain ⟨appended, readRows, hAppended⟩ :=
    js_thick_gap_archive_bounded_rows_append_l V collection hSuccessorOrdinal hSuccessor
      newRow stage G H B hNew hStage
      (seedGraphRange stage G H B hNew.archive)
      (hullGraphRange stage G H B hNew.archive)
      (gapGraphRange stage G H B hNew.archive)
      (rowRange newRow stage G H B hNew) hExtends
  exact ⟨newRow, appended, readRows, hAppended, hFullNextKeep, hInvariant⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
