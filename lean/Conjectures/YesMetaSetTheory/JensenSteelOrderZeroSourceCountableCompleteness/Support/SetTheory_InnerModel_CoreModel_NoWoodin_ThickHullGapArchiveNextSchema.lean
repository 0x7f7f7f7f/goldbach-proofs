import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapTransfiniteSeedArchive
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax

/-! # 4.31 档案后继关系的一阶矩阵模式

本模块把已经存在的三层有序对行编码、序列限制、三张图的逐行扩展以及极限三列并
写成实际的一阶模式。完整的 `Js_thick_gap_history_d` 与
`Js_thick_gap_seed_archive_d.step` 暂不塞进行编码；因此这里的关系是原
`Js_thick_gap_archive_next_d` 的编码矩阵投影，而不是-full-archive 断言。

三个实际生产器分别证明初始行、后继细化行和极限交行满足该矩阵。最后的依赖选择
定理直接使用本文件的 `BinarySchema`，不再接收 satisfiability equivalence 作为输入。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)
variable (hE : Extensional M)

/-- 三层有序对的实际一阶行解码。 -/
set_predicate Js_thick_gap_archive_row_code_d / js_thick_gap_archive_row_code_m
    (row stage G H B) in M using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) :=
  ⟪∃ tail graphs, kpair0_sat_l(row, stage, tail) ∧
    kpair0_sat_l(tail, G, graphs) ∧ kpair0_sat_l(graphs, H, B)⟫

theoremₛ js_thick_gap_archive_row_code_iff_l
    {row stage G H B : M.Domain} :
    Js_thick_gap_archive_row_code_d row stage G H B ↔
      Js_thick_gap_row_d row stage G H B := by
  rfl

/-- 用已有原子公式直接写出的非零极限序数条件。 -/
set_predicate Js_thick_gap_limit_ordinal_d / js_thick_gap_limit_ordinal_m
    (i) in M using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) :=
  ⟪Formula.satisfies_isOrdinal_iff(i) ∧ (∃ x, x ∈ i) ∧
    (∀ x, x ∈ i → ∃ y, y ∈ i ∧ x ∈ y)⟫

theoremₛ js_thick_gap_limit_ordinal_iff_l {i : M.Domain} :
    Js_thick_gap_limit_ordinal_d i ↔ M.IsLimitOrdinal i := by
  constructor
  · rintro ⟨hOrdinal, hNonzero, hCofinal⟩
    exact ⟨hOrdinal, hNonzero, hCofinal⟩
  · rintro ⟨hOrdinal, hNonzero, hCofinal⟩
    exact ⟨hOrdinal, hNonzero, hCofinal⟩

/-- 只保留行解码和三张图逐行扩展的矩阵；不量化完整历史不变量。 -/
set_predicate Js_thick_gap_archive_row_encoded_extends_d /
    js_thick_gap_archive_row_encoded_extends_m (earlier later) in M using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) :=
  ⟪∃ stage₁ G₁ H₁ B₁ stage₂ G₂ H₂ B₂,
    Js_thick_gap_archive_row_code_d(earlier, stage₁, G₁, H₁, B₁) ∧
    Js_thick_gap_archive_row_code_d(later, stage₂, G₂, H₂, B₂) ∧
    stage₁ ∈ stage₂ ∧
    (∀ i x, rd_entry0_sat_l(i, x, G₁) → rd_entry0_sat_l(i, x, G₂)) ∧
    (∀ i x, rd_entry0_sat_l(i, x, H₁) → rd_entry0_sat_l(i, x, H₂)) ∧
    (∀ i x, rd_entry0_sat_l(i, x, B₁) → rd_entry0_sat_l(i, x, B₂))⟫

/-- 完整档案行扩展投影到编码矩阵；反向不再需要，也不再声称。 -/
theoremₛ js_thick_gap_archive_row_extends_encoded_l
    {ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily earlier later : M.Domain}
    (h : Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily earlier later) :
    Js_thick_gap_archive_row_encoded_extends_d earlier later := by
  obtain ⟨stage₁, G₁, H₁, B₁, stage₂, G₂, H₂, B₂, row₁, row₂,
    hStage, hSeeds, hHulls, hGaps⟩ := h
  exact ⟨stage₁, G₁, H₁, B₁, stage₂, G₂, H₂, B₂,
    (js_thick_gap_archive_row_code_iff_l).mpr row₁.code,
    (js_thick_gap_archive_row_code_iff_l).mpr row₂.code,
    hStage, hSeeds, hHulls, hGaps⟩

/-- 原后继关系的编码矩阵投影。极限支保留三列并和精确交，但暂不要求旧档案。 -/
set_predicate Js_thick_gap_archive_next_encoded_d / js_thick_gap_archive_next_encoded_m
    (δ zero baseRow initial nextRow) in M using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))), hE :=
  ⟪∃ length stage seeds hulls gaps,
    Formula.satisfies_isSequenceOfLength_iff(initial, length) ∧
    KP.succ0_sat_l(stage, length) ∧
    Js_thick_gap_archive_row_code_d(nextRow, stage, seeds, hulls, gaps) ∧
    ((∀ x, x ∉ length) → Formula.satisfies_extensionalEq_iff_eq(nextRow, baseRow)) ∧
    (∀ α rowα, α ∈ length →
      Formula.satisfies_orderedPairMem_iff(α, rowα, initial) →
      Js_thick_gap_archive_row_encoded_extends_d(rowα, nextRow)) ∧
    (Js_thick_gap_limit_ordinal_d(length) →
      ∃ oldSeeds oldHulls oldGaps A J c,
        (∀ i x, rd_entry0_sat_l(i, x, seeds) ↔
          rd_entry0_sat_l(i, x, oldSeeds) ∨
          (Formula.satisfies_extensionalEq_iff_eq(i, length) ∧
            Formula.satisfies_extensionalEq_iff_eq(x, A))) ∧
        (∀ i x, rd_entry0_sat_l(i, x, hulls) ↔
          rd_entry0_sat_l(i, x, oldHulls) ∨
          (Formula.satisfies_extensionalEq_iff_eq(i, length) ∧
            Formula.satisfies_extensionalEq_iff_eq(x, J))) ∧
        (∀ i x, rd_entry0_sat_l(i, x, gaps) ↔
          rd_entry0_sat_l(i, x, oldGaps) ∨
          (Formula.satisfies_extensionalEq_iff_eq(i, length) ∧
            Formula.satisfies_extensionalEq_iff_eq(x, c))) ∧
        (∀ x, x ∈ A ↔ x ∈ δ ∧
          ∀ i C, rd_entry0_sat_l(i, C, oldSeeds) → x ∈ C) ∧
        (∀ i x, rd_entry0_sat_l(i, x, oldSeeds) ↔
          ∃ α rowα stageα Gα Hα Bα,
            α ∈ length ∧
            Formula.satisfies_orderedPairMem_iff(α, rowα, initial) ∧
            Js_thick_gap_archive_row_code_d(rowα, stageα, Gα, Hα, Bα) ∧
            rd_entry0_sat_l(i, x, Gα)) ∧
        (∀ i x, rd_entry0_sat_l(i, x, oldHulls) ↔
          ∃ α rowα stageα Gα Hα Bα,
            α ∈ length ∧
            Formula.satisfies_orderedPairMem_iff(α, rowα, initial) ∧
            Js_thick_gap_archive_row_code_d(rowα, stageα, Gα, Hα, Bα) ∧
            rd_entry0_sat_l(i, x, Hα)) ∧
        (∀ i x, rd_entry0_sat_l(i, x, oldGaps) ↔
          ∃ α rowα stageα Gα Hα Bα,
            α ∈ length ∧
            Formula.satisfies_orderedPairMem_iff(α, rowα, initial) ∧
            Js_thick_gap_archive_row_code_d(rowα, stageα, Gα, Hα, Bα) ∧
            rd_entry0_sat_l(i, x, Bα)))⟫

/-- 三个固定参数依次为 `δ`、零行索引和初始行；二元参数为限制与后行。 -/
noncomputable def js_thick_gap_archive_next_encoded_s : BinarySchema 3 := {
  code := closedₛ js_thick_gap_archive_next_encoded_m
    (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }

/-- 模式解释与编码矩阵语义的双向满足定理。 -/
theoremₛ js_thick_gap_archive_next_encoded_s_denote_l
    (ρ : Env M 3) (initial nextRow : M.Domain) :
    js_thick_gap_archive_next_encoded_s.denote ρ initial nextRow ↔
      Js_thick_gap_archive_next_encoded_d V (ρ.bound 0) (ρ.bound 1) (ρ.bound 2)
        initial nextRow := by
  simp only [js_thick_gap_archive_next_encoded_s, schema_read,
    js_thick_gap_archive_next_encoded_sat_l V (ZFC.models_zf_l V).1,
    Definitional.Term.eval_newest]
  rfl

/-- 完整原关系必然满足编码矩阵；此处只证明这一真实投影。 -/
theoremₛ js_thick_gap_archive_next_encoded_of_full_l
    {ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily
      zero baseRow initial nextRow : M.Domain}
    (h : Js_thick_gap_archive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily zero baseRow initial nextRow) :
    Js_thick_gap_archive_next_encoded_d V δ zero baseRow initial nextRow := by
  obtain ⟨length, stage, seeds, hulls, gaps, hSequence, hSuccessor, hRow,
    hZero, hExtends, hLimit⟩ := h
  refine ⟨length, stage, seeds, hulls, gaps, hSequence, hSuccessor,
    (js_thick_gap_archive_row_code_iff_l).mpr hRow.code, hZero, ?_, ?_⟩
  · intro α rowα hα hPair
    exact js_thick_gap_archive_row_extends_encoded_l V
      (hExtends α rowα hα hPair)
  · intro hLimitOrdinal
    obtain ⟨oldSeeds, oldHulls, oldGaps, A, J, c, _hOldArchive,
      readG, readH, readB, readA, seedColumns, hullColumns, gapColumns⟩ :=
      hLimit ((js_thick_gap_limit_ordinal_iff_l).mp hLimitOrdinal)
    exact ⟨oldSeeds, oldHulls, oldGaps, A, J, c,
      readG, readH, readB, readA, seedColumns, hullColumns, gapColumns⟩

/-- 非零后继的矩阵构造器；零支由前驱元矛盾消失，极限支由后继非极限消失。 -/
theoremₛ js_thick_gap_archive_next_encoded_of_successor_l
    {δ zero baseRow length stage previous seeds hulls gaps initial nextRow : M.Domain}
    (hInitial : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) initial length)
    (hStage : M.SuccessorOf stage length)
    (hLengthSuccessor : M.SuccessorOf length previous)
    (hNext : Js_thick_gap_archive_row_code_d nextRow stage seeds hulls gaps)
    (hExtends : ∀ α rowα, M.mem α length → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial →
      Js_thick_gap_archive_row_encoded_extends_d rowα nextRow) :
    Js_thick_gap_archive_next_encoded_d V δ zero baseRow initial nextRow := by
  refine ⟨length, stage, seeds, hulls, gaps, hInitial, hStage, hNext, ?_, hExtends, ?_⟩
  · intro hEmpty
    exact (hEmpty previous hLengthSuccessor.predecessor_mem).elim
  · intro hLimit
    exact (js_thick_gap_successor_not_limit_l V hInitial.1 hLengthSuccessor
      ((js_thick_gap_limit_ordinal_iff_l).mp hLimit)).elim

/-- 非零极限的矩阵构造器；旧档案只作为真实生产数据，不进入一阶行编码。 -/
theoremₛ js_thick_gap_archive_next_encoded_of_limit_l
    {ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily
      zero baseRow length stage seeds hulls gaps initial nextRow
      oldSeeds oldHulls oldGaps A J c : M.Domain}
    (hInitial : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) initial length)
    (hStage : M.SuccessorOf stage length)
    (hLimit : M.IsLimitOrdinal length)
    (hNext : Js_thick_gap_archive_row_code_d nextRow stage seeds hulls gaps)
    (hExtends : ∀ α rowα, M.mem α length → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial →
      Js_thick_gap_archive_row_encoded_extends_d rowα nextRow)
    (hOldArchive : Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily oldSeeds oldHulls oldGaps)
    (readG : ∀ i x, Rd_entry_d i x seeds ↔
      Rd_entry_d i x oldSeeds ∨ (i = length ∧ x = A))
    (readH : ∀ i x, Rd_entry_d i x hulls ↔
      Rd_entry_d i x oldHulls ∨ (i = length ∧ x = J))
    (readB : ∀ i x, Rd_entry_d i x gaps ↔
      Rd_entry_d i x oldGaps ∨ (i = length ∧ x = c))
    (readA : ∀ x, M.mem x A ↔ M.mem x δ ∧
      ∀ i C, Rd_entry_d i C oldSeeds → M.mem x C)
    (seedColumns : ∀ i x, Rd_entry_d i x oldSeeds ↔
      ∃ α rowα stageα Gα Hα Bα,
        M.mem α length ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial ∧
        Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Gα)
    (hullColumns : ∀ i x, Rd_entry_d i x oldHulls ↔
      ∃ α rowα stageα Gα Hα Bα,
        M.mem α length ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial ∧
        Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Hα)
    (gapColumns : ∀ i x, Rd_entry_d i x oldGaps ↔
      ∃ α rowα stageα Gα Hα Bα,
        M.mem α length ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial ∧
        Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Bα) :
    Js_thick_gap_archive_next_encoded_d V δ zero baseRow initial nextRow := by
  refine ⟨length, stage, seeds, hulls, gaps, hInitial, hStage, hNext, ?_, hExtends, ?_⟩
  · intro hEmpty
    obtain ⟨x, hx⟩ := hLimit.2.1
    exact (hEmpty x hx).elim
  · intro _
    exact ⟨oldSeeds, oldHulls, oldGaps, A, J, c,
      readG, readH, readB, readA, seedColumns, hullColumns, gapColumns⟩

/-- 实际初始行生产器满足编码矩阵。 -/
theoremₛ js_thick_gap_archive_initial_next_encoded_l
    {ω Ω δ τ X allowed T K Q g zero one seedFamily hullFamily gapFamily
      A J c initial : M.Domain}
    (hEmpty : ∀ value, ¬ M.mem value zero)
    (cofinal : ∀ A J, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A → Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y)
    (hOneOrdinal : M.IsOrdinal one) (hOne : M.SuccessorOf one zero)
    (hA : M.mem A seedFamily) (hJ : M.mem J hullFamily) (hc : M.mem c gapFamily)
    (strongA : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A) (hullJ : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J)
    (gapC : M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
      ∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = c ∨ M.mem c x))
    (hInitial : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) initial zero) :
    ∃ baseRow G H B,
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily baseRow one G H B ∧
      Js_thick_gap_archive_next_encoded_d V δ zero baseRow initial baseRow := by
  obtain ⟨baseRow, G, H, B, hRow, _readG, _readH, _readB⟩ :=
    js_thick_gap_archive_initial_row_l V hEmpty cofinal hOneOrdinal hOne hA hJ hc
      strongA hullJ gapC
  refine ⟨baseRow, G, H, B, hRow, ?_⟩
  refine ⟨zero, one, G, H, B, hInitial, hOne,
    (js_thick_gap_archive_row_code_iff_l).mpr hRow.code, ?_, ?_, ?_⟩
  · intro _
    rfl
  · intro α _ hα
    exact (hEmpty α hα).elim
  · intro hLimit
    obtain ⟨x, hx⟩ := ((js_thick_gap_limit_ordinal_iff_l).mp hLimit).2.1
    exact (hEmpty x hx).elim

/-- 实际后继细化生产器满足编码矩阵；完整行和完整扩展仍一并返回。 -/
theoremₛ js_thick_gap_archive_successor_next_encoded_l
    {ω Ω δ κ τ X allowed T D K U Q g length successor previous
      seedFamily hullFamily gapFamily G H B base baseHull oldCode initial zero baseRow
      : M.Domain}
    (oldRow : Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily oldCode length G H B)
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
    (hInitial : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) initial length)
    (prefixExtends : ∀ α rowα, M.mem α length → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial →
      Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily rowα oldCode) :
    ∃ newRow G' H' B' Γ J c,
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily newRow successor G' H' B' ∧
      Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily oldCode newRow ∧
      (∀ i x, Rd_entry_d i x G' ↔ Rd_entry_d i x G ∨ (i = length ∧ x = Γ)) ∧
      (∀ i x, Rd_entry_d i x H' ↔ Rd_entry_d i x H ∨ (i = length ∧ x = J)) ∧
      (∀ i x, Rd_entry_d i x B' ↔ Rd_entry_d i x B ∨ (i = length ∧ x = c)) ∧
      M.MemberSubset Γ base ∧ M.MemberSubset J baseHull ∧
      Js_thick_gap_archive_next_encoded_d V δ zero baseRow initial newRow := by
  obtain ⟨newRow, G', H', B', Γ, J, c, hNew, hExtends, readG, readH, readB,
    Γbase, JbaseHull⟩ :=
    js_thick_gap_archive_successor_row_l V oldRow hω hcf regular ωΩ τΩ Ωκ δX top
      limit ΩX graph thickSpec defSpec hLengthSuccessor hSuccessorOrdinal hSuccessor
      baseRowEntry baseHullRow seedRange hullRange gapRange gΩ bounded cofinal
  refine ⟨newRow, G', H', B', Γ, J, c, hNew, hExtends,
    readG, readH, readB, Γbase, JbaseHull, ?_⟩
  apply js_thick_gap_archive_next_encoded_of_successor_l V
    (δ := δ) (zero := zero) (baseRow := baseRow) (previous := previous)
    hInitial hSuccessor hLengthSuccessor
    ((js_thick_gap_archive_row_code_iff_l).mpr hNew.code)
  intro α rowα hα hPair
  exact js_thick_gap_archive_row_extends_encoded_l V
    (js_thick_gap_archive_row_extends_trans_l
      (prefixExtends α rowα hα hPair) hExtends)

/-- 实际极限交生产器满足编码矩阵；三列并读法由真实前缀给出。 -/
theoremₛ js_thick_gap_archive_limit_next_encoded_l
    {ω Ω δ κ τ X allowed T D K Q g length successor
      seedFamily hullFamily gapFamily G H B initial zero baseRow : M.Domain}
    (archive : Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ) (lengthκ : M.mem length κ)
    (limit : M.IsLimitOrdinal length) (δX : M.MemberSubset δ X)
    (hΩ : M.IsOrdinal Ω) (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (hSuccessorOrdinal : M.IsOrdinal successor) (hSuccessor : M.SuccessorOf successor length)
    (seedRange : ∀ A, M.MemberSubset A δ → M.mem A seedFamily)
    (hullRange : ∀ J, M.MemberSubset J X → M.mem J hullFamily)
    (gapRange : M.MemberSubset Ω gapFamily)
    (hInitial : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) initial length)
    (prefixDecode : ∀ α rowα, M.mem α length → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial →
      ∃ stageα Gα Hα Bα,
        Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
          seedFamily hullFamily gapFamily rowα stageα Gα Hα Bα ∧
        M.mem stageα length)
    (seedColumns : ∀ i x, Rd_entry_d i x G ↔
      ∃ α rowα stageα Gα Hα Bα,
        M.mem α length ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial ∧
        Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Gα)
    (hullColumns : ∀ i x, Rd_entry_d i x H ↔
      ∃ α rowα stageα Gα Hα Bα,
        M.mem α length ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial ∧
        Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Hα)
    (gapColumns : ∀ i x, Rd_entry_d i x B ↔
      ∃ α rowα stageα Gα Hα Bα,
        M.mem α length ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial ∧
        Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Bα) :
    ∃ newRow G' H' B' A J c,
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily newRow successor G' H' B' ∧
      (∀ i x, Rd_entry_d i x G' ↔ Rd_entry_d i x G ∨ (i = length ∧ x = A)) ∧
      (∀ i x, Rd_entry_d i x H' ↔ Rd_entry_d i x H ∨ (i = length ∧ x = J)) ∧
      (∀ i x, Rd_entry_d i x B' ↔ Rd_entry_d i x B ∨ (i = length ∧ x = c)) ∧
      (∀ x, M.mem x A ↔ M.mem x δ ∧ ∀ i C, Rd_entry_d i C G → M.mem x C) ∧
      (∀ i V, Rd_entry_d i V H → M.MemberSubset J V) ∧
      Js_thick_gap_archive_next_encoded_d V δ zero baseRow initial newRow := by
  obtain ⟨newRow, G', H', B', A, J, c, hNew, readG, readH, readB, readA, hullOld⟩ :=
    js_thick_gap_archive_limit_row_l V archive hω hcf regular ωκ τκ lengthκ limit δX
      hΩ gΩ bounded graph hSuccessorOrdinal hSuccessor seedRange hullRange gapRange
  have hExtends : ∀ α rowα, M.mem α length → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial →
      Js_thick_gap_archive_row_encoded_extends_d rowα newRow := by
    intro α rowα hα hPair
    obtain ⟨stageα, Gα, Hα, Bα, hRowα, hStageα⟩ := prefixDecode α rowα hα hPair
    refine ⟨stageα, Gα, Hα, Bα, successor, G', H', B',
      (js_thick_gap_archive_row_code_iff_l).mpr hRowα.code,
      (js_thick_gap_archive_row_code_iff_l).mpr hNew.code,
      (hSuccessor stageα).mpr (Or.inl hStageα), ?_, ?_, ?_⟩
    · intro i x hx
      apply (readG i x).mpr
      apply Or.inl
      exact (seedColumns i x).mpr
        ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hPair, hRowα.code, hx⟩
    · intro i x hx
      apply (readH i x).mpr
      apply Or.inl
      exact (hullColumns i x).mpr
        ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hPair, hRowα.code, hx⟩
    · intro i x hx
      apply (readB i x).mpr
      apply Or.inl
      exact (gapColumns i x).mpr
        ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hPair, hRowα.code, hx⟩
  have hNext := js_thick_gap_archive_next_encoded_of_limit_l
    (V := V) (ω := ω) (Ω := Ω) (δ := δ) (τ := τ) (X := X)
    (allowed := allowed) (T := T) (K := K) (Q := Q) (g := g)
    (seedFamily := seedFamily) (hullFamily := hullFamily) (gapFamily := gapFamily)
    (zero := zero) (baseRow := baseRow) (length := length) (stage := successor)
    (seeds := G') (hulls := H') (gaps := B') (initial := initial) (nextRow := newRow)
    (oldSeeds := G) (oldHulls := H) (oldGaps := B) (A := A) (J := J) (c := c)
    hInitial hSuccessor limit
    ((js_thick_gap_archive_row_code_iff_l).mpr hNew.code) hExtends archive
    readG readH readB readA seedColumns hullColumns gapColumns
  exact ⟨newRow, G', H', B', A, J, c, hNew, readG, readH, readB, readA, hullOld, hNext⟩

/-- 实际依赖选择消费者：源模式由本文件构造，不接收 `read` 等价式。 -/
theoremₛ js_thick_gap_transfinite_choice_encoded_l
    (CM : M.Models ZFC) {ω δ zero baseRow length : M.Domain}
    (hω : M.IsOmega ω) (hLength : M.IsOrdinal length)
    (step : ∀ i initial, M.mem i length →
      M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (js_thick_gap_archive_next_encoded_s.denote
        (⟨Fin.cases δ (Fin.cases zero (fun _ => baseRow)), fun _ => baseRow⟩ : Env M 3))
        initial i →
      ∃ nextRow, Js_thick_gap_archive_next_encoded_d V δ zero baseRow initial nextRow) :
    ∃ F,
      M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (js_thick_gap_archive_next_encoded_s.denote
        (⟨Fin.cases δ (Fin.cases zero (fun _ => baseRow)), fun _ => baseRow⟩ : Env M 3))
        F length ∧
      (∀ i row, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i row F →
        ∃ stage G H B,
          Js_thick_gap_archive_row_code_d row stage G H B ∧ M.SuccessorOf stage i) ∧
      (∀ i j rowᵢ rowⱼ, M.mem i j → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i rowᵢ F →
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j rowⱼ F →
        Js_thick_gap_archive_row_encoded_extends_d rowᵢ rowⱼ) := by
  let ρ : Env M 3 :=
    ⟨Fin.cases δ (Fin.cases zero (fun _ => baseRow)), fun _ => baseRow⟩
  have read initial nextRow :
      js_thick_gap_archive_next_encoded_s.denote ρ initial nextRow ↔
        Js_thick_gap_archive_next_encoded_d V δ zero baseRow initial nextRow :=
    js_thick_gap_archive_next_encoded_s_denote_l V ρ initial nextRow
  have stepφ : ∀ i initial, M.mem i length →
      M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (js_thick_gap_archive_next_encoded_s.denote ρ)
        initial i →
      ∃ nextRow,
        js_thick_gap_archive_next_encoded_s.denote ρ initial nextRow := by
    intro i initial hi hPrefix
    obtain ⟨nextRow, hNext⟩ := step i initial hi hPrefix
    exact ⟨nextRow, (read initial nextRow).mpr hNext⟩
  obtain ⟨F, hF⟩ := ZFC.transfinite_dependent_choice_l
    (I := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))) CM hω hLength js_thick_gap_archive_next_encoded_s ρ stepφ
  refine ⟨F, hF, ?_, ?_⟩
  · intro i row hRow
    have hi : M.mem i length := (hF.1.2.2 i).mpr ⟨row, hRow⟩
    obtain ⟨initial, hRestriction, hNext⟩ := hF.2 i hi row hRow
    have hPrefix := hF.1.restriction hi hRestriction
    obtain ⟨len, stage, G, H, B, hSequence, hSuccessor, hCode, _⟩ :=
      (read initial row).mp hNext
    have hLengthEq : len = i := (ZFC.models_zf_l V).1.eq_of_same_members len i
      (fun x => (hSequence.2.2 x).trans (hPrefix.2.2 x).symm)
    exact ⟨stage, G, H, B, hCode, hLengthEq ▸ hSuccessor⟩
  · intro i j rowᵢ rowⱼ hij hRowᵢ hRowⱼ
    have hj : M.mem j length := (hF.1.2.2 j).mpr ⟨rowⱼ, hRowⱼ⟩
    obtain ⟨initial, hRestriction, hNext⟩ := hF.2 j hj rowⱼ hRowⱼ
    have hRowᵢPrefix : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i rowᵢ initial :=
      (hRestriction.2 i rowᵢ).mpr ⟨hij, hRowᵢ⟩
    obtain ⟨len, _, _, _, _, hSequence, _, _, _, hExtends, _⟩ :=
      (read initial rowⱼ).mp hNext
    have hLengthEq : len = j := (ZFC.models_zf_l V).1.eq_of_same_members len j
      (fun x => (hSequence.2.2 x).trans ((hF.1.restriction hj hRestriction).2.2 x).symm)
    exact hExtends i rowᵢ (hLengthEq.symm ▸ hij) hRowᵢPrefix

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
