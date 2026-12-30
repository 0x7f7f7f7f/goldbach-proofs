import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapDecreasingSeedHistory
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapHistoryUnion
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # 4.31 的超限种子档案图

本模块把已有的后继细化与精确极限交生产器包装成同一张编码行图。行图本身由
内部依赖选择递归构造；每一行携带一个真实的种子档案，后行按三条函数图列扩展
前行。非零极限行还保留三列并的读法与种子的精确交读法。

完整的 Ω 递归仍需要一个源 schema，把 `Js_thick_gap_archive_next_d` 写成
`BinarySchema`。这里把该具体关系、所有行 coherence，以及极限行的三列接口
全部固定下来；有界选择由 `ZFC.transfinite_dependent_choice_l` 实际执行。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 一行编码同时携带阶段长度、三张历史图和一个真实的局部种子档案。 -/
structure Js_thick_gap_archive_row_d
    (I : kpair_convention_l.Interpretation M)
    (ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily : M.Domain)
    (row stage G H B : M.Domain) : Prop where
  code : Js_thick_gap_row_d row stage G H B
  archive : Js_thick_gap_seed_archive_d I ω Ω δ τ X allowed T K Q g stage
    seedFamily hullFamily gapFamily G H B

theoremₛ js_thick_gap_archive_row_unique_l
    {I : kpair_convention_l.Interpretation M}
    {ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily : M.Domain}
    {row stage₁ G₁ H₁ B₁ stage₂ G₂ H₂ B₂ : M.Domain}
    (first : Js_thick_gap_archive_row_d I ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily row stage₁ G₁ H₁ B₁)
    (second : Js_thick_gap_archive_row_d I ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily row stage₂ G₂ H₂ B₂) :
    stage₁ = stage₂ ∧ G₁ = G₂ ∧ H₁ = H₂ ∧ B₁ = B₂ :=
  js_thick_gap_row_unique_l first.code second.code

/-- 行 coherence 采用三条函数图列的条目读法；原始集合包含可由有序对编码
    唯一性另行转成 `MemberSubset`。 -/
def Js_thick_gap_archive_row_extends_d
    (I : kpair_convention_l.Interpretation M)
    (ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily : M.Domain)
    (earlier later : M.Domain) : Prop :=
  ∃ stage₁ G₁ H₁ B₁ stage₂ G₂ H₂ B₂,
    Js_thick_gap_archive_row_d I ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily earlier stage₁ G₁ H₁ B₁ ∧
    Js_thick_gap_archive_row_d I ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily later stage₂ G₂ H₂ B₂ ∧
    M.mem stage₁ stage₂ ∧
    (∀ i x, Rd_entry_d i x G₁ → Rd_entry_d i x G₂) ∧
    (∀ i x, Rd_entry_d i x H₁ → Rd_entry_d i x H₂) ∧
    (∀ i x, Rd_entry_d i x B₁ → Rd_entry_d i x B₂)

theoremₛ js_thick_gap_archive_row_extends_trans_l
    {I : kpair_convention_l.Interpretation M}
    {ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily : M.Domain}
    {earlier middle later : M.Domain}
    (first : Js_thick_gap_archive_row_extends_d I ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily earlier middle)
    (second : Js_thick_gap_archive_row_extends_d I ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily middle later) :
    Js_thick_gap_archive_row_extends_d I ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily earlier later := by
  obtain ⟨stage₁, G₁, H₁, B₁, stage₂, G₂, H₂, B₂, row₁, row₂,
    stage₁₂, seeds₁₂, hulls₁₂, gaps₁₂⟩ := first
  obtain ⟨stage₂', G₂', H₂', B₂', stage₃, G₃, H₃, B₃, row₂', row₃,
    stage₂₃, seeds₂₃, hulls₂₃, gaps₂₃⟩ := second
  obtain ⟨rfl, rfl, rfl, rfl⟩ := js_thick_gap_archive_row_unique_l row₂ row₂'
  refine ⟨stage₁, G₁, H₁, B₁, stage₃, G₃, H₃, B₃, row₁, row₃, ?_, ?_, ?_, ?_⟩
  · exact row₃.archive.history.lengthOrdinal.transitive stage₂ stage₂₃ stage₁ stage₁₂
  · exact fun i x hx => seeds₂₃ i x (seeds₁₂ i x hx)
  · exact fun i x hx => hulls₂₃ i x (hulls₁₂ i x hx)
  · exact fun i x hx => gaps₂₃ i x (gaps₁₂ i x hx)

theoremₛ js_thick_gap_archive_row_mk_l
    {ω Ω δ τ X allowed T K Q g stage seedFamily hullFamily gapFamily G H B : M.Domain}
    (archive : Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g stage
      seedFamily hullFamily gapFamily G H B) :
    ∃ row, Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily row stage G H B := by
  obtain_dep ⟨graphs, hullPair⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total H B
  obtain_dep ⟨tail, seedPair⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total G graphs
  obtain_dep ⟨row, rowPair⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total stage tail
  exact ⟨row, ⟨tail, graphs, rowPair, seedPair, hullPair⟩, archive⟩

theoremₛ js_thick_gap_successor_below_l (zf : M.Models ZF)
    {Ω c : M.Domain} (limit : M.IsLimitOrdinal Ω) (cΩ : M.mem c Ω) :
    ∃ v, M.mem v Ω ∧ M.SuccessorOf v c := by
  let kp := ZF.modelsKP zf
  obtainₛ s, succ := ⟪succₛ(c)⟫ via zf
  obtain_dep ⟨k, kΩ, ck⟩ := limit.2.2 c cΩ
  refine ⟨s, ?_, succ⟩
  exact ordinal_down_l kp (KP.successor_isOrdinal kp (limit.1.mem cΩ) succ) limit.1
    (fun x hx => ((succ x).mp hx).elim
      ((limit.1.mem kΩ).transitive c ck x)
      (fun h => (zf.1.eq_of_same_members x c h).symm ▸ ck)) kΩ

theoremₛ js_thick_gap_ordinal_cases_l (zf : M.Models ZF) {i : M.Domain}
    (hi : M.IsOrdinal i) :
    (∀ x, ¬ M.mem x i) ∨ (∃ previous, M.SuccessorOf i previous) ∨
      M.IsLimitOrdinal i := by
  rcases hi.classify zf.1 with zero | ⟨p, _, hp⟩ | limit
  · exact Or.inl zero
  · exact Or.inr (Or.inl ⟨p, hp⟩)
  · exact Or.inr (Or.inr limit)

theoremₛ js_thick_gap_successor_not_limit_l (V : M.Models ZFC)
    {i previous : M.Domain} (hi : M.IsOrdinal i)
    (hsuccessor : M.SuccessorOf i previous) : ¬ M.IsLimitOrdinal i := by
  rintro ⟨_, ⟨x, hx⟩, hcofinal⟩
  obtain ⟨y, hy, previousY⟩ := hcofinal previous hsuccessor.predecessor_mem
  rcases (hsuccessor y).mp hy with previousY' | same
  · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) previous
      ((hi.mem hsuccessor.predecessor_mem).transitive y previousY' previous previousY)
  · have eq : y = previous := V.1.eq_of_same_members y previous same
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) previous (eq ▸ previousY)

/-- 实际构造初始档案行；三张图由对象层追加定理产生。 -/
theoremₛ js_thick_gap_archive_initial_row_l
    {ω Ω δ τ X allowed T K Q g zero one seedFamily hullFamily gapFamily A J c : M.Domain}
    (hEmpty : ∀ value, ¬ M.mem value zero)
    (cofinal : ∀ A J, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A → Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y)
    (hOneOrdinal : M.IsOrdinal one) (hOne : M.SuccessorOf one zero)
    (hA : M.mem A seedFamily) (hJ : M.mem J hullFamily) (hc : M.mem c gapFamily)
    (strongA : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A) (hullJ : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J)
    (gapC : M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
      ∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = c ∨ M.mem c x)) :
    ∃ row G H B, Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily row one G H B ∧
      (∀ i x, Rd_entry_d i x G ↔ Rd_entry_d i x zero ∨ (i = zero ∧ x = A)) ∧
      (∀ i x, Rd_entry_d i x H ↔ Rd_entry_d i x zero ∨ (i = zero ∧ x = J)) ∧
      ∀ i x, Rd_entry_d i x B ↔ Rd_entry_d i x zero ∨ (i = zero ∧ x = c) := by
  obtain ⟨G, H, B, archive, readG, readH, readB⟩ :=
    js_thick_gap_seed_archive_initial_l V hEmpty cofinal hOneOrdinal hOne hA hJ hc
      strongA hullJ gapC
  obtain ⟨row, hrow⟩ := js_thick_gap_archive_row_mk_l V archive
  exact ⟨row, G, H, B, hrow, readG, readH, readB⟩

/-- 实际执行一次后继细化，并把旧档案行扩展为新档案行。 -/
theoremₛ js_thick_gap_archive_successor_row_l
    {ω Ω δ κ τ X allowed T D K U Q g length successor previous
      seedFamily hullFamily gapFamily G H B base baseHull oldCode : M.Domain}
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
    (baseRow : Rd_entry_d previous base G) (baseHullRow : Rd_entry_d previous baseHull H)
    (seedRange : ∀ A, M.MemberSubset A δ → M.mem A seedFamily)
    (hullRange : ∀ J, M.MemberSubset J X → M.mem J hullFamily)
    (gapRange : M.MemberSubset Ω gapFamily)
    (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (cofinal : ∀ A J, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A → Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y) :
    ∃ newRow G' H' B' Γ J c,
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily newRow successor G' H' B' ∧
      Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily oldCode newRow ∧
      (∀ i x, Rd_entry_d i x G' ↔ Rd_entry_d i x G ∨ (i = length ∧ x = Γ)) ∧
      (∀ i x, Rd_entry_d i x H' ↔ Rd_entry_d i x H ∨ (i = length ∧ x = J)) ∧
      (∀ i x, Rd_entry_d i x B' ↔ Rd_entry_d i x B ∨ (i = length ∧ x = c)) ∧
      M.MemberSubset Γ base ∧ M.MemberSubset J baseHull := by
  obtain ⟨G', H', B', Γ, J, c, nextArchive, readG, readH, readB, Γbase, JbaseHull⟩ :=
    js_thick_gap_seed_archive_refine_l V oldRow.archive hω hcf regular ωΩ τΩ Ωκ δX top
      limit ΩX graph thickSpec defSpec hLengthSuccessor hSuccessorOrdinal hSuccessor
      baseRow baseHullRow seedRange hullRange gapRange gΩ bounded cofinal
  obtain ⟨newRow, hnew⟩ := js_thick_gap_archive_row_mk_l V nextArchive
  refine ⟨newRow, G', H', B', Γ, J, c, hnew, ?_, readG, readH, readB, Γbase, JbaseHull⟩
  refine ⟨length, G, H, B, successor, G', H', B', oldRow, hnew,
    hSuccessor.predecessor_mem, ?_, ?_, ?_⟩
  · exact fun i x hx => (readG i x).mpr (Or.inl hx)
  · exact fun i x hx => (readH i x).mpr (Or.inl hx)
  · exact fun i x hx => (readB i x).mpr (Or.inl hx)

/-- 在已经装配出的真实极限档案上执行精确极限交，并实际追加极限行。 -/
theoremₛ js_thick_gap_archive_limit_row_l
    {ω Ω δ κ τ X allowed T D K Q g length successor
      seedFamily hullFamily gapFamily G H B : M.Domain}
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
    (gapRange : M.MemberSubset Ω gapFamily) :
    ∃ newRow G' H' B' A J c,
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily newRow successor G' H' B' ∧
      (∀ i x, Rd_entry_d i x G' ↔ Rd_entry_d i x G ∨ (i = length ∧ x = A)) ∧
      (∀ i x, Rd_entry_d i x H' ↔ Rd_entry_d i x H ∨ (i = length ∧ x = J)) ∧
      (∀ i x, Rd_entry_d i x B' ↔ Rd_entry_d i x B ∨ (i = length ∧ x = c)) ∧
      (∀ x, M.mem x A ↔ M.mem x δ ∧ ∀ i C, Rd_entry_d i C G → M.mem x C) ∧
      ∀ i V, Rd_entry_d i V H → M.MemberSubset J V := by
  obtain ⟨G', H', B', A, J, c, nextArchive, readG, readH, readB, readA, hullOld⟩ :=
    js_thick_gap_seed_archive_limit_l V archive hω hcf regular ωκ τκ lengthκ limit δX
      hΩ gΩ bounded graph hSuccessorOrdinal hSuccessor seedRange hullRange gapRange
  obtain ⟨newRow, hnew⟩ := js_thick_gap_archive_row_mk_l V nextArchive
  exact ⟨newRow, G', H', B', A, J, c, hnew, readG, readH, readB, readA, hullOld⟩

/-- 下一步的具体关系。零步指向给定的初始行；后继步由细化生产器给出；
    极限步必须给出三列并及精确种子交。 -/
noncomputable def Js_thick_gap_archive_next_d
    (I : kpair_convention_l.Interpretation M)
    (ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily : M.Domain)
    (zero baseRow initial nextRow : M.Domain ) : Prop :=
  ∃ length stage seeds hulls gaps, M.IsSequenceOfLength I initial length ∧
  M.SuccessorOf stage length ∧ Js_thick_gap_archive_row_d I ω Ω δ τ X allowed T K Q g
    seedFamily hullFamily gapFamily nextRow stage seeds hulls gaps ∧
  ((∀ x, ¬ M.mem x length) → nextRow = baseRow) ∧
  (∀ α rowα, M.mem α length → M.PairMember I α rowα initial →
    Js_thick_gap_archive_row_extends_d I ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily rowα nextRow) ∧
  (M.IsLimitOrdinal length →
    ∃ oldSeeds oldHulls oldGaps A J c,
      Js_thick_gap_seed_archive_d I ω Ω δ τ X allowed T K Q g length
        seedFamily hullFamily gapFamily oldSeeds oldHulls oldGaps ∧
      (∀ i x, Rd_entry_d i x seeds ↔
        Rd_entry_d i x oldSeeds ∨ (i = length ∧ x = A)) ∧
      (∀ i x, Rd_entry_d i x hulls ↔
        Rd_entry_d i x oldHulls ∨ (i = length ∧ x = J)) ∧
      (∀ i x, Rd_entry_d i x gaps ↔
        Rd_entry_d i x oldGaps ∨ (i = length ∧ x = c)) ∧
      (∀ x, M.mem x A ↔ M.mem x δ ∧
        ∀ i C, Rd_entry_d i C oldSeeds → M.mem x C) ∧
      (∀ i x, Rd_entry_d i x oldSeeds ↔
        ∃ α rowα stageα Gα Hα Bα,
          M.mem α length ∧ M.PairMember I α rowα initial ∧
          Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Gα) ∧
      (∀ i x, Rd_entry_d i x oldHulls ↔
        ∃ α rowα stageα Gα Hα Bα,
          M.mem α length ∧ M.PairMember I α rowα initial ∧
          Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Hα) ∧
      (∀ i x, Rd_entry_d i x oldGaps ↔
        ∃ α rowα stageα Gα Hα Bα,
          M.mem α length ∧ M.PairMember I α rowα initial ∧
          Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Bα))

/-- 真正的内部依赖选择递归。源 schema 只负责把 `archive_next_d` 写成
    一阶关系；选择函数与行图由项目已有的有界选择递归定理构造。 -/
theoremₛ js_thick_gap_transfinite_choice_l
    (CM : M.Models ZFC) {n : Nat}
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily zero baseRow : M.Domain}
    (hω : M.IsOmega ω) (hLength : M.IsOrdinal length)
    (φ : BinarySchema n) (ρ : Env M n)
    (read : ∀ initial nextRow, φ.denote ρ initial nextRow ↔
      Js_thick_gap_archive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily zero baseRow initial nextRow)
    (step : ∀ i initial, M.mem i length →
      M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (φ.denote ρ) initial i →
      ∃ nextRow, Js_thick_gap_archive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily zero baseRow initial nextRow) :
    ∃ F, M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (φ.denote ρ) F length ∧
      (∀ i row, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i row F →
        ∃ stage G H B, Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
          seedFamily hullFamily gapFamily row stage G H B ∧ M.SuccessorOf stage i) ∧
      (∀ i j rowᵢ rowⱼ, M.mem i j → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i rowᵢ F →
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j rowⱼ F →
        Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
          seedFamily hullFamily gapFamily rowᵢ rowⱼ) := by
  have stepφ : ∀ i initial, M.mem i length →
      M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (φ.denote ρ) initial i →
      ∃ nextRow, φ.denote ρ initial nextRow := by
    intro i initial hi hprefix
    obtain ⟨nextRow, hnext⟩ := step i initial hi hprefix
    exact ⟨nextRow, (read initial nextRow).mpr hnext⟩
  obtain_dep ⟨F, hF⟩ := ZFC.transfinite_dependent_choice_l (I := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))))
    CM hω hLength φ ρ stepφ
  refine ⟨F, hF, ?_, ?_⟩
  · intro i row hrow
    have hi : M.mem i length := (hF.1.2.2 i).mpr ⟨row, hrow⟩
    obtain ⟨initial, restriction, hnext⟩ := hF.2 i hi row hrow
    have hprefix := hF.1.restriction hi restriction
    obtain_dep ⟨len, stage, G, H, B, hsequence, hsuccessor, harchive, _⟩ :=
      (read initial row).mp hnext
    have hlength : len = i := (ZFC.models_zf_l V).1.eq_of_same_members len i
      (fun x => (hsequence.2.2 x).trans (hprefix.2.2 x).symm)
    exact ⟨stage, G, H, B, harchive, hlength ▸ hsuccessor⟩
  · intro i j rowᵢ rowⱼ hij hrowᵢ hrowⱼ
    have hj : M.mem j length := (hF.1.2.2 j).mpr ⟨rowⱼ, hrowⱼ⟩
    obtain ⟨initial, restriction, hnext⟩ := hF.2 j hj rowⱼ hrowⱼ
    have hrowᵢPrefix : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i rowᵢ initial :=
      (restriction.2 i rowᵢ).mpr ⟨hij, hrowᵢ⟩
    obtain_dep ⟨len, _, _, _, _, hseq, _, _, _, extend, _⟩ := (read initial rowⱼ).mp hnext
    have hlength : len = j := (ZFC.models_zf_l V).1.eq_of_same_members len j
      (fun x => (hseq.2.2 x).trans ((hF.1.restriction hj restriction).2.2 x).symm)
    exact extend i rowᵢ (hlength.symm ▸ hij) hrowᵢPrefix

/-- 非零极限消费者：从已构造的行图读出真实极限档案、三列并以及精确交。 -/
theoremₛ js_thick_gap_transfinite_limit_row_l
    {n : Nat} {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      zero baseRow F ν row : M.Domain}
    (φ : BinarySchema n) (ρ : Env M n)
    (read : ∀ initial nextRow, φ.denote ρ initial nextRow ↔
      Js_thick_gap_archive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily zero baseRow initial nextRow)
    (hF : M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (φ.denote ρ) F length)
    (hν : M.mem ν length) (hνLimit : M.IsLimitOrdinal ν)
    (hrow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν row F) :
    ∃ stage G H B oldSeeds oldHulls oldGaps A J c,
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily row stage G H B ∧
      M.SuccessorOf stage ν ∧
      Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g ν
        seedFamily hullFamily gapFamily oldSeeds oldHulls oldGaps ∧
      (∀ i x, Rd_entry_d i x G ↔
        Rd_entry_d i x oldSeeds ∨ (i = ν ∧ x = A)) ∧
      (∀ i x, Rd_entry_d i x H ↔
        Rd_entry_d i x oldHulls ∨ (i = ν ∧ x = J)) ∧
      (∀ i x, Rd_entry_d i x B ↔
        Rd_entry_d i x oldGaps ∨ (i = ν ∧ x = c)) ∧
      (∀ x, M.mem x A ↔ M.mem x δ ∧
        ∀ i C, Rd_entry_d i C oldSeeds → M.mem x C) ∧
      (∀ i x, Rd_entry_d i x oldSeeds ↔
        ∃ α rowα stageα Gα Hα Bα,
          M.mem α ν ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα F ∧
          Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Gα) ∧
      (∀ i x, Rd_entry_d i x oldHulls ↔
        ∃ α rowα stageα Gα Hα Bα,
          M.mem α ν ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα F ∧
          Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Hα) ∧
      (∀ i x, Rd_entry_d i x oldGaps ↔
        ∃ α rowα stageα Gα Hα Bα,
          M.mem α ν ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα F ∧
          Js_thick_gap_row_d rowα stageα Gα Hα Bα ∧ Rd_entry_d i x Bα) := by
  obtain ⟨initial, restriction, hnext⟩ := hF.2 ν hν row hrow
  obtain ⟨len, stage, G, H, B, hsequence, hsuccessor, harchive, _, _, limitColumns⟩ :=
    (read initial row).mp hnext
  have hlength : len = ν := (ZFC.models_zf_l V).1.eq_of_same_members len ν
    (fun x => (hsequence.2.2 x).trans ((hF.1.restriction hν restriction).2.2 x).symm)
  subst len
  obtain ⟨oldSeeds, oldHulls, oldGaps, A, J, c, holdArchive, readG, readH, readB,
    readA, seedColumns, hullColumns, gapColumns⟩ := limitColumns hνLimit
  refine ⟨stage, G, H, B, oldSeeds, oldHulls, oldGaps, A, J, c, harchive,
    hsuccessor, holdArchive, readG, readH, readB, readA, ?_, ?_, ?_⟩
  · intro i x
    rw [seedColumns i x]
    constructor
    · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hrowα, hcode, hx⟩
      exact ⟨α, rowα, stageα, Gα, Hα, Bα, hα,
        ((restriction.2 α rowα).mp hrowα).2, hcode, hx⟩
    · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hrowα, hcode, hx⟩
      exact ⟨α, rowα, stageα, Gα, Hα, Bα, hα,
        (restriction.2 α rowα).mpr ⟨hα, hrowα⟩, hcode, hx⟩
  · intro i x
    rw [hullColumns i x]
    constructor
    · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hrowα, hcode, hx⟩
      exact ⟨α, rowα, stageα, Gα, Hα, Bα, hα,
        ((restriction.2 α rowα).mp hrowα).2, hcode, hx⟩
    · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hrowα, hcode, hx⟩
      exact ⟨α, rowα, stageα, Gα, Hα, Bα, hα,
        (restriction.2 α rowα).mpr ⟨hα, hrowα⟩, hcode, hx⟩
  · intro i x
    rw [gapColumns i x]
    constructor
    · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hrowα, hcode, hx⟩
      exact ⟨α, rowα, stageα, Gα, Hα, Bα, hα,
        ((restriction.2 α rowα).mp hrowα).2, hcode, hx⟩
    · rintro ⟨α, rowα, stageα, Gα, Hα, Bα, hα, hrowα, hcode, hx⟩
      exact ⟨α, rowα, stageα, Gα, Hα, Bα, hα,
        (restriction.2 α rowα).mpr ⟨hα, hrowα⟩, hcode, hx⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
