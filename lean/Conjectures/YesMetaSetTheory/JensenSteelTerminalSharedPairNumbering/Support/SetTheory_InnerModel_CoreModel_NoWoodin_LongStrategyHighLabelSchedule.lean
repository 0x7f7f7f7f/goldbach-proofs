import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyOrdinalLabelTestTree
import YesMetaZFC.Tactic.Witness

/-! # 从高初段嵌入构造有限标号调度记录

目标枚举与源枚举经同一个高初段嵌入相容。每个记录的第 k 行因此是实际嵌入
在源枚举 k-前缀上的限制；目标 j-前缀的每个值都已由源 j-坐标携带。有限扩展
只添加一个严格更高的坐标，不把期限见证或前缀通过性作为输入。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Js_long_high_enum_d (ω α O V enumeration targetEnumeration f : M.Domain) : Prop where
  source : Fn0_d ω α enumeration
  target : Fn0_d ω O targetEnumeration
  source_cover : ∀ x, M.mem x α →
    ∃ i, M.mem i ω ∧ Rd_entry_d i x enumeration
  target_cover : ∀ a, M.mem a O →
    ∃ i, M.mem i ω ∧ Rd_entry_d i a targetEnumeration
  coherent : ∀ i x a, Rd_entry_d i x enumeration → Rd_entry_d x a f →
    Rd_entry_d i a targetEnumeration

structure Js_long_high_row_d (α O V enumeration f n row : M.Domain) : Type u where
  carrier : M.Domain
  function : Fn0_d carrier O row
  entry : ∀ x a, Rd_entry_d x a row ↔
    M.mem x carrier ∧ Rd_entry_d x a f
  source : ∀ x, M.mem x carrier ↔
    ∃ i, M.mem i n ∧ Rd_entry_d i x enumeration

structure Js_long_high_record_d (ω α O V enumeration f n Pool seq : M.Domain) : Prop where
  length : M.mem n ω
  function : Fn0_d n Pool seq
  rows : ∀ k row, Rd_entry_d k row seq →
    Nonempty (Js_long_high_row_d α O V enumeration f k row)

section
variable (hExt : Extensional M)

set_predicate Js_long_append_value_d / js_long_append_value_m
    (n seq newRow k row) in M using hExt :=
  ⟪(k ∈ n ∧ rd_entry0_sat_l(k, row, seq)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(k, n) ∧
     Formula.satisfies_extensionalEq_iff_eq(row, newRow))⟫

end

section
include Z

theoremₛ Js_long_high_enum_d.witness_l
    {ω α O V enumeration targetEnumeration f j b : M.Domain}
    (high : Js_long_initial_height_d α O V f)
    (henum : Js_long_high_enum_d ω α O V enumeration targetEnumeration f)
    (hjb : Rd_entry_d j b targetEnumeration) :
    ∃ y, Rd_entry_d j y enumeration ∧ Rd_entry_d y b f := by
  have hj : M.mem j ω :=
    (fn0_function_l (ZF.modelsKP Z) henum.target).input_mem_of_pairMember hjb
  obtain_dep ⟨x, hx, hjx⟩ := henum.source.2.1 j hj
  obtain_dep ⟨a, _, hxa⟩ := high.graph.2.1 x hx
  have hja : Rd_entry_d j a targetEnumeration := henum.coherent j x a hjx hxa
  have eq : a = b := (fn0_function_l (ZF.modelsKP Z) henum.target).1.2 j a b hja hjb
  exact ⟨x, hjx, eq ▸ hxa⟩

theoremₛ js_long_high_row_exists_l
    {ω α O V enumeration f n : M.Domain}
    (high : Js_long_initial_height_d α O V f)
    (enumerationFn : Fn0_d ω α enumeration) :
    ∃ row, Nonempty (Js_long_high_row_d α O V enumeration f n row) := by
  obtainₛ D, domain := ⟪x ∈ α | ∃ i ∈ n, rd_entry0_sat_l(i, x, enumeration)⟫
  have sub : M.MemberSubset D α := fun x hx => ((domain x).mp hx).1
  obtainₛ row, restriction := ⟪f ↾ D⟫ using (kp_pair_l (ZF.modelsKP Z))
  have fn := restriction.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP Z) high.graph) sub
  refine ⟨row, ⟨⟨D, fn0_of_function_l (ZF.modelsKP Z) fn, fun x a => restriction.2 x a, ?_⟩⟩⟩
  intro x
  exact (domain x).trans
    ⟨And.right, fun h => by
      obtain_dep ⟨i, hi, hix⟩ := h
      exact ⟨(enumerationFn.bound_l hix).2, i, hi, hix⟩⟩

theoremₛ Js_long_high_row_d.test_l
    {ω α O V enumeration f n row : M.Domain}
    (high : Js_long_initial_height_d α O V f)
    (enumerationFn : Fn0_d ω α enumeration)
    (hrow : Js_long_high_row_d α O V enumeration f n row) :
    Js_long_ordinal_label_row_d α O V enumeration n row := by
  refine ⟨hrow.carrier, hrow.function, ?_, ?_⟩
  · intro x
    refine (hrow.source x).trans ⟨?_, ?_⟩
    · rintro ⟨i, hi, hix⟩
      exact ⟨(enumerationFn.bound_l hix).2, i, hi, hix⟩
    · rintro ⟨_, i, hi, hix⟩
      exact ⟨i, hi, hix⟩
  · intro x y a b xa yb
    exact high.order x y a b
      ((hrow.entry x a).mp xa).2 ((hrow.entry y b).mp yb).2

theoremₛ js_long_high_row_unique_l
    {α O V enumeration f n row next : M.Domain}
    (hrow : Js_long_high_row_d α O V enumeration f n row)
    (hnext : Js_long_high_row_d α O V enumeration f n next) :
    row = next := by
  refine Structure.IsSetRelation.eq_of_pairMember_iff Z.1
    (fn0_function_l (ZF.modelsKP Z) hrow.function).1.1 (fn0_function_l (ZF.modelsKP Z) hnext.function).1.1 ?_
  intro x a
  exact (hrow.entry x a).trans
    ((and_congr ((hrow.source x).trans (hnext.source x).symm) Iff.rfl).trans
      (hnext.entry x a).symm)

theoremₛ js_long_high_row_nested_l
    {ω α O V enumeration f n m row next : M.Domain}
    (hω : M.IsOmega ω)
    (hm : M.mem m ω) (hnm : M.mem n m)
    (hrow : Js_long_high_row_d α O V enumeration f n row)
    (hnext : Js_long_high_row_d α O V enumeration f m next) :
    M.MemberSubset row next := by
  intro p hp
  obtain_dep ⟨x, a, tag, hxa⟩ :=
    (Structure.IsSetRelation.mem_iff_pairMember (fn0_function_l (ZF.modelsKP Z) hrow.function).1.1).mp hp
  have hx := (fn0_function_l (ZF.modelsKP Z) hrow.function).input_mem_of_pairMember hxa
  obtain_dep ⟨i, hi, hix⟩ := (hrow.source x).mp hx
  have him : M.mem i m := ((hω.isOrdinal (ZF.modelsKP Z)).mem hm).transitive n hnm i hi
  have hxnext : M.mem x hnext.carrier := (hnext.source x).mpr ⟨i, him, hix⟩
  have hxnextEntry : Rd_entry_d x a next := (hnext.entry x a).mpr
    ⟨hxnext, ((hrow.entry x a).mp hxa).2⟩
  obtain_dep ⟨q, hq, hqnext⟩ := hxnextEntry
  exact ((kp_pair_l (ZF.modelsKP Z)).unique tag hq).symm ▸ hqnext

theoremₛ Js_long_high_row_d.check_l
    {ω α O V enumeration targetEnumeration f n row j b : M.Domain}
    (high : Js_long_initial_height_d α O V f)
    (henum : Js_long_high_enum_d ω α O V enumeration targetEnumeration f)
    (hrow : Js_long_high_row_d α O V enumeration f n row)
    (hj : M.mem j n) (hjb : Rd_entry_d j b targetEnumeration) :
    ∃ y, Rd_entry_d y b row := by
  obtain_dep ⟨y, hjy, hyb⟩ := Js_long_high_enum_d.witness_l Z high henum hjb
  have hyD : M.mem y hrow.carrier := (hrow.source y).mpr ⟨j, hj, hjy⟩
  exact ⟨y, (hrow.entry y b).mpr ⟨hyD, hyb⟩⟩

theoremₛ Js_long_high_row_d.mem_pool_l
    {ω α O V enumeration f n row pairs Pool : M.Domain}
    (enumerationFn : Fn0_d ω α enumeration)
    (hrow : Js_long_high_row_d α O V enumeration f n row)
    (pairRead : ∀ p, M.mem p pairs ↔
      ∃ x, M.mem x α ∧ ∃ a, M.mem a O ∧ KPair_d M p x a)
    (poolRead : ∀ row, M.mem row Pool ↔ M.MemberSubset row pairs) :
    M.mem row Pool := by
  apply (poolRead row).mpr
  intro p hp
  obtain_dep ⟨x, a, tag, hxa⟩ :=
    (Structure.IsSetRelation.mem_iff_pairMember (fn0_function_l (ZF.modelsKP Z) hrow.function).1.1).mp hp
  have hx := (fn0_function_l (ZF.modelsKP Z) hrow.function).input_mem_of_pairMember hxa
  have ha := (fn0_function_l (ZF.modelsKP Z) hrow.function).output_mem_of_pairMember hxa
  obtain_dep ⟨i, hi, hix⟩ := (hrow.source x).mp hx
  have hxα : M.mem x α := (enumerationFn.bound_l hix).2
  exact (pairRead p).mpr ⟨x, hxα, a, ha, tag⟩

theoremₛ js_long_high_record_schedule_prefix_l
    {ω α O V enumeration targetEnumeration f tests Pool n seq : M.Domain}
    (hω : M.IsOmega ω) (high : Js_long_initial_height_d α O V f)
    (henum : Js_long_high_enum_d ω α O V enumeration targetEnumeration f)
    (record : Js_long_high_record_d ω α O V enumeration f n Pool seq)
    (test : ∀ i row, Rd_entry_d i row tests ↔
      M.mem i ω ∧ Js_long_ordinal_label_row_d α O V enumeration i row) :
    Js_long_schedule_prefix_d ω Pool tests targetEnumeration V seq := by
  refine ⟨n, record.length, record.function, ?_, ?_, ?_⟩
  · intro k hk row hkr
    have hkω : M.mem k ω := hω.transitive (ZF.modelsKP Z) n record.length k hk
    obtain ⟨hrow⟩ := record.rows k row hkr
    exact (test k row).mpr ⟨hkω, Js_long_high_row_d.test_l Z high henum.source hrow⟩
  · intro i hi k hk hik row next hrow hnext
    have hkω : M.mem k ω := hω.transitive (ZF.modelsKP Z) n record.length k hk
    obtain ⟨rowData⟩ := record.rows i row hrow
    obtain ⟨nextData⟩ := record.rows k next hnext
    exact js_long_high_row_nested_l Z hω hkω hik rowData nextData
  · intro k hk row hkr j hj b hjb _ _ _ _
    obtain ⟨hrow⟩ := record.rows k row hkr
    exact Js_long_high_row_d.check_l Z high henum hrow hj hjb

theoremₛ js_long_high_record_append_l
    {ω α O V enumeration f n m Pool seq newRow : M.Domain}
    (record : Js_long_high_record_d ω α O V enumeration f n Pool seq)
    (hm : M.SuccessorOf m n)
    (hnew : Js_long_high_row_d α O V enumeration f n newRow)
    (hnewPool : M.mem newRow Pool) :
    ∃ next, Fn0_d m Pool next ∧
      (∀ k row, Rd_entry_d k row next ↔
        Js_long_append_value_d n seq newRow k row) ∧
      M.MemberSubset seq next := by
  obtainₛ next, hf, hs := ⟪k ∈ m ↦ row ∈ Pool |
    js_long_append_value_sat_l(n, seq, newRow, k, row)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro k hk
    rcases (hm k).mp hk with hkn | sameMembers
    · obtain_dep ⟨row, _, hkr⟩ := record.function.2.1 k hkn
      exact ⟨row, Or.inl ⟨hkn, hkr⟩⟩
    · have same := Z.1.eq_of_same_members k n sameMembers
      subst k
      exact ⟨newRow, Or.inr ⟨rfl, rfl⟩⟩
  case unique =>
    intro k _ row other first second
    rcases first with ⟨hkn, hfirst⟩ | ⟨firstKey, firstValue⟩
    · rcases second with ⟨_, hsecond⟩ | ⟨secondKey, _⟩
      · exact (fn0_function_l (ZF.modelsKP Z) record.function).1.2 k row other hfirst hsecond
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) n (secondKey ▸ hkn)).elim
    · rcases second with ⟨hkn, _⟩ | ⟨_, secondValue⟩
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) n (firstKey ▸ hkn)).elim
      · exact firstValue.trans secondValue.symm
  case bound =>
    intro k row _ h
    rcases h with ⟨_, hkr⟩ | ⟨rfl, rfl⟩
    · exact (record.function.bound_l hkr).2
    · exact hnewPool
  have spec (k row : M.Domain) :
      Rd_entry_d k row next ↔ Js_long_append_value_d n seq newRow k row := by
    refine (hs k row).trans ⟨And.right, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨hkn, _⟩ | ⟨rfl, _⟩
    · exact (hm k).mpr (Or.inl hkn)
    · exact hm.predecessor_mem
  refine ⟨next, fn0_of_function_l (ZF.modelsKP Z) hf, spec, ?_⟩
  intro p hp
  obtain_dep ⟨k, row, tag, hkr⟩ :=
    (Structure.IsSetRelation.mem_iff_pairMember (fn0_function_l (ZF.modelsKP Z) record.function).1.1).mp hp
  have hk := (fn0_function_l (ZF.modelsKP Z) record.function).input_mem_of_pairMember hkr
  have hknext : Rd_entry_d k row next := (spec k row).mpr (Or.inl ⟨hk, hkr⟩)
  obtain_dep ⟨q, hq, hqnext⟩ := hknext
  exact ((kp_pair_l (ZF.modelsKP Z)).unique tag hq).symm ▸ hqnext

theoremₛ js_long_high_record_start_l
    {ω α O V enumeration f Pool : M.Domain}
    (hω : M.IsOmega ω) :
    ∃ zero seq, (∀ x, ¬ M.mem x zero) ∧ M.mem zero ω ∧
      Js_long_high_record_d ω α O V enumeration f zero Pool seq := by
  obtain_dep ⟨zero, hz, hzω⟩ := hω.1.1
  have hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) zero zero Pool := ds_empty_fun_l (kp_pair_l (ZF.modelsKP Z)) hz
  have hrecord : Js_long_high_record_d ω α O V enumeration f zero Pool zero := by
    refine ⟨hzω, fn0_of_function_l (ZF.modelsKP Z) hf, ?_⟩
    intro k _ hkr
    exact (hz k (hf.input_mem_of_pairMember hkr)).elim
  exact ⟨zero, zero, hz, hzω, hrecord⟩

theoremₛ js_long_high_record_extend_l
    {ω α O V enumeration targetEnumeration f tests Pool n seq : M.Domain}
    (hω : M.IsOmega ω) (high : Js_long_initial_height_d α O V f)
    (henum : Js_long_high_enum_d ω α O V enumeration targetEnumeration f)
    (hn : M.mem n ω)
    (test : ∀ i row, Rd_entry_d i row tests ↔
      M.mem i ω ∧ Js_long_ordinal_label_row_d α O V enumeration i row)
    (poolClosed : ∀ {k row : M.Domain}, M.mem k ω →
      Js_long_high_row_d α O V enumeration f k row → M.mem row Pool)
    (record : Js_long_high_record_d ω α O V enumeration f n Pool seq) :
    ∃ m next, M.mem m ω ∧ M.SuccessorOf m n ∧
      Js_long_high_record_d ω α O V enumeration f m Pool next ∧
      M.MemberSubset seq next ∧
      Js_long_schedule_prefix_d ω Pool tests targetEnumeration V next := by
  obtain_dep ⟨m, hm, hmω⟩ := hω.1.2 n hn
  obtain_dep ⟨newRow, ⟨hnew⟩⟩ := js_long_high_row_exists_l Z high henum.source
  have hnewPool : M.mem newRow Pool := poolClosed hn hnew
  obtain_dep ⟨next, hnextFn, hnextSpec, hsub⟩ :=
    js_long_high_record_append_l Z record hm hnew hnewPool
  have hrecord : Js_long_high_record_d ω α O V enumeration f m Pool next := by
    refine ⟨hmω, hnextFn, ?_⟩
    intro k row hkr
    rcases (hnextSpec k row).mp hkr with ⟨hkn, hkr⟩ | ⟨rfl, rfl⟩
    · exact record.rows k row hkr
    · exact ⟨hnew⟩
  refine ⟨m, next, hmω, hm, hrecord, hsub, ?_⟩
  exact js_long_high_record_schedule_prefix_l Z hω high henum hrecord test

theoremₛ js_long_high_record_extend_power_pool_l
    {ω α O V enumeration targetEnumeration f tests Pool pairs n seq : M.Domain}
    (hω : M.IsOmega ω) (high : Js_long_initial_height_d α O V f)
    (henum : Js_long_high_enum_d ω α O V enumeration targetEnumeration f)
    (hn : M.mem n ω)
    (test : ∀ i row, Rd_entry_d i row tests ↔
      M.mem i ω ∧ Js_long_ordinal_label_row_d α O V enumeration i row)
    (pairRead : ∀ p, M.mem p pairs ↔
      ∃ x, M.mem x α ∧ ∃ a, M.mem a O ∧ KPair_d M p x a)
    (poolRead : ∀ row, M.mem row Pool ↔ M.MemberSubset row pairs)
    (record : Js_long_high_record_d ω α O V enumeration f n Pool seq) :
    ∃ m next, M.mem m ω ∧ M.SuccessorOf m n ∧
      Js_long_high_record_d ω α O V enumeration f m Pool next ∧
      M.MemberSubset seq next ∧
      Js_long_schedule_prefix_d ω Pool tests targetEnumeration V next := by
  apply js_long_high_record_extend_l Z hω high henum hn test ?_ record
  intro k row hk hrow
  exact Js_long_high_row_d.mem_pool_l Z henum.source hrow pairRead poolRead

theoremₛ js_long_high_record_extend_tree_node_l
    {ω α O V enumeration targetEnumeration f tests Pool Seq T pairs n seq : M.Domain}
    (hω : M.IsOmega ω) (high : Js_long_initial_height_d α O V f)
    (henum : Js_long_high_enum_d ω α O V enumeration targetEnumeration f)
    (hn : M.mem n ω)
    (test : ∀ i row, Rd_entry_d i row tests ↔
      M.mem i ω ∧ Js_long_ordinal_label_row_d α O V enumeration i row)
    (pairRead : ∀ p, M.mem p pairs ↔
      ∃ x, M.mem x α ∧ ∃ a, M.mem a O ∧ KPair_d M p x a)
    (poolRead : ∀ row, M.mem row Pool ↔ M.MemberSubset row pairs)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω Pool Seq)
    (treeSpec : ∀ seq, M.mem seq T ↔ M.mem seq Seq ∧
      Js_long_schedule_prefix_d ω Pool tests targetEnumeration V seq)
    (record : Js_long_high_record_d ω α O V enumeration f n Pool seq) :
    ∃ m next, M.mem m ω ∧ M.SuccessorOf m n ∧
      Js_long_high_record_d ω α O V enumeration f m Pool next ∧
      M.MemberSubset seq next ∧ M.mem next T := by
  obtain_dep ⟨m, next, hmω, hm, hrecord, hsub, hprefix⟩ :=
    js_long_high_record_extend_power_pool_l Z hω high henum hn test
      pairRead poolRead record
  refine ⟨m, next, hmω, hm, hrecord, hsub, ?_⟩
  apply (treeSpec next).mpr
  exact ⟨(space next).mpr ⟨m, hmω, fn0_function_l (ZF.modelsKP Z) hrecord.function⟩, hprefix⟩

theoremₛ js_long_high_record_tree_node_l
    {ω α O V enumeration targetEnumeration f tests Pool Seq T n seq : M.Domain}
    (hω : M.IsOmega ω) (high : Js_long_initial_height_d α O V f)
    (henum : Js_long_high_enum_d ω α O V enumeration targetEnumeration f)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω Pool Seq)
    (treeSpec : ∀ seq, M.mem seq T ↔ M.mem seq Seq ∧
      Js_long_schedule_prefix_d ω Pool tests targetEnumeration V seq)
    (record : Js_long_high_record_d ω α O V enumeration f n Pool seq)
    (test : ∀ i row, Rd_entry_d i row tests ↔
      M.mem i ω ∧ Js_long_ordinal_label_row_d α O V enumeration i row) :
    M.mem seq T := by
  apply (treeSpec seq).mpr
  refine ⟨(space seq).mpr ⟨n, record.length, fn0_function_l (ZF.modelsKP Z) record.function⟩, ?_⟩
  exact js_long_high_record_schedule_prefix_l Z hω high henum record test

theoremₛ js_long_high_schedule_tree_power_pool_l
    {ω α O V targetEnumeration tests : M.Domain}
    (hω : M.IsOmega ω) :
    ∃ pairs Pool Seq T,
      (∀ p, M.mem p pairs ↔
        ∃ x, M.mem x α ∧ ∃ a, M.mem a O ∧ KPair_d M p x a) ∧
      (∀ row, M.mem row Pool ↔ M.MemberSubset row pairs) ∧
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω Pool Seq ∧ Tree_d Seq T ∧
      (∀ seq, M.mem seq T ↔ M.mem seq Seq ∧
        Js_long_schedule_prefix_d ω Pool tests targetEnumeration V seq) := by
  obtainₛ pairs, pairRead := ⟪α × O⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ Pool, poolRead := ⟪𝒫(pairs)⟫ via Z
  obtain_dep ⟨Seq, space⟩ := js_long_finite_sequence_space_l Z hω (X := Pool)
  obtainₛ T, read := ⟪s ∈ Seq |
    js_long_schedule_prefix_sat_l(ω, Pool, tests, targetEnumeration, V, s)⟫
  have tree : Tree_d Seq T := by
    refine ⟨?_, ?_⟩
    · intro s hs
      exact ((read s).mp hs).1
    · intro s hs t ht hts
      apply (read t).mpr
      exact ⟨ht, js_long_schedule_prefix_prefix_l Z hω space ((read s).mp hs).2 ht hts⟩
  exact ⟨pairs, Pool, Seq, T, pairRead, poolRead, space, tree, read⟩

end
end YesMetaZFC.SetTheory.InnerModel.NoWoodin
