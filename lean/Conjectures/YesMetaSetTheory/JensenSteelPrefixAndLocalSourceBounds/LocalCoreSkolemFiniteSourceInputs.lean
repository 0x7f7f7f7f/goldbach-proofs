import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.LocalCoreSkolemReflectedRowTable
import YesMetaZFC.Model.SetTheory.Source.FinitePartial

/-! # Lemma 6.1：Skolem 像表的有限源内输入

源载体的配对与并集封闭性构造全部内部有限函数图。公式码的有限程序逐行
坐标均在 `ω` 中，因此每个码、每个标签及其 Kuratowski 参数码都在源载体中。
有限函数图的两次并集给出包含全部坐标的实际值界。

这些输入替换反射像表中的 `finiteMem`、`codeMem` 与 `valueBound`，并直接
供应给已有的有限厚壳像消费者；不增加独立公理或编译提示。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 由源内配对构造 Kuratowski 对，并保留实际对码的成员性。 -/
private theoremₛ js_skolem_kpair_mem_of_pair_l
    {carrier left right : M.Domain}
    (pair : ∀ a b, M.mem a carrier → M.mem b carrier →
      ∃ code, M.mem code carrier ∧ Pair_d M code a b)
    (hleft : M.mem left carrier) (hright : M.mem right carrier) :
    ∃ code, M.mem code carrier ∧ KPair_d M code left right := by
  obtain_dep ⟨singleCode, hsingle, hsingleSpec⟩ := pair left left hleft hleft
  obtain_dep ⟨bothCode, hboth, hbothSpec⟩ := pair left right hleft hright
  obtain_dep ⟨code, hcode, hcodeSpec⟩ := pair singleCode bothCode hsingle hboth
  exact ⟨code, hcode, singleCode, bothCode,
    (fun value => (hsingleSpec value).trans ⟨fun h => h.elim id id, Or.inl⟩),
    hbothSpec, hcodeSpec⟩

/-- 两次源内并集收集有限函数图的全部坐标。 -/
private theoremₛ js_skolem_envelope_of_union_l
    {carrier graph : M.Domain}
    (union : ∀ value, M.mem value carrier →
      ∃ code, M.mem code carrier ∧ M.IsUnionOf code value)
    (hgraph : M.mem graph carrier) :
    ∃ bound, M.mem bound carrier ∧
      ∀ left right, Rd_entry_d left right graph → M.mem left bound ∧ M.mem right bound := by
  obtain_dep ⟨first, hfirst, hfirstSpec⟩ := union graph hgraph
  obtain_dep ⟨bound, hbound, hboundSpec⟩ := union first hfirst
  refine ⟨bound, hbound, fun left right hedge => ?_⟩
  obtain_dep ⟨code, hcode, hgraphCode⟩ := hedge
  have contains value (hvalue : value = left ∨ value = right) : M.mem value bound := by
    obtain_dep ⟨inner, hinner, hvalueInner⟩ := (kpair_union_l M hcode value).mpr hvalue
    exact (hboundSpec value).mpr
      ⟨inner, (hfirstSpec inner).mpr ⟨code, hgraphCode, hinner⟩, hvalueInner⟩
  exact ⟨contains left (Or.inl rfl), contains right (Or.inr rfl)⟩

/-- 有限全函数由源内配对、并集和内部有限归纳构造。 -/
private theoremₛ js_skolem_finite_function_mem_of_pair_union_l
    {ω carrier length tuple : M.Domain}
    (hω : M.IsOmega ω) (hcarrier : M.TransitiveSet carrier)
    (pair : ∀ a b, M.mem a carrier → M.mem b carrier →
      ∃ code, M.mem code carrier ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value carrier →
      ∃ code, M.mem code carrier ∧ M.IsUnionOf code value)
    (hωcarrier : M.mem ω carrier)
    (hlength : M.mem length ω)
    (htuple : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple length carrier) :
    M.mem tuple carrier := by
  exact sc_finite_function_l (ZF.modelsKP Z) hω hcarrier pair union
    hωcarrier (fun value hvalue => hvalue) hlength
    (fn0_of_function_l (ZF.modelsKP Z) htuple)

/-- 合法有限程序的每个指令都属于源内的固定自然数乘积。 -/
private theoremₛ js_skolem_program_mem_of_pair_union_l
    {ω carrier length program : M.Domain}
    (hω : M.IsOmega ω) (hcarrier : M.TransitiveSet carrier)
    (pair : ∀ a b, M.mem a carrier → M.mem b carrier →
      ∃ code, M.mem code carrier ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value carrier →
      ∃ code, M.mem code carrier ∧ M.IsUnionOf code value)
    (hωcarrier : M.mem ω carrier)
    (hprogram : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω length program) :
    M.mem program carrier := by
  have nodeMem {row node : M.Domain} (edge : M.PairMember (kp_pair_l (ZF.modelsKP Z)) row node program) :
      M.mem node carrier := by
    have hrow : M.mem row length := (hprogram.2.1.2.2 row).mpr ⟨node, edge⟩
    have hrowω : M.mem row ω :=
      hω.transitive (ZF.modelsKP Z) length hprogram.1 row hrow
    have earlier {index : M.Domain} (hindex : M.mem index row) : M.mem index ω :=
      hω.transitive (ZF.modelsKP Z) row hrowω index hindex
    have nodeBound {opcode : Nat} {left right : M.Domain}
        (hop : Sop_d (kp_pair_l (ZF.modelsKP Z)) opcode node left right)
        (hleft : M.mem left ω) (hright : M.mem right ω) : M.mem node carrier := by
      obtain_dep ⟨arguments, number, hnumber, harguments, hcode⟩ := hop
      have hnumberCarrier : M.mem number carrier :=
        hcarrier ω hωcarrier number (num_mem_l Z.1 hω hnumber)
      have hleftCarrier : M.mem left carrier := hcarrier ω hωcarrier left hleft
      have hrightCarrier : M.mem right carrier := hcarrier ω hωcarrier right hright
      obtain_dep ⟨argumentsCarrier, hargumentsCarrier, hargumentsPair⟩ :=
        js_skolem_kpair_mem_of_pair_l pair hleftCarrier hrightCarrier
      have hargumentsInCarrier : M.mem arguments carrier :=
        ((kp_pair_l (ZF.modelsKP Z)).unique hargumentsPair harguments) ▸ hargumentsCarrier
      obtain_dep ⟨nodeCarrier, hnodeCarrier, hnodePair⟩ :=
        js_skolem_kpair_mem_of_pair_l pair hnumberCarrier hargumentsInCarrier
      exact ((kp_pair_l (ZF.modelsKP Z)).unique hnodePair hcode) ▸ hnodeCarrier
    rcases hprogram.2.2 row node edge with
      ⟨left, right, hop, hleft, hright⟩ |
      ⟨left, right, hop, hleft, hright⟩ |
      ⟨left, right, hop, hleft, hright⟩ |
      ⟨left, right, hop, hleft, hright⟩
    · exact nodeBound hop hleft hright
    · exact nodeBound hop hleft hright
    · exact nodeBound hop (earlier hleft) (earlier hright)
    · exact nodeBound hop hleft (earlier hright)
  have hfunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) program length carrier :=
    ⟨hprogram.2.1.2.1, hprogram.2.1.2.2, fun row hrow => by
      obtain_dep ⟨node, edge⟩ := (hprogram.2.1.2.2 row).mp hrow
      exact ⟨node, nodeMem edge, edge⟩⟩
  exact js_skolem_finite_function_mem_of_pair_union_l Z hω hcarrier pair union hωcarrier
    hprogram.1 hfunction

/-- 每个实际公式码由有限程序和根编号的 Kuratowski 对构成。 -/
private theoremₛ js_skolem_formula_code_mem_of_pair_union_l
    {ω carrier codeSet formula : M.Domain}
    (hω : M.IsOmega ω) (hcarrier : M.TransitiveSet carrier)
    (pair : ∀ a b, M.mem a carrier → M.mem b carrier →
      ∃ code, M.mem code carrier ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value carrier →
      ∃ code, M.mem code carrier ∧ M.IsUnionOf code value)
    (hωcarrier : M.mem ω carrier)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP Z)) ω codeSet) (hformula : M.mem formula codeSet) :
    M.mem formula carrier := by
  obtain_dep ⟨length, program, root, hcode, hprogram, hroot⟩ :=
    (codes formula).mp hformula
  have hprogramCarrier :=
    js_skolem_program_mem_of_pair_union_l Z hω hcarrier pair union hωcarrier hprogram
  have hrootω : M.mem root ω :=
    hω.transitive (ZF.modelsKP Z) length hprogram.1 root hroot
  have hrootCarrier : M.mem root carrier := hcarrier ω hωcarrier root hrootω
  obtain_dep ⟨codeCarrier, hcodeCarrier, hcodePair⟩ :=
    js_skolem_kpair_mem_of_pair_l pair hprogramCarrier hrootCarrier
  exact ((kp_pair_l (ZF.modelsKP Z)).unique hcodePair hcode) ▸ hcodeCarrier

/-- 有限实参图属于源载体。 -/
theoremₛ js_skolem_code_mem_of_pair_union_l
    {ω carrier codeSet labels length label tuple code : M.Domain}
    (hω : M.IsOmega ω) (hcarrier : M.TransitiveSet carrier)
    (pair : ∀ a b, M.mem a carrier → M.mem b carrier →
      ∃ code, M.mem code carrier ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value carrier →
      ∃ code, M.mem code carrier ∧ M.IsUnionOf code value)
    (hωcarrier : M.mem ω carrier)
    (codes : Scode_d (kp_pair_l (ZF.modelsKP Z)) ω codeSet)
    (hlabels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) labels codeSet ω)
    (hlength : M.mem length ω) (hlabel : M.mem label labels)
    (htuple : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple length carrier)
    (hcode : (kp_pair_l (ZF.modelsKP Z)).Codes code label tuple) :
    M.mem code carrier := by
  have htupleCarrier :=
    js_skolem_finite_function_mem_of_pair_union_l Z hω hcarrier pair union hωcarrier
      hlength htuple
  obtain_dep ⟨formula, hformula, index, hindex, hlabelPair⟩ :=
    (hlabels label).mp hlabel
  have hformulaCarrier :=
    js_skolem_formula_code_mem_of_pair_union_l Z hω hcarrier pair union hωcarrier
      codes hformula
  have hindexCarrier : M.mem index carrier :=
    hcarrier ω hωcarrier index hindex
  obtain_dep ⟨labelCarrier, hlabelCarrier, hlabelPairCarrier⟩ :=
    js_skolem_kpair_mem_of_pair_l pair hformulaCarrier hindexCarrier
  have hlabelInCarrier : M.mem label carrier :=
    ((kp_pair_l (ZF.modelsKP Z)).unique hlabelPairCarrier hlabelPair) ▸ hlabelCarrier
  obtain_dep ⟨codeCarrier, hcodeCarrier, hcodePair⟩ :=
    js_skolem_kpair_mem_of_pair_l pair hlabelInCarrier htupleCarrier
  exact ((kp_pair_l (ZF.modelsKP Z)).unique hcodePair hcode) ▸ hcodeCarrier

/-- 有限函数图的全部输入和输出坐标落在同一个源内包络中。 -/
theoremₛ js_skolem_value_bound_of_pair_union_l
    {ω carrier length tuple : M.Domain}
    (hω : M.IsOmega ω) (hcarrier : M.TransitiveSet carrier)
    (pair : ∀ a b, M.mem a carrier → M.mem b carrier →
      ∃ code, M.mem code carrier ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value carrier →
      ∃ code, M.mem code carrier ∧ M.IsUnionOf code value)
    (hωcarrier : M.mem ω carrier)
    (hlength : M.mem length ω)
    (htuple : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple length carrier) :
    ∃ bound, M.mem bound carrier ∧ Fn0_d length bound tuple := by
  have htupleCarrier :=
    js_skolem_finite_function_mem_of_pair_union_l Z hω hcarrier pair union hωcarrier
      hlength htuple
  obtain_dep ⟨bound, hbound, hboundSpec⟩ :=
    js_skolem_envelope_of_union_l union htupleCarrier
  exact ⟨bound, hbound, (fn0_of_function_l (ZF.modelsKP Z) htuple).retarget_l
    (fun input output edge => (hboundSpec input output edge).2)⟩

/-- 由实际源配对与并集一次性供应反射像表的三个有限输入。 -/
theoremₛ js_skolem_finite_source_inputs_of_pair_union_l
    {ω sourceCode carrier default formulaSet tupleSpace labels domain graph : M.Domain}
    (hω : M.IsOmega ω) (hcarrier : M.TransitiveSet carrier)
    (pair : ∀ a b, M.mem a carrier → M.mem b carrier →
      ∃ code, M.mem code carrier ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value carrier →
      ∃ code, M.mem code carrier ∧ M.IsUnionOf code value)
    (hωcarrier : M.mem ω carrier)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω sourceCode carrier default formulaSet tupleSpace labels domain graph) :
    (∀ {length tuple : M.Domain}, M.mem length ω →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple length carrier → M.mem tuple carrier) ∧
    (∀ {length label tuple code : M.Domain}, M.mem length ω → M.mem label labels →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple length carrier → (kp_pair_l (ZF.modelsKP Z)).Codes code label tuple →
      M.mem code carrier) ∧
    (∀ {length tuple : M.Domain}, M.mem length ω →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple length carrier →
      ∃ bound, M.mem bound carrier ∧ Fn0_d length bound tuple) := by
  have finiteMem : ∀ {length tuple : M.Domain}, M.mem length ω →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple length carrier → M.mem tuple carrier := by
    intro length tuple hlength htuple
    exact js_skolem_finite_function_mem_of_pair_union_l Z hω hcarrier pair union hωcarrier
      hlength htuple
  have codeMem : ∀ {length label tuple code : M.Domain}, M.mem length ω →
      M.mem label labels → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple length carrier →
      (kp_pair_l (ZF.modelsKP Z)).Codes code label tuple → M.mem code carrier := by
    intro length label tuple code hlength hlabel htuple hcode
    exact js_skolem_code_mem_of_pair_union_l Z hω hcarrier pair union hωcarrier
      sourceRule.codes sourceRule.labels hlength hlabel htuple hcode
  have valueBound : ∀ {length tuple : M.Domain}, M.mem length ω →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple length carrier →
      ∃ bound, M.mem bound carrier ∧ Fn0_d length bound tuple := by
    intro length tuple hlength htuple
    exact js_skolem_value_bound_of_pair_union_l Z hω hcarrier pair union hωcarrier
      hlength htuple
  exact ⟨finiteMem, codeMem, valueBound⟩

/-- 第 55 轮壳像消费者的源配对/并集版本：三个外给有限闭包结论均由实际载体导出。 -/
theoremₛ js_skolem_reflected_finitary_hull_iteration_image_pair_union_l
    {ω sourceCode targetCode carrier sourceRelation targetCarrier targetRelation map
      default defaultImage formulaSet tupleSpace labels domain graph seed targetSeed hullImage : M.Domain}
    (hω : M.IsOmega ω) (hcarrier : M.TransitiveSet carrier)
    (htarget : M.TransitiveSet targetCarrier)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) sourceCode carrier sourceRelation)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) targetCode targetCarrier targetRelation)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω sourceCode targetCode carrier targetCarrier map)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω sourceCode carrier default formulaSet tupleSpace labels domain graph)
    (hωcarrier : M.mem ω carrier) (baseImage : Rd_entry_d default defaultImage map)
    (pair : ∀ a b, M.mem a carrier → M.mem b carrier →
      ∃ code, M.mem code carrier ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value carrier →
      ∃ code, M.mem code carrier ∧ M.IsUnionOf code value)
    (ruleFixed : ∀ label, M.mem label labels → Rd_entry_d label label map)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) map seed targetSeed)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω carrier labels graph seed hullImage) :
    ∃ targetGraph imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) map hullImage imageSet ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω targetCarrier labels targetGraph targetSeed imageSet := by
  obtain ⟨finiteMem, codeMem, valueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z hω hcarrier pair union hωcarrier sourceRule
  exact js_skolem_reflected_finitary_hull_iteration_image_l Z hω hcarrier htarget source target arrow
    sourceRule hωcarrier baseImage finiteMem codeMem valueBound ruleFixed seedImage hull

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
