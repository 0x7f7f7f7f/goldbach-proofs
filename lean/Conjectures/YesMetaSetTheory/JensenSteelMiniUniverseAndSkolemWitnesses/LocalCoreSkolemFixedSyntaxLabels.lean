import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.LocalCoreSkolemFiniteSourceInputs

/-! # Lemma 6.1：实际 Skolem 语法标签的固定性

公式码在当前编码中是 `(有限程序, 根行号)`，标签是 `(公式码, ω 编号)`。
源内配对与并集先给出有限程序、公式码和标签的实际成员性；初等图对 ω 的
逐点固定性再沿指令的 Kuratowski 编码、有限函数图、公式码和标签逐层读回。
因此第 56 轮真实源配对/并集壳像消费者所需的 `ruleFixed` 不再是外给前提。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际源配对与并集封闭性固定全部合法 Skolem 标签。 -/
theoremₛ js_skolem_rule_fixed_of_syntax_pair_union_l
    {ω sourceCode targetCode carrier sourceRelation targetCarrier targetRelation map
      default formulaSet tupleSpace labels domain graph : M.Domain}
    (hω : M.IsOmega ω) (hcarrier : M.TransitiveSet carrier)
    (htarget : M.TransitiveSet targetCarrier)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) sourceCode carrier sourceRelation)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) targetCode targetCarrier targetRelation)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω sourceCode targetCode carrier targetCarrier map)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω sourceCode carrier default formulaSet tupleSpace labels domain graph)
    (hωcarrier : M.mem ω carrier)
    (pair : ∀ a b, M.mem a carrier → M.mem b carrier →
      ∃ code, M.mem code carrier ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value carrier →
      ∃ code, M.mem code carrier ∧ M.IsUnionOf code value) :
    ∀ label, M.mem label labels → Rd_entry_d label label map := by
  obtain ⟨finiteMem, _, valueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z hω hcarrier pair union hωcarrier sourceRule
  have natural := arrow.natural_l Z hω hcarrier htarget source target hωcarrier
  have kpairMem {left right : M.Domain}
      (hleft : M.mem left carrier) (hright : M.mem right carrier) :
      ∃ code, M.mem code carrier ∧ KPair_d M code left right := by
    obtain_dep ⟨singleCode, hsingle, hsingleSpec⟩ := pair left left hleft hleft
    obtain_dep ⟨bothCode, hboth, hbothSpec⟩ := pair left right hleft hright
    obtain_dep ⟨code, hcode, hcodeSpec⟩ := pair singleCode bothCode hsingle hboth
    exact ⟨code, hcode, singleCode, bothCode,
      (fun value => (hsingleSpec value).trans ⟨fun h => h.elim id id, Or.inl⟩),
      hbothSpec, hcodeSpec⟩
  have programFunction {length program : M.Domain}
      (hprogram : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω length program) :
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) program length carrier := by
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
          kpairMem hleftCarrier hrightCarrier
        have hargumentsInCarrier : M.mem arguments carrier :=
          ((kp_pair_l (ZF.modelsKP Z)).unique hargumentsPair harguments) ▸ hargumentsCarrier
        obtain_dep ⟨nodeCarrier, hnodeCarrier, hnodePair⟩ :=
          kpairMem hnumberCarrier hargumentsInCarrier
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
    exact ⟨hprogram.2.1.2.1, hprogram.2.1.2.2, fun row hrow => by
      obtain_dep ⟨node, edge⟩ := (hprogram.2.1.2.2 row).mp hrow
      exact ⟨node, nodeMem edge, edge⟩⟩
  have formulaMem {codeSet formula : M.Domain}
      (codes : Scode_d (kp_pair_l (ZF.modelsKP Z)) ω codeSet) (hformula : M.mem formula codeSet) :
      M.mem formula carrier := by
    obtain_dep ⟨length, program, root, hcode, hprogram, hroot⟩ :=
      (codes formula).mp hformula
    have hfunction := programFunction hprogram
    have hprogramCarrier := finiteMem hprogram.1 hfunction
    have hrootω : M.mem root ω :=
      hω.transitive (ZF.modelsKP Z) length hprogram.1 root hroot
    have hrootCarrier : M.mem root carrier := hcarrier ω hωcarrier root hrootω
    obtain_dep ⟨code, hcodeCarrier, hcodePair⟩ := kpairMem hprogramCarrier hrootCarrier
    exact ((kp_pair_l (ZF.modelsKP Z)).unique hcodePair hcode) ▸ hcodeCarrier
  have formulaFixed {codeSet formula : M.Domain}
      (codes : Scode_d (kp_pair_l (ZF.modelsKP Z)) ω codeSet) (hformula : M.mem formula codeSet) :
      Rd_entry_d formula formula map := by
    obtain_dep ⟨length, program, root, hcode, hprogram, hroot⟩ :=
      (codes formula).mp hformula
    have hfunction := programFunction hprogram
    have hprogramCarrier := finiteMem hprogram.1 hfunction
    obtain_dep ⟨_, hbound, hboundFn⟩ := valueBound hprogram.1 hfunction
    have nodeFixed {row node : M.Domain} (edge : M.PairMember (kp_pair_l (ZF.modelsKP Z)) row node program) :
        Rd_entry_d node node map := by
      have hrow : M.mem row length := (hprogram.2.1.2.2 row).mpr ⟨node, edge⟩
      have hrowω : M.mem row ω :=
        hω.transitive (ZF.modelsKP Z) length hprogram.1 row hrow
      have earlier {index : M.Domain} (hindex : M.mem index row) : M.mem index ω :=
        hω.transitive (ZF.modelsKP Z) row hrowω index hindex
      have hnode : M.mem node carrier := hfunction.output_mem_of_pairMember edge
      have finish {opcode : Nat} {left right : M.Domain}
          (hop : Sop_d (kp_pair_l (ZF.modelsKP Z)) opcode node left right)
          (hleft : M.mem left ω) (hright : M.mem right ω) :
          Rd_entry_d node node map := by
        obtain_dep ⟨arguments, number, hnumber, harguments, hnodeCode⟩ := hop
        have hnumberFixed := natural number (num_mem_l Z.1 hω hnumber)
        have hargumentsMem : M.mem arguments carrier :=
          (KPair_d.mem_l M hnodeCode hcarrier hnode).2
        have hargumentsFixed := arrow.fixed_pair_l Z hω hcarrier htarget source target
          hargumentsMem harguments (natural left hleft) (natural right hright)
        exact arrow.fixed_pair_l Z hω hcarrier htarget source target
          hnode hnodeCode hnumberFixed hargumentsFixed
      rcases hprogram.2.2 row node edge with
        ⟨left, right, hop, hleft, hright⟩ |
        ⟨left, right, hop, hleft, hright⟩ |
        ⟨left, right, hop, hleft, hright⟩ |
        ⟨left, right, hop, hleft, hright⟩
      · exact finish hop hleft hright
      · exact finish hop hleft hright
      · exact finish hop (earlier hleft) (earlier hright)
      · exact finish hop hleft (earlier hright)
    have hprogramFixed := arrow.fixed_function_l Z hω hcarrier htarget source target
      (natural length hprogram.1)
      (fun index hindex => natural index
        (hω.transitive (ZF.modelsKP Z) length hprogram.1 index hindex))
      hbound hprogramCarrier hboundFn (fun _ _ edge => nodeFixed edge)
    have hrootω : M.mem root ω :=
      hω.transitive (ZF.modelsKP Z) length hprogram.1 root hroot
    exact arrow.fixed_pair_l Z hω hcarrier htarget source target
      (formulaMem codes hformula) hcode hprogramFixed (natural root hrootω)
  intro label hlabel
  obtain_dep ⟨formula, hformula, index, hindex, hlabelPair⟩ :=
    (sourceRule.labels label).mp hlabel
  have hformulaCarrier := formulaMem sourceRule.codes hformula
  have hindexCarrier : M.mem index carrier := hcarrier ω hωcarrier index hindex
  obtain_dep ⟨code, hcodeCarrier, hcodePair⟩ := kpairMem hformulaCarrier hindexCarrier
  have hlabelCarrier : M.mem label carrier := ((kp_pair_l (ZF.modelsKP Z)).unique hcodePair hlabelPair) ▸ hcodeCarrier
  exact arrow.fixed_pair_l Z hω hcarrier htarget source target
    hlabelCarrier hlabelPair (formulaFixed sourceRule.codes hformula) (natural index hindex)

/-- 第 56 轮真实源配对/并集壳像定理的无外给 `ruleFixed` 版本。 -/
theoremₛ js_skolem_reflected_finitary_hull_iteration_image_fixed_syntax_pair_union_l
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
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) map seed targetSeed)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω carrier labels graph seed hullImage) :
    ∃ targetGraph imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) map hullImage imageSet ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω targetCarrier labels targetGraph targetSeed imageSet := by
  have ruleFixed := js_skolem_rule_fixed_of_syntax_pair_union_l Z hω hcarrier htarget
    source target arrow sourceRule hωcarrier pair union
  exact js_skolem_reflected_finitary_hull_iteration_image_pair_union_l Z hω hcarrier htarget
    source target arrow sourceRule hωcarrier baseImage pair union ruleFixed seedImage hull

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
