import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.LocalCoreOldRootCanonicalLabelInputs
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.LocalCoreOldRootTailThickRule

/-! # Lemma 6.1：最小构造选中的见证行与旧根矛盾

`Ssk_wit_d` 是公式满足关系，同一公式的任意两个见证一般不相等，所以本文件
不为任意 `Ssk_wit_d` 结论函数性。旧消费者
`js_local_core_weasel_old_root_tail_thick_rule_contradiction_l` 的
`tailFunctional` 前提由两条只作用于实际选中候选的受限陈述取代：

* `js_tail_canonical_row_complete_on_selected_candidates_l`：已经由最小构造
  认证为规范值（`Ra_sw_val_d`）的实际见证候选，必是尾图 `hullGraph` 的实际
  图行。这是对 actual selected witness candidates 的行完备性。
* `js_tail_selected_witness_rows_l`：源最小行沿首腿的实际像与尾图复制行
  在同一共享标签上取同一值。这是只作用于两张实际图行的受限函数性。

`js_local_core_weasel_old_root_tail_thick_rule_selected_rows_contradiction_l`
把实际认证的最小/复制行接回原旧根矛盾：除 `tailFunctional` 外，原有前提、
模型区分（`W` 根模型、`X` 阶段模型、`Y` 终端模型）以及受限首腿
`stageGraph` 的尾腿反射路线全部保留。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 受限行完备性：最小构造认证的规范见证候选就是尾图的实际图行。

`canonical` 给出最小构造选出的规范值，`witness` 说明该候选是实际见证。
尾图在共享标签 `t` 的码上只有一行；该行若有见证则由 `targetCanonical`
也是规范值，再由目标实际良序的唯一性与候选相同。默认支断言目标侧没有
见证，与 `witness` 矛盾。因此不需要任意 `Ssk_wit_d` 的函数性。 -/
theoremₛ js_tail_canonical_row_complete_on_selected_candidates_l
    {ω stageCode X tailDefault tailCodes tailTupleSpace hullTable hullDomain
      hullGraph stageLevel δ stageOrder t a i s y : M.Domain}
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodes tailTupleSpace
      hullTable hullDomain hullGraph)
    (od : M.IsOrdinal δ) (targetOrder : Ra_order_value_d stageLevel δ X stageOrder)
    (targetCanonical : ∀ {t a i s q z : M.Domain}, M.mem t hullTable → KPair_d M t a i →
      (kp_pair_l (ZF.modelsKP Z)).Codes q t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) q z hullGraph →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z →
      Ra_sw_val_d (ZF.modelsKP Z) stageLevel X stageOrder tailDefault a i s z)
    (ht : M.mem t hullTable) (hti : KPair_d M t a i)
    (hparams : ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X)
    (hyX : M.mem y X)
    (witness : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y)
    (canonical : Ra_sw_val_d (ZF.modelsKP Z) stageLevel X stageOrder tailDefault a i s y) :
    ∃ q, (kp_pair_l (ZF.modelsKP Z)).Codes q t s ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y hullGraph := by
  obtain_dep ⟨q, hq⟩ := (kp_pair_l (ZF.modelsKP Z)).total t s
  have qD : M.mem q hullDomain :=
    (tailRule.domain q).mpr ⟨t, ht, s, (tailRule.params s).mpr hparams, hq⟩
  obtain_dep ⟨z, _, hqz⟩ := tailRule.graph.2.2 q qD
  obtain_dep ⟨a₀, i₀, t₀, s₀, hti₀, hqs₀, choice⟩ := tailRule.select q z hqz
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hqs₀
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hti hti₀
  rcases choice with real | ⟨absent, _⟩
  · have zCanonical := targetCanonical ht hti hq hqz real
    have same := Ra_sw_val_d.unique_l canonical zCanonical
      (ra_order_coherence_l (ZF.models_kpi_l Z) od targetOrder).2.1
    exact ⟨q, hq, same.symm ▸ hqz⟩
  · exact (absent ⟨y, hyX, witness⟩).elim

/-- 两张实际图行的受限函数性：源最小行与尾图复制行在同一共享标签上同值。

源侧实际图行 `(p, x)` 由已经执行的有界最小式读回成源规范值，`tupleImage`
是同一有限参数列沿首腿的实际像，`hxy` 是该行值的实际像。尾图实际行
`(q, z)` 由 R1 反射表读回成目标规范值。两侧规范值沿 `sw_graph_l` 的同一
初等图搬运后，由目标实际良序的唯一性相同。 -/
theoremₛ js_tail_selected_witness_rows_l
    {ω rootCode stageCode W R X P e rootDefault tailDefault
      rootCodes tailCodes rootParams tailParams rootDomain tailDomain
      rootRuleGraph hullGraph hullTable rootLevel stageLevel α β γ δ
      rootOrder stageOrder Cw t a i s s' p x y q z : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W) (hX : M.TransitiveSet X)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P)
    (firstArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode stageCode W X e)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodes tailParams
      hullTable tailDomain hullGraph)
    (baseImage : Rd_entry_d rootDefault tailDefault e)
    (hωW : M.mem ω W)
    (pair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (oa : M.IsOrdinal α) (sourceLevel : Ja_value_d rootLevel α W)
    (ob : M.IsOrdinal β) (targetLevel : Ja_value_d stageLevel β X)
    (og : M.IsOrdinal γ) (sourceOrder : Ra_order_value_d rootLevel γ W rootOrder)
    (od : M.IsOrdinal δ) (targetOrder : Ra_order_value_d stageLevel δ X stageOrder)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) rootCode W rootLevel R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) stageCode X stageLevel P)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) rootCode R stageCode P e sx.1 sy.1)
    (subCw : M.MemberSubset Cw W) (trCw : M.TransitiveSet Cw)
    (localize : ∀ {a i s w}, Js_early_skolem_witness_pack_d (ZF.modelsKP Z) rootLevel W
      rootDefault a i s w → M.mem w Cw)
    (sourceReadback : ∀ {t a i s p x n}, M.mem t hullTable → KPair_d M t a i →
      (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootRuleGraph →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault a i s x →
      M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n W →
      js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
        (js_early_skolem_bounded_minimum_env rootLevel Cw rootOrder rootDefault a i) s x)
    (rowReadback : ∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y hullGraph →
      ∃ p x, M.mem p rootDomain ∧ M.mem x W ∧
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootRuleGraph ∧ Rd_entry_d p q e ∧ Rd_entry_d x y e)
    (ht : M.mem t hullTable) (hti : KPair_d M t a i)
    (hp : (kp_pair_l (ZF.modelsKP Z)).Codes p t s) (hpx : M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootRuleGraph)
    (witnessX : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault a i s x)
    (hxy : Rd_entry_d x y e)
    (tupleImage : Rd_entry_d s s' e)
    (hq : (kp_pair_l (ZF.modelsKP Z)).Codes q t s') (hqz : M.PairMember (kp_pair_l (ZF.modelsKP Z)) q z hullGraph)
    (witnessZ : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s' z) :
    y = z := by
  have sourceCertificate : ∀ {t a i s p x : M.Domain}, M.mem t hullTable →
      KPair_d M t a i → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootRuleGraph →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault a i s x →
      Ra_sw_val_d (ZF.modelsKP Z) rootLevel W rootOrder rootDefault a i s x := by
    intro t a i s p x ht hti hp hpx witness
    exact js_skolem_source_canonical_of_bounded_minimum_readback_l Z rootRule
      subCw trCw (fun w => localize (a := a) (i := i) (s := s))
      hp hpx witness (fun _ hn hsn hw => sourceReadback ht hti hp hpx hw hn hsn)
  have valueBound {n s : M.Domain} (hn : M.mem n ω)
      (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n W) :
      ∃ A, M.mem A W ∧ Fn0_d n A s :=
    (js_skolem_finite_source_inputs_of_pair_union_l Z hω hW pair union hωW
      rootRule).2.2 hn hs
  have ruleFixed : ∀ t, M.mem t hullTable → Rd_entry_d t t e :=
    js_skolem_rule_fixed_of_syntax_pair_union_l Z hω hW hX
      rootModel stageModel firstArrow rootRule hωW pair union
  have xCanonical := sourceCertificate ht hti hp hpx witnessX
  have zCanonical := js_skolem_target_canonical_of_reflected_rows_l Z hω hW hX
    rootModel stageModel firstArrow rootRule tailRule
    (Selected := hullTable) (fun _ ht => ht) hωW baseImage valueBound ruleFixed
    oa sourceLevel ob targetLevel og sourceOrder od targetOrder sx sy skolem
    sourceCertificate rowReadback ht hti hq hqz witnessZ
  obtain_dep ⟨b, hb, j, hj, labelCode⟩ := (rootRule.labels t).mp ht
  obtain ⟨ab, ij⟩ := kpair_injective_l M hti labelCode
  have hi : M.mem i ω := ij.symm ▸ hj
  have ii := firstArrow.natural_l Z hω hW hX rootModel stageModel hωW i hi
  have aa : Rd_entry_d a a e := by
    obtain_dep ⟨a₃, i₃, _, _, pair₀, ha₀, _⟩ :=
      firstArrow.kpair_preimage_l Z hω hW hX rootModel stageModel (ruleFixed t ht) hti
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair₀ hti
    exact ha₀
  have graph := Spred_s1map_d.sw_graph_l Z oa sourceLevel ob targetLevel
    og sourceOrder od targetOrder sx sy skolem baseImage aa ii tupleImage
  have yCanonical := (graph.1 x y hxy).mp xCanonical
  exact Ra_sw_val_d.unique_l yCanonical zCanonical
    (ra_order_coherence_l (ZF.models_kpi_l Z) od targetOrder).2.1

/-- 旧根矛盾的实际最小/复制行版本。

原 `js_local_core_weasel_old_root_tail_thick_rule_contradiction_l` 的
`tailFunctional`（任意 `Ssk_wit_d` 候选的函数性）由源侧有界最小读回
`sourceReadback` 与尾图反射行读回 `rowReadback` 取代：共享标签上的首腿行
改由 `js_old_root_canonical_rows_of_selected_input_l` 直接给出，受限首腿
`stageGraph` 的每一行随即进入尾 Skolem 图，其余路线、模型区分与全部原有
前提保持不变。 -/
theoremₛ js_local_core_weasel_old_root_tail_thick_rule_selected_rows_contradiction_l
    {ω zero one treeHeight treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable terminalNode f
      rootCode W R tipCode Y S s i p e h κ ℓ F κImage image stageCode X P
      seed targetSeed rootDefault rootCodes rootParams rootDomain rootRuleGraph
      tailDefault tailCodeSet tailTupleSpace hullTable hullDomain hullGraph
      sourceAllowed targetAllowed rootLevel stageLevel α β γ δ rootOrder stageOrder
      Cw : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one treeHeight treeTable mapTable extenderTable zero
      terminalNode s i p e h)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (tipTransitive : M.TransitiveSet Y)
    (stageRow : Rd_entry_d s stageCode modelTable)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P) (stageTransitive : M.TransitiveSet X)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image)
    (tailFixed : Rd_entry_d κ κ h)
    (rootSeedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f seed targetSeed)
    (seedRoot : M.MemberSubset seed W)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (hωW : M.mem ω W)
    (rootPair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (rootUnion : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (baseImage : Rd_entry_d rootDefault tailDefault e)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodeSet tailTupleSpace
      hullTable hullDomain hullGraph)
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (oa : M.IsOrdinal α) (sourceLevel : Ja_value_d rootLevel α W)
    (ob : M.IsOrdinal β) (targetLevel : Ja_value_d stageLevel β X)
    (og : M.IsOrdinal γ) (sourceOrder : Ra_order_value_d rootLevel γ W rootOrder)
    (od : M.IsOrdinal δ) (targetOrder : Ra_order_value_d stageLevel δ X stageOrder)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) rootCode W rootLevel R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) stageCode X stageLevel P)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) rootCode R stageCode P e sx.1 sy.1)
    (subCw : M.MemberSubset Cw W) (trCw : M.TransitiveSet Cw)
    (localize : ∀ {a i s w}, Js_early_skolem_witness_pack_d (ZF.modelsKP Z) rootLevel W
      rootDefault a i s w → M.mem w Cw)
    (sourceReadback : ∀ {t a i s p x n}, M.mem t hullTable → KPair_d M t a i →
      (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootRuleGraph →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault a i s x →
      M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n W →
      js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
        (js_early_skolem_bounded_minimum_env rootLevel Cw rootOrder rootDefault a i) s x)
    (rowReadback : ∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y hullGraph →
      ∃ p x, M.mem p rootDomain ∧ M.mem x W ∧
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x rootRuleGraph ∧ Rd_entry_d p q e ∧ Rd_entry_d x y e)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (seedStage : M.MemberSubset seed X)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed) :
    False := by
  obtain_dep ⟨_, reflectedGraph, _, _, fullRowMem, rootContra⟩ :=
    js_local_core_weasel_old_root_internal_reflected_graph_contradiction_l Z
      (auxiliary := auxiliary) (degreesTable := degreesTable) (exchangeTable := exchangeTable)
      (lambdaTable := lambdaTable) (ℓ := ℓ) (F := F) (κImage := κImage)
      (rootHullGraph := rootRuleGraph) (rootHullSeq := rootParams)
      (hullSeq := tailTupleSpace)
      maps start terminalMap
      rootRow rootModel rootTransitive tipRow tipModel tipTransitive stageRow stageModel
      stageTransitive terminalCritical tailFixed rootSeedImage seedRoot
      rootRule.graph rootRule.params rootRule.domain tailRule hωX pair union
      seedImage seedStage sourceDef sourceSeedMem targetSeedMem
  have tailArrow := maps.typed s terminalNode h stageCode X P tipCode Y S
    start.tail_map stageRow tipRow stageModel.1 tipModel.1
  have firstArrow := maps.typed zero s e rootCode W R stageCode X P
    start.first_map rootRow stageRow rootModel.1 stageModel.1
  have rootArrow := maps.typed zero terminalNode f rootCode W R tipCode Y S
    terminalMap rootRow tipRow rootModel.1 tipModel.1
  have commute := maps.commute zero s terminalNode e h f
    start.first_map start.tail_map terminalMap
  have branch : It_comp_d e h f := by
    refine ⟨rootArrow.1.1.1.1, fun x z => ⟨?_, ?_⟩⟩
    · intro xz
      obtain_dep ⟨y, hy, xy⟩ := firstArrow.1.1.2.2 x (rootArrow.1.1.input_mem_of_pairMember xz)
      obtain_dep ⟨z', _, yz⟩ := tailArrow.1.1.2.2 y hy
      have same := rootArrow.1.1.1.2 x z' z (commute x y z' xy yz) xz
      exact ⟨y, xy, same ▸ yz⟩
    · rintro ⟨y, xy, yz⟩
      exact commute x y z xy yz
  obtain_dep ⟨rootFiniteMem, _, rootValueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z maps.omega rootTransitive
      rootPair rootUnion hωW rootRule
  obtain_dep ⟨stageFiniteMem, _, stageValueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z maps.omega stageTransitive
      pair union hωX tailRule
  have rootRuleFixed := js_skolem_rule_fixed_of_syntax_pair_union_l Z maps.omega
    rootTransitive stageTransitive rootModel stageModel firstArrow rootRule
    hωW rootPair rootUnion
  obtain_dep ⟨_, stageParams, stageDomain, stageGraph,
      _, paramsImage, stageDomainSpec, stageGraphFn,
      stageRowMem, rootTailRows⟩ :=
    js_old_root_first_selected_reflected_rows_l Z maps.omega
      rootTransitive stageTransitive rootModel stageModel firstArrow rootRule
      hωW rootPair rootUnion
  have finiteImage {n tuple tuple' : M.Domain} (hn : M.mem n ω)
      (htuple : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple n W)
      (htuple' : Rd_entry_d tuple tuple' e) :
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple' n X := by
    obtain_dep ⟨bound, hbound, hfn⟩ := rootValueBound hn htuple
    obtain_dep ⟨bound', hbound', hboundImage⟩ := firstArrow.1.1.2.2 bound hbound
    have moved := (firstArrow.function_l Z maps.omega rootTransitive stageTransitive
      rootModel stageModel
      (firstArrow.natural_l Z maps.omega rootTransitive stageTransitive rootModel stageModel
        hωW n hn) hboundImage htuple').mp hfn
    exact (fn0_function_l (ZF.modelsKP Z) moved).mono_target_l (kp_pair_l (ZF.modelsKP Z)) (stageTransitive bound' hbound')
  have reflectedFinite : ∀ tuple', M.mem tuple' stageParams →
      ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tuple' n X := by
    intro tuple' htuple'
    obtain_dep ⟨tuple, htuple, htupleImage⟩ := (paramsImage tuple').mp htuple'
    obtain_dep ⟨n, hn, hfn⟩ := (rootRule.params tuple).mp htuple
    exact ⟨n, hn, finiteImage hn hfn htupleImage⟩
  have stageDomainSubset : M.MemberSubset stageDomain hullDomain := by
    intro code hcode
    obtain_dep ⟨label, hlabel, tuple', htuple', hcodePair⟩ :=
      (stageDomainSpec code).mp hcode
    obtain_dep ⟨n, hn, hfn⟩ := reflectedFinite tuple' htuple'
    exact (tailRule.domain code).mpr
      ⟨label, hlabel, tuple', (tailRule.params tuple').mpr ⟨n, hn, hfn⟩, hcodePair⟩
  have rootTailRowsCanonical :
      Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W X hullTable rootRuleGraph hullGraph e W X :=
    js_old_root_canonical_rows_of_selected_input_l Z maps.omega
      rootTransitive stageTransitive rootModel stageModel firstArrow rootRule tailRule
      (fun _ h => h) baseImage hωW rootPair rootUnion
      oa sourceLevel ob targetLevel og sourceOrder od targetOrder sx sy skolem
      subCw trCw localize sourceReadback rowReadback
  have stageRowsToTail : ∀ code value,
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) code value stageGraph → M.PairMember (kp_pair_l (ZF.modelsKP Z)) code value hullGraph := by
    intro code value hrow
    obtain_dep ⟨rootCode, rootValue, hrootCode, hrootValue, hrootRow,
        hrootCodeImage, hrootValueImage⟩ := (stageRowMem code value).mp hrow
    obtain_dep ⟨label, hlabel, tuple, htuple, hrootCodePair⟩ :=
      (rootRule.domain rootCode).mp hrootCode
    obtain_dep ⟨n, hn, hfn⟩ := (rootRule.params tuple).mp htuple
    have htupleW := rootFiniteMem hn hfn
    obtain_dep ⟨tuple', _, htupleImage⟩ := firstArrow.1.1.2.2 tuple htupleW
    have htuple'Fn := finiteImage hn hfn htupleImage
    have align : ∀ index letter target, M.PairMember (kp_pair_l (ZF.modelsKP Z)) index letter tuple →
        Rd_entry_d letter target e → M.PairMember (kp_pair_l (ZF.modelsKP Z)) index target tuple' := by
      intro index letter target hindexLetter hletterTarget
      have hindexω := maps.omega.transitive (ZF.modelsKP Z) n hn index
        (hfn.input_mem_of_pairMember hindexLetter)
      obtain_dep ⟨letter', _, hletterImage⟩ := firstArrow.1.1.2.2 letter
        (hfn.output_mem_of_pairMember hindexLetter)
      have moved := (firstArrow.entry_l Z maps.omega rootTransitive stageTransitive
        rootModel stageModel
        (firstArrow.natural_l Z maps.omega rootTransitive stageTransitive rootModel stageModel
          hωW index hindexω) hletterImage htupleImage).mp hindexLetter
      have same : letter' = target :=
        firstArrow.1.1.1.2 letter letter' target hletterImage hletterTarget
      exact same ▸ moved
    obtain_dep ⟨targetCode, htargetCode, htargetRow⟩ :=
      rootTailRowsCanonical hn hlabel hfn htuple'Fn align hrootCodePair hrootRow hrootValueImage
    have codePair : (kp_pair_l (ZF.modelsKP Z)).Codes code label tuple' :=
      (firstArrow.kpair_l Z maps.omega rootTransitive stageTransitive rootModel stageModel
        hrootCodeImage (rootRuleFixed label hlabel) htupleImage).mp hrootCodePair
    have sameCode : targetCode = code := (kp_pair_l (ZF.modelsKP Z)).unique htargetCode codePair
    exact sameCode ▸ htargetRow
  obtain_dep ⟨_, tipGraph, _, _, tipRowMem, tailRows⟩ :=
    js_old_root_selected_reflected_tail_rows_l Z maps.omega
      stageTransitive tipTransitive stageModel tipModel tailArrow tailRule
      hωX pair union stageDomainSpec stageGraphFn reflectedFinite
  have rootRowsRestricted :
      Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootRuleGraph tipGraph f W Y :=
    js_old_root_hull_rows_on_of_branch_rows_l Z maps.omega
      rootTransitive stageTransitive tipTransitive rootModel stageModel tipModel
      firstArrow tailArrow hωW hωX
      rootFiniteMem rootValueBound stageFiniteMem stageValueBound
      (fun _ hvalue => hvalue) branch rootTailRows tailRows
  have tipRowsToReflected : ∀ code value,
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) code value tipGraph → M.PairMember (kp_pair_l (ZF.modelsKP Z)) code value reflectedGraph := by
    intro code value hrow
    obtain_dep ⟨sourceCode, sourceValue, hsourceCode, hsourceValue,
        hsourceRow, hsourceCodeImage, hsourceValueImage⟩ :=
      (tipRowMem code value).mp hrow
    exact (fullRowMem code value).mpr
      ⟨sourceCode, sourceValue, stageDomainSubset sourceCode hsourceCode, hsourceValue,
        stageRowsToTail sourceCode sourceValue hsourceRow,
        hsourceCodeImage, hsourceValueImage⟩
  have rootRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootRuleGraph reflectedGraph f := by
    intro n label tuple tuple' code value target hn hlabel htuple htuple' align
      hcode hrow himage
    obtain_dep ⟨targetCode, htargetCode, htargetRow⟩ :=
      rootRowsRestricted hn hlabel htuple htuple' align hcode hrow himage
    exact ⟨targetCode, htargetCode, tipRowsToReflected targetCode target htargetRow⟩
  exact rootContra rootRows

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
