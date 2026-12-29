import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.LocalCoreReflectionHullRange
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.LocalCoreSkolemReflectedRowTable
import Conjectures.YesMetaSetTheory.JensenSteelMiniUniverseAndSkolemWitnesses.LocalCoreSkolemFixedSyntaxLabels

/-! # The old-root range from an actual reflected Skolem table

The target rows of the R1 reflected table are actual row readbacks, not
canonical-minimum certificates.  They give full finitary-hull row transport.
Together with a represented hull on the old-root comparison map, this
discharges the reflection-hull range input of the old-root contradiction.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_old_root_reflected_finite_function_l
    {ω c d X R Y S e n s s' : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (hωX : M.mem ω X) (hn : M.mem n ω) (hss' : Rd_entry_d s s' e)
    {A : M.Domain} (hA : M.mem A X) (hs : Fn0_d n A s) :
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y := by
  have natural := arrow.natural_l Z hω hX hY source target hωX n hn
  obtain_dep ⟨A', hA', hAA'⟩ := arrow.1.1.2.2 A hA
  have moved := (arrow.function_l Z hω hX hY source target natural hAA' hss').mp hs
  exact (fn0_function_l (ZF.modelsKP Z) moved).mono_target_l (kp_pair_l (ZF.modelsKP Z)) (hY A' hA')

private theoremₛ js_old_root_reflected_finite_align_l
    {ω c d X R Y S e n s s' j a b : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (hωX : M.mem ω X) (hn : M.mem n ω)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) (hss' : Rd_entry_d s s' e)
    (ja : M.PairMember (kp_pair_l (ZF.modelsKP Z)) j a s) (ab : Rd_entry_d a b e) :
    M.PairMember (kp_pair_l (ZF.modelsKP Z)) j b s' := by
  have hjω := hω.transitive (ZF.modelsKP Z) n hn j (hs.input_mem_of_pairMember ja)
  have natural := arrow.natural_l Z hω hX hY source target hωX j hjω
  obtain_dep ⟨a', _, ha'⟩ := arrow.1.1.2.2 a (hs.output_mem_of_pairMember ja)
  have moved := (arrow.entry_l Z hω hX hY source target natural ha' hss').mp ja
  have same : a' = b := arrow.1.1.1.2 a a' b ha' ab
  exact same ▸ moved

/-- The actual R1 row readback gives row transport for the whole source
    carrier.  No canonicity of the selected Skolem witness is needed. -/
theoremₛ js_skolem_reflected_hull_rows_l
    {ω c d X R Y S e u C V T D K K' : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V T D K)
    (rowMem : ∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y K' ↔
      ∃ p x, M.mem p D ∧ M.mem x X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K ∧
        Rd_entry_d p q e ∧ Rd_entry_d x y e)
    (hωX : M.mem ω X)
    (finiteMem : ∀ {n s}, M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X → M.mem s X)
    (codeMem : ∀ {n t s p}, M.mem n ω → M.mem t T →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.mem p X)
    (valueBound : ∀ {n s}, M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X →
      ∃ A, M.mem A X ∧ Fn0_d n A s)
    (ruleFixed : ∀ t, M.mem t T → Rd_entry_d t t e) :
    Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e := by
  intro n t s s' p x y hn ht hs hs' align hp px xy
  obtain_dep ⟨g, _, sg⟩ := arrow.1.1.2.2 s (finiteMem hn hs)
  obtain_dep ⟨A, hA, hbound⟩ := valueBound hn hs
  have hfg := js_old_root_reflected_finite_function_l Z hω hX hY source target arrow
    hωX hn sg hA hbound
  have same : s' = g := (fn0_of_function_l (ZF.modelsKP Z) hs').ext_l Z.1
    (fn0_of_function_l (ZF.modelsKP Z) hfg) (fun i hi => by
      obtain_dep ⟨a, ha, ia⟩ := hs.2.2 i hi
      obtain_dep ⟨b, _, ab⟩ := arrow.1.1.2.2 a ha
      exact ⟨b, align i a b ia ab,
        js_old_root_reflected_finite_align_l Z hω hX hY source target arrow
          hωX hn hs sg ia ab⟩)
  subst s'
  obtain_dep ⟨q, _, pq⟩ := arrow.1.1.2.2 p (codeMem hn ht hs hp)
  have codeQ := (arrow.kpair_l Z hω hX hY source target pq (ruleFixed t ht) sg).mp hp
  exact ⟨q, codeQ, (rowMem q y).mpr ⟨p, x, sourceRule.graph.input_mem_of_pairMember px,
    sourceRule.graph.output_mem_of_pairMember px, px, pq, xy⟩⟩

/-- Old-root exclusion from a genuinely represented root hull and the actual
    R1 reflected target table.  The source hull is also constructed from its
    seed.  The conclusion is obtained by feeding the range discharged here to
    `js_local_core_weasel_old_root_reflection_contradiction_l`. -/
theoremₛ js_local_core_weasel_old_root_reflected_table_contradiction_l
    {ω zero one β treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable terminalNode f
      rootCode W R tipCode Y S s i p e h κ ℓ F κImage image stageCode X P
      seed targetSeed rootHullDomain rootHullSeq rootHullGraph
      hullTable hullDomain hullDomain' hullSeq hullGraph hullGraph'
      sourceAllowed targetAllowed tailDefault tailCodeSet tailTupleSpace : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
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
    (rootGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) rootHullGraph rootHullDomain W)
    (rootTuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω W rootHullSeq)
    (rootTableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) rootHullDomain hullTable rootHullSeq)
    (rootRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootHullGraph hullGraph' f)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph' hullDomain' Y)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodeSet tailTupleSpace
      hullTable hullDomain hullGraph)
    (rowMem : ∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y hullGraph' ↔
      ∃ p x, M.mem p hullDomain ∧ M.mem x X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x hullGraph ∧
        Rd_entry_d p q h ∧ Rd_entry_d x y h)
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (seedStage : M.MemberSubset seed X)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed) :
    False := by
  have tailArrow := maps.typed s terminalNode h stageCode X P tipCode Y S
    start.tail_map stageRow tipRow stageModel.1 tipModel.1
  obtain_dep ⟨finiteMem, codeMem, valueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z maps.omega stageTransitive
      pair union hωX tailRule
  have ruleFixed := js_skolem_rule_fixed_of_syntax_pair_union_l Z maps.omega
    stageTransitive tipTransitive stageModel tipModel tailArrow tailRule hωX pair union
  have tailRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable hullGraph hullGraph' h :=
    js_skolem_reflected_hull_rows_l Z maps.omega stageTransitive
    tipTransitive stageModel tipModel tailArrow tailRule rowMem hωX finiteMem
    codeMem valueBound ruleFixed
  obtain_dep ⟨_, _, hull, _, _, _, _, _, sourceHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega (T := hullTable) tailRule.graph seedStage
  exact js_local_core_weasel_old_root_reflection_hull_contradiction_l Z
    (auxiliary := auxiliary) (degreesTable := degreesTable) (exchangeTable := exchangeTable)
    (lambdaTable := lambdaTable) (ℓ := ℓ) (F := F) (κImage := κImage) maps start terminalMap
    rootRow rootModel rootTransitive tipRow tipModel tipTransitive stageRow stageModel
    stageTransitive terminalCritical tailFixed rootSeedImage seedRoot rootGraph rootTuples
    rootTableDomain rootRows tailRule.graph targetGraph tailRule.params tailRule.domain
    tailRows seedImage sourceHull sourceDef sourceSeedMem targetSeedMem

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
