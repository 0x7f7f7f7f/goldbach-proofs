import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.CoveringMiniUniverseReflectedHeight
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceComposition
import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # Claim 5.12 的 mini-universe 内部基数无界性

Definition 4.2(a) 的 mini-universe 条件在源内排除最大基数。这里不把背景基数
代表带入源，而是在源内双射候选集中取最小序数，证明每个源内序数都有实际的
内部基数代表。随后由无最大内部基数得到源内基数无界，并送入已有的实际
超幂高度定理和实际 `Pβ` 反射行消费者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 序数的实际源内基数代表；双射图属于同一源载体。 -/
structure Js_internal_cardinal_representative_d
    {omega kappa finite carrier relation : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) omega kappa finite carrier relation)
    (ordinal representative : M.Domain) : Prop where
  cardinal : Js_internal_cardinal_d Z source representative
  below : representative = ordinal ∨ M.mem representative ordinal
  bijection : ∃ map, M.mem map carrier ∧
    M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) map representative ordinal

/-- Definition 4.2(a) 的精确源内形式：没有最大的内部基数。 -/
def Js_mini_universe_d
    {omega kappa finite carrier relation : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) omega kappa finite carrier relation) : Prop :=
  ∀ cardinal, Js_internal_cardinal_d Z source cardinal →
    ∃ larger, Js_internal_cardinal_d Z source larger ∧ M.mem cardinal larger

variable (k : M.Models KP) in
private set_predicate Js_mini_cardinal_candidate_d / js_mini_cardinal_candidate_m
    (carrier ordinal candidate) in M using k, k.1 :=
  ⟪KP.ord0_sat_l(candidate) ∧ ∃ map ∈ carrier, sh_bijection_sat_l(map, candidate, ordinal)⟫

private theoremₛ js_mini_compose_bijections_l
    {omega kappa finite carrier relation leftSet middleSet rightSet firstMap secondMap : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) omega kappa finite carrier relation)
    (leftMem : M.mem leftSet carrier) (middleMem : M.mem middleSet carrier)
    (rightMem : M.mem rightSet carrier) (firstMem : M.mem firstMap carrier)
    (secondMem : M.mem secondMap carrier)
    (firstBij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) firstMap leftSet middleSet)
    (secondBij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) secondMap middleSet rightSet) :
    ∃ composite, M.mem composite carrier ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) composite leftSet rightSet := by
  obtain_dep ⟨_, model⟩ := source.code
  have firstFn := fn0_of_function_l (ZF.modelsKP Z) firstBij.1.1
  have secondFn := fn0_of_function_l (ZF.modelsKP Z) secondBij.1.1
  obtain_dep ⟨composite, owned, broad⟩ :=
    sc_compose_l Z source.omega source.transitive model source.theory
      leftMem middleMem firstMem secondMem firstFn
      (secondFn.mono_target_l (source.transitive rightSet rightMem))
  have comp := broad.retarget_l secondFn
  refine ⟨composite, owned.1, ⟨fn0_function_l (ZF.modelsKP Z) comp.1, ?_⟩, ?_⟩
  · intro left left' output leftEdge left'Edge
    obtain_dep ⟨middle, leftMiddle, middleOutput⟩ := (comp.entry_l firstFn secondFn).mp leftEdge
    obtain_dep ⟨middle', left'Middle', middle'Output⟩ :=
      (comp.entry_l firstFn secondFn).mp left'Edge
    have same := secondBij.1.2 middle middle' output middleOutput middle'Output
    exact firstBij.1.2 left left' middle leftMiddle (same.symm ▸ left'Middle')
  · intro output outputMem
    obtain_dep ⟨middle, middleMem', middleOutput⟩ := secondBij.2 output outputMem
    obtain_dep ⟨left, leftMem', leftMiddle⟩ := firstBij.2 middle middleMem'
    exact ⟨left, leftMem', (comp.entry_l firstFn secondFn).mpr ⟨middle, leftMiddle, middleOutput⟩⟩

private theoremₛ js_mini_compose_injections_l
    {omega kappa finite carrier relation leftSet middleSet rightSet firstMap secondMap : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) omega kappa finite carrier relation)
    (leftMem : M.mem leftSet carrier) (middleMem : M.mem middleSet carrier)
    (rightMem : M.mem rightSet carrier) (firstMem : M.mem firstMap carrier)
    (secondMem : M.mem secondMap carrier)
    (firstInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) firstMap leftSet middleSet)
    (secondInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) secondMap middleSet rightSet) :
    ∃ composite, M.mem composite carrier ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) composite leftSet rightSet := by
  obtain_dep ⟨_, model⟩ := source.code
  have firstFn := fn0_of_function_l (ZF.modelsKP Z) firstInj.1
  have secondFn := fn0_of_function_l (ZF.modelsKP Z) secondInj.1
  obtain_dep ⟨composite, owned, broad⟩ :=
    sc_compose_l Z source.omega source.transitive model source.theory
      leftMem middleMem firstMem secondMem firstFn
      (secondFn.mono_target_l (source.transitive rightSet rightMem))
  have comp := broad.retarget_l secondFn
  refine ⟨composite, owned.1, ⟨fn0_function_l (ZF.modelsKP Z) comp.1, ?_⟩⟩
  intro left left' output leftEdge left'Edge
  obtain_dep ⟨middle, leftMiddle, middleOutput⟩ := (comp.entry_l firstFn secondFn).mp leftEdge
  obtain_dep ⟨middle', left'Middle', middle'Output⟩ :=
    (comp.entry_l firstFn secondFn).mp left'Edge
  have same := secondInj.2 middle middle' output middleOutput middle'Output
  exact firstInj.2 left left' middle leftMiddle (same.symm ▸ left'Middle')

/-- 在源内双射候选集中取最小序数，得到每个序数的实际内部基数代表。 -/
theoremₛ js_internal_cardinal_representative_exists_l
    {omega kappa finite carrier relation ordinal : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) omega kappa finite carrier relation)
    (ordinalMem : M.mem ordinal carrier) (ordinalOrd : M.IsOrdinal ordinal) :
    ∃ representative, Js_internal_cardinal_representative_d Z source ordinal representative := by
  obtain_dep ⟨_, model⟩ := source.code
  obtain_dep ⟨successor, successorOrd, successorOf⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ordinalOrd
  obtain_dep ⟨identityMap, identityMem, identityFn, identityGraph⟩ :=
    sc_identity_l Z source.omega source.transitive model source.theory ordinalMem
  have identityBij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) identityMap ordinal ordinal :=
    ⟨⟨fn0_function_l (ZF.modelsKP Z) identityFn, fun left right value leftEdge rightEdge =>
      ((identityGraph left value).mp leftEdge).2.trans
        ((identityGraph right value).mp rightEdge).2.symm⟩,
      fun value valueMem => ⟨value, valueMem, (identityGraph value value).mpr ⟨valueMem, rfl⟩⟩⟩
  have ordinalCandidate : Js_mini_cardinal_candidate_d (ZF.modelsKP Z) carrier ordinal ordinal :=
    ⟨ordinalOrd, identityMap, identityMem, identityBij⟩
  obtainₛ candidates, read :=
    ⟪candidate ∈ successor | Js_mini_cardinal_candidate_d(carrier, ordinal, candidate)⟫
  have ordinalMember : M.mem ordinal candidates :=
    (read ordinal).mpr ⟨successorOf.predecessor_mem, ordinalCandidate⟩
  obtain_dep ⟨representative, representativeMember, least⟩ :=
    KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨ordinal, ordinalMember⟩
  obtain ⟨representativeSuccessor, representativeCandidate⟩ := (read representative).mp representativeMember
  have representativeBelow : representative = ordinal ∨ M.mem representative ordinal :=
    ((successorOf representative).mp representativeSuccessor).elim Or.inr
      (fun same => Or.inl (Z.1.eq_of_same_members representative ordinal same))
  have representativeMem : M.mem representative carrier :=
    representativeBelow.elim (fun same => same.symm ▸ ordinalMem)
      (source.transitive ordinal ordinalMem representative)
  have representativeOrd : M.IsOrdinal representative := successorOrd.mem representativeSuccessor
  obtain ⟨_, representativeMap, representativeMapMem, representativeBij⟩ := representativeCandidate
  have cardinalExcludes (smaller : M.Domain) (smallerRepresentative : M.mem smaller representative)
      (map : M.Domain) (mapMem : M.mem map carrier)
      (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) map smaller representative) : False := by
    have smallerMem := source.transitive representative representativeMem smaller smallerRepresentative
    obtain_dep ⟨composite, compositeMem, compositeBij⟩ :=
      js_mini_compose_bijections_l Z source smallerMem representativeMem ordinalMem
        mapMem representativeMapMem bij representativeBij
    have smallerCandidate : Js_mini_cardinal_candidate_d (ZF.modelsKP Z) carrier ordinal smaller :=
      ⟨representativeOrd.mem smallerRepresentative, composite, compositeMem, compositeBij⟩
    exact least smaller
      ((read smaller).mpr ⟨successorOrd.transitive representative representativeSuccessor smaller
        smallerRepresentative, smallerCandidate⟩) smallerRepresentative
  let nonempty : Nonempty {value // M.mem value carrier} := ⟨⟨ordinal, ordinalMem⟩⟩
  let internal := rt_model_l carrier nonempty
  let pairs := (source.algebra_l (ZF.modelsKP Z)).pair
  let internalPairs := rt_pair_l source.transitive nonempty Z.1 pairs
  let internalRepresentative : internal.Domain := ⟨representative, representativeMem⟩
  have internalCardinal : internal.IsCardinal internalPairs internalRepresentative := by
    refine ⟨rt_ordinal_l source.transitive nonempty internalRepresentative representativeOrd, ?_⟩
    rintro smaller smallerRepresentative ⟨map, internalBij⟩
    exact cardinalExcludes smaller.val smallerRepresentative map.val map.property
      ((rt_bijection_l source.transitive nonempty Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs
        map smaller internalRepresentative).mp internalBij)
  refine ⟨representative, ?_⟩
  exact ⟨⟨representativeMem, internalCardinal⟩, representativeBelow,
    representativeMap, representativeMapMem, representativeBij⟩

/-- 无最大内部基数加上实际内部基数代表，给出 Definition 4.2(a) 的无界内部基数。 -/
theoremₛ js_mini_universe_internal_cardinals_unbounded_l
    {omega kappa finite carrier relation background : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) omega kappa finite carrier relation)
    (backgroundOrd : M.IsOrdinal background)
    (height : Ra_height_d background carrier) (miniUniverse : Js_mini_universe_d Z source) :
    ∀ ordinal, M.mem ordinal background →
      ∃ cardinal, M.mem cardinal background ∧ Js_internal_cardinal_d Z source cardinal ∧
        M.mem ordinal cardinal := by
  intro ordinal ordinalBackground
  have ordinalMem : M.mem ordinal carrier := ((height ordinal).mp ordinalBackground).1
  have ordinalOrd : M.IsOrdinal ordinal := backgroundOrd.mem ordinalBackground
  obtain_dep ⟨representative, representativeData⟩ :=
    js_internal_cardinal_representative_exists_l Z source ordinalMem ordinalOrd
  have representativeMem := representativeData.cardinal.mem
  obtain_dep ⟨cardinal, cardinalData, representativeCardinal⟩ :=
    miniUniverse representative representativeData.cardinal
  let nonempty : Nonempty {value // M.mem value carrier} := ⟨⟨ordinal, ordinalMem⟩⟩
  have cardinalOrd : M.IsOrdinal cardinal :=
    (rt_ordinal_iff_l source.transitive nonempty (ZF.modelsKP Z) ⟨cardinal, cardinalData.mem⟩).mp
      cardinalData.cardinal.1
  have cardinalBackground : M.mem cardinal background :=
    (height cardinal).mpr ⟨cardinalData.mem, cardinalOrd⟩
  obtain_dep ⟨representativeMap, representativeMapMem, representativeBij⟩ :=
    representativeData.bijection
  obtainₛ inverseMap, inverseBij, inverseRows := ⟪invₛ(representativeMap)⟫ via representativeBij
  obtain_dep ⟨_, model⟩ := source.code
  have inverseFn := fn0_of_function_l (ZF.modelsKP Z) inverseBij.1.1
  have inverseMem : M.mem inverseMap carrier :=
    sc_inverse_mem_l Z source.omega source.transitive model source.theory
      representativeMem ordinalMem representativeMapMem inverseFn inverseRows
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) cardinalOrd ordinalOrd with same | below | above
  · have injection : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) inverseMap cardinal representative := by
      simpa [same] using inverseBij.1
    exact (js_internal_cardinal_no_injection_l Z source cardinalOrd representativeCardinal
      cardinalData inverseMem injection).elim
  · obtain_dep ⟨inclusionMap, inclusionMem, inclusionFn, inclusionGraph⟩ :=
      sc_identity_l Z source.omega source.transitive model source.theory cardinalData.mem
    have inclusion : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) inclusionMap cardinal ordinal :=
      ⟨fn0_function_l (ZF.modelsKP Z) (inclusionFn.mono_target_l (ordinalOrd.transitive cardinal below)),
        fun left right value leftEdge rightEdge =>
          ((inclusionGraph left value).mp leftEdge).2.trans
            ((inclusionGraph right value).mp rightEdge).2.symm⟩
    obtain_dep ⟨composite, compositeMem, compositeInj⟩ :=
      js_mini_compose_injections_l Z source cardinalData.mem ordinalMem representativeMem
        inclusionMem inverseMem inclusion inverseBij.1
    exact (js_internal_cardinal_no_injection_l Z source cardinalOrd representativeCardinal
      cardinalData compositeMem compositeInj).elim
  · exact ⟨cardinal, cardinalBackground, cardinalData, above⟩

/-- 源内无最大基数与 Definition 4.2(a) 的无界内部基数条件等价。 -/
theoremₛ js_mini_universe_iff_internal_cardinals_unbounded_l
    {omega kappa finite carrier relation background : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) omega kappa finite carrier relation)
    (backgroundOrd : M.IsOrdinal background) (height : Ra_height_d background carrier) :
    Js_mini_universe_d Z source ↔
      ∀ ordinal, M.mem ordinal background →
        ∃ cardinal, M.mem cardinal background ∧ Js_internal_cardinal_d Z source cardinal ∧
          M.mem ordinal cardinal := by
  constructor
  · exact js_mini_universe_internal_cardinals_unbounded_l Z source backgroundOrd height
  · intro unbounded cardinal cardinalData
    let nonempty : Nonempty {value // M.mem value carrier} :=
      ⟨⟨cardinal, cardinalData.mem⟩⟩
    have cardinalOrd : M.IsOrdinal cardinal :=
      (rt_ordinal_iff_l source.transitive nonempty (ZF.modelsKP Z) ⟨cardinal, cardinalData.mem⟩).mp
        cardinalData.cardinal.1
    have cardinalBackground : M.mem cardinal background :=
      (height cardinal).mpr ⟨cardinalData.mem, cardinalOrd⟩
    obtain_dep ⟨larger, _, largerData, cardinalLarger⟩ :=
      unbounded cardinal cardinalBackground
    exact ⟨larger, largerData, cardinalLarger⟩

/-- Claim 5.12 的 mini-universe 条件形式：只假定实际源内无最大基数。 -/
theoremₛ js_mini_universe_internal_cardinals_ultrapower_height_le_of_no_largest_l
    {omega measure finite carrier relation code family familyRelation targetRelation targetCarrier
      map targetCode background predicate heightIndex : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) omega measure finite carrier relation)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) code carrier relation)
    (targetCode' : Smem_d (kp_pair_l (ZF.modelsKP Z)) targetCode targetCarrier targetRelation)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) omega measure family familyRelation code targetCode map)
    (restricted : Em_source_d omega measure family carrier familyRelation)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) background) (omegaBackground : M.mem omega background)
    (familyBackground : M.mem family background)
    (heightIndexOrd : M.IsOrdinal heightIndex)
    (level' : Ja_value_d predicate heightIndex carrier)
    (height : Ra_height_d background carrier)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) predicate heightIndex)
    (miniUniverse : Js_mini_universe_d Z source) :
    ∃ ordinalHeight, M.IsOrdinal ordinalHeight ∧
      (M.mem ordinalHeight background ∨ ordinalHeight = background) ∧
      ∀ value, M.mem value ordinalHeight ↔
        M.mem value targetCarrier ∧ M.IsOrdinal value := by
  have unbounded := js_mini_universe_internal_cardinals_unbounded_l Z source
    regular.isCardinal.1 height miniUniverse
  exact js_mini_universe_internal_cardinals_ultrapower_height_le_of_unbounded_l
    Z source sourceCode targetCode' actual restricted regular omegaBackground familyBackground
      heightIndexOrd level' height acceptable unbounded

/-- 实际 `Pβ` 反射行消费者：把 mini-universe 的无最大内部基数条件送入 Round 63 高度定理。 -/
theoremₛ Js_cover_prototype_tables_d.reflected_mini_universe_height_of_no_largest_l
    {omega alpha s t C E N Q Hcut A B Heights L J P background beta p measure finite carrier relation
      family reflection N₀ V₀ A₀ heightIndex delta : M.Domain}
    (tables : Js_cover_prototype_tables_d Z omega alpha B A Heights L J P)
    (cuts : Js_cover_cut_tables_d Z alpha s t C E N Q Hcut A B)
    (sourceRow : Rd_entry_d beta p P)
    (sourceOrdinalRow : Js_cover_prototype_ordinal_row_d Z omega P background beta delta)
    (sourceHeightEq : delta = background)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) p carrier relation)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) omega measure finite carrier relation)
    (familyData : Em_source_d omega measure L carrier family)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) omega measure L carrier family)
    (reflectionData : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) reflection N₀ V₀)
    (cardinalInHull : ∀ cardinal, Rd_entry_d beta cardinal C → M.mem cardinal N₀)
    (imageBounds : ∀ cardinal ordinal, Rd_entry_d beta cardinal C → Rd_entry_d cardinal ordinal reflection →
      M.MemberSubset ordinal L ∧ M.mem ordinal background)
    (heightIndexOrd : M.IsOrdinal heightIndex) (level : Ja_value_d A₀ heightIndex carrier)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) A₀ heightIndex)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) background) (omegaBackground : M.mem omega background)
    (miniUniverse : Js_mini_universe_d Z source)
    (wellFounded : ∀ cardinal ordinal slots G, Rd_entry_d beta cardinal C →
      Rd_entry_d cardinal ordinal reflection →
      (∀ row U, Rd_entry_d row U G ↔ M.mem row slots ∧ ∃ U₀, Rd_entry_d row U₀ family ∧
        ∀ T, M.mem T U ↔ M.mem T carrier ∧ M.mem T U₀) →
      ∀ J₀ O Z₀ A₁ p₀ T₀ S₀ q Y₀ V,
        Ep_system_d (kp_pair_l (ZF.modelsKP Z)) omega measure ordinal carrier relation G J₀ O Z₀ A₁ p₀ T₀ S₀ →
        Di_limit_d A₁ p₀ T₀ S₀ q Y₀ V → Wf_rel_d Y₀ V) :
    ∃ cardinal ordinal slots G d Y S j ordinalHeight,
      Rd_entry_d beta cardinal C ∧ Rd_entry_d cardinal ordinal reflection ∧
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) omega ordinal slots ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G ∧
      Em_source_d omega measure ordinal carrier G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) omega measure ordinal carrier G ∧
      (∀ row U, Rd_entry_d row U G ↔ M.mem row slots ∧ ∃ U₀, Rd_entry_d row U₀ family ∧
        ∀ T, M.mem T U ↔ M.mem T carrier ∧ M.mem T U₀) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) p carrier relation ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) omega measure ordinal G p d j ∧ M.mem ordinal background ∧
      M.IsOrdinal ordinalHeight ∧ (M.mem ordinalHeight background ∨ ordinalHeight = background) ∧
      ∀ value, M.mem value ordinalHeight ↔ M.mem value Y ∧ M.IsOrdinal value := by
  have sourceHeightData := sourceOrdinalRow
  obtain_dep ⟨p₀, Y₀, S₀, Aᵣ, aᵣ, modelRow, code, _, _, _, _, sourceHeightRow, _, _⟩ :=
    sourceHeightData
  have modelEq := tables.model_graph.2 beta p₀ p modelRow sourceRow
  subst p₀
  have sourceHeight : Ra_height_d background carrier := by
    have carrierEq := (smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) code.1 sourceCode.1).1
    exact carrierEq ▸ (sourceHeightEq ▸ sourceHeightRow)
  have unbounded := js_mini_universe_internal_cardinals_unbounded_l Z source
    regular.isCardinal.1 sourceHeight miniUniverse
  exact tables.reflected_mini_universe_height_l Z cuts sourceRow sourceOrdinalRow sourceHeightEq
    sourceCode source familyData coherent reflectionData cardinalInHull imageBounds heightIndexOrd
    level acceptable regular omegaBackground unbounded wellFounded

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
