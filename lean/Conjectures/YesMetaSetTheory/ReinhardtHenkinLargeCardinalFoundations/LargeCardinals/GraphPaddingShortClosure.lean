import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.GraphPadding
import YesMetaZFC.SetTheory.Card.Basic
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

namespace Reinhardt.LargeCardinals.ClosureCardinals.ShortClosure

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Reinhardt.SetTheory.NBG
open Reinhardt.LargeCardinals.ProtoOmegaHuge
open Reinhardt.LargeCardinals.ClosureCardinals

universe u

theorem pair_d_classStructure_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hTrans : ClassTransitive V C)
    {set left right : V.Domain}
    (hSet : C set) (hLeft : C left) (hRight : C right) :
    Pair_d (ClassStructure V C hC) ⟨set, hSet⟩ ⟨left, hLeft⟩ ⟨right, hRight⟩ ↔
      Pair_d V set left right := by
  constructor
  · intro hInternal value
    constructor
    · intro hValue
      have hValueC : C value := hTrans value set hSet hValue
      rcases (hInternal ⟨value, hValueC⟩).mp hValue with hEqual | hEqual
      · exact Or.inl (congrArg Subtype.val hEqual)
      · exact Or.inr (congrArg Subtype.val hEqual)
    · intro hValue
      rcases hValue with hEqual | hEqual
      · exact hEqual ▸ (hInternal ⟨left, hLeft⟩).mpr (Or.inl rfl)
      · exact hEqual ▸ (hInternal ⟨right, hRight⟩).mpr (Or.inr rfl)
  · intro hAmbient value
    constructor
    · intro hValue
      rcases (hAmbient value.val).mp hValue with hEqual | hEqual
      · exact Or.inl (Subtype.ext hEqual)
      · exact Or.inr (Subtype.ext hEqual)
    · intro hValue
      rcases hValue with hEqual | hEqual
      · exact (hAmbient value.val).mpr
          (Or.inl (congrArg Subtype.val hEqual))
      · exact (hAmbient value.val).mpr
          (Or.inr (congrArg Subtype.val hEqual))

private theorem singletonOf_iff_pair_d
    {S : Structure.{u}} {set value : S.Domain} :
    S.IsSingletonOf set value ↔ Pair_d S set value value := by
  constructor
  · intro h x
    exact (h x).trans ⟨Or.inl, fun hEq => hEq.elim id id⟩
  · intro h x
    exact (h x).trans ⟨fun hEq => hEq.elim id id, Or.inl⟩

theorem kPair_coords_mem_of_class
    {V : Structure.{u}} {C : Class V}
    (hTrans : ClassTransitive V C)
    {pair left right : V.Domain}
    (hPairC : C pair) (hPair : KPair_d V pair left right) :
    C left ∧ C right := by
  obtain_dep ⟨_, t, _, ht, hOuter⟩ := hPair
  have htC : C t := hTrans t pair hPairC ((hOuter t).mpr (Or.inr rfl))
  exact ⟨hTrans left t htC ((ht left).mpr (Or.inl rfl)),
    hTrans right t htC ((ht right).mpr (Or.inr rfl))⟩

theorem kPair_d_classStructure_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hTrans : ClassTransitive V C)
    {pair left right : V.Domain}
    (hPairC : C pair) (hLeft : C left) (hRight : C right) :
    KPair_d (ClassStructure V C hC) ⟨pair, hPairC⟩ ⟨left, hLeft⟩ ⟨right, hRight⟩ ↔
      KPair_d V pair left right := by
  constructor
  · intro hInternal
    obtain_dep ⟨s, t, hs, ht, hp⟩ := hInternal
    exact_pack ⟨s.val, t.val,
      singletonOf_iff_pair_d.mpr ((pair_d_classStructure_iff hTrans s.property hLeft hLeft).mp
        (singletonOf_iff_pair_d.mp hs)),
      (pair_d_classStructure_iff hTrans t.property hLeft hRight).mp ht,
      (pair_d_classStructure_iff hTrans hPairC s.property t.property).mp hp⟩
  · intro hAmbient
    obtain_dep ⟨s, t, hs, ht, hp⟩ := hAmbient
    have hsC : C s := hTrans s pair hPairC ((hp s).mpr (Or.inl rfl))
    have htC : C t := hTrans t pair hPairC ((hp t).mpr (Or.inr rfl))
    exact_pack ⟨⟨s, hsC⟩, ⟨t, htC⟩,
      singletonOf_iff_pair_d.mpr ((pair_d_classStructure_iff hTrans hsC hLeft hLeft).mpr
        (singletonOf_iff_pair_d.mp hs)),
      (pair_d_classStructure_iff hTrans htC hLeft hRight).mpr ht,
      (pair_d_classStructure_iff hTrans hPairC hsC htC).mpr hp⟩

theorem kPair_d_classStructure_iff_of_pair_mem
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hTrans : ClassTransitive V C)
    {pair left right : V.Domain}
    (hPairC : C pair) :
    (∃ hLeft : C left, ∃ hRight : C right,
      KPair_d (ClassStructure V C hC) ⟨pair, hPairC⟩ ⟨left, hLeft⟩ ⟨right, hRight⟩) ↔
      KPair_d V pair left right := by
  constructor
  · rintro ⟨hLeft, hRight, hInternal⟩
    exact (kPair_d_classStructure_iff hTrans hPairC hLeft hRight).mp hInternal
  · intro hAmbient
    rcases kPair_coords_mem_of_class hTrans hPairC hAmbient with ⟨hLeft, hRight⟩
    exact ⟨hLeft, hRight,
      (kPair_d_classStructure_iff hTrans hPairC hLeft hRight).mpr hAmbient⟩

theorem kp_pair_l_codes_classStructure_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {pair left right : V.Domain}
    (hPairC : C pair) (hLeft : C left) (hRight : C right) :
    (kp_pair_l (ZF.modelsKP hCZF)).Codes
        ⟨pair, hPairC⟩ ⟨left, hLeft⟩ ⟨right, hRight⟩ ↔
      (kp_pair_l (ZF.modelsKP hZF)).Codes pair left right := by
  change KPair_d (ClassStructure V C hC) ⟨pair, hPairC⟩ ⟨left, hLeft⟩ ⟨right, hRight⟩ ↔
    KPair_d V pair left right
  exact kPair_d_classStructure_iff hTrans hPairC hLeft hRight

theorem pairMember_coords_mem_of_class
    {V : Structure.{u}} {C : Class V}
    (hZF : V.Models ZF)
    (hTrans : ClassTransitive V C)
    {relation left right : V.Domain}
    (hRelationC : C relation)
    (hPair : V.PairMember (kp_pair_l (ZF.modelsKP hZF)) left right relation) :
    C left ∧ C right := by
  rcases hPair with ⟨pair, hCode, hMember⟩
  have hPairC : C pair := hTrans pair relation hRelationC hMember
  have hKPair : KPair_d V pair left right := hCode
  exact kPair_coords_mem_of_class hTrans hPairC hKPair

theorem pairMember_classStructure_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {relation left right : V.Domain}
    (hRelationC : C relation) (hLeft : C left) (hRight : C right) :
    (ClassStructure V C hC).PairMember
        (kp_pair_l (ZF.modelsKP hCZF)) ⟨left, hLeft⟩ ⟨right, hRight⟩
        ⟨relation, hRelationC⟩ ↔
      V.PairMember (kp_pair_l (ZF.modelsKP hZF)) left right relation := by
  constructor
  · rintro ⟨pair, hCode, hMember⟩
    have hMemberAmbient : V.mem pair.val relation := hMember
    have hPairC : C pair.val := hTrans pair.val relation hRelationC hMemberAmbient
    exact ⟨pair.val,
      (kp_pair_l_codes_classStructure_iff hZF hCZF hTrans
        hPairC hLeft hRight).mp hCode,
      hMemberAmbient⟩
  · rintro ⟨pair, hCode, hMember⟩
    have hPairC : C pair := hTrans pair relation hRelationC hMember
    exact ⟨⟨pair, hPairC⟩,
      (kp_pair_l_codes_classStructure_iff hZF hCZF hTrans
        hPairC hLeft hRight).mpr hCode,
      hMember⟩

theorem isSetRelation_classStructure_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {relation : V.Domain}
    (hRelationC : C relation) :
    (ClassStructure V C hC).IsSetRelation
        (kp_pair_l (ZF.modelsKP hCZF)) ⟨relation, hRelationC⟩ ↔
      V.IsSetRelation (kp_pair_l (ZF.modelsKP hZF)) relation := by
  constructor
  · intro hInternal pair hMember
    have hPairC : C pair := hTrans pair relation hRelationC hMember
    rcases hInternal ⟨pair, hPairC⟩ hMember with ⟨left, right, hCode⟩
    exact ⟨left.val, right.val,
      (kp_pair_l_codes_classStructure_iff hZF hCZF hTrans
        hPairC left.property right.property).mp hCode⟩
  · intro hAmbient pair hMember
    have hPairC : C pair.val := hTrans pair.val relation hRelationC hMember
    rcases hAmbient pair.val hMember with ⟨left, right, hCode⟩
    have hKPair : KPair_d V pair.val left right := hCode
    rcases kPair_coords_mem_of_class hTrans hPairC hKPair with ⟨hLeft, hRight⟩
    exact ⟨⟨left, hLeft⟩, ⟨right, hRight⟩,
      (kp_pair_l_codes_classStructure_iff hZF hCZF hTrans
        hPairC hLeft hRight).mpr hCode⟩

theorem isRestrictionOf_classStructure_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {restriction function source : V.Domain}
    (hRestrictionC : C restriction) (hFunctionC : C function) (hSourceC : C source) :
    (ClassStructure V C hC).IsRestrictionOf
        (kp_pair_l (ZF.modelsKP hCZF))
        ⟨restriction, hRestrictionC⟩ ⟨function, hFunctionC⟩ ⟨source, hSourceC⟩ ↔
      V.IsRestrictionOf (kp_pair_l (ZF.modelsKP hZF)) restriction function source := by
  constructor
  · intro hInternal
    refine ⟨(isSetRelation_classStructure_iff hZF hCZF hTrans hRestrictionC).mp
      hInternal.1, ?_⟩
    intro input output
    constructor
    · intro hPair
      rcases pairMember_coords_mem_of_class hZF hTrans hRestrictionC hPair with
        ⟨hInput, hOutput⟩
      have hInternalPair :
          (ClassStructure V C hC).PairMember
            (kp_pair_l (ZF.modelsKP hCZF)) ⟨input, hInput⟩ ⟨output, hOutput⟩
            ⟨restriction, hRestrictionC⟩ :=
        (pairMember_classStructure_iff hZF hCZF hTrans
          hRestrictionC hInput hOutput).mpr hPair
      rcases (hInternal.2 ⟨input, hInput⟩ ⟨output, hOutput⟩).mp hInternalPair with
        ⟨hInputSource, hInternalFunctionPair⟩
      exact ⟨hInputSource,
        (pairMember_classStructure_iff hZF hCZF hTrans
          hFunctionC hInput hOutput).mp hInternalFunctionPair⟩
    · rintro ⟨hInputSource, hFunctionPair⟩
      have hInput : C input := hTrans input source hSourceC hInputSource
      rcases pairMember_coords_mem_of_class hZF hTrans hFunctionC hFunctionPair with
        ⟨_, hOutput⟩
      have hInternalFunctionPair :
          (ClassStructure V C hC).PairMember
            (kp_pair_l (ZF.modelsKP hCZF)) ⟨input, hInput⟩ ⟨output, hOutput⟩
            ⟨function, hFunctionC⟩ :=
        (pairMember_classStructure_iff hZF hCZF hTrans
          hFunctionC hInput hOutput).mpr hFunctionPair
      have hInternalPair :=
        (hInternal.2 ⟨input, hInput⟩ ⟨output, hOutput⟩).mpr
          ⟨hInputSource, hInternalFunctionPair⟩
      exact (pairMember_classStructure_iff hZF hCZF hTrans
        hRestrictionC hInput hOutput).mp hInternalPair
  · intro hAmbient
    refine ⟨(isSetRelation_classStructure_iff hZF hCZF hTrans hRestrictionC).mpr
      hAmbient.1, ?_⟩
    intro input output
    constructor
    · intro hInternalPair
      have hAmbientPair :=
        (pairMember_classStructure_iff hZF hCZF hTrans
          hRestrictionC input.property output.property).mp hInternalPair
      rcases (hAmbient.2 input.val output.val).mp hAmbientPair with
        ⟨hInputSource, hAmbientFunctionPair⟩
      exact ⟨hInputSource,
        (pairMember_classStructure_iff hZF hCZF hTrans
          hFunctionC input.property output.property).mpr hAmbientFunctionPair⟩
    · rintro ⟨hInputSource, hInternalFunctionPair⟩
      have hAmbientFunctionPair :=
        (pairMember_classStructure_iff hZF hCZF hTrans
          hFunctionC input.property output.property).mp hInternalFunctionPair
      have hAmbientPair :=
        (hAmbient.2 input.val output.val).mpr
          ⟨hInputSource, hAmbientFunctionPair⟩
      exact (pairMember_classStructure_iff hZF hCZF hTrans
        hRestrictionC input.property output.property).mpr hAmbientPair

theorem isSetFunction_classStructure_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {function : V.Domain}
    (hFunctionC : C function) :
    (ClassStructure V C hC).IsSetFunction
        (kp_pair_l (ZF.modelsKP hCZF)) ⟨function, hFunctionC⟩ ↔
      V.IsSetFunction (kp_pair_l (ZF.modelsKP hZF)) function := by
  constructor
  · intro hInternal
    refine ⟨(isSetRelation_classStructure_iff hZF hCZF hTrans hFunctionC).mp
      hInternal.1, ?_⟩
    intro input first second hFirst hSecond
    rcases pairMember_coords_mem_of_class hZF hTrans hFunctionC hFirst with
      ⟨hInput, hFirstC⟩
    rcases pairMember_coords_mem_of_class hZF hTrans hFunctionC hSecond with
      ⟨_, hSecondC⟩
    have hInternalFirst :=
      (pairMember_classStructure_iff hZF hCZF hTrans
        hFunctionC hInput hFirstC).mpr hFirst
    have hInternalSecond :=
      (pairMember_classStructure_iff hZF hCZF hTrans
        hFunctionC hInput hSecondC).mpr hSecond
    exact congrArg Subtype.val (hInternal.2 ⟨input, hInput⟩ ⟨first, hFirstC⟩
      ⟨second, hSecondC⟩ hInternalFirst hInternalSecond)
  · intro hAmbient
    refine ⟨(isSetRelation_classStructure_iff hZF hCZF hTrans hFunctionC).mpr
      hAmbient.1, ?_⟩
    intro input first second hFirst hSecond
    have hAmbientFirst :=
      (pairMember_classStructure_iff hZF hCZF hTrans
        hFunctionC input.property first.property).mp hFirst
    have hAmbientSecond :=
      (pairMember_classStructure_iff hZF hCZF hTrans
        hFunctionC input.property second.property).mp hSecond
    exact Subtype.ext (hAmbient.2 input.val first.val second.val hAmbientFirst hAmbientSecond)

theorem isDomainOf_classStructure_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {function source : V.Domain}
    (hFunctionC : C function) (hSourceC : C source) :
    (ClassStructure V C hC).IsDomainOf
        (kp_pair_l (ZF.modelsKP hCZF)) ⟨source, hSourceC⟩ ⟨function, hFunctionC⟩ ↔
      V.IsDomainOf (kp_pair_l (ZF.modelsKP hZF)) source function := by
  constructor
  · intro hInternal input
    constructor
    · intro hInput
      have hInputC : C input := hTrans input source hSourceC hInput
      rcases (hInternal ⟨input, hInputC⟩).mp hInput with ⟨output, hPair⟩
      exact ⟨output.val,
        (pairMember_classStructure_iff hZF hCZF hTrans
          hFunctionC hInputC output.property).mp hPair⟩
    · rintro ⟨output, hPair⟩
      rcases pairMember_coords_mem_of_class hZF hTrans hFunctionC hPair with
        ⟨hInputC, hOutputC⟩
      have hInternalPair :=
        (pairMember_classStructure_iff hZF hCZF hTrans
          hFunctionC hInputC hOutputC).mpr hPair
      exact (hInternal ⟨input, hInputC⟩).mpr ⟨⟨output, hOutputC⟩, hInternalPair⟩
  · intro hAmbient input
    constructor
    · intro hInput
      rcases (hAmbient input.val).mp hInput with ⟨output, hPair⟩
      rcases pairMember_coords_mem_of_class hZF hTrans hFunctionC hPair with
        ⟨_, hOutputC⟩
      exact ⟨⟨output, hOutputC⟩,
        (pairMember_classStructure_iff hZF hCZF hTrans
          hFunctionC input.property hOutputC).mpr hPair⟩
    · rintro ⟨output, hPair⟩
      exact (hAmbient input.val).mpr ⟨output.val,
        (pairMember_classStructure_iff hZF hCZF hTrans
          hFunctionC input.property output.property).mp hPair⟩

theorem isSetFunctionFromTo_classStructure_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {function source target : V.Domain}
    (hFunctionC : C function) (hSourceC : C source) (hTargetC : C target) :
    (ClassStructure V C hC).IsSetFunctionFromTo
        (kp_pair_l (ZF.modelsKP hCZF))
        ⟨function, hFunctionC⟩ ⟨source, hSourceC⟩ ⟨target, hTargetC⟩ ↔
      V.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) function source target := by
  constructor
  · intro hInternal
    refine ⟨(isSetFunction_classStructure_iff hZF hCZF hTrans hFunctionC).mp
      hInternal.1,
      (isDomainOf_classStructure_iff hZF hCZF hTrans hFunctionC hSourceC).mp
        hInternal.2.1, ?_⟩
    intro input hInput
    have hInputC : C input := hTrans input source hSourceC hInput
    rcases hInternal.2.2 ⟨input, hInputC⟩ hInput with ⟨output, hOutput, hPair⟩
    exact ⟨output.val, hOutput,
      (pairMember_classStructure_iff hZF hCZF hTrans
        hFunctionC hInputC output.property).mp hPair⟩
  · intro hAmbient
    refine ⟨(isSetFunction_classStructure_iff hZF hCZF hTrans hFunctionC).mpr
      hAmbient.1,
      (isDomainOf_classStructure_iff hZF hCZF hTrans hFunctionC hSourceC).mpr
        hAmbient.2.1, ?_⟩
    intro input hInput
    rcases hAmbient.2.2 input.val hInput with ⟨output, hOutput, hPair⟩
    have hOutputC : C output := hTrans output target hTargetC hOutput
    exact ⟨⟨output, hOutputC⟩, hOutput,
      (pairMember_classStructure_iff hZF hCZF hTrans
        hFunctionC input.property hOutputC).mpr hPair⟩

theorem isSetInjective_classStructure_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {function : V.Domain}
    (hFunctionC : C function) :
    (ClassStructure V C hC).IsSetInjective
        (kp_pair_l (ZF.modelsKP hCZF)) ⟨function, hFunctionC⟩ ↔
      V.IsSetInjective (kp_pair_l (ZF.modelsKP hZF)) function := by
  constructor
  · intro hInternal first second output hFirst hSecond
    rcases pairMember_coords_mem_of_class hZF hTrans hFunctionC hFirst with
      ⟨hFirstC, hOutputC⟩
    rcases pairMember_coords_mem_of_class hZF hTrans hFunctionC hSecond with
      ⟨hSecondC, _⟩
    have hInternalFirst :=
      (pairMember_classStructure_iff hZF hCZF hTrans
        hFunctionC hFirstC hOutputC).mpr hFirst
    have hInternalSecond :=
      (pairMember_classStructure_iff hZF hCZF hTrans
        hFunctionC hSecondC hOutputC).mpr hSecond
    exact congrArg Subtype.val (hInternal ⟨first, hFirstC⟩ ⟨second, hSecondC⟩
      ⟨output, hOutputC⟩ hInternalFirst hInternalSecond)
  · intro hAmbient first second output hFirst hSecond
    have hAmbientFirst :=
      (pairMember_classStructure_iff hZF hCZF hTrans
        hFunctionC first.property output.property).mp hFirst
    have hAmbientSecond :=
      (pairMember_classStructure_iff hZF hCZF hTrans
        hFunctionC second.property output.property).mp hSecond
    exact Subtype.ext (hAmbient first.val second.val output.val hAmbientFirst hAmbientSecond)

theorem isSetInjectionFromTo_classStructure_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {function source target : V.Domain}
    (hFunctionC : C function) (hSourceC : C source) (hTargetC : C target) :
    (ClassStructure V C hC).IsSetInjectionFromTo
        (kp_pair_l (ZF.modelsKP hCZF))
        ⟨function, hFunctionC⟩ ⟨source, hSourceC⟩ ⟨target, hTargetC⟩ ↔
      V.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF))
        function source target := by
  constructor
  · intro hInternal
    exact ⟨(isSetFunctionFromTo_classStructure_iff hZF hCZF hTrans
      hFunctionC hSourceC hTargetC).mp hInternal.1,
      (isSetInjective_classStructure_iff hZF hCZF hTrans hFunctionC).mp hInternal.2⟩
  · intro hAmbient
    exact ⟨(isSetFunctionFromTo_classStructure_iff hZF hCZF hTrans
      hFunctionC hSourceC hTargetC).mpr hAmbient.1,
      (isSetInjective_classStructure_iff hZF hCZF hTrans hFunctionC).mpr hAmbient.2⟩

theorem isSetSurjectiveOnto_classStructure_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {function source target : V.Domain}
    (hFunctionC : C function) (hSourceC : C source) (hTargetC : C target) :
    (ClassStructure V C hC).IsSetSurjectiveOnto
        (kp_pair_l (ZF.modelsKP hCZF))
        ⟨function, hFunctionC⟩ ⟨source, hSourceC⟩ ⟨target, hTargetC⟩ ↔
      V.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP hZF))
        function source target := by
  constructor
  · intro hInternal output hOutput
    have hOutputC : C output := hTrans output target hTargetC hOutput
    rcases hInternal ⟨output, hOutputC⟩ hOutput with ⟨input, hInput, hPair⟩
    exact ⟨input.val, hInput,
      (pairMember_classStructure_iff hZF hCZF hTrans
        hFunctionC input.property hOutputC).mp hPair⟩
  · intro hAmbient output hOutput
    rcases hAmbient output.val hOutput with ⟨input, hInput, hPair⟩
    have hInputC : C input := hTrans input source hSourceC hInput
    exact ⟨⟨input, hInputC⟩, hInput,
      (pairMember_classStructure_iff hZF hCZF hTrans
        hFunctionC hInputC output.property).mpr hPair⟩

theorem isSetBijectionFromTo_classStructure_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {function source target : V.Domain}
    (hFunctionC : C function) (hSourceC : C source) (hTargetC : C target) :
    (ClassStructure V C hC).IsSetBijectionFromTo
        (kp_pair_l (ZF.modelsKP hCZF))
        ⟨function, hFunctionC⟩ ⟨source, hSourceC⟩ ⟨target, hTargetC⟩ ↔
      V.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP hZF))
        function source target := by
  constructor
  · intro hInternal
    exact ⟨(isSetInjectionFromTo_classStructure_iff hZF hCZF hTrans
      hFunctionC hSourceC hTargetC).mp hInternal.1,
      (isSetSurjectiveOnto_classStructure_iff hZF hCZF hTrans
        hFunctionC hSourceC hTargetC).mp hInternal.2⟩
  · intro hAmbient
    exact ⟨(isSetInjectionFromTo_classStructure_iff hZF hCZF hTrans
      hFunctionC hSourceC hTargetC).mpr hAmbient.1,
      (isSetSurjectiveOnto_classStructure_iff hZF hCZF hTrans
        hFunctionC hSourceC hTargetC).mpr hAmbient.2⟩

theorem graph_isRestrictionOf_padded
    {V : Structure.{u}} (hZF : V.Models ZF)
    {graph source target length filler padded : V.Domain}
    (hGraph : V.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF))
      graph source target)
    (hPairs :
      ∀ input output,
        V.PairMember (kp_pair_l (ZF.modelsKP hZF)) input output padded ↔
          V.mem input length ∧
            ((V.mem input source ∧
                V.PairMember (kp_pair_l (ZF.modelsKP hZF)) input output graph) ∨
              (¬ V.mem input source ∧ output = filler)))
    (hSource : ∀ input, V.mem input source → V.mem input length) :
    V.IsRestrictionOf (kp_pair_l (ZF.modelsKP hZF)) graph padded source := by
  refine ⟨hGraph.1.1, ?_⟩
  intro input output
  constructor
  · intro hGraphPair
    have hInput : V.mem input source :=
      hGraph.input_mem_of_pairMember hGraphPair
    exact ⟨hInput, (hPairs input output).mpr
      ⟨hSource input hInput, Or.inl ⟨hInput, hGraphPair⟩⟩⟩
  · rintro ⟨hInput, hPaddedPair⟩
    rcases (hPairs input output).mp hPaddedPair with ⟨_, hValue⟩
    rcases hValue with ⟨_, hGraphPair⟩ | ⟨hNot, _⟩
    · exact hGraphPair
    · exact False.elim (hNot hInput)

theorem shortGraph_mem_of_nonempty
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {graph source target length : V.Domain}
    (hClosure : ExternalFunctionClosure V C
      (kp_pair_l (ZF.modelsKP hZF)) length)
    (hGraph : V.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF))
      graph source target)
    (hSourceC : C source)
    (hTargetC : C target)
    (hSource : ∀ input, V.mem input source → V.mem input length)
    (hTargetNonempty : ∃ filler, V.mem filler target) :
    C graph := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let J := kp_pair_l (ZF.modelsKP hCZF)
  rcases hTargetNonempty with ⟨filler, hFiller⟩
  rcases exists_paddedFunction hZF I hGraph hFiller with
    ⟨padded, hPadded, hPairs⟩
  have hPaddedC : C padded := by
    apply hClosure padded target hPadded
    intro index value hPair
    rcases (hPairs index value).mp hPair with ⟨_, hValue⟩
    rcases hValue with ⟨_, hGraphPair⟩ | ⟨_, rfl⟩
    · exact hTrans value target hTargetC
        (hGraph.output_mem_of_pairMember hGraphPair)
    · exact hTrans _ target hTargetC hFiller
  rcases ZF.exists_restriction hCZF J ⟨padded, hPaddedC⟩ ⟨source, hSourceC⟩ with
    ⟨truncated, hTruncated⟩
  have hAmbientTruncated : V.IsRestrictionOf I truncated.val padded source :=
    (isRestrictionOf_classStructure_iff hZF hCZF hTrans
      truncated.property hPaddedC hSourceC).mp hTruncated
  have hGraphRestriction : V.IsRestrictionOf I graph padded source :=
    graph_isRestrictionOf_padded hZF hGraph hPairs hSource
  have hEqual : truncated.val = graph :=
    Structure.IsRestrictionOf.eq hZF.1 hAmbientTruncated hGraphRestriction
  rw [← hEqual]
  exact truncated.property

theorem shortGraph_mem_of_empty
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {graph source target : V.Domain}
    (hGraph : V.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF))
      graph source target)
    (hTargetEmpty : ∀ value, ¬ V.mem value target) :
    C graph := by
  rcases KP.exists_empty (ZF.modelsKP hCZF) with ⟨empty, hEmpty⟩
  have hAmbientEmpty : ∀ value, ¬ V.mem value empty.val := by
    intro value hValue
    have hValueC : C value := hTrans value empty.val empty.property hValue
    exact hEmpty ⟨value, hValueC⟩ hValue
  have hGraphEmpty : ∀ pair, ¬ V.mem pair graph := by
    intro pair hPair
    rcases hGraph.1.1 pair hPair with ⟨input, output, hCode⟩
    have hOutput : V.mem output target :=
      hGraph.output_mem_of_pairMember ⟨pair, hCode, hPair⟩
    exact hTargetEmpty output hOutput
  have hEqual : graph = empty.val :=
    hZF.1.eq_of_empty_l hGraphEmpty hAmbientEmpty
  rw [hEqual]
  exact empty.property

theorem shortGraph_mem
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {graph source target length : V.Domain}
    (hClosure : ExternalFunctionClosure V C
      (kp_pair_l (ZF.modelsKP hZF)) length)
    (hGraph : V.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF))
      graph source target)
    (hSourceC : C source)
    (hTargetC : C target)
    (hSource : ∀ input, V.mem input source → V.mem input length) :
    C graph := by
  by_cases hTargetNonempty : ∃ filler, V.mem filler target
  · exact shortGraph_mem_of_nonempty hZF hCZF hTrans hClosure hGraph
      hSourceC hTargetC hSource hTargetNonempty
  · exact shortGraph_mem_of_empty hZF hCZF hTrans hGraph
      (fun value hValue => hTargetNonempty ⟨value, hValue⟩)

theorem equinumerous_classStructure_iff_of_below
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (hCZF : (ClassStructure V C hC).Models ZF)
    (hTrans : ClassTransitive V C)
    {theta source target : V.Domain}
    (hThetaOrdinal : V.IsOrdinal theta)
    (hThetaC : C theta)
    (hClosure : ExternalFunctionClosure V C
      (kp_pair_l (ZF.modelsKP hZF)) theta)
    (hSourceTheta : V.mem source theta)
    (hTargetTheta : V.mem target theta) :
    (ClassStructure V C hC).Equinumerous
        (kp_pair_l (ZF.modelsKP hCZF))
        ⟨source, hTrans source theta hThetaC hSourceTheta⟩
        ⟨target, hTrans target theta hThetaC hTargetTheta⟩ ↔
      V.Equinumerous (kp_pair_l (ZF.modelsKP hZF)) source target := by
  have hSourceC : C source := hTrans source theta hThetaC hSourceTheta
  have hTargetC : C target := hTrans target theta hThetaC hTargetTheta
  have hSourceBelow : ∀ input, V.mem input source → V.mem input theta := by
    intro input hInput
    exact hThetaOrdinal.transitive source hSourceTheta input hInput
  constructor
  · rintro ⟨graph, hBijection⟩
    exact ⟨graph.val,
      (isSetBijectionFromTo_classStructure_iff hZF hCZF hTrans
        graph.property hSourceC hTargetC).mp hBijection⟩

  · rintro ⟨graph, hBijection⟩
    have hGraphC : C graph :=
      shortGraph_mem hZF hCZF hTrans hClosure hBijection.1.1
        hSourceC hTargetC hSourceBelow
    exact ⟨⟨graph, hGraphC⟩,
      (isSetBijectionFromTo_classStructure_iff hZF hCZF hTrans
        hGraphC hSourceC hTargetC).mpr hBijection⟩

end Reinhardt.LargeCardinals.ClosureCardinals.ShortClosure
