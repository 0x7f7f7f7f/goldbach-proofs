import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCofinalCandidateCollection

/-! # Source-local candidate selection at the actual stack height

The selection relation is bounded in the source row carrier.  A cofinal map
into the actual stack height selects a source-local native subfamily.  That
subfamily generates the same limit carrier and row sequence as the original
family, so the existing hull-certified height consumer applies to it.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}}

private set_predicate Js_certified_stack_height_selection_d / js_certified_stack_height_selection_m
    (D C B d r) in M :=
  ⟪d ∈ D ∧ r ∈ C ∧ ∃ X ∈ B, ∃ η ∈ B, ∃ P ∈ B, ∃ A ∈ B, ∃ q ∈ B,
      kpair0_sat_l(q, P, A) ∧ rd_triple0_sat_l(r, X, η, q) ∧
      ∀ x ∈ d, x ∈ η⟫

private theoremₛ js_certified_stack_height_selection_delta_l {n}
    (D C B d r : Term n) :
    (js_certified_stack_height_selection_m D C B d r).IsDelta0 := by
  exact .conj (.mem ..) (.conj (.mem ..) (.existsMem _ (.existsMem _
    (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.conj (rd_triple0_delta_l ..)
        (.forallMem _ (.mem ..))))))))))

private noncomputable def js_certified_stack_height_selection_schema : Delta0BinarySchema 3 where
  code := closedₛ js_certified_stack_height_selection_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
  delta0 := deltaₛ js_certified_stack_height_selection_delta_l ..

private theoremₛ js_certified_stack_height_selection_denote_l
    (h : M.Models KP) (D C B d r : M.Domain) :
    js_certified_stack_height_selection_schema.toBinarySchema.denote
      (⟨Fin.cases D (Fin.cases C (fun _ => B)), fun _ => D⟩ : Env M 3) d r ↔
      Js_certified_stack_height_selection_d D C B d r := by
  unfold js_certified_stack_height_selection_schema
  exact readₛ js_certified_stack_height_selection_sat_l h.1 ..

private set_predicate Js_certified_stack_height_range_d / js_certified_stack_height_range_m
    (D F r) in M :=
  ⟪∃ d ∈ D, rd_entry0_sat_l(d, r, F)⟫

private theoremₛ js_certified_stack_height_range_delta_l {n} (D F r : Term n) :
    (js_certified_stack_height_range_m D F r).IsDelta0 := by
  exact .existsMem _ (rd_entry0_delta_l ..)

private noncomputable def js_certified_stack_height_range_schema : UnarySchema 2 where
  code := closedₛ js_certified_stack_height_range_m (.bound 1) (.bound 2) .newest

private theoremₛ js_certified_stack_height_range_denote_l
    (h : M.Models KP) (D F r : M.Domain) :
    js_certified_stack_height_range_schema.denote
      (⟨Fin.cases D (fun _ => F), fun _ => D⟩ : Env M 2) r ↔
      Js_certified_stack_height_range_d D F r := by
  unfold js_certified_stack_height_range_schema
  exact readₛ js_certified_stack_height_range_sat_l h.1 ..

section SourceLocalSelection

variable (Z : M.Models ZF)

/-- Uniformize the bounded native-height relation in the source.  The ambient
graph is used only for totality.  Its exact source-local range is cofinal in
the actual stack height by the given cofinal map into that height. -/
theoremₛ js_stack_source_local_stack_height_selection_l
    {ω Psrc code relation D Cfamily B Ω μ G stackHeight : M.Domain}
    (hω : M.IsOmega ω)
    (trPsrc : M.TransitiveSet Psrc)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP Z)) code Psrc relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Psrc relation)
    (hD : M.mem D Psrc) (hCfamily : M.mem Cfamily Psrc)
    (hB : M.mem B Psrc) (trB : M.TransitiveSet B)
    (candidateBound : M.MemberSubset Cfamily B)
    (smallD : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) D μ) (μΩ : M.mem μ Ω)
    (cofinalIntoHeight : ∀ γ, M.mem γ stackHeight →
      ∃ d, M.mem d D ∧ M.mem γ d)
    (graph : Fn0_d D Cfamily G)
    (graphHeight : ∀ d r, Rd_entry_d d r G →
      ∃ X η P A, Rd_quad_d r X η P A ∧ ∀ x, M.mem x d → M.mem x η)
    (smallCfamily : ∃ ν, M.mem ν Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Cfamily ν) :
    ∃ F R, M.mem F Psrc ∧ M.mem R Psrc ∧
      Fn0_d D Cfamily F ∧
      (∀ r, M.mem r R ↔ ∃ d, M.mem d D ∧ Rd_entry_d d r F) ∧
      M.MemberSubset R Cfamily ∧
      M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) D μ ∧
      ∃ ν, M.mem ν Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) R ν ∧
      ∀ γ, M.mem γ stackHeight → ∃ r X η P A,
        M.mem r R ∧ Rd_quad_d r X η P A ∧ M.mem γ η := by
  let φ := js_certified_stack_height_selection_schema
  let ρ : Env M 3 :=
    ⟨Fin.cases D (Fin.cases Cfamily (fun _ => B)), fun _ => D⟩
  have total : ∀ d, M.mem d D →
      ∃ r, M.mem r Cfamily ∧ φ.toBinarySchema.denote ρ d r := by
    intro d hd
    obtain_dep ⟨r, hr, hdG⟩ := graph.2.1 d hd
    obtain_dep ⟨X, η, P, A, row, hsub⟩ := graphHeight d r hdG
    have hrB : M.mem r B := candidateBound r hr
    obtain_dep ⟨hX, hη, hP, hA⟩ := Rd_quad_d.mem_l trB hrB row
    obtain_dep ⟨pairPA, hpairPA, tripleCode, htripleCode, hcode⟩ := row
    have h₀ := hcode.mem_l M trB hrB
    have h₁ := htripleCode.mem_l M trB h₀.2
    have hpairB : M.mem pairPA B := h₁.2
    refine ⟨r, hr, (js_certified_stack_height_selection_denote_l (ZF.modelsKP Z)
      D Cfamily B d r).mpr ?_⟩
    exact ⟨hd, hr, X, hX, η, hη, P, hP, A, hA, pairPA, hpairB,
      hpairPA, ⟨tripleCode, htripleCode, hcode⟩, hsub⟩
  obtain_dep ⟨F, hF, hfn, hgraph⟩ :=
    sc_uniform_source_l Z hω trPsrc smem theory φ.toBinarySchema φ.delta0 ρ
      (Fin.cases hD (Fin.cases hCfamily (fun _ => hB))) hD hCfamily total
  let rangeSchema := js_certified_stack_height_range_schema
  let rangeEnv : Env M 2 := ⟨Fin.cases D (fun _ => F), fun _ => D⟩
  have rangeRead (r : M.Domain) : rangeSchema.denote rangeEnv r ↔
      ∃ d, M.mem d D ∧ Rd_entry_d d r F := by
    exact js_certified_stack_height_range_denote_l (ZF.modelsKP Z) D F r
  have rangeDelta : Formula.IsDelta0 js_certified_stack_height_range_schema.code.erase := by
    simp only [schema_read, js_certified_stack_height_range_schema]
    exact js_certified_stack_height_range_delta_l ..
  have rangeParams : ∀ parameter, M.mem (rangeEnv.bound parameter) Psrc :=
    Fin.cases hD (fun _ => hF)
  let algebra := theory.algebra_l _ (ZF.modelsKP Z) trPsrc smem
  obtain_dep ⟨pairBound, pairBoundInLayer, coordinates⟩ := algebra.envelope_l hF
  obtain_dep ⟨R, hR, hspec⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω trPsrc smem theory
      rangeSchema rangeDelta rangeEnv rangeParams pairBoundInLayer
  have rangeExact (r : M.Domain) : M.mem r R ↔
      ∃ d, M.mem d D ∧ Rd_entry_d d r F := by
    constructor
    · intro hr
      obtain_dep ⟨_hrBound, hrFormula⟩ := (hspec r).mp hr
      exact (rangeRead r).mp hrFormula
    · intro hr
      obtain_dep ⟨d, hd, hdF⟩ := hr
      exact (hspec r).mpr ⟨(coordinates d r hdF).2,
        (rangeRead r).mpr ⟨d, hd, hdF⟩⟩
  have rangeSubset : M.MemberSubset R Cfamily := by
    intro r hr
    obtain_dep ⟨d, _hd, hdF⟩ := (rangeExact r).mp hr
    have hselection :=
      (js_certified_stack_height_selection_denote_l (ZF.modelsKP Z) D Cfamily B d r).mp (hgraph d r hdF)
    exact hselection.2.1
  have smallRange : ∃ ν, M.mem ν Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) R ν := by
    obtain_dep ⟨ν, hνΩ, _injCfamily, injCfamilySpec⟩ := smallCfamily
    obtainₛ _rangeInj, rangeInjSpec := ⟪R ↪ Cfamily⟫ using (kp_pair_l (ZF.modelsKP Z)) via rangeSubset
    exact ⟨ν, hνΩ, ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) rangeInjSpec injCfamilySpec⟩
  have cofinalRangeHeight : ∀ γ, M.mem γ stackHeight → ∃ r X η P A,
      M.mem r R ∧ Rd_quad_d r X η P A ∧ M.mem γ η := by
    intro γ hγ
    obtain_dep ⟨d, hdD, hγd⟩ := cofinalIntoHeight γ hγ
    obtain_dep ⟨r, _hrC, hdF⟩ := hfn.2.1 d hdD
    have hselection :=
      (js_certified_stack_height_selection_denote_l (ZF.modelsKP Z) D Cfamily B d r).mp (hgraph d r hdF)
    obtain_dep ⟨_, _, X, _hX, η, _hη, P, _hP, A, _hA, pairPA, _hpairB,
      hpairPA, htripleCode, hsub⟩ := hselection
    exact ⟨r, X, η, P, A, (rangeExact r).mpr ⟨d, hdD, hdF⟩,
      ⟨pairPA, hpairPA, htripleCode⟩, hsub γ hγd⟩
  obtain_dep ⟨ν, hν, hsmall⟩ := smallRange
  exact ⟨F, R, hF, hR, hfn, rangeExact, rangeSubset, μΩ, smallD,
    ν, hν, hsmall, cofinalRangeHeight⟩

end SourceLocalSelection

section HullCertifiedSelection

variable (C : M.Models ZFC)

/-- The selected source-local native range generates the same limit carrier and
row sequence as the original family.  The existing hull-certified consumer is
then run on that selected range at the same actual stack height. -/
theoremₛ js_stack_selected_candidate_hull_certified_local_bound_l
    {ω Ω κ θ Cfamily targetStack targetE targetFamily
      psrc csrc Rsrc Sdst Tdst Xsrc Psrc fsrc kmap D B μ G
      stackHeight heightCarrier : M.Domain}
    (seed : ∃ r X η P A, M.mem r Cfamily ∧ Rd_quad_d r X η P A)
    (ordinal : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A → M.IsOrdinal η)
    (layers : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (higher : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s Cfamily ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r Cfamily → M.mem s Cfamily →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (limθ : M.IsLimitOrdinal θ) (Ωθ : M.mem Ω θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ Tdst)
    (moved : M.mem κ Ω)
    (trPsrc : M.TransitiveSet Psrc) (collapse : Mc_iso_d Xsrc Psrc fsrc)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) psrc Psrc Rsrc) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) csrc Tdst Sdst)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω psrc csrc Psrc Tdst kmap)
    (nativeFamilyEdge : Rd_entry_d Cfamily targetFamily kmap)
    (reverse : ∀ x a, Rd_entry_d a x kmap ↔ Rd_entry_d x a fsrc)
    (κΩ : Rd_entry_d κ Ω kmap) (fixed : ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ kmap)
    (closedPsrc : ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω Psrc → M.mem g Psrc)
    (closedXsrc : ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω Xsrc → M.mem g Xsrc)
    (smallPsrc : ∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Psrc μ)
    (smallE : ∃ Q, M.TransitiveSet Q ∧ M.mem targetE Q ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q Ω)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Ω)
    (powers : ∀ α U, M.mem α Ω → M.IsPowerSetOf U α →
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U Ω)
    (countable : ∀ η W, M.mem η Ω → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W ω η →
      ∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W μ)
    (largeTarget : ∃ U μ, M.IsPowerSetOf U Ω ∧ M.mem μ θ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U μ)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω Psrc Rsrc)
    (hD : M.mem D Psrc) (hB : M.mem B Psrc)
    (trB : M.TransitiveSet B) (candidateBound : M.MemberSubset Cfamily B)
    (smallD : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) D μ) (μΩ : M.mem μ Ω)
    (cofinalIntoHeight : ∀ γ, M.mem γ stackHeight →
      ∃ d, M.mem d D ∧ M.mem γ d)
    (graph : Fn0_d D Cfamily G)
    (graphHeight : ∀ d r, Rd_entry_d d r G →
      ∃ X η P A, Rd_quad_d r X η P A ∧ ∀ x, M.mem x d → M.mem x η)
    (actualHeight : Ra_height_d stackHeight heightCarrier)
    (actualMembers : ∀ x, M.mem x heightCarrier ↔ ∃ r X η P A,
      M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem x X) :
    ∃ (Seq Carrier : M.Domain),
      (∀ x, M.mem x Carrier ↔ ∃ r X η P A,
        M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem x X) ∧
      (∀ p, M.mem p Seq ↔ ∃ r X η P A,
        M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem p P) ∧
      ∀ (stackEdge : Rd_entry_d Carrier targetStack kmap)
        (eEdge : Rd_entry_d Seq targetE kmap)
        (κCarrier : M.mem κ Carrier) (above : M.mem κ stackHeight)
        (length : stackHeight = Ω ∨ M.mem stackHeight Ω),
        ∃ R μ, M.mem R Psrc ∧ M.MemberSubset R Cfamily ∧ M.mem μ Ω ∧
          M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) R μ ∧
          Js_stack_candidate_local_height_bound_d (ZFC.models_zf_l C) Ω R stackHeight := by
  have familyMem : M.mem Cfamily Psrc :=
    map.1.1.input_mem_of_pairMember nativeFamilyEdge
  have familySubset : M.MemberSubset Cfamily Psrc := trPsrc Cfamily familyMem
  have smallCfamily : ∃ ν, M.mem ν Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Cfamily ν := by
    obtain_dep ⟨ν, hνΩ, _injPsrc, injPsrcSpec⟩ := smallPsrc
    obtainₛ _familyInj, familyInjSpec := ⟪Cfamily ↪ Psrc⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) via familySubset
    exact ⟨ν, hνΩ, ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) familyInjSpec injPsrcSpec⟩
  obtain_dep ⟨Seq, Carrier, b, δ, Cut, limb, limδ, stack, heightδ, trace,
    traceLevel, members, rows, rowBelow, noTriple, carrierData, localTrace⟩ :=
    js_stack_limit_carrier_l (ZFC.models_zf_l C) seed ordinal layers higher comparable
  have carrierSame : Carrier = heightCarrier :=
    (ZFC.models_zf_l C).1.eq_of_same_members Carrier heightCarrier (fun x =>
      (members x).trans (actualMembers x).symm)
  have heightSame : δ = stackHeight :=
    (ZFC.models_zf_l C).1.eq_of_same_members δ stackHeight (fun x => by
      rw [heightδ x, carrierSame, actualHeight x])
  obtain_dep ⟨F, R, hF, hR, hfn, rangeExact, rangeSubset, _μΩ, _smallD,
    ν, hνΩ, smallRange, cofinalRangeHeight⟩ :=
    js_stack_source_local_stack_height_selection_l (ZFC.models_zf_l C) hw trPsrc src theory
      hD familyMem hB trB candidateBound smallD μΩ cofinalIntoHeight
      graph graphHeight smallCfamily
  have ordinalR {r X η P A} (hr : M.mem r R) (row : Rd_quad_d r X η P A) :
      M.IsOrdinal η := ordinal (rangeSubset r hr) row
  have layersR {r X η P A} (hr : M.mem r R) (row : Rd_quad_d r X η P A) :
      Ra_level_d P X ∧ Ra_height_d η X := layers (rangeSubset r hr) row
  have comparableR {r s X η P A Y ζ Q B}
      (hr : M.mem r R) (hs : M.mem s R)
      (cr : Rd_quad_d r X η P A) (cs : Rd_quad_d s Y ζ Q B) :
      Js_stack_sequence_comparison_d X η P A Y ζ Q B :=
    comparable (rangeSubset r hr) (rangeSubset s hs) cr cs
  have higherR {r X η P A} (hr : M.mem r R) (row : Rd_quad_d r X η P A) :
      ∃ s Y ζ Q B, M.mem s R ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ := by
    have hηδ : M.mem η δ := (carrierData (rangeSubset r hr) row).2.1
    have hηHeight : M.mem η stackHeight := heightSame ▸ hηδ
    obtain_dep ⟨s, Y, ζ, Q, B, hs, cs, hηζ⟩ := cofinalRangeHeight η hηHeight
    exact ⟨s, Y, ζ, Q, B, hs, cs, hηζ⟩
  obtain_dep ⟨γ, hγ⟩ := limδ.2.1
  have hγHeight : M.mem γ stackHeight := heightSame ▸ hγ
  obtain_dep ⟨r₀, X₀, η₀, P₀, A₀, hr₀, row₀, _⟩ := cofinalRangeHeight γ hγHeight
  have seedR : ∃ r X η P A, M.mem r R ∧ Rd_quad_d r X η P A :=
    ⟨r₀, X₀, η₀, P₀, A₀, hr₀, row₀⟩
  obtain_dep ⟨SeqR, CarrierR, bR, δR, CutR, limbR, limδR, stackR, heightδR,
    traceR, traceLevelR, membersR, rowsR, rowBelowR, noTripleR, carrierDataR,
    localTraceR⟩ := js_stack_limit_carrier_l (ZFC.models_zf_l C) seedR ordinalR layersR higherR comparableR
  have before {r s X η P A Y ζ Q B}
      (hr : M.mem r Cfamily) (hs : M.mem s Cfamily)
      (cr : Rd_quad_d r X η P A) (cs : Rd_quad_d s Y ζ Q B)
      (lt : M.mem η ζ) : M.mem X Y := by
    rcases comparable hr hs cr cs with eq | ⟨xy, _, _, _⟩ | ⟨_, gt, _, _⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) η (eq.2.1.symm ▸ lt)).elim
    · exact xy
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) ζ ((ordinal hs cs).transitive η lt ζ gt)).elim
  have carrierSubsetR : M.MemberSubset CarrierR Carrier := by
    intro x hx
    obtain_dep ⟨r, X, η, P, A, hr, row, hxX⟩ := (membersR x).mp hx
    exact (members x).mpr ⟨r, X, η, P, A, rangeSubset r hr, row, hxX⟩
  have carrierSubset : M.MemberSubset Carrier CarrierR := by
    intro x hx
    obtain_dep ⟨r, X, η, P, A, hr, row, hxX⟩ := (members x).mp hx
    have hηδ : M.mem η δ := (carrierData hr row).2.1
    have hηHeight : M.mem η stackHeight := heightSame ▸ hηδ
    obtain_dep ⟨s, Y, ζ, Q, B, hs, cs, hηζ⟩ := cofinalRangeHeight η hηHeight
    have hXY : M.mem X Y := before hr (rangeSubset s hs) row cs hηζ
    obtain_dep ⟨_, _, levelY⟩ := (layersR hs cs).1
    have transY := ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) levelY
    exact (membersR x).mpr ⟨s, Y, ζ, Q, B, hs, cs, transY X hXY x hxX⟩
  have carrierSameR : CarrierR = Carrier :=
    (ZFC.models_zf_l C).1.eq_of_same_members CarrierR Carrier (fun x =>
      ⟨carrierSubsetR x, carrierSubset x⟩)
  have strict {r s X η P A Y ζ Q B}
      (hr : M.mem r Cfamily) (hs : M.mem s Cfamily)
      (cr : Rd_quad_d r X η P A) (cs : Rd_quad_d s Y ζ Q B)
      (lt : M.mem η ζ) :
      Je_seq_passive_cut_d Q η P ∧ Js_stack_top_rows_d Q η A := by
    rcases comparable hr hs cr cs with eq | ⟨_, _, passive, top⟩ | ⟨_, gt, _, _⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) η (eq.2.1.symm ▸ lt)).elim
    · exact ⟨passive, top⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) ζ ((ordinal hs cs).transitive η lt ζ gt)).elim
  have sequenceSubsetR : M.MemberSubset SeqR Seq := by
    intro p hp
    obtain_dep ⟨r, X, η, P, A, hr, row, hpP⟩ := (rowsR p).mp hp
    exact (rows p).mpr ⟨r, X, η, P, A, rangeSubset r hr, row, hpP⟩
  have sequenceSubset : M.MemberSubset Seq SeqR := by
    intro p hp
    obtain_dep ⟨r, X, η, P, A, hr, row, hpP⟩ := (rows p).mp hp
    have hηδ : M.mem η δ := (carrierData hr row).2.1
    have hηHeight : M.mem η stackHeight := heightSame ▸ hηδ
    obtain_dep ⟨s, Y, ζ, Q, B, hs, cs, hηζ⟩ := cofinalRangeHeight η hηHeight
    have hpQ : M.mem p Q := (((strict hr (rangeSubset s hs) row cs hηζ).1 p).mp hpP).1
    exact (rowsR p).mpr ⟨s, Y, ζ, Q, B, hs, cs, hpQ⟩
  have sequenceSameR : SeqR = Seq :=
    (ZFC.models_zf_l C).1.eq_of_same_members SeqR Seq (fun p =>
      ⟨sequenceSubsetR p, sequenceSubset p⟩)
  have heightSameR : δR = stackHeight :=
    (ZFC.models_zf_l C).1.eq_of_same_members δR stackHeight (fun x => by
      rw [heightδR x, carrierSameR, ← heightSame, heightδ x])
  obtain_dep ⟨SeqCert, CarrierCert, bCert, δCert, CutCert, limbCert, limδCert,
    stackCert, heightCert, traceCert, traceLevelCert, membersCert, rowsCert,
    rowBelowCert, noTripleCert, carrierDataCert, localTraceCert, certified⟩ :=
    js_stack_candidate_hull_certified_union_height_l C seedR ordinalR layersR higherR
      comparableR wf hw wκ limθ Ωθ hT moved trPsrc collapse src dst map reverse κΩ
      fixed closedPsrc closedXsrc hR smallPsrc smallE regular powers countable
      largeTarget
  have carrierCertSame : CarrierCert = CarrierR :=
    (ZFC.models_zf_l C).1.eq_of_same_members CarrierCert CarrierR (fun x =>
      (membersCert x).trans (membersR x).symm)
  have heightCertSame : δCert = δR :=
    (ZFC.models_zf_l C).1.eq_of_same_members δCert δR (fun x => by
      rw [heightCert x, carrierCertSame, heightδR x])
  refine ⟨Seq, Carrier, members, rows, ?_⟩
  intro stackEdge eEdge κCarrier above length
  have κCarrierCert : M.mem κ CarrierCert := by
    rw [carrierCertSame, carrierSameR]
    exact κCarrier
  have aboveCert : M.mem κ δCert := by
    rw [heightCertSame, heightSameR]
    exact above
  have lengthCert : δCert = Ω ∨ M.mem δCert Ω := by
    rw [heightCertSame, heightSameR]
    exact length
  have stackEdgeCert : Rd_entry_d CarrierCert targetStack kmap := by
    rw [carrierCertSame, carrierSameR]
    exact stackEdge
  have eEdgeCert : Rd_entry_d SeqCert targetE kmap := by
    have seqCertSame : SeqCert = SeqR :=
      (ZFC.models_zf_l C).1.eq_of_same_members SeqCert SeqR (fun p =>
        (rowsCert p).trans (rowsR p).symm)
    rw [seqCertSame, sequenceSameR]
    exact eEdge
  obtain_dep ⟨μ, hμΩ, smallFamilyR, _smallCarrierR, localBound, _⟩ :=
    certified stackEdgeCert eEdgeCert κCarrierCert aboveCert lengthCert
  have localBoundSelected : Js_stack_candidate_local_height_bound_d (ZFC.models_zf_l C) Ω R δR := by
    rw [← heightCertSame]
    exact localBound
  have localBoundHeight : Js_stack_candidate_local_height_bound_d (ZFC.models_zf_l C) Ω R stackHeight := by
    rw [← heightSameR]
    exact localBoundSelected
  exact ⟨R, μ, hR, rangeSubset, hμΩ, smallFamilyR, localBoundHeight⟩

end HullCertifiedSelection

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
