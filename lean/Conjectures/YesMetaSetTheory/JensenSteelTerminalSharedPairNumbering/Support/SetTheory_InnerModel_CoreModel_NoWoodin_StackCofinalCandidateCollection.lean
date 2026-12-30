import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCandidateHullCertifiedHeightFamily
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceRecordRankCollect

/-! # 4.19(a): a source-local small cofinal candidate collection

The ambient graph is used only to prove totality of a bounded height-selection
relation.  The relation itself mentions only the source-local index set, the
original candidate set, the actual transitive row carrier, and the original
candidate rows.  Source uniformization therefore produces an actual graph in the
source; source separation then gives its exact range.  The hull-certified
consumer below is run on the original candidate family, so its passive rows and
limit carrier are not replaced by the selected subfamily.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}}

private set_predicate Js_candidate_height_selection_d / js_candidate_height_selection_m
    (D C B d r) in M :=
  ⟪d ∈ D ∧ r ∈ C ∧ ∃ X ∈ B, ∃ η ∈ B, ∃ P ∈ B, ∃ A ∈ B, ∃ q ∈ B,
      kpair0_sat_l(q, P, A) ∧ rd_triple0_sat_l(r, X, η, q) ∧
      ∀ x ∈ d, x ∈ η⟫

private theoremₛ js_candidate_height_selection_delta_l {n}
    (D C B d r : Term n) :
    (js_candidate_height_selection_m D C B d r).IsDelta0 := by
  exact .conj (.mem ..) (.conj (.mem ..) (.existsMem _ (.existsMem _
    (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.conj (rd_triple0_delta_l ..)
        (.forallMem _ (.mem ..))))))))))

/-- The binary environment is `[D, C, B]`; the input is `d` and the output is
`r`.  Thus `closedₛ` sees `D, C, B, d, r` as bounds `2, 3, 4, 1, 0`. -/
private noncomputable def js_candidate_height_selection_schema : Delta0BinarySchema 3 where
  code := closedₛ js_candidate_height_selection_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
  delta0 := deltaₛ js_candidate_height_selection_delta_l ..

private theoremₛ js_candidate_height_selection_denote_l
    (h : M.Models KP) (D C B d r : M.Domain) :
    js_candidate_height_selection_schema.toBinarySchema.denote
      (⟨Fin.cases D (Fin.cases C (fun _ => B)), fun _ => D⟩ : Env M 3) d r ↔
      Js_candidate_height_selection_d D C B d r := by
  unfold js_candidate_height_selection_schema
  exact readₛ js_candidate_height_selection_sat_l h.1 ..

private set_predicate Js_candidate_local_range_d / js_candidate_local_range_m
    (D F r) in M :=
  ⟪∃ d ∈ D, rd_entry0_sat_l(d, r, F)⟫

private theoremₛ js_candidate_local_range_delta_l {n} (D F r : Term n) :
    (js_candidate_local_range_m D F r).IsDelta0 := by
  exact .existsMem _ (rd_entry0_delta_l ..)

/-- The unary environment is `[D, F]`; the input is `r`.  Thus `closedₛ` sees
`D, F, r` as bounds `1, 2, 0`. -/
private noncomputable def js_candidate_local_range_schema : UnarySchema 2 where
  code := closedₛ js_candidate_local_range_m (.bound 1) (.bound 2) .newest

private theoremₛ js_candidate_local_range_denote_l
    (h : M.Models KP) (D F r : M.Domain) :
    js_candidate_local_range_schema.denote
      (⟨Fin.cases D (fun _ => F), fun _ => D⟩ : Env M 2) r ↔
      Js_candidate_local_range_d D F r := by
  unfold js_candidate_local_range_schema
  exact readₛ js_candidate_local_range_sat_l h.1 ..

section SourceLocalSelection

variable (Z : M.Models ZF)

/-- Uniformize the bounded original-height relation in the actual source.

`G` is an ambient graph from the small index set `D` into the original candidate
set.  It is used only for totality.  `B` is the actual transitive row carrier in
the source.  The returned `F` is source-local, and `R` is its exact source-local
range.  The range is cofinal in `Ω` by the original candidate height relation.
Its size bound is obtained from the original source-small candidate set, which
is the bound available to the real hull-certified interface. -/
theoremₛ js_stack_source_local_cofinal_selection_l
    {ω Psrc code relation D Cfamily B Ω μ G : M.Domain}
    (hω : M.IsOmega ω)
    (trPsrc : M.TransitiveSet Psrc)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP Z)) code Psrc relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Psrc relation)
    (hD : M.mem D Psrc) (hCfamily : M.mem Cfamily Psrc)
    (hB : M.mem B Psrc) (trB : M.TransitiveSet B)
    (candidateBound : M.MemberSubset Cfamily B)
    (smallD : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) D μ) (μΩ : M.mem μ Ω)
    (cofinalD : ∀ α, M.mem α Ω → ∃ d, M.mem d D ∧ M.mem α d)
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
      ∀ α, M.mem α Ω → ∃ r X η P A,
        M.mem r R ∧ Rd_quad_d r X η P A ∧ M.mem α η := by
  let φ := js_candidate_height_selection_schema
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
    refine ⟨r, hr, (js_candidate_height_selection_denote_l (ZF.modelsKP Z)
      D Cfamily B d r).mpr ?_⟩
    exact ⟨hd, hr, X, hX, η, hη, P, hP, A, hA, pairPA, hpairB,
      hpairPA, ⟨tripleCode, htripleCode, hcode⟩, hsub⟩
  obtain_dep ⟨F, hF, hfn, hgraph⟩ :=
    sc_uniform_source_l Z hω trPsrc smem theory φ.toBinarySchema φ.delta0 ρ
      (Fin.cases hD (Fin.cases hCfamily (fun _ => hB))) hD hCfamily total
  let rangeSchema := js_candidate_local_range_schema
  let rangeEnv : Env M 2 := ⟨Fin.cases D (fun _ => F), fun _ => D⟩
  have rangeRead (r : M.Domain) : rangeSchema.denote rangeEnv r ↔
      ∃ d, M.mem d D ∧ Rd_entry_d d r F := by
    exact js_candidate_local_range_denote_l (ZF.modelsKP Z) D F r
  have rangeDelta : Formula.IsDelta0 js_candidate_local_range_schema.code.erase := by
    simp only [schema_read, js_candidate_local_range_schema]
    exact js_candidate_local_range_delta_l ..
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
      (js_candidate_height_selection_denote_l (ZF.modelsKP Z) D Cfamily B d r).mp (hgraph d r hdF)
    exact hselection.2.1
  have smallRange : ∃ ν, M.mem ν Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) R ν := by
    obtain_dep ⟨ν, hνΩ, _injCfamily, injCfamilySpec⟩ := smallCfamily
    obtainₛ _rangeInj, rangeInjSpec := ⟪R ↪ Cfamily⟫ using (kp_pair_l (ZF.modelsKP Z)) via rangeSubset
    exact ⟨ν, hνΩ, ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) rangeInjSpec injCfamilySpec⟩
  have cofinalRange : ∀ α, M.mem α Ω → ∃ r X η P A,
      M.mem r R ∧ Rd_quad_d r X η P A ∧ M.mem α η := by
    intro α hα
    obtain_dep ⟨d, hdD, hαd⟩ := cofinalD α hα
    obtain_dep ⟨r, _hrC, hdF⟩ := hfn.2.1 d hdD
    have hselection :=
      (js_candidate_height_selection_denote_l (ZF.modelsKP Z) D Cfamily B d r).mp (hgraph d r hdF)
    obtain_dep ⟨_, _, X, _hX, η, _hη, P, _hP, A, _hA, pairPA, _hpairB,
      hpairPA, htripleCode, hsub⟩ := hselection
    exact ⟨r, X, η, P, A, (rangeExact r).mpr ⟨d, hdD, hdF⟩,
      ⟨pairPA, hpairPA, htripleCode⟩, hsub α hαd⟩
  obtain_dep ⟨ν, hν, hsmall⟩ := smallRange
  exact ⟨F, R, hF, hR, hfn, rangeExact, rangeSubset, μΩ, smallD,
    ν, hν, hsmall, cofinalRange⟩

end SourceLocalSelection

/-- A cofinal subfamily makes the original candidate family cofinal in `Ω`.
This is the only property of the selected range consumed by the certified
contradiction below. -/
theoremₛ js_stack_candidate_family_cofinal_of_range_l
    {Ω Cfamily R : M.Domain}
    (rangeSubset : M.MemberSubset R Cfamily)
    (cofinalRange : ∀ α, M.mem α Ω → ∃ r X η P A,
      M.mem r R ∧ Rd_quad_d r X η P A ∧ M.mem α η) :
    ∀ α, M.mem α Ω → ∃ r X η P A,
      M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem α η := by
  intro α hα
  obtain_dep ⟨r, X, η, P, A, hr, row, hαη⟩ := cofinalRange α hα
  exact ⟨r, X, η, P, A, rangeSubset r hr, row, hαη⟩

section HullCertifiedContradiction

variable (C : M.Models ZFC)

/-- The actual consumer for the source-local range.

The call to `js_stack_candidate_hull_certified_union_height_l` uses `Cfamily`,
not the selected range.  Consequently `Seq`, `Carrier`, `δ`, and `Cut` in the
conclusion are the original limit carrier and its original passive-row readback.
The selected range is used only to prove that this same original family is
cofinal in `Ω`, which contradicts the real hull-certified strict local height
bound. -/
theoremₛ js_stack_candidate_hull_certified_cofinal_contradiction_l
    {ω Ω κ θ Cfamily targetStack targetE
      psrc csrc Rsrc Sdst Tdst Xsrc Psrc fsrc kmap D B μ G : M.Domain}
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
    (reverse : ∀ x a, Rd_entry_d a x kmap ↔ Rd_entry_d x a fsrc)
    (κΩ : Rd_entry_d κ Ω kmap) (fixed : ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ kmap)
    (closedPsrc : ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω Psrc → M.mem g Psrc)
    (closedXsrc : ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω Xsrc → M.mem g Xsrc)
    (familyMem : M.mem Cfamily Psrc)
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
    (cofinalD : ∀ α, M.mem α Ω → ∃ d, M.mem d D ∧ M.mem α d)
    (graph : Fn0_d D Cfamily G)
    (graphHeight : ∀ d r, Rd_entry_d d r G →
      ∃ X η P A, Rd_quad_d r X η P A ∧ ∀ x, M.mem x d → M.mem x η) :
    ∃ (Seq Carrier b δ Cut : M.Domain),
      M.IsLimitOrdinal b ∧ M.IsLimitOrdinal δ ∧
      Ja_value_d Seq b Carrier ∧ Ra_height_d δ Carrier ∧
      Ra_cut_d Seq Carrier Cut ∧ Ja_value_d Cut b Carrier ∧
      (∀ x, M.mem x Carrier ↔ ∃ r X η P A,
        M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem x X) ∧
      (∀ p, M.mem p Seq ↔ ∃ r X η P A,
        M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem p P) ∧
      (∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
        M.mem X Carrier ∧ M.mem η δ ∧ Je_seq_passive_cut_d Seq η P ∧
        Js_stack_top_rows_d Seq η A ∧
        ∃ a B, M.mem a b ∧ Ja_value_d Seq a X ∧ Ra_cut_d Seq X B ∧
          Ra_cut_d P X B) ∧
      ∀ (stackEdge : Rd_entry_d Carrier targetStack kmap)
        (eEdge : Rd_entry_d Seq targetE kmap)
        (κCarrier : M.mem κ Carrier) (above : M.mem κ δ)
        (length : δ = Ω ∨ M.mem δ Ω), False := by
  have familySubset : M.MemberSubset Cfamily Psrc := trPsrc Cfamily familyMem
  have smallCfamily : ∃ ν, M.mem ν Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Cfamily ν := by
    obtain_dep ⟨ν, hνΩ, _injPsrc, injPsrcSpec⟩ := smallPsrc
    obtainₛ _familyInj, familyInjSpec := ⟪Cfamily ↪ Psrc⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) via familySubset
    exact ⟨ν, hνΩ, ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) familyInjSpec injPsrcSpec⟩
  obtain_dep ⟨F, R, hF, hR, hfn, rangeExact, rangeSubset, _μΩ, _smallD,
    ν, hνΩ, smallRange, cofinalRange⟩ :=
    js_stack_source_local_cofinal_selection_l (ZFC.models_zf_l C) hw trPsrc src theory
      hD familyMem hB trB candidateBound smallD μΩ cofinalD graph graphHeight
      smallCfamily
  have cofinalFamily :=
    js_stack_candidate_family_cofinal_of_range_l rangeSubset cofinalRange
  obtain_dep ⟨Seq, Carrier, b, δ, Cut, limb, limδ, stack, heightδ, trace,
    traceLevel, members, rows, rowBelow, noTriple, carrierData, localTrace, certified⟩ :=
    js_stack_candidate_hull_certified_union_height_l C seed ordinal layers higher comparable
      wf hw wκ limθ Ωθ hT moved trPsrc collapse src dst map reverse κΩ fixed
      closedPsrc closedXsrc familyMem smallPsrc smallE regular powers countable largeTarget
  refine ⟨Seq, Carrier, b, δ, Cut, limb, limδ, stack, heightδ, trace, traceLevel,
    members, rows, carrierData, ?_⟩
  intro stackEdge eEdge κCarrier above length
  obtain_dep ⟨_, _, _, _, localBound, _⟩ :=
    certified stackEdge eEdge κCarrier above length
  exact js_stack_candidate_local_height_bound_not_cofinal_l (ZFC.models_zf_l C) localBound cofinalFamily

end HullCertifiedContradiction

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
