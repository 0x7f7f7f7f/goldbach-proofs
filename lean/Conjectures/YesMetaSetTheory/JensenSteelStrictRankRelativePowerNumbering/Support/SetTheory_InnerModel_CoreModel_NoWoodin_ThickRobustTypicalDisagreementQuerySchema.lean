import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalDisagreementReflection
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapFunctionalSkolemTermCode

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

include V in
theoremₛ js_robust_append_finite_values_l
    {ω n J graph : M.Domain} {k : Nat}
    (hω : M.IsOmega ω) (hnω : M.mem n ω)
    (graphFn : Fn0_d n J graph)
    (values : Fin k → M.Domain) (hvalues : ∀ j, M.mem (values j) J) :
    ∃ (bound : M.Domain) (coords : Fin k → M.Domain) (graph' : M.Domain),
      (n = bound ∨ M.mem n bound) ∧
      M.mem bound ω ∧ Fn0_d bound J graph' ∧
      (∀ i x, Rd_entry_d i x graph → Rd_entry_d i x graph') ∧
      (∀ j, M.mem (coords j) bound) ∧
      (∀ j, Rd_entry_d (coords j) (values j) graph') := by
  induction k generalizing n graph with
  | zero =>
      exact ⟨n, Fin.elim0, graph, Or.inl rfl, hnω, graphFn,
        fun _ _ h => h, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ k ih =>
      obtain_dep ⟨next, hNext, nextω⟩ := hω.1.2 n hnω
      have nOrdinal : M.IsOrdinal n := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) n hnω
      have nextOrdinal : M.IsOrdinal next := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) next nextω
      obtain_dep ⟨graph₁, graph₁Fn, read₁⟩ :=
        js_thick_gap_graph_append_l (ZF.modelsKP (ZFC.models_zf_l V)) nOrdinal graphFn nextOrdinal hNext (hvalues 0)
      obtain_dep ⟨bound, coords, graph', hle, hboundω, hgraph', preserve, coordsBound, rows⟩ :=
        ih nextω graph₁Fn (fun j => values j.succ) (fun j => hvalues j.succ)
      have nNext : M.mem n next := hNext.predecessor_mem
      have nBound : M.mem n bound := by
        rcases hle with hEq | hlt
        · exact hEq ▸ nNext
        · exact (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) bound hboundω).transitive next hlt n nNext
      refine ⟨bound, Fin.cases n coords, graph', Or.inr nBound, hboundω, hgraph', ?_, ?_, ?_⟩
      · intro i x row
        exact preserve i x ((read₁ i x).mpr (Or.inl row))
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · exact nBound
        · exact coordsBound i
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · exact preserve n (values 0) ((read₁ n (values 0)).mpr (Or.inr ⟨rfl, rfl⟩))
        · exact rows i

structure Js_robust_disagreement_layout_d (ω J b : M.Domain) : Type u where
  bound : M.Domain
  boundω : M.mem bound ω
  graph : M.Domain
  graphFn : Fn0_d bound J graph
  bIndex : M.Domain
  bBound : M.mem bIndex bound
  bRow : Rd_entry_d bIndex b graph
  inputIndex : M.Domain
  inputFresh : M.mem bound inputIndex
  inputω : M.mem inputIndex ω
  witnessIndex : M.Domain
  witnessFresh : M.mem inputIndex witnessIndex
  witnessω : M.mem witnessIndex ω

structure Js_robust_disagreement_table_d
    (ω source X R J b T₀ term d₀ d₁ : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (matrix₀ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₀ sourceModel)
    (matrix₁ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₁ sourceModel) : Type u where
  layout : Js_robust_disagreement_layout_d ω J b
  coords₀ : Fin matrix₀.arity → M.Domain
  coords₀Bound : ∀ j, M.mem (coords₀ j) layout.bound
  rows₀ : ∀ j, Rd_entry_d (coords₀ j) (matrix₀.q j) layout.graph
  coords₁ : Fin matrix₁.arity → M.Domain
  coords₁Bound : ∀ j, M.mem (coords₁ j) layout.bound
  rows₁ : ∀ j, Rd_entry_d (coords₁ j) (matrix₁.q j) layout.graph

theoremₛ js_robust_disagreement_table_exists_l
    {ω source X R J b T₀ term d₀ d₁ n₀ P₀ : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (matrix₀ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₀ sourceModel)
    (matrix₁ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₁ sourceModel)
    (hn₀ω : M.mem n₀ ω) (params₀ : Fn0_d n₀ P₀ d₀)
    (params₀J : ∀ i x, Rd_entry_d i x d₀ → M.mem x J)
    (hbJ : M.mem b J)
    (params₁J : ∀ j, M.mem (matrix₁.q j) J) :
    Nonempty (Js_robust_disagreement_table_d V ω source X R J b T₀ term d₀ d₁
      sourceModel matrix₀ matrix₁) := by
  have paramsFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d₀ n₀ P₀ := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) params₀
  have params₀JFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d₀ n₀ J := by
    refine ⟨paramsFunction.1, paramsFunction.2.1, fun i hi => ?_⟩
    obtain_dep ⟨x, _, row⟩ := paramsFunction.2.2 i hi
    exact ⟨x, params₀J i x row, row⟩
  have graph₀ : Fn0_d n₀ J d₀ := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) params₀JFunction
  let values : Fin (matrix₁.arity + 1) → M.Domain :=
    Fin.cases b (fun j => matrix₁.q j)
  have hvalues : ∀ j, M.mem (values j) J := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hbJ
    · exact params₁J i
  obtain_dep ⟨bound, coords, graph, hle, hboundω, hgraph, preserve, coordsBound, rows⟩ :=
    js_robust_append_finite_values_l V hω hn₀ω graph₀ values hvalues
  have coords₀Bound (j : Fin matrix₀.arity) : M.mem (matrix₀.coords j) bound := by
    have hi := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) params₀).input_mem_of_pairMember (matrix₀.paramRow j)
    rcases hle with hEq | hlt
    · exact hEq ▸ hi
    · exact (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) bound hboundω).transitive n₀ hlt _ hi
  obtain_dep ⟨inputIndex, hInputFresh, inputω⟩ := hω.1.2 bound hboundω
  obtain_dep ⟨witnessIndex, hWitnessFresh, witnessω⟩ := hω.1.2 inputIndex inputω
  refine ⟨{
    layout := {
      bound := bound
      boundω := hboundω
      graph := graph
      graphFn := hgraph
      bIndex := coords 0
      bBound := coordsBound 0
      bRow := by simpa only [values, Fin.cases_zero, Fin.cases_succ] using rows 0
      inputIndex := inputIndex
      inputFresh := hInputFresh.predecessor_mem
      inputω := inputω
      witnessIndex := witnessIndex
      witnessFresh := hWitnessFresh.predecessor_mem
      witnessω := witnessω }
    coords₀ := matrix₀.coords
    coords₀Bound := coords₀Bound
    rows₀ := fun j => preserve _ _ (matrix₀.paramRow j)
    coords₁ := fun j => coords j.succ
    coords₁Bound := fun j => coordsBound j.succ
    rows₁ := by
      intro j
      simpa only [values, Fin.cases_zero, Fin.cases_succ] using rows j.succ }⟩

theoremₛ js_robust_disagreement_body_code_l
    {ω source X R u C S T₀ D₀ K T term d₀ d₁ b J : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (matrix₀ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₀ sourceModel.1)
    (matrix₁ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₁ sourceModel.1)
    (termMem : M.mem term T)
    (table : Js_robust_disagreement_table_d V ω source X R J b T₀ term d₀ d₁
      sourceModel.1 matrix₀ matrix₁) :
    ∃ code len F root, M.mem code C ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω code len F root ∧
      ∀ x y h, M.mem x X → M.mem y X → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) h ω X →
        Rd_entry_d table.layout.inputIndex x h →
        Rd_entry_d table.layout.witnessIndex y h →
        Rd_entry_d table.layout.bIndex b h →
        (∀ j, Rd_entry_d (table.coords₀ j) (matrix₀.q j) h) →
        (∀ j, Rd_entry_d (table.coords₁ j) (matrix₁.q j) h) →
        (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source code h ↔
          Js_robust_disagreement_d V ω T K term d₀ d₁ b y x) := by
  let layout := table.layout
  have boundInput : M.mem layout.bound layout.inputIndex := layout.inputFresh
  have inputWitness : M.mem layout.inputIndex layout.witnessIndex := layout.witnessFresh
  have inputOrdinal : M.IsOrdinal layout.inputIndex :=
    hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) layout.inputIndex layout.inputω
  have boundOrdinal : M.IsOrdinal layout.bound :=
    hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) layout.bound layout.boundω
  have witnessOrdinal : M.IsOrdinal layout.witnessIndex :=
    hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) layout.witnessIndex layout.witnessω
  have boundWitness : M.mem layout.bound layout.witnessIndex :=
    witnessOrdinal.transitive layout.inputIndex inputWitness layout.bound boundInput
  have bIndexω : M.mem layout.bIndex ω :=
    (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive layout.bound layout.boundω layout.bIndex layout.bBound
  obtain_dep ⟨σ, witnessσ, σω⟩ := hω.1.2 layout.witnessIndex layout.witnessω
  have σOrdinal : M.IsOrdinal σ := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) σ σω
  have boundσ : M.mem layout.bound σ :=
    σOrdinal.transitive layout.witnessIndex witnessσ.predecessor_mem layout.bound boundWitness
  have inputσ : M.mem layout.inputIndex σ :=
    σOrdinal.transitive layout.witnessIndex witnessσ.predecessor_mem layout.inputIndex inputWitness
  have bIndexσ : M.mem layout.bIndex σ :=
    σOrdinal.transitive layout.bound boundσ layout.bIndex layout.bBound
  have coords₀σ (j : Fin matrix₀.arity) : M.mem (table.coords₀ j) σ :=
    σOrdinal.transitive layout.bound boundσ _ (table.coords₀Bound j)
  have coords₁σ (j : Fin matrix₁.arity) : M.mem (table.coords₁ j) σ :=
    σOrdinal.transitive layout.bound boundσ _ (table.coords₁Bound j)
  let v₀ : Fin (matrix₀.arity + 2) → M.Domain :=
    Fin.cases layout.witnessIndex (Fin.cases layout.inputIndex table.coords₀)
  let v₁ : Fin (matrix₁.arity + 2) → M.Domain :=
    Fin.cases layout.witnessIndex (Fin.cases layout.inputIndex table.coords₁)
  have hv₀ : ∀ i, M.mem (v₀ i) σ := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact witnessσ.predecessor_mem
    · exact inputσ
    · exact coords₀σ k
  have hv₁ : ∀ i, M.mem (v₁ i) σ := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact witnessσ.predecessor_mem
    · exact inputσ
    · exact coords₁σ k
  obtainₛ e, he := ⟪∅[M]⟫
  have hF : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e e :=
    ⟨num_mem_l (ZFC.models_zf_l V).1 hω (show Num_d 0 e from he),
      Structure.IsSequenceOfLength.empty (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) he,
      fun _ _ ⟨p, _, hp⟩ => (he p hp).elim⟩
  obtain_dep ⟨n₀, F₀, k₀, build₀, compile₀⟩ :=
    source_compile_core_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (source_core_l matrix₀.formula)
      (source_core_closed_l matrix₀.formula matrix₀.closed) v₀ σω hv₀ hF
  obtain_dep ⟨n₁, F₁, k₁, build₁, compile₁⟩ :=
    source_compile_core_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (source_core_l matrix₁.formula)
      (source_core_closed_l matrix₁.formula matrix₁.closed) v₁ σω hv₁ build₀.program
  obtain_dep ⟨lenMemθ, GMemθ, buildMemθ, relMemθ⟩ :=
    sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω build₁.program layout.witnessω bIndexω
  obtain_dep ⟨lenMemμ, GMemμ, buildMemμ, relMemμ⟩ :=
    sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω buildMemθ.program layout.inputω bIndexω
  have bothMem := buildMemθ.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) buildMemμ
  obtain_dep ⟨lenθμ, Gθμ, rootθμ, buildθμ, andθμ⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω buildMemμ.program
      (buildMemμ.span n₁ buildMemθ.root) buildMemμ.root
  have memProgram := bothMem.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) buildθμ
  obtain_dep ⟨lenθμ₀, Gθμ₀, rootθμ₀, buildθμ₀, andθμ₀⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω buildθμ.program buildθμ.root
      ((build₁.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) memProgram).span k₀ build₀.root)
  have positiveProgram := memProgram.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) buildθμ₀
  obtain_dep ⟨lenNot, GNot, rootNot, buildNot, notSem⟩ :=
    sfm_neg_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω buildθμ₀.program (positiveProgram.span k₁ build₁.root)
  obtain_dep ⟨lenBody, GBody, rootBody, buildBody, andBody⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω buildNot.program
      (buildNot.span rootθμ₀ buildθμ₀.root) buildNot.root
  obtain_dep ⟨bodyCode, hbodyCode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total GBody rootBody
  have hBody : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω bodyCode lenBody GBody rootBody :=
    ⟨hbodyCode, buildBody.program, buildBody.root⟩
  have bodyC : M.mem bodyCode C :=
    (skolem.codes bodyCode).mpr ⟨lenBody, GBody, rootBody, hBody⟩
  refine ⟨bodyCode, lenBody, GBody, rootBody, bodyC, hBody, ?_⟩
  intro x y h hx hy hhX hxRow hyRow hbRow hrows₀ hrows₁
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have hhE : M.mem h E := (hE h).mpr hhX
  have hbX : M.mem b X := hhX.output_mem_of_pairMember hbRow
  let ρ₀ := js_gap_term_source_env V sourceModel.1 matrix₀.q matrix₀.hq x y hx hy
  let ρ₁ := js_gap_term_source_env V sourceModel.1 matrix₁.q matrix₁.hq x y hx hy
  have hρ₀ : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (v₀ i) (ρ₀.bound i).val h := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact hyRow
    · exact hxRow
    · exact hrows₀ k
  have hρ₁ : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (v₁ i) (ρ₁.bound i).val h := by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact hyRow
    · exact hxRow
    · exact hrows₁ k
  have matrixSat₀ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F₀ n₀ k₀ h ↔
      Definitional.Semantics.satisfies Semantics.interpretation ρ₀ matrix₀.formula := by
    exact (compile₀ X R sourceModel.1.2.1 E hE h hhE ρ₀ hρ₀).trans
      (source_core_sat_l matrix₀.formula ρ₀)
  have matrixSat₁ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F₁ n₁ k₁ h ↔
      Definitional.Semantics.satisfies Semantics.interpretation ρ₁ matrix₁.formula := by
    exact (compile₁ X R sourceModel.1.2.1 E hE h hhE ρ₁ hρ₁).trans
      (source_core_sat_l matrix₁.formula ρ₁)
  have value₀Sat : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F₀ n₀ k₀ h ↔
      Js_gap_term_value_d V ω T K term x d₀ y := by
    exact matrixSat₀.trans
      ((js_gap_functional_term_row_iff_l V hω sourceModel.1 skolem matrix₀ termMem hx hy).symm.trans
        (js_gap_term_value_iff_row_l V).symm)
  have value₁Sat : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F₁ n₁ k₁ h ↔
      Js_gap_term_value_d V ω T K term x d₁ y := by
    exact matrixSat₁.trans
      ((js_gap_functional_term_row_iff_l V hω sourceModel.1 skolem matrix₁ termMem hx hy).symm.trans
        (js_gap_term_value_iff_row_l V).symm)
  have memθSat : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E GMemθ lenMemθ n₁ h ↔ M.mem y b := by
    exact (relMemθ X R E h y b hE hhE hyRow hbRow).trans
      ((sourceModel.2 y b).trans ⟨fun h => h.2.2, fun h => ⟨hy, hbX, h⟩⟩)
  have memμSat : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E GMemμ lenMemμ lenMemθ h ↔ M.mem x b := by
    exact (relMemμ X R E h x b hE hhE hxRow hbRow).trans
      ((sourceModel.2 x b).trans ⟨fun h => h.2.2, fun h => ⟨hx, hbX, h⟩⟩)
  have notValue₁Sat : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E GNot lenNot rootNot h ↔
      ¬ Js_gap_term_value_d V ω T K term x d₁ y := by
    exact (notSem X R E h hhE).trans (not_congr
      (((positiveProgram.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) build₁.program build₁.root X R E h).symm).trans value₁Sat))
  have satθμ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E Gθμ lenθμ rootθμ h ↔
      (M.mem y b ∧ M.mem x b) := by
    exact (andθμ X R E h hhE).trans (and_congr
      ((buildMemμ.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) buildMemθ.program buildMemθ.root X R E h).symm.trans memθSat)
      memμSat)
  have satθμ₀ : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E Gθμ₀ lenθμ₀ rootθμ₀ h ↔
      ((M.mem y b ∧ M.mem x b) ∧ Js_gap_term_value_d V ω T K term x d₀ y) := by
    exact (andθμ₀ X R E h hhE).trans (and_congr satθμ
      (((build₁.comp (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) memProgram).sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) build₀.program build₀.root X R E h).symm.trans
        value₀Sat))
  have satBody : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E GBody lenBody rootBody h ↔
      (((M.mem y b ∧ M.mem x b) ∧ Js_gap_term_value_d V ω T K term x d₀ y) ∧
        ¬ Js_gap_term_value_d V ω T K term x d₁ y) := by
    exact (andBody X R E h hhE).trans (and_congr
      ((buildNot.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) buildθμ₀.program buildθμ₀.root X R E h).symm.trans satθμ₀)
      notValue₁Sat)
  have decoded : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E GBody lenBody rootBody h ↔
      Js_robust_disagreement_d V ω T K term d₀ d₁ b y x := by
    simpa only [Js_robust_disagreement_d, and_assoc] using satBody
  exact (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sourceModel.1 hBody hE).trans decoded

def Js_robust_disagreement_input_code_scoped_d
    (I : kpair_convention_l.Interpretation M)
    (ω source X C J T K term d₀ d₁ b : M.Domain)
    (layout : Js_robust_disagreement_layout_d ω J b) : Prop :=
  ∃ formula, M.mem formula C ∧
    ∀ f, Senv_agree_d I layout.bound layout.graph f →
      M.IsSetFunctionFromTo I f ω J →
      ∀ μ g, M.mem μ X → Senv_update_d I f layout.inputIndex μ g →
        (Satisfies_d I ω source formula g ↔
          ∃ θ, Js_robust_disagreement_d V ω T K term d₀ d₁ b θ μ)

def Js_robust_disagreement_output_code_scoped_d
    (I : kpair_convention_l.Interpretation M)
    (ω source X C J T K term d₀ d₁ b : M.Domain)
    (layout : Js_robust_disagreement_layout_d ω J b) (μ : M.Domain) : Prop :=
  ∃ formula, M.mem formula C ∧
    ∀ f g, Senv_agree_d I layout.bound layout.graph f →
      M.IsSetFunctionFromTo I f ω J → Senv_update_d I f layout.inputIndex μ g →
      ∀ θ h, M.mem θ X → Senv_update_d I g layout.witnessIndex θ h →
        (Satisfies_d I ω source formula h ↔
          Js_robust_disagreement_d V ω T K term d₀ d₁ b θ μ)

theoremₛ js_robust_disagreement_input_code_scoped_l
    {ω source X R u C S T₀ D₀ K T term d₀ d₁ b J : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (matrix₀ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₀ sourceModel.1)
    (matrix₁ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₁ sourceModel.1)
    (termMem : M.mem term T)
    (table : Js_robust_disagreement_table_d V ω source X R J b T₀ term d₀ d₁
      sourceModel.1 matrix₀ matrix₁)
    (hullSubset : M.MemberSubset J X) (hbX : M.MemberSubset b X) :
    Js_robust_disagreement_input_code_scoped_d V (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K term d₀ d₁ b
      table.layout := by
  obtain_dep ⟨bodyCode, lenBody, FBody, rootBody, bodyC, hBody, denotes⟩ :=
    js_robust_disagreement_body_code_l V hω sourceModel skolem matrix₀ matrix₁ termMem table
  obtain_dep ⟨lenInput, GInput, rootInput, buildInput, exSem⟩ :=
    sfm_ex_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω hBody.2.1 table.layout.witnessω hBody.2.2
  obtain_dep ⟨inputFormula, hInputPair⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total GInput rootInput
  have hInput : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω inputFormula lenInput GInput rootInput :=
    ⟨hInputPair, buildInput.program, buildInput.root⟩
  have inputC : M.mem inputFormula C :=
    (skolem.codes inputFormula).mpr ⟨lenInput, GInput, rootInput, hInput⟩
  refine ⟨inputFormula, inputC, ?_⟩
  intro f agree hf μ g hμX hg
  have hgX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω X :=
    hg.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (hf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullSubset) table.layout.inputω hμX
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have hgE : M.mem g E := (hE g).mpr hgX
  have boundOrdinal : M.IsOrdinal table.layout.bound :=
    hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) table.layout.bound table.layout.boundω
  have boundInput : M.mem table.layout.bound table.layout.inputIndex :=
    table.layout.inputFresh
  have inputWitness : M.mem table.layout.inputIndex table.layout.witnessIndex :=
    table.layout.witnessFresh
  have inputOrdinal : M.IsOrdinal table.layout.inputIndex :=
    hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) table.layout.inputIndex table.layout.inputω
  have witnessOrdinal := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) table.layout.witnessIndex table.layout.witnessω
  have boundWitness : M.mem table.layout.bound table.layout.witnessIndex :=
    witnessOrdinal.transitive table.layout.inputIndex inputWitness table.layout.bound boundInput
  have inputNotOfBound {i : M.Domain} (hi : M.mem i table.layout.bound) :
      table.layout.inputIndex ≠ i := by
    intro hEq
    have hbi : M.mem table.layout.bound i := hEq ▸ boundInput
    have hiω : M.mem i ω :=
      (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive table.layout.bound table.layout.boundω i hi
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) i
      ((hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) i hiω).transitive table.layout.bound hbi i hi)
  have witnessNotOfBound {i : M.Domain} (hi : M.mem i table.layout.bound) :
      table.layout.witnessIndex ≠ i := by
    intro hEq
    have hiω : M.mem i ω :=
      (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive table.layout.bound table.layout.boundω i hi
    have hiWitness : M.mem i table.layout.witnessIndex :=
      witnessOrdinal.transitive table.layout.bound boundWitness i hi
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) table.layout.witnessIndex
      (hEq ▸ hiWitness)
  have witnessNotInput : table.layout.witnessIndex ≠ table.layout.inputIndex := by
    intro hEq
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) table.layout.inputIndex (hEq ▸ inputWitness)
  have rowG {i z : M.Domain} (hfresh : i ≠ table.layout.inputIndex)
      (row : Rd_entry_d i z f) : Rd_entry_d i z g :=
    (hg.2 i z).mpr (Or.inr ⟨hfresh, row⟩)
  have hbRowF : Rd_entry_d table.layout.bIndex b f :=
    (agree table.layout.bIndex b table.layout.bBound).mp table.layout.bRow
  have rows₀F : ∀ j, Rd_entry_d (table.coords₀ j) (matrix₀.q j) f :=
    fun j => (agree _ _ (table.coords₀Bound j)).mp (table.rows₀ j)
  have rows₁F : ∀ j, Rd_entry_d (table.coords₁ j) (matrix₁.q j) f :=
    fun j => (agree _ _ (table.coords₁Bound j)).mp (table.rows₁ j)
  have hbRowG : Rd_entry_d table.layout.bIndex b g :=
    rowG (Ne.symm (inputNotOfBound table.layout.bBound)) hbRowF
  have rows₀G : ∀ j, Rd_entry_d (table.coords₀ j) (matrix₀.q j) g :=
    fun j => rowG (Ne.symm (inputNotOfBound (table.coords₀Bound j))) (rows₀F j)
  have rows₁G : ∀ j, Rd_entry_d (table.coords₁ j) (matrix₁.q j) g :=
    fun j => rowG (Ne.symm (inputNotOfBound (table.coords₁Bound j))) (rows₁F j)
  have hμRowG : Rd_entry_d table.layout.inputIndex μ g :=
    (hg.2 table.layout.inputIndex μ).mpr (Or.inl ⟨rfl, rfl⟩)
  have hInputDecode : Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source inputFormula g ↔
      Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E GInput lenInput rootInput g :=
    satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sourceModel.1 hInput hE
  refine hInputDecode.trans ((exSem X R E g hgE).trans ?_)
  constructor
  · rintro ⟨θ, k, hθX, hUpdate, hSat⟩
    have rowK {i z : M.Domain} (hfresh : i ≠ table.layout.witnessIndex)
        (row : Rd_entry_d i z g) : Rd_entry_d i z k :=
      (hUpdate.2 i z).mpr (Or.inr ⟨hfresh, row⟩)
    have hkX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) k ω X :=
      hUpdate.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hgX table.layout.witnessω hθX
    have hkE : M.mem k E := (hE k).mpr hkX
    have hμRowK : Rd_entry_d table.layout.inputIndex μ k :=
      rowK witnessNotInput.symm hμRowG
    have hθRowK : Rd_entry_d table.layout.witnessIndex θ k :=
      (hUpdate.2 table.layout.witnessIndex θ).mpr (Or.inl ⟨rfl, rfl⟩)
    have hbRowK : Rd_entry_d table.layout.bIndex b k :=
      rowK (Ne.symm (witnessNotOfBound table.layout.bBound)) hbRowG
    have rows₀K : ∀ j, Rd_entry_d (table.coords₀ j) (matrix₀.q j) k :=
      fun j => rowK (Ne.symm (witnessNotOfBound (table.coords₀Bound j))) (rows₀G j)
    have rows₁K : ∀ j, Rd_entry_d (table.coords₁ j) (matrix₁.q j) k :=
      fun j => rowK (Ne.symm (witnessNotOfBound (table.coords₁Bound j))) (rows₁G j)
    have hSat' : Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source bodyCode k :=
      (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sourceModel.1 hBody hE).mpr hSat
    exact ⟨θ, (denotes μ θ k hμX hθX hkX hμRowK hθRowK hbRowK rows₀K rows₁K).mp hSat'⟩
  · rintro ⟨θ, hdis⟩
    have hθX : M.mem θ X := hbX θ hdis.1
    obtain_dep ⟨k, hUpdate, hk⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hgX table.layout.witnessω hθX
    have hkX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) k ω X :=
      hUpdate.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hgX table.layout.witnessω hθX
    have hkE : M.mem k E := (hE k).mpr hkX
    have hμRowK : Rd_entry_d table.layout.inputIndex μ k :=
      (hUpdate.2 table.layout.inputIndex μ).mpr
        (Or.inr ⟨witnessNotInput.symm, hμRowG⟩)
    have hθRowK : Rd_entry_d table.layout.witnessIndex θ k :=
      (hUpdate.2 table.layout.witnessIndex θ).mpr (Or.inl ⟨rfl, rfl⟩)
    have hbRowK : Rd_entry_d table.layout.bIndex b k :=
      (hUpdate.2 table.layout.bIndex b).mpr
        (Or.inr ⟨(witnessNotOfBound table.layout.bBound).symm, hbRowG⟩)
    have rows₀K : ∀ j, Rd_entry_d (table.coords₀ j) (matrix₀.q j) k :=
      fun j => (hUpdate.2 _ _).mpr
        (Or.inr ⟨(witnessNotOfBound (table.coords₀Bound j)).symm, rows₀G j⟩)
    have rows₁K : ∀ j, Rd_entry_d (table.coords₁ j) (matrix₁.q j) k :=
      fun j => (hUpdate.2 _ _).mpr
        (Or.inr ⟨(witnessNotOfBound (table.coords₁Bound j)).symm, rows₁G j⟩)
    have hSat : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E FBody lenBody rootBody k :=
      (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sourceModel.1 hBody hE).mp
        ((denotes μ θ k hμX hθX hkX hμRowK hθRowK hbRowK rows₀K rows₁K).mpr hdis)
    exact ⟨θ, k, hθX, hUpdate, hSat⟩

theoremₛ js_robust_disagreement_output_code_scoped_l
    {ω source X R u C S T₀ D₀ K T term d₀ d₁ b J μ : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (matrix₀ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₀ sourceModel.1)
    (matrix₁ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₁ sourceModel.1)
    (termMem : M.mem term T)
    (table : Js_robust_disagreement_table_d V ω source X R J b T₀ term d₀ d₁
      sourceModel.1 matrix₀ matrix₁)
    (hullSubset : M.MemberSubset J X) (hμJ : M.mem μ J) :
    Js_robust_disagreement_output_code_scoped_d V (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K term d₀ d₁ b
      table.layout μ := by
  obtain_dep ⟨bodyCode, lenBody, FBody, rootBody, bodyC, hBody, denotes⟩ :=
    js_robust_disagreement_body_code_l V hω sourceModel skolem matrix₀ matrix₁ termMem table
  refine ⟨bodyCode, bodyC, ?_⟩
  intro f g agree hf hg θ h hθX hUpdate
  have hgJ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω J :=
    hg.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hf table.layout.inputω hμJ
  have hhX : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) h ω X :=
    hUpdate.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (hgJ.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullSubset) table.layout.witnessω hθX
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have hhE : M.mem h E := (hE h).mpr hhX
  have boundOrdinal : M.IsOrdinal table.layout.bound :=
    hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) table.layout.bound table.layout.boundω
  have boundInput : M.mem table.layout.bound table.layout.inputIndex :=
    table.layout.inputFresh
  have inputWitness : M.mem table.layout.inputIndex table.layout.witnessIndex :=
    table.layout.witnessFresh
  have inputOrdinal : M.IsOrdinal table.layout.inputIndex :=
    hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) table.layout.inputIndex table.layout.inputω
  have witnessOrdinal := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) table.layout.witnessIndex table.layout.witnessω
  have boundWitness : M.mem table.layout.bound table.layout.witnessIndex :=
    witnessOrdinal.transitive table.layout.inputIndex inputWitness table.layout.bound boundInput
  have inputNotOfBound {i : M.Domain} (hi : M.mem i table.layout.bound) :
      table.layout.inputIndex ≠ i := by
    intro hEq
    have hbi : M.mem table.layout.bound i := hEq ▸ boundInput
    have hiω : M.mem i ω :=
      (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive table.layout.bound table.layout.boundω i hi
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) i
      ((hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) i hiω).transitive table.layout.bound hbi i hi)
  have witnessNotOfBound {i : M.Domain} (hi : M.mem i table.layout.bound) :
      table.layout.witnessIndex ≠ i := by
    intro hEq
    have hiω : M.mem i ω :=
      (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive table.layout.bound table.layout.boundω i hi
    have hiWitness : M.mem i table.layout.witnessIndex :=
      witnessOrdinal.transitive table.layout.bound boundWitness i hi
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) table.layout.witnessIndex (hEq ▸ hiWitness)
  have witnessNotInput : table.layout.witnessIndex ≠ table.layout.inputIndex := by
    intro hEq
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) table.layout.inputIndex (hEq ▸ inputWitness)
  have rowG {i z : M.Domain} (hfresh : i ≠ table.layout.inputIndex)
      (row : Rd_entry_d i z f) : Rd_entry_d i z g :=
    (hg.2 i z).mpr (Or.inr ⟨hfresh, row⟩)
  have rowH {i z : M.Domain} (hfresh : i ≠ table.layout.witnessIndex)
      (row : Rd_entry_d i z g) : Rd_entry_d i z h :=
    (hUpdate.2 i z).mpr (Or.inr ⟨hfresh, row⟩)
  have hbRowF : Rd_entry_d table.layout.bIndex b f :=
    (agree table.layout.bIndex b table.layout.bBound).mp table.layout.bRow
  have rows₀F : ∀ j, Rd_entry_d (table.coords₀ j) (matrix₀.q j) f :=
    fun j => (agree _ _ (table.coords₀Bound j)).mp (table.rows₀ j)
  have rows₁F : ∀ j, Rd_entry_d (table.coords₁ j) (matrix₁.q j) f :=
    fun j => (agree _ _ (table.coords₁Bound j)).mp (table.rows₁ j)
  have hbRowG : Rd_entry_d table.layout.bIndex b g :=
    rowG (Ne.symm (inputNotOfBound table.layout.bBound)) hbRowF
  have rows₀G : ∀ j, Rd_entry_d (table.coords₀ j) (matrix₀.q j) g :=
    fun j => rowG (Ne.symm (inputNotOfBound (table.coords₀Bound j))) (rows₀F j)
  have rows₁G : ∀ j, Rd_entry_d (table.coords₁ j) (matrix₁.q j) g :=
    fun j => rowG (Ne.symm (inputNotOfBound (table.coords₁Bound j))) (rows₁F j)
  have hμRowG : Rd_entry_d table.layout.inputIndex μ g :=
    (hg.2 table.layout.inputIndex μ).mpr (Or.inl ⟨rfl, rfl⟩)
  have hμRowH : Rd_entry_d table.layout.inputIndex μ h := rowH witnessNotInput.symm hμRowG
  have hθRowH : Rd_entry_d table.layout.witnessIndex θ h :=
    (hUpdate.2 table.layout.witnessIndex θ).mpr (Or.inl ⟨rfl, rfl⟩)
  have hbRowH : Rd_entry_d table.layout.bIndex b h :=
    rowH (Ne.symm (witnessNotOfBound table.layout.bBound)) hbRowG
  have rows₀H : ∀ j, Rd_entry_d (table.coords₀ j) (matrix₀.q j) h :=
    fun j => rowH (Ne.symm (witnessNotOfBound (table.coords₀Bound j))) (rows₀G j)
  have rows₁H : ∀ j, Rd_entry_d (table.coords₁ j) (matrix₁.q j) h :=
    fun j => rowH (Ne.symm (witnessNotOfBound (table.coords₁Bound j))) (rows₁G j)
  exact (denotes μ θ h (hullSubset μ hμJ) hθX hhX hμRowH hθRowH hbRowH rows₀H rows₁H)

/-- The actual finite argument graph supplies the environment for the two
Tarski–Vaught applications. It preserves the matrix parameters while first
reflecting the input and then reflecting its witness. -/
theoremₛ js_robust_typical_disagreement_reflect_from_matrices_l
    {ω source X R u C S T₀ D₀ K T term d₀ d₁ b J n P θ₀ μ₀ : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (matrix₀ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₀ sourceModel.1)
    (matrix₁ : Js_gap_functional_term_matrix_d V ω source X R T₀ term d₁ sourceModel.1)
    (termMem : M.mem term T) (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X) (hbX : M.MemberSubset b X)
    (hnω : M.mem n ω) (params₀ : Fn0_d n P d₀)
    (params₀J : ∀ i x, Rd_entry_d i x d₀ → M.mem x J)
    (params₁J : ∀ j, M.mem (matrix₁.q j) J)
    (hbJ : M.mem b J) (hμ₀X : M.mem μ₀ X)
    (hdis₀ : Js_robust_disagreement_d V ω T K term d₀ d₁ b θ₀ μ₀) :
    ∃ θ μ, M.mem θ J ∧ M.mem μ J ∧
      Js_robust_disagreement_d V ω T K term d₀ d₁ b θ μ := by
  obtain_dep ⟨table⟩ := js_robust_disagreement_table_exists_l V hω sourceModel.1
    matrix₀ matrix₁ hnω params₀ params₀J hbJ params₁J
  obtain_dep ⟨f, fill, hf⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V)
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) table.layout.graphFn) hbJ
  have agree : Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) table.layout.bound table.layout.graph f := by
    intro i x hi
    have hiω := (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive table.layout.bound table.layout.boundω i hi
    refine ⟨fun row => (fill.2 i x).mpr ⟨hiω, Or.inl ⟨hi, row⟩⟩, ?_⟩
    intro row
    rcases ((fill.2 i x).mp row).2 with actual | default
    · exact actual.2
    · exact (default.1 hi).elim
  obtain_dep ⟨input, hInput, inputRead⟩ :=
    js_robust_disagreement_input_code_scoped_l V hω sourceModel skolem
      matrix₀ matrix₁ termMem table hullSubset hbX
  obtain_dep ⟨g, hg, _⟩ :=
    senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (hf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullSubset) table.layout.inputω hμ₀X
  have hgSat := (inputRead f agree hf μ₀ g hμ₀X hg).mpr ⟨θ₀, hdis₀⟩
  obtain_dep ⟨μ, h, hμJ, hUpdateμ, hSatμ⟩ := tv input table.layout.inputIndex f
    hInput table.layout.inputω hf ⟨μ₀, g, hμ₀X, hg, hgSat⟩
  obtain_dep ⟨θ₀', hdis₀'⟩ :=
    (inputRead f agree hf μ h (hullSubset μ hμJ) hUpdateμ).mp hSatμ
  obtain_dep ⟨output, hOutput, outputRead⟩ :=
    js_robust_disagreement_output_code_scoped_l V hω sourceModel skolem
      matrix₀ matrix₁ termMem table hullSubset hμJ
  have hh := hUpdateμ.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hf table.layout.inputω hμJ
  have hθ₀'X : M.mem θ₀' X := hbX θ₀' hdis₀'.1
  obtain_dep ⟨k, hk, _⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (hh.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullSubset)
    table.layout.witnessω hθ₀'X
  have hkSat := (outputRead f h agree hf hUpdateμ θ₀' k hθ₀'X hk).mpr hdis₀'
  obtain_dep ⟨θ, l, hθJ, hUpdateθ, hSatθ⟩ := tv output table.layout.witnessIndex h
    hOutput table.layout.witnessω hh ⟨θ₀', k, hθ₀'X, hk, hkSat⟩
  exact ⟨θ, μ, hθJ, hμJ,
    (outputRead f h agree hf hUpdateμ θ l (hullSubset θ hθJ) hUpdateθ).mp hSatθ⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
