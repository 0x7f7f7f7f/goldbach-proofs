import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangLevelNamedQuery


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}}

/-- The source and table rows used to evaluate the fixed level atom at a supported index. -/
structure Jrw_chang_fixed_level_support_m
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (ω ν stageSeqs bounds graphSpaces levels sets enums A reals base : M.Domain) where
  c : M.Domain
  U : M.Domain
  z : M.Domain
  uniform : Jrw_chang_uniform_level_support_m I ω c U z ν stageSeqs bounds graphSpaces
  level_row : Rd_entry_d ν c levels
  set_row : Rd_entry_d ν U sets
  enum_row : Rd_entry_d ν z enums
  set_unique : ∀ U', Rd_entry_d ν U' sets → U' = U
  enum_unique : ∀ z', Rd_entry_d ν z' enums → z' = z
  stage_unique : ∀ stages', Rd_entry_d ν stages' stageSeqs → stages' = uniform.stages
  bound_unique : ∀ bound', Rd_entry_d ν bound' bounds → bound' = uniform.bound
  graph_unique : ∀ graphs', Rd_entry_d ν graphs' graphSpaces → graphs' = uniform.graphs
  theory : Sc_theory_d I ω uniform.X uniform.R
  base_mem : M.mem base uniform.X
  A_mem : M.mem A uniform.X
  reals_mem : M.mem reals uniform.X
  omega_mem : M.mem ω uniform.X
  graphs_mem : M.mem uniform.graphs uniform.X
  U_mem : M.mem U uniform.X
  z_mem : M.mem z uniform.X

private noncomputable def jrw_chang_fixed_level_colour_m {N : Nat}
    (pool sets enums stageSeqs bounds graphSpaces base A code ω reals
      v0 v1 v2 v3 ν R U z stages bound graphs : Term N) : Formula 1 N :=
  .conj (.mem R pool)
    (.conj (rd_entry0_m ν U sets)
      (.conj (rd_entry0_m ν z enums)
        (.conj (rd_entry0_m ν stages stageSeqs)
          (.conj (rd_entry0_m ν bound bounds)
            (.conj (rd_entry0_m ν graphs graphSpaces)
              (Formula.forallMem base
                (.iff (.mem .newest R.weaken)
                  (jrw_chang_uniform_level_query_m A.weaken reals.weaken graphs.weaken
                    code.weaken ω.weaken U.weaken z.weaken stages.weaken bound.weaken
                    v0.weaken v1.weaken v2.weaken v3.weaken .newest))))))))

private noncomputable def jrw_chang_fixed_level_colour_code : Formula 1 17 :=
  let body : Formula 1 22 := jrw_chang_fixed_level_colour_m
    (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)
    (.bound 13) (.bound 14) (.bound 15) (.bound 16) (.bound 17)
    (.bound 18) (.bound 19) (.bound 20) (.bound 21)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  .existsE (.existsE (.existsE (.existsE (.existsE body))))

private noncomputable def jrw_chang_fixed_level_colour_schema : BinarySchema 15 where
  code := closedₛ[by
    simp -implicitDefEqProofs [jrw_chang_fixed_level_colour_code,
      jrw_chang_fixed_level_colour_m, jrw_chang_uniform_level_query_m,
      jrw_chang_uniform_comp_edge_m, jrw_chang_uniform_level_witness_m,
      kpair0_m, rd_entry0_m, Definitional.Formula.FreeClosed]]
    jrw_chang_fixed_level_colour_code

/-- A pool member is a colour when its points in the base satisfy the query read
using the source rows at this index. -/
noncomputable def Jrw_chang_fixed_level_colour_data_d
    (pool sets enums stageSeqs bounds graphSpaces base A code ω reals
      v0 v1 v2 v3 ν R : M.Domain) : Prop :=
  ∃ U z stages bound graphs,
    M.mem R pool ∧
    Rd_entry_d ν U sets ∧ Rd_entry_d ν z enums ∧
    Rd_entry_d ν stages stageSeqs ∧ Rd_entry_d ν bound bounds ∧
    Rd_entry_d ν graphs graphSpaces ∧
    ∀ q, M.mem q base →
      (M.mem q R ↔ Jrw_chang_uniform_level_query_d A reals graphs code ω U z
        stages bound v0 v1 v2 v3 q)

private noncomputable def jrw_chang_fixed_level_colour_env
    (pool sets enums stageSeqs bounds graphSpaces base A code ω reals
      v0 v1 v2 v3 : M.Domain) : Env M 15 :=
  ⟨Fin.cases pool (Fin.cases sets (Fin.cases enums (Fin.cases stageSeqs
    (Fin.cases bounds (Fin.cases graphSpaces (Fin.cases base (Fin.cases A
      (Fin.cases code (Fin.cases ω (Fin.cases reals (Fin.cases v0 (Fin.cases v1
        (Fin.cases v2 (Fin.cases v3 Fin.elim0)))))))))))))), fun _ => pool⟩

private theoremₛ jrw_chang_fixed_level_colour_schema_sat_l
    (Z : M.Models ZF) (ρ : Env M 15) (ν R : M.Domain) :
    jrw_chang_fixed_level_colour_schema.denote ρ ν R ↔
      Jrw_chang_fixed_level_colour_data_d
        (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4)
        (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9)
        (ρ.bound 10) (ρ.bound 11) (ρ.bound 12) (ρ.bound 13) (ρ.bound 14) ν R := by
  apply (BinarySchema.read_open _ _ ρ ν R).trans
  simp only [jrw_chang_fixed_level_colour_code, jrw_chang_fixed_level_colour_m,
    Jrw_chang_fixed_level_colour_data_d, jrw_chang_uniform_level_query_m,
    Jrw_chang_uniform_level_query_d, jrw_chang_uniform_comp_edge_m_sat_l Z,
    jrw_chang_uniform_level_witness_m_sat_l Z, kpair0_sat_l Z.1,
    Formula.satisfies_exists_iff, Formula.satisfies_existsMem_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_extensionalEq_iff_eq Z.1, rd_entry0_sat_l Z.1,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, Term.eval_bound] <;> rfl

section

variable (Z : M.Models ZF)

include Z in
theoremₛ jrw_chang_fixed_level_colour_data_support_read_l
    {ω ν stageSeqs bounds graphSpaces levels sets enums A reals base pool R : M.Domain}
    (hPool : M.IsPowerSetOf pool base)
    (code : Jrw_chang_uniform_level_code_m (kp_pair_l (ZF.modelsKP Z)) ω) (ha : M.mem code.a A)
    (s : Jrw_chang_fixed_level_support_m (kp_pair_l (ZF.modelsKP Z)) ω ν stageSeqs bounds graphSpaces
      levels sets enums A reals base)
    (hReals : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) reals ω ω)
    (hdata : Jrw_chang_fixed_level_colour_data_d pool sets enums stageSeqs bounds
      graphSpaces base A code.a ω reals (code.coord 0) (code.coord 1) (code.coord 2)
      (code.coord 3) ν R) :
    ∀ q, M.mem q R ↔ M.mem q base ∧
      ∃ f, KPair_d M q code.a f ∧ Jrw_chang_named_level_instance_d Z code s.uniform f := by
  obtain_dep ⟨U, z, stages, bound, graphs, hRpool, hU, hz, hs, hb, hg, hread⟩ := hdata
  have hUeq : U = s.U := s.set_unique U hU
  have hzeq : z = s.z := s.enum_unique z hz
  have hseq : stages = s.uniform.stages := s.stage_unique stages hs
  have hbeq : bound = s.uniform.bound := s.bound_unique bound hb
  have hgeq : graphs = s.uniform.graphs := s.graph_unique graphs hg
  subst U
  subst z
  subst stages
  subst bound
  subst graphs
  intro q
  have read (hq : M.mem q base) :=
    (hread q hq).trans (jrw_chang_uniform_level_instance_readback_l Z code s.uniform ha hReals)
  constructor
  · intro hq
    have hqbase : M.mem q base := (hPool R).mp hRpool q hq
    exact ⟨hqbase, (read hqbase).mp hq⟩
  · rintro ⟨hqbase, hquery⟩
    exact (read hqbase).mpr hquery

include Z in
/-- Separate each truth set in its source, then assemble the unique colours
into an internal function on the supported indices. -/
theoremₛ jrw_chang_fixed_level_colour_producer_l
    {ω S levels sets enums stageSeqs bounds graphSpaces A reals base pool : M.Domain}
    (hω : M.IsOmega ω) (hPool : M.IsPowerSetOf pool base)
    (code : Jrw_chang_uniform_level_code_m (kp_pair_l (ZF.modelsKP Z)) ω) (ha : M.mem code.a A)
    (hReals : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) reals ω ω)
    (supports : ∀ ν, M.mem ν S → Jrw_chang_fixed_level_support_m (kp_pair_l (ZF.modelsKP Z)) ω ν stageSeqs
      bounds graphSpaces levels sets enums A reals base) :
    ∃ colours, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) colours S pool ∧ Fn0_d S pool colours ∧
      (∀ ν R, M.PairMember (kp_pair_l (ZF.modelsKP Z)) ν R colours ↔
        M.mem ν S ∧ Jrw_chang_fixed_level_colour_data_d pool sets enums
          stageSeqs bounds graphSpaces base A code.a ω reals
          (code.coord 0) (code.coord 1) (code.coord 2) (code.coord 3) ν R) := by
  let χ := jrw_chang_fixed_level_colour_schema
  let η := jrw_chang_fixed_level_colour_env pool sets enums stageSeqs bounds
    graphSpaces base A code.a ω reals (code.coord 0) (code.coord 1)
      (code.coord 2) (code.coord 3)
  have decode (ν R : M.Domain) : χ.denote η ν R ↔
      Jrw_chang_fixed_level_colour_data_d pool sets enums stageSeqs bounds graphSpaces
        base A code.a ω reals (code.coord 0) (code.coord 1) (code.coord 2) (code.coord 3) ν R :=
    jrw_chang_fixed_level_colour_schema_sat_l Z η ν R
  have bounded ν R (h : χ.denote η ν R) : M.mem R pool := by
    obtain_dep ⟨U, z, stages, bound, graphs, hpool, _⟩ := (decode ν R).mp h
    exact hpool
  have total : ∀ ν, M.mem ν S → ∃ R, χ.denote η ν R := by
    intro ν hν
    let s := supports ν hν
    obtain_dep ⟨truth, _, spec⟩ :=
      jrw_chang_uniform_level_query_separate_l Z hω s.uniform.transitive s.uniform.model
        s.theory code s.uniform ha s.A_mem hReals s.reals_mem s.graphs_mem s.omega_mem
        s.U_mem s.z_mem s.uniform.stages_mem s.uniform.bound_mem s.base_mem
    have hTruthPool : M.mem truth pool :=
      (hPool truth).mpr (fun q hq => ((spec q).mp hq).1)
    refine ⟨truth, (decode ν truth).mpr
      ⟨s.U, s.z, s.uniform.stages, s.uniform.bound, s.uniform.graphs, hTruthPool,
        s.set_row, s.enum_row, s.uniform.stage_row, s.uniform.bound_row, s.uniform.graph_row, ?_⟩⟩
    intro q hq
    exact ((spec q).trans (and_iff_right hq)).trans
      (jrw_chang_uniform_level_instance_readback_l Z code s.uniform ha hReals).symm
  have unique ν (hν : M.mem ν S) R R' (hR : χ.denote η ν R) (hR' : χ.denote η ν R') :
      R = R' := by
    let s := supports ν hν
    have read := jrw_chang_fixed_level_colour_data_support_read_l Z hPool code ha s hReals
      ((decode ν R).mp hR)
    have read' := jrw_chang_fixed_level_colour_data_support_read_l Z hPool code ha s hReals
      ((decode ν R').mp hR')
    exact Z.1.eq_of_same_members R R' (fun q => (read q).trans (read' q).symm)
  obtain_dep ⟨colours, hColours, read⟩ :=
    ZF.exists_setFunctionFromTo_of_denote Z (kp_pair_l (ZF.modelsKP Z)) χ η (source := S) (target := pool)
      total unique (fun ν R _ h => bounded ν R h)
  exact ⟨colours, hColours, fn0_of_function_l (ZF.modelsKP Z) hColours,
    fun ν R => (read ν R).trans (and_congr_right fun _ => decode ν R)⟩

end

section

variable (V : M.Models ZFC)

include V in
/-- The power bound gives a stationary fibre on which the same real has the
same fixed-code truth value at every supported Chang level. -/
theoremₛ jrw_chang_fixed_level_stationary_colour_agreement_l
    {ω Ω τ S levels sets enums stageSeqs bounds graphSpaces A reals base pool
      α two twoSet zero one : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hS : Oc_stationary_d Ω S)
    (hα : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α base) (hατ : M.mem α τ)
    (hPool : M.IsPowerSetOf pool base)
    (hTwo : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) two twoSet)
    (hTwoValues : ∀ value, M.mem value twoSet ↔ value = zero ∨ value = one)
    (hZeroOne : zero ≠ one)
    (smallPowers : ∀ γ, M.mem γ τ → ∃ δ, M.mem δ Ω ∧
      ∀ power, M.IsPowerSetOf power γ → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ power)
    (code : Jrw_chang_uniform_level_code_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω)
    (ha : M.mem code.a A)
    (supports : ∀ ν, M.mem ν S → Jrw_chang_fixed_level_support_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν stageSeqs
      bounds graphSpaces levels sets enums A reals base)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base A reals)
    (hReals : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) reals ω ω) :
    ∃ colours colorCard S₄ R,
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colours S pool ∧ Fn0_d S pool colours ∧
      (∀ ν R, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours ↔
        M.mem ν S ∧ Jrw_chang_fixed_level_colour_data_d pool sets enums
          stageSeqs bounds graphSpaces base A code.a ω reals
          (code.coord 0) (code.coord 1) (code.coord 2) (code.coord 3) ν R) ∧
      M.mem colorCard Ω ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colorCard pool ∧
      M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colorCard two α ∧
      Oc_stationary_d Ω S₄ ∧ (∃ sub : M.MemberSubset S₄ S,
        M.mem R pool ∧
        (∀ ν, M.mem ν S₄ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours) ∧
        (∀ ν (hν : M.mem ν S), M.mem (supports ν hν).uniform.extender
          (supports ν hν).uniform.X) ∧
        ∀ ν ξ (hν : M.mem ν S₄) (hξ : M.mem ξ S₄) f, Fn0_d ω ω f →
          (Jrw_chang_named_level_instance_d (ZFC.models_zf_l V) code (supports ν (sub ν hν)).uniform f ↔
            Jrw_chang_named_level_instance_d (ZFC.models_zf_l V) code (supports ξ (sub ξ hξ)).uniform f)) := by
  obtain_dep ⟨colours, hColours, hColoursFn, hColourRead⟩ :=
    jrw_chang_fixed_level_colour_producer_l (ZFC.models_zf_l V) hω hPool code ha hReals supports
  obtain_dep ⟨colorCard, hColorSmall, hColorCard, hColorPower⟩ :=
    js_robust_typical_pool_power_bound_l V hατ hα hPool hTwo hTwoValues hZeroOne smallPowers
  obtain_dep ⟨R, S₄, hR, hS₄, sub, hConstant⟩ :=
    js_robust_stationary_same_colour_l V hω ωΩ hΩ hS hColorCard hColorSmall hColours
  refine ⟨colours, colorCard, S₄, R, hColours, hColoursFn, hColourRead,
    hColorSmall, hColorCard, hColorPower, hS₄, sub, hR, hConstant,
    (fun ν hν => (supports ν hν).uniform.extender_mem), ?_⟩
  intro ν ξ hν hξ f hf
  obtain_dep ⟨q, hq⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total code.a f
  have hqbase : M.mem q base := (hBase q).mpr
    ⟨code.a, ha, f, (hReals f).mpr (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hf), hq⟩
  have read (i : M.Domain) (hi : M.mem i S₄) :
      M.mem q R ↔ Jrw_chang_named_level_instance_d (ZFC.models_zf_l V) code
        (supports i (sub i hi)).uniform f := by
    have hdata := ((hColourRead i R).mp (hConstant i hi)).2
    have hread := jrw_chang_fixed_level_colour_data_support_read_l (ZFC.models_zf_l V) hPool code ha
      (supports i (sub i hi)) hReals hdata q
    constructor
    · intro hmem
      obtain_dep ⟨_, f', hq', hinst⟩ := hread.mp hmem
      have eq : f' = f := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective hq' hq).2
      exact eq ▸ hinst
    · intro hinst
      exact hread.mpr ⟨hqbase, f, hq, hinst⟩
  exact (read ν hν).symm.trans (read ξ hξ)

end

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
