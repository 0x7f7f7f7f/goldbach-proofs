import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangExpansionQuerySyntax
import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangNamedQueryColour
import YesMetaZFC.Model.SetTheory.Internal.FunctionCode


/-!
Lemma 4.31, uniform level-atom fragment.

The stage sequence and the restricted extender predicate are kept as separate
data.  The level atom is compiled to an actual internal formula code.  Its
valuation is an internal sequence, and a real-coded enumeration represents
that valuation by composition.  The resulting Δ⁰ formula is separated in the
source, so the named-query truth set is an internal set, not a host-language
denotation.  The output is the truth set for the level-atom code with the stage sequence
and bound fixed by the support data.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}}

section Codes

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- The compiled level formula and its coordinates, ordered as element, stage
sequence, bound, and index. -/
structure Jrw_chang_uniform_level_code_m (ω : M.Domain) where
  a : M.Domain
  n : M.Domain
  F : M.Domain
  r : M.Domain
  coord : Fin 4 → M.Domain
  formula : Sformula_d I ω a n F r
  coord_injective : Function.Injective coord
  coord_mem : ∀ i, M.mem (coord i) ω
  correct :
    ∀ {c X R E g : M.Domain} (values : Env M 4),
      M.TransitiveSet X → Smem_d I c X R → M.IsFunctionSpace I E ω X →
      M.mem g E → (∀ i, M.PairMember I (coord i) (values.bound i) g) →
      (Satisfies_d I ω c a g ↔
        Jrw_chang_level_query_d (values.bound 1) (values.bound 2)
          (values.bound 3) (values.bound 0))

/-- The level-stage sequence, the codomain bound, and the separate extender
predicate of the supported Chang structure. -/
structure Jrw_chang_uniform_level_support_m
    (ω c U z ν : M.Domain) (stageSeqs bounds graphSpaces : M.Domain) where
  stages : M.Domain
  bound : M.Domain
  extender : M.Domain
  graphs : M.Domain
  X : M.Domain
  R : M.Domain
  stage_row : Rd_entry_d ν stages stageSeqs
  bound_row : Rd_entry_d ν bound bounds
  graph_row : Rd_entry_d ν graphs graphSpaces
  model : Smem_d I c X R
  transitive : M.TransitiveSet X
  enum : Fn0_d ω U z
  subsetUX : M.MemberSubset U X
  stages_mem : M.mem stages X
  bound_mem : M.mem bound X
  extender_mem : M.mem extender X
  graph_spec : ∀ x, M.mem x graphs ↔ Fn0_d ω U x

theoremₛ jrw_chang_uniform_level_code_formation_l
    (hZF : M.Models ZF) {ω : M.Domain} (hω : M.IsOmega ω) :
    Nonempty (Jrw_chang_uniform_level_code_m I ω) := by
  let φ := jrw_chang_level_atom_schema.code.erase
  have closed : φ.FreeClosed := jrw_chang_level_atom_schema.code.closed
  obtain_dep ⟨a, n, F, r, v, hF, hv, hc⟩ := source_compile_l I hZF hω φ closed
  have hinj : Function.Injective v :=
    fun i j h => Fin.ext (num_injective_l (ZF.modelsKP hZF) (hv i) (h.symm ▸ hv j))
  refine ⟨⟨a, n, F, r, v, hF, hinj, (fun i => num_mem_l hZF.1 hω (hv i)), ?_⟩⟩
  intro c X R E g values hX hm hE hg hp
  let ρ : Env M 3 := ⟨fun i => values.bound i.succ, values.free⟩
  have abs := Scompile_d.delta_l I hc closed jrw_chang_level_atom_schema_delta0_l
    values hX hm hE hg hp
  have query : Formula.satisfies values φ ↔
      Jrw_chang_level_query_d (values.bound 1) (values.bound 2)
        (values.bound 3) (values.bound 0) :=
    (Formula.closed_env_l φ closed (by funext i; exact Fin.cases rfl (fun _ => rfl) i)).trans
      ((UnarySchema.denote_iff jrw_chang_level_atom_schema ρ (values.bound 0)).symm.trans
        (jrw_chang_level_atom_schema_sat_l hZF ρ (values.bound 0)))
  exact (satisfies_decode_l I hZF.1 hm.1 hF hE).trans (abs.trans query)

end Codes

section Formulas

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- The Δ⁰ composition edge read by the uniform query formula. -/
noncomputable def jrw_chang_uniform_comp_edge_m {N : Nat}
    (ω U f z x : Term N) : Formula 1 N :=
  .forallMem ω (.existsMem ω.weaken (.existsMem U.weaken.weaken
    (.conj (rd_entry0_m (.bound 2) (.bound 1) f.weaken.weaken.weaken)
      (.conj (rd_entry0_m (.bound 1) .newest z.weaken.weaken.weaken)
        (rd_entry0_m (.bound 2) .newest x.weaken.weaken.weaken)))))

theoremₛ jrw_chang_uniform_comp_edge_m_delta0_l {N : Nat}
    (ω U f z x : Term N) :
    (jrw_chang_uniform_comp_edge_m ω U f z x).IsDelta0 := by
  exact .forallMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

theoremₛ jrw_chang_uniform_comp_edge_m_sat_l
    (Z : M.Models ZF) {N : Nat} (ω U f z x : Term N) (ρ : Env M N) :
    Formula.satisfies ρ (jrw_chang_uniform_comp_edge_m ω U f z x) ↔
      ∀ i, M.mem i (ω.eval ρ) → ∃ w, M.mem w (ω.eval ρ) ∧
        ∃ u, M.mem u (U.eval ρ) ∧
          Rd_entry_d i w (f.eval ρ) ∧ Rd_entry_d w u (z.eval ρ) ∧
            Rd_entry_d i u (x.eval ρ) := by
  simp only [jrw_chang_uniform_comp_edge_m, Formula.satisfies_forallMem_iff,
    Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    rd_entry0_sat_l Z.1, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, Term.eval_bound] <;> rfl

/-- The bounded level witness.  The stage sequence and bound are fixed data
of the supported Chang structure; the element and index are read from the
real-coded valuation. -/
noncomputable def jrw_chang_uniform_level_witness_m {N : Nat}
    (U stages bound v0 v1 v2 v3 x : Term N) : Formula 1 N :=
  .existsMem U (.existsMem U.weaken (.existsMem bound.weaken.weaken
    (.conj (rd_entry0_m v0.weaken.weaken.weaken (.bound 2) x.weaken.weaken.weaken)
      (.conj (rd_entry0_m v1.weaken.weaken.weaken
          stages.weaken.weaken.weaken x.weaken.weaken.weaken)
        (.conj (rd_entry0_m v2.weaken.weaken.weaken
            bound.weaken.weaken.weaken x.weaken.weaken.weaken)
          (.conj (rd_entry0_m v3.weaken.weaken.weaken (.bound 1)
              x.weaken.weaken.weaken)
            (.conj (rd_entry0_m (.bound 1) .newest stages.weaken.weaken.weaken)
              (.mem (.bound 2) .newest))))))))

theoremₛ jrw_chang_uniform_level_witness_m_delta0_l {N : Nat}
    (U stages bound v0 v1 v2 v3 x : Term N) :
    (jrw_chang_uniform_level_witness_m U stages bound v0 v1 v2 v3 x).IsDelta0 := by
  exact .existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..)
          (.conj (rd_entry0_delta_l ..)
            (.conj (rd_entry0_delta_l ..) (.mem _ _))))))))

theoremₛ jrw_chang_uniform_level_witness_m_sat_l
    (Z : M.Models ZF) {N : Nat}
    (U stages bound v0 v1 v2 v3 x : Term N) (ρ : Env M N) :
    Formula.satisfies ρ (jrw_chang_uniform_level_witness_m U stages bound v0 v1 v2 v3 x) ↔
      ∃ e, M.mem e (U.eval ρ) ∧ ∃ index, M.mem index (U.eval ρ) ∧
        ∃ L, M.mem L (bound.eval ρ) ∧
          Rd_entry_d (v0.eval ρ) e (x.eval ρ) ∧
          Rd_entry_d (v1.eval ρ) (stages.eval ρ) (x.eval ρ) ∧
          Rd_entry_d (v2.eval ρ) (bound.eval ρ) (x.eval ρ) ∧
          Rd_entry_d (v3.eval ρ) index (x.eval ρ) ∧
          Rd_entry_d index L (stages.eval ρ) ∧ M.mem e L := by
  simp only [jrw_chang_uniform_level_witness_m, Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    rd_entry0_sat_l Z.1, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, Term.eval_bound] <;> rfl

/-- The uniform named-query formula.  All quantifiers are bounded: codes by
`A`, reals by `reals`, valuations by the actual function space `graphs`, and
level witnesses by `U` and `bound`. -/
noncomputable def jrw_chang_uniform_level_query_m {N : Nat}
    (A reals graphs code ω U z stages bound v0 v1 v2 v3 q : Term N) : Formula 1 N :=
  .existsMem A (.existsMem reals.weaken (.existsMem graphs.weaken.weaken
    (.conj (kpair0_m q.weaken.weaken.weaken (.bound 2) (.bound 1))
      (.conj (Formula.extensionalEq (.bound 2) code.weaken.weaken.weaken)
        (.conj (jrw_chang_uniform_comp_edge_m ω.weaken.weaken.weaken
            U.weaken.weaken.weaken (.bound 1) z.weaken.weaken.weaken .newest)
          (jrw_chang_uniform_level_witness_m U.weaken.weaken.weaken
            stages.weaken.weaken.weaken bound.weaken.weaken.weaken
            v0.weaken.weaken.weaken v1.weaken.weaken.weaken
            v2.weaken.weaken.weaken v3.weaken.weaken.weaken .newest))))))

theoremₛ jrw_chang_uniform_level_query_m_delta0_l {N : Nat}
    (A reals graphs code ω U z stages bound v0 v1 v2 v3 q : Term N) :
    (jrw_chang_uniform_level_query_m A reals graphs code ω U z stages bound
      v0 v1 v2 v3 q).IsDelta0 := by
  exact .existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..)
      (.conj (.atom _ _ _)
        (.conj (jrw_chang_uniform_comp_edge_m_delta0_l ..)
          (jrw_chang_uniform_level_witness_m_delta0_l ..))))))

/-- Host shape of the Δ⁰ formula.  It is used only to state the schema
denotation; the theorems below replace it by actual internal named queries. -/
noncomputable def Jrw_chang_uniform_level_query_d
    (A reals graphs code ω U z stages bound v0 v1 v2 v3 q : M.Domain) : Prop :=
  ∃ a, M.mem a A ∧ ∃ f, M.mem f reals ∧ ∃ x, M.mem x graphs ∧
    KPair_d M q a f ∧ a = code ∧
    (∀ i, M.mem i ω → ∃ w, M.mem w ω ∧ ∃ u, M.mem u U ∧
      Rd_entry_d i w f ∧ Rd_entry_d w u z ∧ Rd_entry_d i u x) ∧
    ∃ e, M.mem e U ∧ ∃ index, M.mem index U ∧ ∃ L, M.mem L bound ∧
      Rd_entry_d v0 e x ∧ Rd_entry_d v1 stages x ∧ Rd_entry_d v2 bound x ∧
      Rd_entry_d v3 index x ∧ Rd_entry_d index L stages ∧ M.mem e L

noncomputable def jrw_chang_uniform_level_query_schema : UnarySchema 13 :=
  { code := closedₛ[by
      simp -implicitDefEqProofs [jrw_chang_uniform_level_query_m,
        jrw_chang_uniform_comp_edge_m, jrw_chang_uniform_level_witness_m,
        kpair0_m, rd_entry0_m, Definitional.Formula.FreeClosed]]
      (jrw_chang_uniform_level_query_m
      (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)
      (.bound 13) .newest) }

theoremₛ jrw_chang_uniform_level_query_schema_delta0_l :
    Formula.IsDelta0 jrw_chang_uniform_level_query_schema.code.erase := by
  simp only [jrw_chang_uniform_level_query_schema, schema_read, jrw_chang_uniform_level_query_m]
  exact .existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..)
      (.conj (.atom _ _ _)
        (.conj (jrw_chang_uniform_comp_edge_m_delta0_l ..)
          (jrw_chang_uniform_level_witness_m_delta0_l ..))))))

theoremₛ jrw_chang_uniform_level_query_schema_sat_l
    (Z : M.Models ZF) (ρ : Env M 13) (q : M.Domain) :
    jrw_chang_uniform_level_query_schema.denote ρ q ↔
      Jrw_chang_uniform_level_query_d
        (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4)
        (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9)
        (ρ.bound 10) (ρ.bound 11) (ρ.bound 12) q := by
  simp only [jrw_chang_uniform_level_query_schema, schema_eval,
    jrw_chang_uniform_level_query_m, Jrw_chang_uniform_level_query_d,
    jrw_chang_uniform_comp_edge_m, jrw_chang_uniform_level_witness_m,
    Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_extensionalEq_iff_eq Z.1, kpair0_sat_l Z.1,
    rd_entry0_sat_l Z.1, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, Term.eval_bound] <;> rfl

end Formulas

section NamedLevel

variable (Z : M.Models ZF)

/-- An internal real names an assignment whose level parameters are pinned to
the stage sequence and bound of the supported Chang level. -/
noncomputable def Jrw_chang_named_level_instance_d
    {ω c U z ν stageSeqs bounds graphSpaces : M.Domain}
    (code : Jrw_chang_uniform_level_code_m (kp_pair_l (ZF.modelsKP Z)) ω)
    (level : Jrw_chang_uniform_level_support_m (kp_pair_l (ZF.modelsKP Z)) ω c U z ν stageSeqs bounds graphSpaces)
    (f : M.Domain) : Prop :=
  ∃ g element index, Fn0_d ω ω f ∧ Fn0_d ω U g ∧ Cp0_d ω ω U f z g ∧
    Rd_entry_d (code.coord 0) element g ∧ Rd_entry_d (code.coord 1) level.stages g ∧
    Rd_entry_d (code.coord 2) level.bound g ∧ Rd_entry_d (code.coord 3) index g ∧
    Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c code.a g

theoremₛ jrw_chang_uniform_level_instance_readback_l
    {ω c U z ν stageSeqs bounds graphSpaces A reals q : M.Domain}
    (code : Jrw_chang_uniform_level_code_m (kp_pair_l (ZF.modelsKP Z)) ω)
    (level : Jrw_chang_uniform_level_support_m (kp_pair_l (ZF.modelsKP Z)) ω c U z ν stageSeqs bounds graphSpaces)
    (hA : M.mem code.a A)
    (hreals : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) reals ω ω) :
    Jrw_chang_uniform_level_query_d A reals level.graphs code.a ω U z
      level.stages level.bound (code.coord 0) (code.coord 1) (code.coord 2) (code.coord 3) q ↔
    ∃ f, KPair_d M q code.a f ∧ Jrw_chang_named_level_instance_d Z code level f := by
  have eval {g element index : M.Domain} (hg : Fn0_d ω U g)
      (he : Rd_entry_d (code.coord 0) element g)
      (hs : Rd_entry_d (code.coord 1) level.stages g)
      (hb : Rd_entry_d (code.coord 2) level.bound g)
      (hi : Rd_entry_d (code.coord 3) index g) :
      Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c code.a g ↔ Jrw_chang_level_query_d level.stages level.bound index element := by
    obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace Z (kp_pair_l (ZF.modelsKP Z)) ω level.X
    have hgX := (fn0_function_l (ZF.modelsKP Z) hg).mono_target_l (kp_pair_l (ZF.modelsKP Z)) level.subsetUX
    let values : Env M 4 :=
      ⟨Fin.cases element (Fin.cases level.stages (Fin.cases level.bound (fun _ => index))),
        fun _ => element⟩
    have hp : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (code.coord i) (values.bound i) g := by
      intro i
      refine Fin.cases he (fun i => ?_) i
      refine Fin.cases hs (fun i => ?_) i
      refine Fin.cases hb (fun i => ?_) i
      exact Fin.cases hi (fun i => i.elim0) i
    exact code.correct values level.transitive level.model hE ((hE g).mpr hgX) hp
  constructor
  · rintro ⟨a, ha, f, hf, g, hg, pair, rfl, comp, element, _, index, _, L, hL,
      he, hs, hb, hi, hrow, hmem⟩
    have hf' := fn0_of_function_l (ZF.modelsKP Z) ((hreals f).mp hf)
    have hg' := (level.graph_spec g).mp hg
    exact ⟨f, pair, g, element, index, hf', hg', ⟨hg', comp⟩, he, hs, hb, hi,
      (eval hg' he hs hb hi).mpr ⟨L, hL, hrow, hmem⟩⟩
  · rintro ⟨f, pair, g, element, index, hf, hg, comp, he, hs, hb, hi, truth⟩
    obtain_dep ⟨L, hL, hrow, hmem⟩ := (eval hg he hs hb hi).mp truth
    exact ⟨code.a, hA, f, (hreals f).mpr (fn0_function_l (ZF.modelsKP Z) hf),
      g, (level.graph_spec g).mpr hg, pair, rfl, comp.2,
      element, (hg.bound_l he).2, index, (hg.bound_l hi).2, L, hL, he, hs, hb, hi, hrow, hmem⟩

/-- Form the fixed level-atom truth set inside the source by Δ₀ separation. -/
theoremₛ jrw_chang_uniform_level_query_separate_l
    {ω c U z ν stageSeqs bounds graphSpaces A reals base W source Src : M.Domain}
    (hω : M.IsOmega ω) (hW : M.TransitiveSet W)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) source W Src) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω W Src)
    (code : Jrw_chang_uniform_level_code_m (kp_pair_l (ZF.modelsKP Z)) ω)
    (level : Jrw_chang_uniform_level_support_m (kp_pair_l (ZF.modelsKP Z)) ω c U z ν stageSeqs bounds graphSpaces)
    (ha : M.mem code.a A) (hA : M.mem A W)
    (hreals : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) reals ω ω) (hReals : M.mem reals W)
    (hGraphs : M.mem level.graphs W) (hωW : M.mem ω W)
    (hU : M.mem U W) (hz : M.mem z W)
    (hStages : M.mem level.stages W) (hBound : M.mem level.bound W)
    (hBase : M.mem base W) :
    ∃ truth, M.mem truth W ∧ ∀ q, M.mem q truth ↔ M.mem q base ∧
      ∃ f, KPair_d M q code.a f ∧ Jrw_chang_named_level_instance_d Z code level f := by
  let ρ : Env M 13 :=
    ⟨(Fin.cases A
      (Fin.cases reals
      (Fin.cases level.graphs
      (Fin.cases code.a
      (Fin.cases ω
      (Fin.cases U
      (Fin.cases z
      (Fin.cases level.stages
      (Fin.cases level.bound
      (Fin.cases (code.coord 0)
      (Fin.cases (code.coord 1)
      (Fin.cases (code.coord 2)
      (Fin.cases (code.coord 3)
      Fin.elim0))))))))))))), fun _ => base⟩
  have hρ : ∀ i, M.mem (ρ.bound i) W := by
    intro i
    have coordMem j := hW ω hωW (code.coord j) (code.coord_mem j)
    refine Fin.cases hA (fun i => ?_) i
    refine Fin.cases hReals (fun i => ?_) i
    refine Fin.cases hGraphs (fun i => ?_) i
    refine Fin.cases (hW A hA code.a ha) (fun i => ?_) i
    refine Fin.cases hωW (fun i => ?_) i
    refine Fin.cases hU (fun i => ?_) i
    refine Fin.cases hz (fun i => ?_) i
    refine Fin.cases hStages (fun i => ?_) i
    refine Fin.cases hBound (fun i => ?_) i
    refine Fin.cases (coordMem 0) (fun i => ?_) i
    refine Fin.cases (coordMem 1) (fun i => ?_) i
    refine Fin.cases (coordMem 2) (fun i => ?_) i
    exact Fin.cases (coordMem 3) (fun i => i.elim0) i
  obtain_dep ⟨truth, hTruth, read⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω hW hm theory
    jrw_chang_uniform_level_query_schema jrw_chang_uniform_level_query_schema_delta0_l ρ hρ hBase
  refine ⟨truth, hTruth, fun q => (read q).trans (and_congr_right fun _ => ?_)⟩
  exact (jrw_chang_uniform_level_query_schema_sat_l Z ρ q).trans
    (jrw_chang_uniform_level_instance_readback_l Z code level ha hreals)

end NamedLevel

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
