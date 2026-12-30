import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalActualDescriptionRanks


/-!
# Lemma 4.31: paired low/high output rows

The producer separates the aligned low/high output incidence in the indexed
source.  Its domain is exactly the set of stages having such an aligned pair;
no totality over terms or stages is asserted.  The final theorem composes the
produced table with the existing actual-description selector.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- A low/high output pair aligned at one stage by a common term and a common
assignment.  The membership bounds make the relation suitable for bounded
separation over the existing output, term, and assignment spaces. -/
def Js_robust_typical_paired_output_row_d
    (S pairPool lowPool highPool termSpace assignmentSpace
      lowOutputs highOutputs lowTerms highTerms lowAssignments highAssignments
      stage pair : M.Domain) : Prop :=
  ∃ low, M.mem low lowPool ∧
  ∃ high, M.mem high highPool ∧
  ∃ term, M.mem term termSpace ∧
  ∃ assignment, M.mem assignment assignmentSpace ∧
    M.mem stage S ∧ M.mem pair pairPool ∧
    Rd_entry_d stage low lowOutputs ∧
    Rd_entry_d stage high highOutputs ∧
    Rd_entry_d stage term lowTerms ∧
    Rd_entry_d stage term highTerms ∧
    Rd_entry_d stage assignment lowAssignments ∧
    Rd_entry_d stage assignment highAssignments ∧
    KPair_d M pair low high

private noncomputable def js_robust_typical_paired_output_row_m {N : Nat}
    (S pairPool lowPool highPool termSpace assignmentSpace
      lowOutputs highOutputs lowTerms highTerms lowAssignments highAssignments
      stage pair : Term N) : Formula 1 N :=
  .existsMem lowPool (.existsMem highPool.weaken
    (.existsMem termSpace.weaken.weaken
      (.existsMem assignmentSpace.weaken.weaken.weaken
        (.conj
          (.mem stage.weaken.weaken.weaken.weaken
            S.weaken.weaken.weaken.weaken)
          (.conj
            (.mem pair.weaken.weaken.weaken.weaken
              pairPool.weaken.weaken.weaken.weaken)
            (.conj
              (rd_entry0_m stage.weaken.weaken.weaken.weaken (.bound 3)
                lowOutputs.weaken.weaken.weaken.weaken)
              (.conj
                (rd_entry0_m stage.weaken.weaken.weaken.weaken (.bound 2)
                  highOutputs.weaken.weaken.weaken.weaken)
                (.conj
                  (rd_entry0_m stage.weaken.weaken.weaken.weaken (.bound 1)
                    lowTerms.weaken.weaken.weaken.weaken)
                  (.conj
                    (rd_entry0_m stage.weaken.weaken.weaken.weaken (.bound 1)
                      highTerms.weaken.weaken.weaken.weaken)
                    (.conj
                      (rd_entry0_m stage.weaken.weaken.weaken.weaken .newest
                        lowAssignments.weaken.weaken.weaken.weaken)
                      (.conj
                        (rd_entry0_m stage.weaken.weaken.weaken.weaken .newest
                          highAssignments.weaken.weaken.weaken.weaken)
                        (kpair0_m pair.weaken.weaken.weaken.weaken (.bound 3) (.bound 2)))))))))))))

private theorem js_robust_typical_paired_output_row_m_delta0_l {N : Nat}
    (S pairPool lowPool highPool termSpace assignmentSpace
      lowOutputs highOutputs lowTerms highTerms lowAssignments highAssignments
      stage pair : Term N) :
    (js_robust_typical_paired_output_row_m S pairPool lowPool highPool termSpace
      assignmentSpace lowOutputs highOutputs lowTerms highTerms lowAssignments
      highAssignments stage pair).IsDelta0 := by
  unfold js_robust_typical_paired_output_row_m
  exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (.mem _ _)
      (.conj (.mem _ _)
        (.conj (rd_entry0_delta_l ..)
          (.conj (rd_entry0_delta_l ..)
            (.conj (rd_entry0_delta_l ..)
              (.conj (rd_entry0_delta_l ..)
                (.conj (rd_entry0_delta_l ..)
                  (.conj (rd_entry0_delta_l ..)
                    (kpair0_delta_l ..))))))))))))

/-- Existence of an aligned output pair at a stage. -/
def Js_robust_typical_paired_output_eligible_d
    (S pairPool lowPool highPool termSpace assignmentSpace
      lowOutputs highOutputs lowTerms highTerms lowAssignments highAssignments
      stage : M.Domain) : Prop :=
  ∃ pair, M.mem pair pairPool ∧
    Js_robust_typical_paired_output_row_d S pairPool lowPool highPool termSpace
      assignmentSpace lowOutputs highOutputs lowTerms highTerms lowAssignments
      highAssignments stage pair

private noncomputable def js_robust_typical_paired_output_eligible_m {N : Nat}
    (S pairPool lowPool highPool termSpace assignmentSpace
      lowOutputs highOutputs lowTerms highTerms lowAssignments highAssignments
      stage : Term N) : Formula 1 N :=
  .existsMem pairPool
    (js_robust_typical_paired_output_row_m S.weaken pairPool.weaken lowPool.weaken
      highPool.weaken termSpace.weaken assignmentSpace.weaken lowOutputs.weaken
      highOutputs.weaken lowTerms.weaken highTerms.weaken lowAssignments.weaken
      highAssignments.weaken stage.weaken .newest)

private theorem js_robust_typical_paired_output_eligible_m_delta0_l {N : Nat}
    (S pairPool lowPool highPool termSpace assignmentSpace
      lowOutputs highOutputs lowTerms highTerms lowAssignments highAssignments
      stage : Term N) :
    (js_robust_typical_paired_output_eligible_m S pairPool lowPool highPool termSpace
      assignmentSpace lowOutputs highOutputs lowTerms highTerms lowAssignments
      highAssignments stage).IsDelta0 := by
  unfold js_robust_typical_paired_output_eligible_m
  exact .existsMem _
    (js_robust_typical_paired_output_row_m_delta0_l S.weaken pairPool.weaken
      lowPool.weaken highPool.weaken termSpace.weaken assignmentSpace.weaken
      lowOutputs.weaken highOutputs.weaken lowTerms.weaken highTerms.weaken
      lowAssignments.weaken highAssignments.weaken stage.weaken .newest)

private noncomputable def js_robust_typical_paired_output_env
    (S pairPool lowPool highPool termSpace assignmentSpace
      lowOutputs highOutputs lowTerms highTerms lowAssignments highAssignments
      : M.Domain) : Env M 12 :=
  ⟨fun index => Fin.cases S (fun index => Fin.cases pairPool (fun index =>
    Fin.cases lowPool (fun index => Fin.cases highPool (fun index =>
    Fin.cases termSpace (fun index => Fin.cases assignmentSpace (fun index =>
    Fin.cases lowOutputs (fun index => Fin.cases highOutputs (fun index =>
    Fin.cases lowTerms (fun index => Fin.cases highTerms (fun index =>
    Fin.cases lowAssignments (fun _ => highAssignments) index) index) index) index)
      index) index) index) index) index) index) index, fun _ => S⟩

private theorem js_robust_typical_paired_output_env_mem
    {X S pairPool lowPool highPool termSpace assignmentSpace
      lowOutputs highOutputs lowTerms highTerms lowAssignments highAssignments : M.Domain}
    (hS : M.mem S X) (hPairPool : M.mem pairPool X)
    (hLowPool : M.mem lowPool X) (hHighPool : M.mem highPool X)
    (hTermSpace : M.mem termSpace X) (hAssignmentSpace : M.mem assignmentSpace X)
    (hLowOutputs : M.mem lowOutputs X) (hHighOutputs : M.mem highOutputs X)
    (hLowTerms : M.mem lowTerms X) (hHighTerms : M.mem highTerms X)
    (hLowAssignments : M.mem lowAssignments X)
    (hHighAssignments : M.mem highAssignments X) :
    ∀ index, M.mem ((js_robust_typical_paired_output_env S pairPool lowPool highPool
      termSpace assignmentSpace lowOutputs highOutputs lowTerms highTerms
      lowAssignments highAssignments).bound index) X := by
  intro index
  exact Fin.cases hS (fun index => Fin.cases hPairPool (fun index =>
    Fin.cases hLowPool (fun index => Fin.cases hHighPool (fun index =>
    Fin.cases hTermSpace (fun index => Fin.cases hAssignmentSpace (fun index =>
    Fin.cases hLowOutputs (fun index => Fin.cases hHighOutputs (fun index =>
    Fin.cases hLowTerms (fun index => Fin.cases hHighTerms (fun index =>
    Fin.cases hLowAssignments (fun _ => hHighAssignments) index) index) index) index)
      index) index) index) index) index) index) index

private noncomputable def js_robust_typical_paired_output_row_schema : BinarySchema 12 where
  code := closedₛ[by
    simp -implicitDefEqProofs [js_robust_typical_paired_output_row_m, kpair0_m,
      rd_entry0_m, Definitional.Formula.FreeClosed]]
    (js_robust_typical_paired_output_row_m
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13)
      (.bound 1) .newest)

private theorem js_robust_typical_paired_output_row_schema_delta0_l :
    Formula.IsDelta0 js_robust_typical_paired_output_row_schema.code.erase := by
  unfold js_robust_typical_paired_output_row_schema
  exact deltaₛ js_robust_typical_paired_output_row_m_delta0_l ..

private theoremₛ js_robust_typical_paired_output_row_schema_sat_l
    (hZF : M.Models ZF) (ρ : Env M 12) (stage pair : M.Domain) :
    js_robust_typical_paired_output_row_schema.denote ρ stage pair ↔
      Js_robust_typical_paired_output_row_d
        (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5)
        (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9) (ρ.bound 10) (ρ.bound 11)
        stage pair := by
  apply (BinarySchema.read_open _ _ ρ stage pair).trans
  simp only [js_robust_typical_paired_output_row_m,
    Js_robust_typical_paired_output_row_d, Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l hZF.1,
    kpair0_sat_l hZF.1, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, Term.eval_bound] <;> rfl

private noncomputable def js_robust_typical_paired_output_eligible_schema : UnarySchema 12 where
  code := closedₛ[by
    simp -implicitDefEqProofs [js_robust_typical_paired_output_eligible_m,
      js_robust_typical_paired_output_row_m, kpair0_m, rd_entry0_m,
      Definitional.Formula.FreeClosed]]
    (js_robust_typical_paired_output_eligible_m
      (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)
      .newest)

private theorem js_robust_typical_paired_output_eligible_schema_delta0_l :
    Formula.IsDelta0 js_robust_typical_paired_output_eligible_schema.code.erase := by
  unfold js_robust_typical_paired_output_eligible_schema
  exact deltaₛ js_robust_typical_paired_output_eligible_m_delta0_l ..

private theoremₛ js_robust_typical_paired_output_eligible_schema_sat_l
    (hZF : M.Models ZF) (ρ : Env M 12) (stage : M.Domain) :
    js_robust_typical_paired_output_eligible_schema.denote ρ stage ↔
      Js_robust_typical_paired_output_eligible_d
        (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5)
        (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9) (ρ.bound 10) (ρ.bound 11)
        stage := by
  apply (UnarySchema.read_open _ _ ρ stage).trans
  simp only [js_robust_typical_paired_output_eligible_m,
    js_robust_typical_paired_output_row_m,
    Js_robust_typical_paired_output_eligible_d,
    Js_robust_typical_paired_output_row_d, Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l hZF.1,
    kpair0_sat_l hZF.1, Definitional.Term.eval_newest,
    Definitional.Term.eval_weaken, Term.eval_bound] <;> rfl

/-- The source-internal paired-output table.  `source_read` is the raw
separation specification; `read` is restricted to the exact domain. -/
structure Js_robust_typical_paired_output_table_d
    (X S pairPool lowPool highPool termSpace assignmentSpace
      lowOutputs highOutputs lowTerms highTerms lowAssignments highAssignments
      : M.Domain) : Type u where
  domain : M.Domain
  paired : M.Domain
  domain_mem : M.mem domain X
  paired_mem : M.mem paired X
  fn : Fn0_d domain pairPool paired
  source_read : ∀ stage pair, Rd_entry_d stage pair paired ↔
    M.mem stage S ∧ M.mem pair pairPool ∧
      Js_robust_typical_paired_output_row_d S pairPool lowPool highPool termSpace
        assignmentSpace lowOutputs highOutputs lowTerms highTerms lowAssignments
        highAssignments stage pair
  domain_read : ∀ stage, M.mem stage domain ↔
    M.mem stage S ∧ ∃ pair, Rd_entry_d stage pair paired
  read : ∀ stage pair, Rd_entry_d stage pair paired ↔
    M.mem stage domain ∧
      Js_robust_typical_paired_output_row_d S pairPool lowPool highPool termSpace
        assignmentSpace lowOutputs highOutputs lowTerms highTerms lowAssignments
        highAssignments stage pair

/-- Produce the missing incidence table by bounded separation in the indexed
source.  Only stages with an aligned low/high pair enter the domain. -/
theoremₛ js_robust_typical_paired_output_table_l
    {ω source X R S pairPool lowPool highPool termSpace assignmentSpace
      lowOutputs highOutputs lowTerms highTerms lowAssignments highAssignments : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS : M.mem S X) (hPairPool : M.mem pairPool X)
    (hLowPool : M.mem lowPool X) (hHighPool : M.mem highPool X)
    (hTermSpace : M.mem termSpace X) (hAssignmentSpace : M.mem assignmentSpace X)
    (hLowOutputs : M.mem lowOutputs X) (hHighOutputs : M.mem highOutputs X)
    (hLowTerms : M.mem lowTerms X) (hHighTerms : M.mem highTerms X)
    (hLowAssignments : M.mem lowAssignments X)
    (hHighAssignments : M.mem highAssignments X)
    (hLowOutputsFn : Fn0_d S lowPool lowOutputs)
    (hHighOutputsFn : Fn0_d S highPool highOutputs) :
    Nonempty (Js_robust_typical_paired_output_table_d X S pairPool lowPool highPool
      termSpace assignmentSpace lowOutputs highOutputs lowTerms highTerms
      lowAssignments highAssignments) := by
  let ρ := js_robust_typical_paired_output_env S pairPool lowPool highPool termSpace
    assignmentSpace lowOutputs highOutputs lowTerms highTerms lowAssignments
    highAssignments
  have hρ : ∀ index, M.mem (ρ.bound index) X :=
    js_robust_typical_paired_output_env_mem hS hPairPool hLowPool hHighPool
      hTermSpace hAssignmentSpace hLowOutputs hHighOutputs hLowTerms hHighTerms
      hLowAssignments hHighAssignments
  obtain_dep ⟨paired, hpairedX, hrel, hpairedSpec⟩ :=
    sc_relation_source_l (ZFC.models_zf_l V) hω hX sourceModel theory
      js_robust_typical_paired_output_row_schema
      js_robust_typical_paired_output_row_schema_delta0_l ρ hρ hS hPairPool
  obtain_dep ⟨domain, hdomainX, hdomainSep⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω hX sourceModel theory
      js_robust_typical_paired_output_eligible_schema
      js_robust_typical_paired_output_eligible_schema_delta0_l ρ hρ hS
  have readRow := js_robust_typical_paired_output_row_schema_sat_l (ZFC.models_zf_l V) ρ
  have readEligible := js_robust_typical_paired_output_eligible_schema_sat_l (ZFC.models_zf_l V) ρ
  have sourceRead : ∀ stage pair, Rd_entry_d stage pair paired ↔
      M.mem stage S ∧ M.mem pair pairPool ∧
        Js_robust_typical_paired_output_row_d S pairPool lowPool highPool termSpace
          assignmentSpace lowOutputs highOutputs lowTerms highTerms lowAssignments
          highAssignments stage pair := by
    intro stage pair
    exact (hpairedSpec stage pair).trans
      (and_congr_right fun _ => and_congr_right fun _ => readRow stage pair)
  have domainRead : ∀ stage, M.mem stage domain ↔
      M.mem stage S ∧ Js_robust_typical_paired_output_eligible_d S pairPool lowPool
        highPool termSpace assignmentSpace lowOutputs highOutputs lowTerms highTerms
        lowAssignments highAssignments stage := by
    intro stage
    exact (hdomainSep stage).trans (and_congr_right fun _ => readEligible stage)
  have domainSpec : ∀ stage, M.mem stage domain ↔
      M.mem stage S ∧ ∃ pair, Rd_entry_d stage pair paired := by
    intro stage
    rw [domainRead stage]
    constructor
    · rintro ⟨hstage, pair, hpairPool, hrow⟩
      exact ⟨hstage, pair, (sourceRead stage pair).mpr ⟨hstage, hpairPool, hrow⟩⟩
    · rintro ⟨hstage, pair, hrow⟩
      have hsource := (sourceRead stage pair).mp hrow
      exact ⟨hstage, pair, hsource.2.1, hsource.2.2⟩
  have functional : ∀ stage first second,
      Rd_entry_d stage first paired → Rd_entry_d stage second paired → first = second := by
    intro stage first second hfirst hsecond
    obtain_dep ⟨_, _, hfirstRow⟩ := (sourceRead stage first).mp hfirst
    obtain_dep ⟨_, _, hsecondRow⟩ := (sourceRead stage second).mp hsecond
    obtain_dep ⟨low, _, high, _, term, _, assignment, _, _, _,
      hlowRow, hhighRow, _, _, _, _, hpair⟩ := hfirstRow
    obtain_dep ⟨low', _, high', _, term', _, assignment', _, _, _,
      hlowRow', hhighRow', _, _, _, _, hpair'⟩ := hsecondRow
    have lowEq : low' = low :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hLowOutputsFn).1.2 stage low' low hlowRow' hlowRow
    have highEq : high' = high :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hHighOutputsFn).1.2 stage high' high hhighRow' hhighRow
    subst low'
    subst high'
    exact kpair_unique_l M (ZFC.models_zf_l V).1 hpair hpair'
  have total : ∀ stage, M.mem stage domain →
      ∃ pair, Rd_entry_d stage pair paired := by
    intro stage hstage
    obtain_dep ⟨_, pair, hrow⟩ := (domainSpec stage).mp hstage
    exact ⟨pair, hrow⟩
  have exactDomain : ∀ stage pair, Rd_entry_d stage pair paired → M.mem stage domain := by
    intro stage pair hrow
    exact (domainSpec stage).mpr ⟨((sourceRead stage pair).mp hrow).1, ⟨pair, hrow⟩⟩
  have boundedTotal : ∀ stage, M.mem stage domain →
      ∃ pair, M.mem pair pairPool ∧ Rd_entry_d stage pair paired := by
    intro stage hstage
    obtain_dep ⟨pair, hrow⟩ := total stage hstage
    exact ⟨pair, ((sourceRead stage pair).mp hrow).2.1, hrow⟩
  have hf : Fn0_d domain pairPool paired :=
    fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) ⟨⟨hrel, functional⟩,
      fun stage => ⟨total stage, fun ⟨pair, h⟩ => exactDomain stage pair h⟩, boundedTotal⟩
  refine ⟨{
    domain := domain
    paired := paired
    domain_mem := hdomainX
    paired_mem := hpairedX
    fn := hf
    source_read := sourceRead
    domain_read := domainSpec
    read := ?_ }⟩
  intro stage pair
  constructor
  · intro hrow
    have hsource := (sourceRead stage pair).mp hrow
    exact ⟨(domainSpec stage).mpr ⟨hsource.1, ⟨pair, hrow⟩⟩, hsource.2.2⟩
  · rintro ⟨hstage, hrow⟩
    have hpairPool : M.mem pair pairPool := by
      obtain_dep ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := hrow
      exact mem
    exact (sourceRead stage pair).mpr
      ⟨((domainSpec stage).mp hstage).1, hpairPool, hrow⟩

/-- An independently supplied evaluation pair gives a genuine row.  This
theorem does not assert that such a pair exists at every stage or term. -/
theoremₛ js_robust_typical_paired_output_nonempty_row_l
    {X S pairPool lowPool highPool termSpace assignmentSpace
      lowOutputs highOutputs lowTerms highTerms lowAssignments highAssignments
      stage low high term assignment pair : M.Domain}
    (table : Js_robust_typical_paired_output_table_d X S pairPool lowPool highPool
      termSpace assignmentSpace lowOutputs highOutputs lowTerms highTerms
      lowAssignments highAssignments)
    (hPairPool : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairPool lowPool highPool)
    (hstage : M.mem stage S)
    (hlow : M.mem low lowPool) (hhigh : M.mem high highPool)
    (hterm : M.mem term termSpace) (hassignment : M.mem assignment assignmentSpace)
    (hlowRow : Rd_entry_d stage low lowOutputs)
    (hhighRow : Rd_entry_d stage high highOutputs)
    (hlowTerm : Rd_entry_d stage term lowTerms)
    (hhighTerm : Rd_entry_d stage term highTerms)
    (hlowAssignment : Rd_entry_d stage assignment lowAssignments)
    (hhighAssignment : Rd_entry_d stage assignment highAssignments)
    (hpair : KPair_d M pair low high) :
    M.mem stage table.domain ∧ Rd_entry_d stage pair table.paired := by
  have hpairPool : M.mem pair pairPool :=
    (hPairPool pair).mpr ⟨low, hlow, high, hhigh, hpair⟩
  have hrow : Js_robust_typical_paired_output_row_d S pairPool lowPool highPool
      termSpace assignmentSpace lowOutputs highOutputs lowTerms highTerms
      lowAssignments highAssignments stage pair :=
    ⟨low, hlow, high, hhigh, term, hterm, assignment, hassignment,
      hstage, hpairPool, hlowRow, hhighRow, hlowTerm, hhighTerm,
      hlowAssignment, hhighAssignment, hpair⟩
  have hsource : Rd_entry_d stage pair table.paired :=
    (table.source_read stage pair).mpr ⟨hstage, hpairPool, hrow⟩
  exact ⟨(table.domain_read stage).mpr ⟨hstage, ⟨pair, hsource⟩⟩, hsource⟩

/-- Compose a produced paired-output table with the actual-description
selector.  `candidateAt` is the remaining paper obligation that decodes an
aligned pair into the two actual descriptions; stage existence and the final
stationary-set membership remain explicit hypotheses. -/
theoremₛ js_robust_typical_paired_output_actual_witness_l
    {ω source X R u C S T₀ D₀ K T terms term b J H B S₄ ν criticals θν θξ
      stageSpace pairPool lowPool highPool termSpace assignmentSpace
      lowOutputs highOutputs lowTerms highTerms lowAssignments highAssignments : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (table : Js_robust_typical_paired_output_table_d X stageSpace pairPool lowPool
      highPool termSpace assignmentSpace lowOutputs highOutputs lowTerms highTerms
      lowAssignments highAssignments)
    (hLowOutputsFn : Fn0_d stageSpace lowPool lowOutputs)
    (hHighOutputsFn : Fn0_d stageSpace highPool highOutputs)
    (hEligible : ∀ stage, M.mem stage S₄ → M.mem stage table.domain)
    (candidateAt : ∀ stage pair, M.mem stage table.domain →
      Rd_entry_d stage pair table.paired →
      ∃ low high, KPair_d M pair low high ∧
        ∃ candidate : Js_robust_typical_actual_reflection_candidate_data_d V
          ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ
          sourceModel.1 stage,
          candidate.descξ.target = low ∧ candidate.descν.target = high)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hbX : M.MemberSubset b X)
    (hν : M.IsOrdinal ν)
    (nonempty : ∃ stage, M.mem stage ν ∧ M.mem stage S₄ ∧
      (∃ critical, M.mem critical ν ∧ Rd_entry_d stage critical criticals) ∧
      ∃ earlier later, Rd_entry_d stage earlier lowOutputs ∧
        Rd_entry_d stage later highOutputs ∧ M.mem θξ earlier ∧
        M.mem θν later ∧ ¬ M.mem θξ later)
    (hνS₄ : M.mem ν S₄) :
    ∃ (eligible stage critical reflectStage : M.Domain)
      (candidate : Js_robust_typical_actual_reflection_candidate_data_d V
        ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ
        sourceModel.1 stage)
      (θ μ : M.Domain),
      Js_robust_typical_stage_choice_d S eligible ν criticals stage critical reflectStage ∧
      (∀ η, M.mem η eligible ↔ M.mem η ν ∧ M.mem η S₄ ∧
        (∃ critical, M.mem critical ν ∧ Rd_entry_d η critical criticals) ∧
        ∃ earlier later, Rd_entry_d η earlier lowOutputs ∧
          Rd_entry_d η later highOutputs ∧ M.mem θξ earlier ∧
          M.mem θν later ∧ ¬ M.mem θξ later) ∧
      M.mem ν S₄ ∧
      candidate.descξ.stage = stage ∧ candidate.descν.stage = ν ∧
      Rd_entry_d candidate.termIndex term terms ∧
      Rd_entry_d candidate.targetIndex candidate.descν.target candidate.descν.targets ∧
      Rd_entry_d candidate.targetIndex candidate.descξ.target candidate.descξ.targets ∧
      Rd_entry_d candidate.lowIndex θν candidate.descν.lowEnum ∧
      Rd_entry_d candidate.lowIndex θξ candidate.descξ.lowEnum ∧
      M.mem θ J ∧ M.mem μ J ∧
      Js_robust_disagreement_d V ω T K term candidate.descξ.d candidate.descν.d b θ μ := by
  let catalog : Js_robust_typical_actual_reflection_catalog_d V
      ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ
      lowOutputs highOutputs sourceModel.1 := {
    decode := by
      intro stage critical earlier later hstageS₄ hstageν hcriticalν hcriticalRow
        hearlierRow hlaterRow
      have hstageDomain : M.mem stage table.domain := hEligible stage hstageS₄
      obtain_dep ⟨_, pair, hpairRow⟩ := (table.domain_read stage).mp hstageDomain
      obtain_dep ⟨low, high, hpair, candidate, hlowEq, hhighEq⟩ :=
        candidateAt stage pair hstageDomain hpairRow
      have hrow := ((table.read stage pair).mp hpairRow).2
      obtain_dep ⟨low', _, high', _, term, _, assignment, _, _, _,
        hlowRow, hhighRow, _, _, _, _, hpair'⟩ := hrow
      have lowEq : low' = low := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective hpair' hpair).1
      have highEq : high' = high := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective hpair' hpair).2
      subst low'
      subst high'
      have lowEarlier : low = earlier :=
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hLowOutputsFn).1.2 stage low earlier hlowRow hearlierRow
      have highLater : high = later :=
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hHighOutputsFn).1.2 stage high later hhighRow hlaterRow
      exact ⟨candidate, hlowEq.trans lowEarlier, hhighEq.trans highLater⟩
    nonempty := nonempty
    pairedStageMem := hνS₄ }
  exact js_robust_typical_least_actual_candidate_witness_l V hω sourceModel skolem tv
    hullSubset hbX hν catalog

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
