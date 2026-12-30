import YesMetaZFC.Model.SetTheory.Source.OmegaClosed
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangLevelColourAgreement


/-!
# Lemma 4.31, S₁: assignment-space rows for the fixed Chang level

The exact assignment space `U ^ ω` is obtained by separating the Δ₀ function
graph predicate from an explicit internal bound.  Bounded ω-closure is used to
show that every function named by the separation is already in the source.
The individual spaces are then collected by internal replacement, and the
resulting rows are fed to the existing fixed-level colour producer.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}}

private noncomputable def jrw_chang_assignment_space_m : Formula 1 3 :=
  fn0_m (.bound 1) (.bound 2) .newest

private theorem jrw_chang_assignment_space_closed :
    jrw_chang_assignment_space_m.FreeClosed := by
  simp -implicitDefEqProofs [jrw_chang_assignment_space_m, fn0_m,
    Definitional.Formula.FreeClosed]

private noncomputable def jrw_chang_assignment_space_schema : UnarySchema 2 where
  code := closedₛ[jrw_chang_assignment_space_closed] jrw_chang_assignment_space_m

private theoremₛ jrw_chang_assignment_space_schema_sat_l
    (Z : M.Models ZF) (ρ : Env M 2) (x : M.Domain) :
    jrw_chang_assignment_space_schema.denote ρ x ↔
      Fn0_d (ρ.bound 0) (ρ.bound 1) x := by
  exact (UnarySchema.read_open jrw_chang_assignment_space_m
    jrw_chang_assignment_space_closed ρ x).trans
      (fn0_sat_l Z.1 (ρ.push x) ..)

private theoremₛ jrw_chang_assignment_space_schema_delta0_l :
    Formula.IsDelta0 jrw_chang_assignment_space_schema.code.erase :=
  (Definitional.ClosedFormula.erase_of_open jrw_chang_assignment_space_m
    jrw_chang_assignment_space_closed).symm ▸ fn0_delta_l ..

section AssignmentSpace

variable (Z : M.Models ZF)

/-- Separate the exact assignment space from an internal bound.  The bound is
only a bounded-collection hypothesis: it need not be exact, and the returned
set has the full extensional specification of `U ^ ω`. -/
theoremₛ jrw_chang_assignment_space_l
    {ω source X R U bound : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hωX : M.mem ω X) (hU : M.mem U X)
    (closed : Sc_bounded_omega_closed_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hBound : M.mem bound X)
    (hBoundSpec : ∀ x, M.mem x X → Fn0_d ω U x → M.mem x bound) :
    ∃ G, M.mem G X ∧ M.MemberSubset G bound ∧
      ∀ x, M.mem x G ↔ Fn0_d ω U x := by
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => U), fun _ => bound⟩
  have hρ : ∀ i, M.mem (ρ.bound i) X := by
    intro i
    exact Fin.cases hωX (fun _ => hU) i
  obtain_dep ⟨G, hG, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω hX hm theory
    jrw_chang_assignment_space_schema jrw_chang_assignment_space_schema_delta0_l
    ρ hρ hBound
  have internal (x : M.Domain) (hx : Fn0_d ω U x) : M.mem x X :=
    (sc_bounded_omega_closed_mem_l (ZF.modelsKP Z) hω hX hm hωX).mp closed U hU x hx
  refine ⟨G, hG, fun x hx => ((spec x).mp hx).1, fun x => ?_⟩
  constructor
  · intro hx
    exact (jrw_chang_assignment_space_schema_sat_l Z ρ x).mp ((spec x).mp hx).2
  · intro hx
    exact (spec x).mpr ⟨hBoundSpec x (internal x hx) hx,
      (jrw_chang_assignment_space_schema_sat_l Z ρ x).mpr hx⟩

end AssignmentSpace

/-- Raw source-row data used before the assignment-space row is known.  In
particular, this structure contains no `graphs` field and no exact
assignment-space witness. -/
structure Jrw_chang_level_source_row_m
    (I : kpair_convention_l.Interpretation M)
    (ω ν stageSeqs bounds levels sets enums A reals base : M.Domain) where
  c : M.Domain
  U : M.Domain
  z : M.Domain
  stages : M.Domain
  bound : M.Domain
  extender : M.Domain
  X : M.Domain
  R : M.Domain
  sequence_bound : M.Domain
  level_row : Rd_entry_d ν c levels
  set_row : Rd_entry_d ν U sets
  enum_row : Rd_entry_d ν z enums
  stage_row : Rd_entry_d ν stages stageSeqs
  bound_row : Rd_entry_d ν bound bounds
  model : Smem_d I c X R
  transitive : M.TransitiveSet X
  enum : Fn0_d ω U z
  subsetUX : M.MemberSubset U X
  stages_mem : M.mem stages X
  bound_mem : M.mem bound X
  extender_mem : M.mem extender X
  theory : Sc_theory_d I ω X R
  closed : Sc_bounded_omega_closed_d I ω X R
  sequence_bound_mem : M.mem sequence_bound X
  sequence_bound_spec : ∀ x, M.mem x X → Fn0_d ω U x →
    M.mem x sequence_bound
  base_mem : M.mem base X
  A_mem : M.mem A X
  reals_mem : M.mem reals X
  omega_mem : M.mem ω X
  U_mem : M.mem U X
  z_mem : M.mem z X

section AssignmentSpaceRow

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Jrw_chang_assignment_space_row_d / jrw_chang_assignment_space_row_m
    (ω sets spaceBound ν G) in M using I :=
  ⟪∃ U, rd_entry0_sat_l(ν, U, sets) ∧ G ∈ spaceBound ∧
      (∀ x, x ∈ G ↔ fn0_sat_l(ω, U, x))⟫

end AssignmentSpaceRow

section SupportRows

variable (Z : M.Models ZF)

/-- Build the missing assignment-space graph rows and package them as fixed
level supports.  `collectionBound` is the explicit common bound needed for
replacement; each row only supplies a possibly larger internal sequence bound. -/
theoremₛ jrw_chang_level_support_rows_l
    {ω S Q E StageCarrier BoundCarrier levels sets enums stageSeqs bounds
      A reals base collectionBound : M.Domain}
    (hω : M.IsOmega ω)
    (hSets : Fn0_d S Q sets)
    (hEnums : Fn0_d S E enums)
    (hStages : Fn0_d S StageCarrier stageSeqs)
    (hBounds : Fn0_d S BoundCarrier bounds)
    (rows : ∀ ν, M.mem ν S → Jrw_chang_level_source_row_m (kp_pair_l (ZF.modelsKP Z)) ω ν stageSeqs
      bounds levels sets enums A reals base)
    (hCollection : ∀ ν (hν : M.mem ν S),
      M.MemberSubset (rows ν hν).sequence_bound collectionBound) :
    ∃ spaceBound graphSpaces,
      M.IsPowerSetOf spaceBound collectionBound ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) graphSpaces S spaceBound ∧
      Fn0_d S spaceBound graphSpaces ∧
      (∀ ν G, Rd_entry_d ν G graphSpaces ↔ M.mem ν S ∧
        Jrw_chang_assignment_space_row_d ω sets spaceBound ν G) ∧
      ∀ ν, M.mem ν S →
        Nonempty (Jrw_chang_fixed_level_support_m (kp_pair_l (ZF.modelsKP Z)) ω ν stageSeqs bounds graphSpaces
          levels sets enums A reals base) := by
  obtainₛ spaceBound, hSpaceBound := ⟪𝒫(collectionBound)⟫ via Z
  obtainₛ graphSpaces, fnGraphSpaces, readGraphSpaces :=
    ⟪ν ∈ S ↦ G ∈ spaceBound |
      Jrw_chang_assignment_space_row_d(ω, sets, spaceBound, ν, G)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro ν hν
    let row := rows ν hν
    obtain_dep ⟨G, _hGX, hGsub, hGspec⟩ :=
      jrw_chang_assignment_space_l Z hω row.transitive row.model row.theory
        row.omega_mem row.U_mem row.closed row.sequence_bound_mem
        row.sequence_bound_spec
    have hGcollection : M.MemberSubset G collectionBound :=
      fun x hx => hCollection ν hν x (hGsub x hx)
    have hGspace : M.mem G spaceBound := (hSpaceBound G).mpr hGcollection
    exact ⟨G, row.U, row.set_row, hGspace, hGspec⟩
  case unique =>
    intro ν _ G G' hG hG'
    obtain_dep ⟨U, hU, _, hspec⟩ := hG
    obtain_dep ⟨U', hU', _, hspec'⟩ := hG'
    have hUU' : U' = U :=
      (fn0_function_l (ZF.modelsKP Z) hSets).1.2 ν U' U hU' hU
    subst U'
    exact Z.1.eq_of_same_members G G' fun x => (hspec x).trans (hspec' x).symm
  case bound =>
    intro ν G _ hG
    obtain_dep ⟨_, _, hGspace, _⟩ := hG
    exact hGspace
  have graphFn := fn0_of_function_l (ZF.modelsKP Z) fnGraphSpaces
  have supports : ∀ ν, M.mem ν S →
      Nonempty (Jrw_chang_fixed_level_support_m (kp_pair_l (ZF.modelsKP Z)) ω ν stageSeqs bounds graphSpaces
        levels sets enums A reals base) := by
    intro ν hν
    let row := rows ν hν
    obtain_dep ⟨G, _, hνG⟩ := graphFn.2.1 ν hν
    obtain_dep ⟨U, hUrow, _, hGspec⟩ := ((readGraphSpaces ν G).mp hνG).2
    have hUeq : U = row.U :=
      (fn0_function_l (ZF.modelsKP Z) hSets).1.2 ν U row.U hUrow row.set_row
    subst U
    have hGX : M.mem G row.X := by
      obtain_dep ⟨G₀, hG₀X, _, hG₀spec⟩ :=
        jrw_chang_assignment_space_l Z hω row.transitive row.model row.theory
          row.omega_mem row.U_mem row.closed row.sequence_bound_mem
          row.sequence_bound_spec
      have hEq : G₀ = G := Z.1.eq_of_same_members G₀ G fun x =>
        (hG₀spec x).trans (hGspec x).symm
      exact hEq ▸ hG₀X
    let uniform : Jrw_chang_uniform_level_support_m (kp_pair_l (ZF.modelsKP Z)) ω row.c row.U row.z ν
        stageSeqs bounds graphSpaces :=
      { stages := row.stages
        bound := row.bound
        extender := row.extender
        graphs := G
        X := row.X
        R := row.R
        stage_row := row.stage_row
        bound_row := row.bound_row
        graph_row := hνG
        model := row.model
        transitive := row.transitive
        enum := row.enum
        subsetUX := row.subsetUX
        stages_mem := row.stages_mem
        bound_mem := row.bound_mem
        extender_mem := row.extender_mem
        graph_spec := hGspec }
    refine ⟨{
        c := row.c
        U := row.U
        z := row.z
        uniform := uniform
        level_row := row.level_row
        set_row := row.set_row
        enum_row := row.enum_row
        set_unique := ?_
        enum_unique := ?_
        stage_unique := ?_
        bound_unique := ?_
        graph_unique := ?_
        theory := row.theory
        base_mem := row.base_mem
        A_mem := row.A_mem
        reals_mem := row.reals_mem
        omega_mem := row.omega_mem
        graphs_mem := hGX
        U_mem := row.U_mem
        z_mem := row.z_mem }⟩
    · intro U' hU'
      exact (fn0_function_l (ZF.modelsKP Z) hSets).1.2 ν U' row.U hU' row.set_row
    · intro z' hz'
      exact (fn0_function_l (ZF.modelsKP Z) hEnums).1.2 ν z' row.z hz' row.enum_row
    · intro stages' hstages'
      exact (fn0_function_l (ZF.modelsKP Z) hStages).1.2 ν stages' row.stages hstages' row.stage_row
    · intro bound' hbound'
      exact (fn0_function_l (ZF.modelsKP Z) hBounds).1.2 ν bound' row.bound hbound' row.bound_row
    · intro graphs' hgraphs'
      exact (fnGraphSpaces).1.2 ν graphs' G hgraphs' hνG
  exact ⟨spaceBound, graphSpaces, hSpaceBound,
    fnGraphSpaces, graphFn, readGraphSpaces, supports⟩

/-- Actual proof consumer: the newly assembled support rows are passed to the
existing fixed-level colour producer.  No truth-agreement premise is used. -/
theoremₛ jrw_chang_level_support_rows_colour_producer_l
    {ω S Q E StageCarrier BoundCarrier levels sets enums stageSeqs bounds
      A reals base pool collectionBound : M.Domain}
    (hω : M.IsOmega ω) (hPool : M.IsPowerSetOf pool base)
    (code : Jrw_chang_uniform_level_code_m (kp_pair_l (ZF.modelsKP Z)) ω) (ha : M.mem code.a A)
    (hReals : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) reals ω ω)
    (hSets : Fn0_d S Q sets)
    (hEnums : Fn0_d S E enums)
    (hStages : Fn0_d S StageCarrier stageSeqs)
    (hBounds : Fn0_d S BoundCarrier bounds)
    (rows : ∀ ν, M.mem ν S → Jrw_chang_level_source_row_m (kp_pair_l (ZF.modelsKP Z)) ω ν stageSeqs
      bounds levels sets enums A reals base)
    (hCollection : ∀ ν (hν : M.mem ν S),
      M.MemberSubset (rows ν hν).sequence_bound collectionBound) :
    ∃ spaceBound graphSpaces colours,
      M.IsPowerSetOf spaceBound collectionBound ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) graphSpaces S spaceBound ∧
      Fn0_d S spaceBound graphSpaces ∧
      (∀ ν G, Rd_entry_d ν G graphSpaces ↔ M.mem ν S ∧
        Jrw_chang_assignment_space_row_d ω sets spaceBound ν G) ∧
      (∀ ν, M.mem ν S →
        Nonempty (Jrw_chang_fixed_level_support_m (kp_pair_l (ZF.modelsKP Z)) ω ν stageSeqs bounds graphSpaces
          levels sets enums A reals base)) ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) colours S pool ∧ Fn0_d S pool colours ∧
      (∀ ν R, M.PairMember (kp_pair_l (ZF.modelsKP Z)) ν R colours ↔
        M.mem ν S ∧ Jrw_chang_fixed_level_colour_data_d pool sets enums
          stageSeqs bounds graphSpaces base A code.a ω reals
          (code.coord 0) (code.coord 1) (code.coord 2) (code.coord 3) ν R) := by
  obtain_dep ⟨spaceBound, graphSpaces, hSpaceBound, hGraphSpaces, hGraphSpacesFn,
    hGraphRead, supports⟩ :=
    jrw_chang_level_support_rows_l Z hω hSets hEnums hStages hBounds
      rows hCollection
  obtain_dep ⟨colours, hColours, hColoursFn, hColourRead⟩ :=
    jrw_chang_fixed_level_colour_producer_l Z hω hPool code ha hReals
      (fun ν hν => Classical.choice (supports ν hν))
  exact ⟨spaceBound, graphSpaces, colours, hSpaceBound, hGraphSpaces,
    hGraphSpacesFn, hGraphRead, supports, hColours, hColoursFn, hColourRead⟩

end SupportRows

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
