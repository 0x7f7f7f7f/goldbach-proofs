import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreInductiveInitialSegmentCoherence
import YesMetaZFC.SetTheory.Card.Properties.StrongLimitCover
import YesMetaZFC.SetTheory.CumulativeRegularCover

/-! # Gluing local core cuts at arbitrarily high singular strong limit indices

This file keeps the two paper inputs to Definition 6.3 separate.  The index
producer is the verified `ZFC.strong_limit_cover_l`.  The local core cuts and
their coherence are explicit premises; they are not replaced by a new pairwise
stage-agreement argument.  The class predicates are the existential unions of
the indexed cuts, and exact restriction readback is proved from coherence and
the cumulative-rank bound.

No complexity bound for the resulting class predicate is asserted here.
 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z

/-- Above any ordinal above a prescribed regular cardinal, produce a singular
strong limit whose cofinality is that cardinal.  This is the direct consumer of
the verified strong-limit cover producer. -/
theoremₛ js_local_core_glue_index_exists_l (CM : M.Models ZFC) {a σ}
    (oa : M.IsOrdinal a) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) σ) (σa : M.mem σ a) :
    ∃ μ, M.mem a μ ∧ M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) μ ∧
      M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) σ μ ∧ M.mem σ μ := by
  obtain ⟨μ, aμ, strong, cofinality⟩ := ZFC.strong_limit_cover_l (kp_pair_l (ZF.modelsKP Z)) CM oa regular
  exact ⟨μ, aμ, strong, cofinality, strong.1.1.transitive a aμ σ σa⟩

/-- An indexed local core cut with its own defining model and passive trace. -/
structure Js_local_core_glue_cut_d (ω μ τ P E : M.Domain) : Prop where
  strong_limit : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) μ
  cofinality : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ
  singular : M.mem τ μ
  cofinality_ordinal : M.IsOrdinal τ
  local_core : ∃ (n : Nat) (passive : UnarySchema n) (ρ : Env M n) (X T K U : M.Domain),
    Js_local_core_prefix_spec_d Z ω X T K U P ∧
      Js_local_core_passive_extender_predicate_d passive ρ P E
  transitive : M.TransitiveSet P
  rank_bound : ∀ R, V_d (kp_pair_l (ZF.modelsKP Z)) τ R → M.MemberSubset P R

/-- Membership in the actual cumulative level at the cut. -/
def Js_local_core_glue_rank_below_d (τ x : M.Domain) : Prop :=
  ∀ R, V_d (kp_pair_l (ZF.modelsKP Z)) τ R → M.mem x R

variable (ω : M.Domain)

/-- A conditional system of indexed local core cuts.  `local_exists` is the
formal local-core existence obligation.  `coherent` is precisely the nested-cut
restriction obligation of Corollary 6.2, with the passive extender trace
included. -/
structure Js_local_core_glue_system_d
    (C : M.Domain → M.Domain → M.Domain → M.Domain → Prop) : Prop where
  cut_spec : ∀ μ τ P E, C μ τ P E →
    Js_local_core_glue_cut_d Z ω μ τ P E
  local_exists : ∀ μ τ, M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) μ →
    M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ → M.mem τ μ → M.IsOrdinal τ →
    ∃ P E, C μ τ P E
  coherent : ∀ μ τ P E ν σ Q F,
    C μ τ P E → C ν σ Q F → (τ = σ ∨ M.mem τ σ) →
    ∃ R, V_d (kp_pair_l (ZF.modelsKP Z)) τ R ∧
      (∀ x, M.mem x P ↔ M.mem x Q ∧ M.mem x R) ∧
      (∀ e, M.mem e E ↔ M.mem e F ∧ M.mem e R)

/-- The strong-limit cover producer and the conditional local-cut existence
premise give cuts at arbitrarily high indices. -/
theoremₛ js_local_core_glue_system_unbounded_l
    {C : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (system : Js_local_core_glue_system_d Z ω C)
    (CM : M.Models ZFC) {a σ}
    (oa : M.IsOrdinal a) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) σ) (σa : M.mem σ a) :
    ∃ μ τ P E, C μ τ P E ∧ M.mem a μ := by
  obtain ⟨μ, aμ, strong, cofinality, singular⟩ :=
    js_local_core_glue_index_exists_l Z CM oa regular σa
  obtain ⟨P, E, hC⟩ := system.local_exists μ σ strong cofinality singular regular.isCardinal.1
  exact ⟨μ, σ, P, E, hC, aμ⟩

/-- At a fixed cofinality index, coherence and the rank bound identify both the
cut and its passive extender trace. -/
theoremₛ js_local_core_glue_cut_unique_l
    {C : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (system : Js_local_core_glue_system_d Z ω C)
    {μ τ P E ν Q F : M.Domain}
    (hC : C μ τ P E) (hD : C ν τ Q F) : P = Q ∧ E = F := by
  obtain ⟨R, hVR, hP, hE⟩ :=
    system.coherent μ τ P E ν τ Q F hC hD (Or.inl rfl)
  have subQ := (system.cut_spec ν τ Q F hD).rank_bound R hVR
  constructor
  · apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro hx
      exact ((hP x).mp hx).1
    · intro hx
      exact (hP x).mpr ⟨hx, subQ x hx⟩
  · apply Z.1.eq_of_same_members
    intro e
    constructor
    · intro he
      exact ((hE e).mp he).1
    · intro he
      obtain_dep ⟨_, _, _, _, _, _, _, _, trace⟩ := (system.cut_spec ν τ Q F hD).local_core
      have heQ := ((trace.mem_iff e).mp he).1
      exact (hE e).mpr ⟨he, subQ e heQ⟩

/-- The actual class membership predicate: the existential union of the
indexed local core cuts. -/
def Js_local_core_glued_member_d
    (C : M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (x : M.Domain) : Prop :=
  ∃ μ τ P E, C μ τ P E ∧ M.mem x P

/-- The actual passive extender trace predicate. -/
def Js_local_core_glued_extender_member_d
    (C : M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (e : M.Domain) : Prop :=
  ∃ μ τ P E, C μ τ P E ∧ M.mem e E

/-- Exact restriction readback for class membership. -/
theoremₛ js_local_core_glue_member_restriction_l
    {C : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (system : Js_local_core_glue_system_d Z ω C)
    {μ τ P E : M.Domain} (hC : C μ τ P E) {x : M.Domain}
    (hxRank : Js_local_core_glue_rank_below_d Z τ x) :
    Js_local_core_glued_member_d C x ↔ M.mem x P := by
  constructor
  · rintro ⟨ν, σ, Q, F, hD, hxQ⟩
    have ordinalτ := (system.cut_spec μ τ P E hC).cofinality_ordinal
    have ordinalσ := (system.cut_spec ν σ Q F hD).cofinality_ordinal
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ordinalτ ordinalσ with hEq | hLt | hGt
    · subst σ
      have hSame := (js_local_core_glue_cut_unique_l Z ω system hD hC).1
      exact hSame.symm ▸ hxQ
    · obtain ⟨R, hVR, hRestrict, _⟩ :=
        system.coherent μ τ P E ν σ Q F hC hD (Or.inr hLt)
      exact (hRestrict x).mpr ⟨hxQ, hxRank R hVR⟩
    · obtain ⟨R, _, hRestrict, _⟩ :=
        system.coherent ν σ Q F μ τ P E hD hC (Or.inr hGt)
      exact ((hRestrict x).mp hxQ).1
  · intro hx
    exact ⟨μ, τ, P, E, hC, hx⟩

/-- Exact restriction readback for the passive extender trace. -/
theoremₛ js_local_core_glue_extender_restriction_l
    {C : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (system : Js_local_core_glue_system_d Z ω C)
    {μ τ P E : M.Domain} (hC : C μ τ P E) {e : M.Domain}
    (heRank : Js_local_core_glue_rank_below_d Z τ e) :
    Js_local_core_glued_extender_member_d C e ↔ M.mem e E := by
  constructor
  · rintro ⟨ν, σ, Q, F, hD, heF⟩
    have ordinalτ := (system.cut_spec μ τ P E hC).cofinality_ordinal
    have ordinalσ := (system.cut_spec ν σ Q F hD).cofinality_ordinal
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ordinalτ ordinalσ with hEq | hLt | hGt
    · subst σ
      have hSame := (js_local_core_glue_cut_unique_l Z ω system hD hC).2
      exact hSame.symm ▸ heF
    · obtain ⟨R, hVR, _, hRestrict⟩ :=
        system.coherent μ τ P E ν σ Q F hC hD (Or.inr hLt)
      exact (hRestrict e).mpr ⟨heF, heRank R hVR⟩
    · obtain ⟨R, _, _, hRestrict⟩ :=
        system.coherent ν σ Q F μ τ P E hD hC (Or.inr hGt)
      exact ((hRestrict e).mp heF).1
  · intro he
    exact ⟨μ, τ, P, E, hC, he⟩

/-- The existential union is transitive because every witnessing cut is. -/
theoremₛ js_local_core_glued_member_transitive_l
    {C : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (system : Js_local_core_glue_system_d Z ω C)
    {x y : M.Domain} (hx : Js_local_core_glued_member_d C x)
    (hyx : M.mem y x) : Js_local_core_glued_member_d C y := by
  obtain ⟨μ, τ, P, E, hC, hxP⟩ := hx
  exact ⟨μ, τ, P, E, hC, (system.cut_spec μ τ P E hC).transitive x hxP y hyx⟩

/-- Every set lies in the rank level of some actual cut. Regular rank bounds
provide a cofinality index, and the strong-limit construction supplies a
singular strong limit at that cofinality. -/
theoremₛ js_local_core_glue_domain_covered_l
    {C : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (system : Js_local_core_glue_system_d Z ω C)
    (CM : M.Models ZFC) (hω : M.IsOmega ω) (x : M.Domain) :
    ∃ μ τ P E, C μ τ P E ∧ Js_local_core_glue_rank_below_d Z τ x := by
  obtain_dep ⟨τ, R, regular, _, rank, hx⟩ := ZFC.v_regular_cover_l (kp_pair_l (ZF.modelsKP Z)) CM hω x
  obtain_dep ⟨a, succ⟩ := KP.exists_successor (ZF.modelsKP Z) τ
  have ordinal := regular.isCardinal.1
  obtain_dep ⟨μ, _, strong, cf, singular⟩ :=
    js_local_core_glue_index_exists_l Z CM (KP.successor_isOrdinal (ZF.modelsKP Z) ordinal succ) regular ((succ τ).mpr (Or.inr (fun _ => Iff.rfl)))
  obtain_dep ⟨P, E, hC⟩ := system.local_exists μ τ strong cf singular ordinal
  refine ⟨μ, τ, P, E, hC, ?_⟩
  intro S hS
  exact (ZF.v_unique_l (kp_pair_l (ZF.modelsKP Z)) Z rank hS) ▸ hx

/-- Exact restrictions to every cut determine both class predicates. The
coverage theorem places an arbitrary set in a cut's rank level, so uniqueness
does not require that either candidate class already be described as a union. -/
theoremₛ js_local_core_glue_class_unique_l
    {C : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (system : Js_local_core_glue_system_d Z ω C)
    (CM : M.Models ZFC) (hω : M.IsOmega ω)
    (member extender : M.Domain → Prop)
    (memberRead : ∀ μ τ P E, C μ τ P E → ∀ x,
      Js_local_core_glue_rank_below_d Z τ x → (member x ↔ M.mem x P))
    (extenderRead : ∀ μ τ P E, C μ τ P E → ∀ e,
      Js_local_core_glue_rank_below_d Z τ e → (extender e ↔ M.mem e E)) :
    member = Js_local_core_glued_member_d C ∧
      extender = Js_local_core_glued_extender_member_d C := by
  constructor
  · funext x
    obtain_dep ⟨μ, τ, P, E, hC, rank⟩ :=
      js_local_core_glue_domain_covered_l Z ω system CM hω x
    exact propext ((memberRead μ τ P E hC x rank).trans
      (js_local_core_glue_member_restriction_l Z ω system hC rank).symm)
  · funext e
    obtain_dep ⟨μ, τ, P, E, hC, rank⟩ :=
      js_local_core_glue_domain_covered_l Z ω system CM hω e
    exact propext ((extenderRead μ τ P E hC e rank).trans
      (js_local_core_glue_extender_restriction_l Z ω system hC rank).symm)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
