import YesMetaZFC.SetTheory.FunctionImage
import Conjectures.YesMetaSetTheory.JensenSteelCountableRepresentativeProjectionTable.CoverCountableRepresentativeProjectionTable

/-! # The enumeration map in the typical-object argument of Lemma 4.31

This module proves the combinatorial part of the typical-object argument in
Jensen–Steel, *K without the measurable*, §4.5.  The bijection is constructed
inside the model from two enumerations with the same equality pattern.  Finite
supports are transported by actual composition graphs, and the finite-query
conclusion is derived from equality of query bits and equality of the target
extender image with the relevant restriction of the source measured set.

Chang `Σ₁` satisfaction is deliberately not represented or proved here.  It is
the separate requirement (ii) in the paper's robustness witness.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate_rule jrw_entry := rd_entry0_sat_l

/-- Two enumeration values are matched at the same internal natural index. -/
private set_predicate Jrw_enumeration_edge_d / jrw_enumeration_edge_m
    (ω e f x y) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ i ∈ ω, jrw_entry(i, x, e) ∧ jrw_entry(i, y, f)⟫

/-- Equal equality patterns make same-index matching a well-defined bijection.
    No bijection is supplied as an input: the function graph is constructed by
    internal replacement, and functionality, injectivity, and surjectivity are
    proved from the two enumeration equations. -/
theoremₛ jrw_enumeration_map_l
    {ω U V e f : M.Domain}
    (left : Fn0_d ω U e) (right : Fn0_d ω V f)
    (left_onto : ∀ x, M.mem x U ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i x e)
    (right_onto : ∀ y, M.mem y V ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i y f)
    (pattern : ∀ i j, M.mem i ω → M.mem j ω →
      ((∃ x, Rd_entry_d i x e ∧ Rd_entry_d j x e) ↔
        (∃ y, Rd_entry_d i y f ∧ Rd_entry_d j y f))) :
    ∃ ψ, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) ψ U V ∧
      ∀ x y, Rd_entry_d x y ψ ↔ M.mem x U ∧
        ∃ i, M.mem i ω ∧ Rd_entry_d i x e ∧ Rd_entry_d i y f := by
  obtainₛ ψ, fn, graph := ⟪x ∈ U ↦ y ∈ V |
    Jrw_enumeration_edge_d(ω, e, f, x, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x hx
    obtain_dep ⟨i, hi, hix⟩ := (left_onto x).mp hx
    obtain_dep ⟨y, _hy, hiy⟩ := right.2.1 i hi
    exact ⟨y, i, hi, hix, hiy⟩
  case unique =>
    intro x _ y y' hy hy'
    obtain_dep ⟨i, hi, hix, hiy⟩ := hy
    obtain_dep ⟨j, hj, hjx, hjy'⟩ := hy'
    have same := (pattern i j hi hj).mp ⟨x, hix, hjx⟩
    obtain_dep ⟨v, hiv, hjv⟩ := same
    have hyv := (fn0_function_l (ZF.modelsKP Z) right).1.2 i y v hiy hiv
    have hy'v := (fn0_function_l (ZF.modelsKP Z) right).1.2 j y' v hjy' hjv
    exact hyv.trans hy'v.symm
  case bound =>
    intro x y _ h
    obtain_dep ⟨i, _hi, _hix, hiy⟩ := h
    exact (right.bound_l hiy).2
  have read x y : Rd_entry_d x y ψ ↔ M.mem x U ∧
      ∃ i, M.mem i ω ∧ Rd_entry_d i x e ∧ Rd_entry_d i y f := by
    constructor
    · intro hxy
      obtain_dep ⟨hx, i, hi, hix, hiy⟩ := (graph x y).mp hxy
      exact ⟨hx, i, hi, hix, hiy⟩
    · rintro ⟨hx, i, hi, hix, hiy⟩
      exact (graph x y).mpr ⟨hx, i, hi, hix, hiy⟩
  refine ⟨ψ, ⟨⟨fn, ?_⟩, ?_⟩, read⟩
  · intro x x' y xy x'y
    obtain_dep ⟨_, i, hi, hix, hiy⟩ := (read x y).mp xy
    obtain_dep ⟨_, j, hj, hjx, hjy⟩ := (read x' y).mp x'y
    have same := (pattern i j hi hj).mpr ⟨y, hiy, hjy⟩
    obtain_dep ⟨v, hiv, hjv⟩ := same
    have hxv := (fn0_function_l (ZF.modelsKP Z) left).1.2 i x v hix hiv
    have hx'v := (fn0_function_l (ZF.modelsKP Z) left).1.2 j x' v hjx hjv
    exact hxv.trans hx'v.symm
  · intro y hy
    obtain_dep ⟨i, hi, hiy⟩ := (right_onto y).mp hy
    obtain_dep ⟨x, hx, hix⟩ := left.2.1 i hi
    exact ⟨x, hx, (read x y).mpr ⟨hx, i, hi, hix, hiy⟩⟩

/-- If both enumerations name the same low ordinal at the same index, the
    constructed map fixes it.  This is the paper's clause (i) on the common
    initial segment. -/
theoremₛ jrw_enumeration_map_fixed_l
    {ω U e f ψ α : M.Domain}
    (left : Fn0_d ω U e)
    (read : ∀ x y, Rd_entry_d x y ψ ↔ M.mem x U ∧
      ∃ i, M.mem i ω ∧ Rd_entry_d i x e ∧ Rd_entry_d i y f)
    {i : M.Domain} (hi : M.mem i ω)
    (hαe : Rd_entry_d i α e) (hαf : Rd_entry_d i α f) :
    Rd_entry_d α α ψ := by
  exact (read α α).mpr ⟨(left.bound_l hαe).2, i, hi, hαe, hαf⟩

/-- Internal composition produces the actual transported finite support.  The
    PairMember composition read supplies input membership and an intermediate
    point; those data are packaged into the correctly oriented `Cp0_d` graph. -/
theoremₛ jrw_transport_finite_support_l
    {m U V a ψ : M.Domain}
    (ha : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) a m U)
    (hψ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) ψ U V) :
    ∃ a', M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) a' m V ∧ Cp0_d m U V a ψ a' := by
  obtain_dep ⟨a', ha', read⟩ := ZF.exists_compositionFunction Z (kp_pair_l (ZF.modelsKP Z)) ha hψ
  refine ⟨a', ha', fn0_of_function_l (ZF.modelsKP Z) ha', ?_⟩
  intro i hi
  obtain_dep ⟨z, hz, hiz⟩ := ha'.2.2 i hi
  obtain_dep ⟨_hi, w, hiw, hwz⟩ := (read i z).mp hiz
  exact ⟨w, ha.output_mem_of_pairMember hiw, z,
    hψ.output_mem_of_pairMember hwz, hiw, hwz, hiz⟩

/-- The composition certificate is read coordinate by coordinate on the actual
    enumerated support tuple.  The input membership is retained, and the
    intermediate point is the source coordinate sent to the target coordinate. -/
theoremₛ jrw_support_transport_coordinates_l
    {m U V a ψ a' : M.Domain}
    (ha : Fn0_d m U a)
    (hψ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) ψ U V)
    (comp : Cp0_d m U V a ψ a') :
    ∀ i z, Rd_entry_d i z a' ↔ M.mem i m ∧
      ∃ w, Rd_entry_d i w a ∧ Rd_entry_d w z ψ := by
  intro i z
  constructor
  · intro hiz
    have hi : M.mem i m := (comp.1.bound_l hiz).1
    obtain_dep ⟨w, _hw, x, _hx, hiw, hwx, hix⟩ := comp.2 i hi
    have hxz : x = z := (fn0_function_l (ZF.modelsKP Z) comp.1).1.2 i x z hix hiz
    subst x
    exact ⟨hi, w, hiw, hwx⟩
  · rintro ⟨hi, w, hiw, hwz⟩
    obtain_dep ⟨w', _hw', x, _hx, hiw', hw'x, hix⟩ := comp.2 i hi
    have hww' : w' = w := (fn0_function_l (ZF.modelsKP Z) ha).1.2 i w' w hiw' hiw
    subst w'
    have hxz : x = z := (hψ).1.2 w x z hw'x hwz
    subst x
    exact hix

/-- Extensional form of `Y' = X ∩ cutoff`. -/
set_predicate Jrw_restricted_image_d / jrw_restricted_image_m
    (cutoff x y) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∀ z, z ∈ y ↔ z ∈ x ∧ z ∈ cutoff⟫

/-- Actual finite-query data used by the typical-object step.  The support and
    measured-set enumerations are internal function graphs.  `query_bits` is
    the constant query pattern on the paper's `S₃`; `restricted_image` is the
    extender-image equality obtained on `S₄`.  Neither field is the typical
    object law itself. -/
structure Jrw_finite_query_table_d
    (ω U V ψ Arity Supports Supports' Measures Measures' Images Images'
      sigma sigma' cutoff A A' X X' Y Y' : M.Domain) : Prop where
  witness_map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) ψ U V
  arity : Fn0_d ω ω Arity
  supports : Fn0_d ω Supports A
  supports_target : Fn0_d ω Supports' A'
  measures : Fn0_d ω Measures X
  measures_target : Fn0_d ω Measures' X'
  images : Fn0_d ω Images Y
  images_target : Fn0_d ω Images' Y'
  support_left : ∀ n m a, Rd_entry_d n m Arity → Rd_entry_d n a A →
    Fn0_d m U a
  support_right : ∀ n m a', Rd_entry_d n m Arity → Rd_entry_d n a' A' →
    Fn0_d m V a'
  support_transport : ∀ n m a a',
    Rd_entry_d n m Arity → Rd_entry_d n a A → Rd_entry_d n a' A' →
    Cp0_d m U V a ψ a'
  image_left : ∀ k x y, Rd_entry_d k x X → Rd_entry_d k y Y →
    Ev_image_d (kp_pair_l (ZF.modelsKP Z)) sigma x y
  image_right : ∀ k x' y', Rd_entry_d k x' X' → Rd_entry_d k y' Y' →
    Ev_image_d (kp_pair_l (ZF.modelsKP Z)) sigma' x' y'
  query_bits : ∀ n k a a' y y',
    Rd_entry_d n a A → Rd_entry_d n a' A' →
    Rd_entry_d k y Y → Rd_entry_d k y' Y' →
    (M.mem a y ↔ M.mem a' y')
  restricted_image : ∀ k x y y',
    Rd_entry_d k x X → Rd_entry_d k y Y → Rd_entry_d k y' Y' →
    Jrw_restricted_image_d cutoff x y'
  support_below_cutoff : ∀ n m a a',
    Rd_entry_d n m Arity → Rd_entry_d n a A → Rd_entry_d n a' A' →
    M.mem a' cutoff

/-- The actual support transport is available for every enumerated query. -/
theoremₛ Jrw_finite_query_table_d.support_coordinates_l
    {ω U V ψ Arity Supports Supports' Measures Measures' Images Images'
      sigma sigma' cutoff A A' X X' Y Y' : M.Domain}
    (table : Jrw_finite_query_table_d
      Z ω U V ψ Arity Supports Supports' Measures Measures' Images Images'
      sigma sigma' cutoff A A' X X' Y Y')
    {n m a a' : M.Domain}
    (hnm : Rd_entry_d n m Arity)
    (ha : Rd_entry_d n a A) (ha' : Rd_entry_d n a' A') :
    ∀ i z, Rd_entry_d i z a' ↔ M.mem i m ∧
      ∃ w, Rd_entry_d i w a ∧ Rd_entry_d w z ψ := by
  exact jrw_support_transport_coordinates_l Z
    (table.support_left n m a hnm ha) table.witness_map
    (table.support_transport n m a a' hnm ha ha')

/-- For actual enumerated supports and measured sets, equality of query bits
    plus the restricted extender-image equality gives the paper's typical
    object law.  The reverse implication also uses that the transported
    support lies below the cut. -/
theoremₛ Jrw_finite_query_table_d.typical_object_law
    {ω U V ψ Arity Supports Supports' Measures Measures' Images Images'
      sigma sigma' cutoff A A' X X' Y Y' : M.Domain}
    (table : Jrw_finite_query_table_d
      Z ω U V ψ Arity Supports Supports' Measures Measures' Images Images'
      sigma sigma' cutoff A A' X X' Y Y')
    {n k a a' x y y' : M.Domain}
    (ha : Rd_entry_d n a A) (ha' : Rd_entry_d n a' A')
    (hx : Rd_entry_d k x X) (hy : Rd_entry_d k y Y) (hy' : Rd_entry_d k y' Y') :
    M.mem a y ↔ M.mem a' x := by
  have hn : M.mem n ω := (table.supports.bound_l ha).1
  obtain_dep ⟨m, _hm, hnm⟩ := table.arity.2.1 n hn
  have hcut := table.support_below_cutoff n m a a' hnm ha ha'
  have hbit := table.query_bits n k a a' y y' ha ha' hy hy'
  have hrestrict := table.restricted_image k x y y' hx hy hy'
  constructor
  · intro hay
    exact ((hrestrict a').mp (hbit.mp hay)).1
  · intro ha'x
    exact hbit.mpr ((hrestrict a').mpr ⟨ha'x, hcut⟩)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
