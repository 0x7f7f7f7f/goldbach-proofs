import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Adeles
open AlgebraicCurve Topology Filter
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F : Type} [Field F] (v : Place F)

theorem localValue (a : F) : Valued.v (embedLocal v a) = v.val.valuation a := by
  change Valued.v (↑(WithVal.toVal v.val.valuation a) : LocalField v) = _
  rw [Valued.valuedCompletion_apply]
  rfl

def integralAdeles (F : Type) [Field F] : AddSubgroup (Adeles F) :=
  { add_mem' := fun hx hy w => add_mem (hx w) (hy w)
    carrier := {x | ∀ w : Place F, x w ∈ LocalIntegers w}
    zero_mem' := fun _ => zero_mem _
    neg_mem' := fun hx w => neg_mem (hx w) }

def evalAtPlace : Adeles F →+ LocalField v where
  toFun x := x v
  map_zero' := rfl
  map_add' _ _ := rfl

def smallAdeles : AddSubgroup (Adeles F) :=
  integralAdeles F ⊓ ((Valued.v (R := LocalField v)).restrict.ltAddSubgroup 1).comap (evalAtPlace v)

theorem smallIsOpen : IsOpen (smallAdeles v : Set (Adeles F)) := by
  have hc : Continuous (evalAtPlace v) := RestrictedProduct.continuous_eval v
  have hi : IsOpen (integralAdeles F : Set (Adeles F)) :=
    RestrictedProduct.isOpen_forall_mem (R := LocalField) (A := fun w : Place F => (LocalIntegers w : Set (LocalField w)))
      (fun _ => Valued.isOpen_valuationSubring _)
  exact hi.inter ((Valued.isOpen_ball (LocalField v) 1).preimage hc)

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem diagonalSmall (a : F) (ha : globalDiagonal k a ∈ smallAdeles v) : a = 0 := by
  let _ : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let _ : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsDiscreteValuationRing v.val := v.property
  let w := asCurvePlace k v.val
  obtain ⟨t,htr,hfd,hsep⟩ := coordinateFromLocalParameter w
  have _ := AlgebraicCurve.isCurveOver_of_transcendental htr hfd hsep
  have hv : ∀ u : Place F, a ∈ u.val := by
    intro u
    have hu : Valued.v (embedLocal u a) ≤ 1 := ha.1 u
    rwa [localValue, u.val.valuation_le_one_iff] at hu
  have hz : a ∈ LSpace (0 : Divisor k F) := by
    refine mem_lSpace_iff_ord.mpr (Or.inr fun u => ?_)
    simpa using u.ord_nonneg_of_mem (hv ⟨u.toValuationSubring, inferInstance⟩)
  have hl : Valued.v.restrict (embedLocal v a) < 1 := ha.2
  rw [Valuation.restrict_lt_one_iff, localValue] at hl
  have hm := (v.val.valuation_lt_one_iff ⟨a,hv v⟩).mpr hl
  exact ((w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos (hv v)).mp hm).elim id (noPositiveOrder hz w)

include v in
theorem diagonalDiscrete :
    DiscreteTopology (globalDiagonal k (F := F)).toAddMonoidHom.range := by
  apply discreteTopology_of_isOpen_singleton_zero
  have h : ({0} : Set (globalDiagonal k (F := F)).toAddMonoidHom.range) =
      Subtype.val ⁻¹' (smallAdeles v : Set (Adeles F)) := by
    ext x
    constructor
    · rintro rfl
      exact (smallAdeles v).zero_mem
    · obtain ⟨a,ha⟩ := x.property
      intro hx
      change x.val ∈ smallAdeles v at hx
      rw [← ha] at hx
      have hh := diagonalSmall v k a hx
      subst a
      exact Subtype.ext (ha.symm.trans (map_zero _))
  rw [h]
  exact (smallIsOpen v).preimage continuous_subtype_val

include k in
omit [FunctionField k F] in
theorem nonzeroSmall [DecidableEq (Place F)] : ∃ x ∈ smallAdeles v, x ≠ 0 := by
  let _ : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  have _ : IsDiscreteValuationRing v.val := v.property
  let w := asCurvePlace k v.val
  obtain ⟨t,ht⟩ := w.exists_ord_eq_one
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hm := (w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos
    (w.mem_of_ord_nonneg ht0 (by omega))).mpr (Or.inr (by omega))
  have hl : Valued.v (embedLocal v t) < 1 := by
    rw [localValue]
    exact (w.toValuationSubring.valuation_lt_one_iff _).mp hm
  let x := singleLocal v (embedLocal v t)
  have he : x v = embedLocal v t := singleLocal_at v _
  refine ⟨x, ⟨?_,?_⟩, ?_⟩
  · intro u
    by_cases h : u = v
    · subst u; rw [he]; exact hl.le
    · rw [show x u = 0 from singleLocal_other v _ h]; exact zero_mem _
  · change Valued.v.restrict (x v) < 1
    rwa [he, Valuation.restrict_lt_one_iff]
  · intro hz
    rw [hz] at he
    exact ht0 ((embedLocal v).injective ((he.symm).trans (map_zero _).symm))

include v in
theorem openSubgroupBetween [DecidableEq (Place F)] :
    ∃ H : AddSubgroup (Adeles F), IsOpen (H : Set (Adeles F)) ∧
      (globalDiagonal k).toAddMonoidHom.range ≤ H ∧ H ≠ ⊤ := by
  obtain ⟨x,hx,hne⟩ := nonzeroSmall v k
  obtain ⟨w,hw⟩ : ∃ w, x w ≠ 0 := by
    by_contra! h
    exact hne (RestrictedProduct.ext _ _ h)
  let r := Units.mk0 (Valued.v.restrict (x w)) (Valued.v.restrict.ne_zero_iff.mpr hw)
  let U := smallAdeles v ⊓ ((Valued.v (R := LocalField w)).restrict.ltAddSubgroup r).comap (evalAtPlace w)
  have hu : IsOpen (U : Set (Adeles F)) := (smallIsOpen v).inter
    ((Valued.isOpen_ball (LocalField w) r.val).preimage (show Continuous (evalAtPlace w) from
      RestrictedProduct.continuous_eval w))
  let D := (globalDiagonal k (F := F)).toAddMonoidHom.range
  refine ⟨D ⊔ U, AddSubgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset
    (hu.mem_nhds U.zero_mem) (show U ≤ D ⊔ U from le_sup_right)), le_sup_left, ?_⟩
  intro ht
  have hmem : x ∈ D ⊔ U := ht.symm ▸ AddSubgroup.mem_top x
  obtain ⟨_,⟨a,rfl⟩,z,hz,haz⟩ := AddSubgroup.mem_sup.mp hmem
  have hb : globalDiagonal k a ∈ smallAdeles v :=
    (eq_sub_of_add_eq haz).symm ▸ (smallAdeles v).sub_mem hx hz.1
  have ha := diagonalSmall v k a hb
  subst a
  rw [map_zero, zero_add] at haz
  subst z
  exact lt_irrefl (Valued.v.restrict (x w)) hz.2


end
end ResearchSupport.Defs.Ramanujan
