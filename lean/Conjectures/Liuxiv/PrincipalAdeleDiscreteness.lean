import Conjectures.Liuxiv.FunctionFieldIdeleTopology

/-!
# Principal adeles and ideles are closed and discrete

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(1),(7),(8), pp. 7, 9.
For the adelic quotient we treat the additive group
and the multiplicative group only, including all places above infinity.
We also prove finiteness and principal translation invariance of the
spaces cut out by a simultaneous adelic bound.
-/

noncomputable section

namespace Liuxiv.PrincipalAdeleDiscreteness
open FunctionFieldIdeleTopology

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

/-- A nonconstant has a pole. Separate it from the integral closure of k
    by a valuation subring, then use finiteness of k to get a place. -/
theorem exists_pole (h : IsGlobalFunctionField k F) (x : F)
    (hx : x ∉ Set.range (algebraMap k F)) :
    ∃ v : GlobalFunctionFieldPlace k F, x ∉ v.valSubring := by
  have hn : x ∉ (integralClosure k F).toSubring :=
    fun hi => hx (h.2.2.2 x (show IsIntegral k x from hi).isAlgebraic)
  obtain ⟨B, _, hb⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  have hB : B ≠ ⊤ := by
    intro he
    apply hb
    rw [he]
    trivial
  have : Finite k := h.1
  exact ⟨⟨B, hB, by infer_instance⟩, hb⟩

theorem all_integral_iff (h : IsGlobalFunctionField k F) (x : F) :
    (∀ v : GlobalFunctionFieldPlace k F, x ∈ v.valSubring) ↔ x ∈ Set.range (algebraMap k F) := by
  constructor
  · intro hx
    by_contra hn
    obtain ⟨v, hv⟩ := exists_pole h x hn
    exact hv (hx v)
  · rintro ⟨a, rfl⟩ v
    exact v.valSubring.algebraMap_mem_of_isTrivialOn a

theorem principal_integral_iff (h : IsGlobalFunctionField k F) (x : F) :
    diagonalEmbedding h x ∈ Set.range (integralAdelesHom k F) ↔
      x ∈ Set.range (algebraMap k F) :=
  (diagonal_mem_range_iff h x).trans (all_integral_iff h x)

abbrev constantUnits (k F : Type*) [Field k] [Field F] [Algebra k F] : kˣ →* Fˣ :=
  Units.map (algebraMap k F).toMonoidHom

theorem principal_unit_integral_iff (h : IsGlobalFunctionField k F) (x : Fˣ) :
    diagonalUnitsEmbedding h x ∈ integralUnits k F ↔ x ∈ Set.range (constantUnits k F) := by
  rw [mem_integralUnits]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := (principal_integral_iff h x.val).mp hx.1
    have h0 : a ≠ 0 := by
      rintro rfl
      exact x.ne_zero (ha.symm.trans (map_zero _))
    exact ⟨Units.mk0 a h0, Units.ext ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(principal_integral_iff h _).mpr ⟨a.val, rfl⟩,
      (principal_integral_iff h _).mpr ⟨a.inv, rfl⟩⟩

def principalAdeles (h : IsGlobalFunctionField k F) : AddSubgroup (FunctionFieldAdeleRing k F) :=
  (diagonalEmbedding h).toAddMonoidHom.range

def principalIdeles (h : IsGlobalFunctionField k F) : Subgroup (FunctionFieldAdeleRing k F)ˣ :=
  (diagonalUnitsEmbedding h).range

theorem integral_principalAdeles (h : IsGlobalFunctionField k F) :
    (principalAdeles h : Set (FunctionFieldAdeleRing k F)) ∩ Set.range (integralAdelesHom k F) =
      Set.range (fun a : k => diagonalEmbedding h (algebraMap k F a)) := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨a, rfl⟩ := (principal_integral_iff h y).mp hy
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨algebraMap k F a, rfl⟩, (principal_integral_iff h _).mpr ⟨a, rfl⟩⟩

theorem integral_principalIdeles (h : IsGlobalFunctionField k F) :
    (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ) ∩
      (integralUnits k F : Set (FunctionFieldAdeleRing k F)ˣ) =
        Set.range (fun a : kˣ => diagonalUnitsEmbedding h (constantUnits k F a)) := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨a, rfl⟩ := (principal_unit_integral_iff h y).mp hy
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨constantUnits k F a, rfl⟩, (principal_unit_integral_iff h _).mpr ⟨a, rfl⟩⟩

private theorem isolated {X : Type*} [TopologicalSpace X] [T1Space X] {D A : Set X}
    (hA : IsOpen A) (hf : (D ∩ A).Finite) (x : D) (hx : x.val ∈ A) :
    IsOpen ({x} : Set D) := by
  have hU : IsOpen (Subtype.val ⁻¹' A : Set D) := hA.preimage continuous_subtype_val
  apply isOpen_singleton_of_finite_mem_nhds x (hU.mem_nhds hx)
  exact (hf.preimage (Subtype.val_injective.injOn (s := _))).subset
    fun y hy => ⟨y.property, hy⟩

theorem principalAdeles_discrete (h : IsGlobalFunctionField k F) :
    DiscreteTopology (principalAdeles h) := by
  have : Finite k := h.1
  apply discreteTopology_of_isOpen_singleton_zero
  refine isolated (D := ↑(principalAdeles h)) (isOpen_range_integralAdelesHom k F) ?_ 0 ?_
  · rw [integral_principalAdeles]
    exact Set.finite_range _
  · exact ⟨0, map_zero _⟩

theorem principalIdeles_discrete (h : IsGlobalFunctionField k F) :
    DiscreteTopology (principalIdeles h) := by
  have : Finite k := h.1
  apply discreteTopology_of_isOpen_singleton_one
  refine isolated (D := ↑(principalIdeles h)) (integralUnits_open k F) ?_ 1 ?_
  · rw [integral_principalIdeles]
    exact Set.finite_range _
  · exact (integralUnits k F).one_mem

theorem principalAdeles_closed (h : IsGlobalFunctionField k F) :
    IsClosed (principalAdeles h : Set (FunctionFieldAdeleRing k F)) := by
  have := principalAdeles_discrete h
  exact AddSubgroup.isClosed_of_discreteTopology

theorem principalIdeles_closed (h : IsGlobalFunctionField k F) :
    IsClosed (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ) := by
  have := principalIdeles_discrete h
  exact Subgroup.isClosed_of_discreteTopology

theorem finite_principalAdeles_in_compact (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)} (hC : IsCompact C) :
    (C ∩ (principalAdeles h : Set (FunctionFieldAdeleRing k F))).Finite := by
  apply (hC.inter_right (principalAdeles_closed h)).finite
  exact (isDiscrete_iff_discreteTopology.mpr (principalAdeles_discrete h)).mono Set.inter_subset_right

theorem finite_principalIdeles_in_compact (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)ˣ} (hC : IsCompact C) :
    (C ∩ (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ)).Finite := by
  apply (hC.inter_right (principalIdeles_closed h)).finite
  exact (isDiscrete_iff_discreteTopology.mpr (principalIdeles_discrete h)).mono Set.inter_subset_right

/-- A compact set contains the diagonal images of only finitely many scalars. -/
theorem finite_diagonal_preimage (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)} (hC : IsCompact C) :
    (diagonalEmbedding h ⁻¹' C).Finite := by
  have hi := (finite_principalAdeles_in_compact h hC).preimage
    (diagonalEmbedding_injective h).injOn
  exact hi.subset fun x hx => ⟨hx, ⟨x, rfl⟩⟩

/-- A compact set of ideles contains only finitely many principal ideles. -/
theorem finite_diagonalUnits_preimage (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)ˣ} (hC : IsCompact C) :
    (diagonalUnitsEmbedding h ⁻¹' C).Finite := by
  have hi := (finite_principalIdeles_in_compact h hC).preimage
    (diagonalUnitsEmbedding_injective h).injOn
  exact hi.subset fun x hx => ⟨hx, ⟨x, rfl⟩⟩

/-- Only finitely many translates of a compact set by principal ideles
can meet a second compact set. -/
theorem finite_meeting_translates (h : IsGlobalFunctionField k F)
    {C D : Set (FunctionFieldAdeleRing k F)ˣ} (hC : IsCompact C) (hD : IsCompact D) :
    {x : Fˣ | ∃ y ∈ C, diagonalUnitsEmbedding h x * y ∈ D}.Finite := by
  have hd : IsCompact ((fun z => z.1 * z.2⁻¹) ''
      (D ×ˢ C : Set ((FunctionFieldAdeleRing k F)ˣ × (FunctionFieldAdeleRing k F)ˣ))) :=
    (hD.prod hC).image (continuous_fst.mul continuous_snd.inv)
  apply (finite_diagonalUnits_preimage h hd).subset
  rintro x ⟨y, hy, hx⟩
  exact ⟨(diagonalUnitsEmbedding h x * y, y), ⟨hx, hy⟩, mul_inv_cancel_right _ _⟩

theorem finite_meeting_add_translates (h : IsGlobalFunctionField k F)
    {C D : Set (FunctionFieldAdeleRing k F)} (hC : IsCompact C) (hD : IsCompact D) :
    {x : F | ∃ y ∈ C, diagonalEmbedding h x + y ∈ D}.Finite := by
  have hd : IsCompact ((fun z => z.1 - z.2) ''
      (D ×ˢ C : Set (FunctionFieldAdeleRing k F × FunctionFieldAdeleRing k F))) :=
    (hD.prod hC).image (continuous_fst.sub continuous_snd)
  apply (finite_diagonal_preimage h hd).subset
  rintro x ⟨y, hy, hx⟩
  exact ⟨(diagonalEmbedding h x + y, y), ⟨hx, hy⟩, add_sub_cancel_right _ _⟩

variable (h : IsGlobalFunctionField k F) (a b : (FunctionFieldAdeleRing k F)ˣ)

/-- Rational functions satisfying a simultaneous adelic bound. When
a represents D, the condition is div(x) + D ≥ 0 for nonzero x. -/
def boundedSpace : Submodule k F := by
  refine Submodule.ofLinearComb
    {x | a.val * diagonalEmbedding h x ∈ Set.range (integralAdelesHom k F)} ?_ ?_
  · refine ⟨0, 0, ?_⟩
    rw [map_zero, map_zero, mul_zero]
  · rintro x ⟨u, hu⟩ y ⟨w, hw⟩ c d
    obtain ⟨r, hr⟩ := (principal_integral_iff h _).2 ⟨c, rfl⟩
    obtain ⟨s, hs⟩ := (principal_integral_iff h _).2 ⟨d, rfl⟩
    refine ⟨r * u + s * w, ?_⟩
    rw [RingHom.map_add, RingHom.map_mul, RingHom.map_mul, hr, hu, hs, hw,
      Algebra.smul_def, Algebra.smul_def, RingHom.map_add, RingHom.map_mul,
      RingHom.map_mul, mul_add, mul_left_comm a.val,
      mul_left_comm a.val (diagonalEmbedding h (algebraMap k F d))]

theorem mem_boundedSpace (x : F) :
    x ∈ boundedSpace h a ↔ ∀ v : GlobalFunctionFieldPlace k F,
      a.val v * algebraMap F v.localField x ∈ v.localIntegers :=
  mem_range_integralAdelesHom k F _

theorem boundedSpace_finite : (boundedSpace h a : Set F).Finite := by
  have hc := (isCompact_range_integralAdelesHom h).image
    (continuous_const.mul continuous_id : Continuous fun z => a.inv * z)
  apply (finite_diagonal_preimage h hc).subset
  intro x hx
  refine ⟨a.val * diagonalEmbedding h x, hx, ?_⟩
  change a.inv * (a.val * diagonalEmbedding h x) = _
  rw [← mul_assoc, a.inv_val, one_mul]

theorem boundedSpace_finiteDimensional : FiniteDimensional k (boundedSpace h a) := by
  have : Finite (boundedSpace h a) := (boundedSpace_finite h a).to_subtype
  exact Module.Finite.of_finite

theorem boundedSpace_one :
    boundedSpace h 1 = Submodule.span k {(1 : F)} := by
  ext x
  change (1 : FunctionFieldAdeleRing k F) * diagonalEmbedding h x ∈
    Set.range (integralAdelesHom k F) ↔ _
  rw [one_mul, principal_integral_iff, Submodule.mem_span_singleton]
  simp only [Algebra.smul_def, mul_one, Set.mem_range]

theorem boundedSpace_one_finrank : Module.finrank k (boundedSpace h 1) = 1 := by
  rw [boundedSpace_one, finrank_span_singleton one_ne_zero]

/-- Comparison works for arbitrary ideles, without a chosen splitting of orders. -/
theorem boundedSpace_mono (hab : (b / a).val ∈ Set.range (integralAdelesHom k F)) :
    boundedSpace h a ≤ boundedSpace h b := by
  rintro x ⟨u, hu⟩
  obtain ⟨v, hv⟩ := hab
  refine ⟨v * u, ?_⟩
  rw [map_mul, hv, hu, ← mul_assoc, ← Units.val_mul, div_mul_cancel]

theorem boundedSpace_eq_of_unit (hab : b / a ∈ integralUnits k F) :
    boundedSpace h a = boundedSpace h b := by
  have hp := (mem_integralUnits k F _).1 hab
  exact le_antisymm (boundedSpace_mono h a b hp.1)
    (boundedSpace_mono h b a (by rw [← inv_div]; exact hp.2))

theorem mem_principal_translate (c : Fˣ) (x : F) :
    x ∈ boundedSpace h (a * diagonalUnitsEmbedding h c) ↔
      c.val * x ∈ boundedSpace h a := by
  rw [mem_boundedSpace, mem_boundedSpace]
  apply forall_congr'
  intro v
  change (a.val v * algebraMap F v.localField c.val) * _ ∈ _ ↔ _
  rw [mul_assoc, map_mul]

/-- Translation by a principal idele does not change the dimension. -/
def translateEquiv (c : Fˣ) :
    boundedSpace h (a * diagonalUnitsEmbedding h c) ≃ₗ[k] boundedSpace h a where
  toFun x := ⟨c.val * x.val, (mem_principal_translate h a c _).1 x.property⟩
  invFun y := ⟨c.inv * y.val, (mem_principal_translate h a c _).2 (by
    rw [← mul_assoc, c.val_inv, one_mul]; exact y.property)⟩
  left_inv x := Subtype.ext (by change c.inv * (c.val * x.val) = _; rw [← mul_assoc, c.inv_val, one_mul])
  right_inv y := Subtype.ext (by change c.val * (c.inv * y.val) = _; rw [← mul_assoc, c.val_inv, one_mul])
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' r x := Subtype.ext (mul_smul_comm _ _ _)

theorem finrank_principal_translate (c : Fˣ) :
    Module.finrank k (boundedSpace h (a * diagonalUnitsEmbedding h c)) =
      Module.finrank k (boundedSpace h a) :=
  (translateEquiv h a c).finrank_eq

theorem finrank_principal (c : Fˣ) :
    Module.finrank k (boundedSpace h (diagonalUnitsEmbedding h c)) = 1 := by
  have e := finrank_principal_translate h 1 c
  rw [one_mul] at e
  exact e.trans (boundedSpace_one_finrank h)

end Liuxiv.PrincipalAdeleDiscreteness
end
