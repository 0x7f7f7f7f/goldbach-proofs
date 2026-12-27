import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.PlaceWeil
/- EDGE II line 142, geometric fibers, and IV C3. -/
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open Field IntermediateField IsLocalRing
variable {k L F : Type} [Field k] [Finite k] [Field L] [Algebra k L]
  [Field F] [Algebra F L] (A : ValuationSubring L)

theorem val_constant {x : L} (h : IsAlgebraic k x) (hx : x ≠ 0) : A.valuation x = 1 := by
  let K := IntermediateField.adjoin k ({x} : Set L)
  have : FiniteDimensional k K := IntermediateField.adjoin.finiteDimensional h.isIntegral
  let := Fintype.ofFinite k
  let := Module.fintypeOfFintype (Module.finBasis k K)
  let y : K := ⟨x,IntermediateField.mem_adjoin_simple_self k x⟩
  have hy : y ≠ 0 := fun e => hx (congrArg (fun z : K => z.val) e)
  have hm : x ^ (Fintype.card K - 1) = 1 := by
    exact congrArg (fun z : K => z.val) (FiniteField.pow_card_sub_one_eq_one y hy)
  have hn : Fintype.card K - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  apply (pow_eq_one_iff_of_nonneg (show 0 ≤ A.valuation x from zero_le) hn).mp
  rw [← map_pow,hm,map_one]

theorem constant_mem {x : L} (h : IsAlgebraic k x) : x ∈ A := by
  by_cases hx : x = 0
  · exact hx.symm ▸ A.zero_mem
  · rw [← A.valuation_le_one_iff,val_constant A h hx]

theorem constant_residue_injective {x y : A} (hx : IsAlgebraic k (x : L))
    (hy : IsAlgebraic k (y : L)) (e : residue A x = residue A y) : x = y := by
  by_contra ne
  have h : x-y ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff,map_sub,e,sub_self]
  have lt := (A.valuation_lt_one_iff _).mp h
  have hn : ((x-y : A) : L) ≠ 0 := fun he => sub_ne_zero.mpr ne (Subtype.ext he)
  exact lt.ne (val_constant A (hx.sub hy) hn)

variable [Algebra k F] [IsScalarTower k F L]
theorem inertia_constants (g : A.inertiaSubgroup F) {x : L} (h : IsAlgebraic k x) :
    g.val.val x = x := by
  let y : A := ⟨x,constant_mem A h⟩
  have e : residue A (g.val • y) = residue A y := by
    rw [ResidueField.residue_smul]
    have he : MulSemiringAction.toRingAut (A.decompositionSubgroup F) (ResidueField A)
      g.val = 1 := g.property
    exact DFunLike.congr_fun he (residue A y)
  have hx : IsAlgebraic k ((g.val • y : A) : L) := h.algHom (g.val.val.toAlgHom.restrictScalars k)
  exact congrArg (fun t : A => t.val) (constant_residue_injective A hx h e)


end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open Field IntermediateField
variable (k : Type) [Field k] [Finite k] (F : Type) [Field F] [Algebra k F]
  {L : Type} [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  (A : ValuationSubring L)

abbrev constantExtension (M : Type) [Field M] [Algebra k M] [Algebra F M] :=
  IntermediateField.adjoin F {x : M | IsAlgebraic k x}

theorem inertia_fixed (g : A.inertiaSubgroup F) (x : constantExtension k F L) :
    g.val.val x.val = x.val := by
  let E := constantExtension k F L
  have h : g.val.val.toAlgHom.comp E.val = E.val :=
    IntermediateField.adjoin_algHom_ext F fun _ hx => inertia_constants A g (k := k) hx
  exact DFunLike.congr_fun h x

def inertiaOver : A.inertiaSubgroup F →* (L ≃ₐ[constantExtension k F L] L) where
  toFun g :=
    { g.val.val.toRingEquiv with
      commutes' := fun x => inertia_fixed k F A g x }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

theorem inertiaOver_injective : Function.Injective (inertiaOver k F A) := by
  intro g h e
  apply Subtype.ext
  apply Subtype.ext
  apply AlgEquiv.ext
  exact fun x => DFunLike.congr_fun e x

variable [IsAlgClosure F L]

def closureIdentification :
    L ≃ₐ[constantExtension k F L] AlgebraicClosure (constantExtension k F L) := by
  let E := constantExtension k F L
  have : IsAlgClosure E L :=
    { isAlgClosed := IsAlgClosure.isAlgClosed F
      isAlgebraic := inferInstance }
  exact IsAlgClosure.equiv E L (AlgebraicClosure E)

def geometricInertia :
    A.inertiaSubgroup F →* absoluteGaloisGroup (constantExtension k F L) :=
  (closureIdentification k F).autCongr.toMonoidHom.comp (inertiaOver k F A)

theorem geometricInertia_injective : Function.Injective (geometricInertia k F A) :=
  (closureIdentification k F).autCongr.injective.comp (inertiaOver_injective k F A)


end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open Field IntermediateField Topology Filter
variable {D K L : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [Field K] [Field L] [Algebra K L]

theorem continuous_on_galois (f : D →* (L ≃ₐ[K] L))
    (h : ∀ x, {g : D | f g x = x} ∈ 𝓝 1) : Continuous f := by
  apply continuous_of_continuousAt_one f
  rw [ContinuousAt,map_one]
  intro t ht
  obtain ⟨M,hM,he⟩ := (krullTopology_mem_nhds_one_iff K L t).mp ht
  let b := Module.finBasis K M
  have hfix : ∀ᶠ g : D in 𝓝 1, ∀ i, f g (b i).val = (b i).val :=
    eventually_all.mpr fun i => h (b i).val
  apply Filter.mem_of_superset hfix
  intro g hg
  apply he
  rw [SetLike.mem_coe,IntermediateField.mem_fixingSubgroup_iff]
  have eq : (f g).toLinearMap.comp M.val.toLinearMap = M.val.toLinearMap :=
    b.ext fun i => hg i
  exact fun x hx => DFunLike.congr_fun eq ⟨x,hx⟩

variable (k : Type) [Field k] [Finite k] (F : Type) [Field F] [Algebra k F]
  [Algebra k L] [Algebra F L] [IsScalarTower k F L] [IsAlgClosure F L]
  (A : ValuationSubring L)

theorem continuous_geometricInertia : Continuous (geometricInertia k F A) := by
  apply continuous_on_galois
  intro x
  let E := closureIdentification (L := L) k F
  let y := E.symm x
  have op : IsOpen {g : A.inertiaSubgroup F | g.val.val y = y} :=
    (stabilizer_isOpen_of_isIntegral (K := F) y).preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  apply Filter.mem_of_superset (op.mem_nhds (x := 1) (show (1 : A.inertiaSubgroup F).val.val y = y from rfl))
  intro g hg
  change E (g.val.val y) = x
  exact (congrArg E hg).trans (E.apply_symm_apply x)


end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
namespace ResearchSupport.Defs.Ramanujan.C3.LegGeometry
noncomputable section
open Field IntermediateField IsLocalRing
variable {k : Type} [Field k] [Finite k] {F : Type} [Field F] [Algebra k F]
  {v : Place F} (p : PlaceLift v)

theorem inverse_frob_constants {x : AlgebraicClosure F} (h : IsAlgebraic k x) :
    (p.frob⁻¹).val x = x ^ Nat.card (ResidueField v.val) := by
  let y : p.A := ⟨x,constant_mem p.A h⟩
  let q := Nat.card (ResidueField v.val)
  have e : residue p.A (p.frob⁻¹ • y) = residue p.A (y ^ q) := by
    rw [ResidueField.residue_smul,map_pow]
    exact p.geometric _
  have hx : IsAlgebraic k ((p.frob⁻¹ • y : p.A) : AlgebraicClosure F) :=
    h.algHom ((p.frob⁻¹).val.toAlgHom.restrictScalars k)
  have hy : IsAlgebraic k ((y ^ q : p.A) : AlgebraicClosure F) := by
    change IsAlgebraic k (p.A.subtype (y ^ q))
    rw [map_pow]
    exact h.pow _
  have eq := congrArg (fun t : p.A => t.val) (constant_residue_injective p.A hx hy e)
  exact eq.trans (map_pow p.A.subtype y q)

theorem geometric_frob_constants {x : AlgebraicClosure F} (h : IsAlgebraic k x) :
    (p.frob.val x) ^ Nat.card (ResidueField v.val) = x := by
  have hx : IsAlgebraic k (p.frob.val x) := h.algHom (p.frob.val.toAlgHom.restrictScalars k)
  rw [← inverse_frob_constants p hx]
  exact p.frob.val.symm_apply_apply x


end
end ResearchSupport.Defs.Ramanujan.C3.LegGeometry
open ResearchSupport.Defs.Ramanujan.C3.LegGeometry
theorem Conjectures.GeneralizedRamanujan.InertiaOnConstants : (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra k F] (v : ResearchSupport.Defs.Ramanujan.Place F) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v), let E := IntermediateField.adjoin F {x : AlgebraicClosure F | IsAlgebraic k x}; (∀ x : AlgebraicClosure F, IsAlgebraic k x → (∀ g : p.A.inertiaSubgroup F, g.val.val x = x) ∧ (p.frob.val x) ^ Nat.card (IsLocalRing.ResidueField v.val) = x) ∧ ∃ (j : p.A.inertiaSubgroup F →* Field.absoluteGaloisGroup E) (ι : AlgebraicClosure F ≃ₐ[E] AlgebraicClosure E), Function.Injective j ∧ Continuous j ∧ ∀ (g : p.A.inertiaSubgroup F) (x : AlgebraicClosure F), (show AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E from j g) (ι x) = ι (g.val.val x)) := by
  intro k F _ _ _ _ v p E
  refine ⟨fun x h => ⟨fun g => inertia_constants p.A g h,geometric_frob_constants p h⟩,
    geometricInertia k F p.A,closureIdentification k F,
    geometricInertia_injective k F p.A,continuous_geometricInertia k F p.A,?_⟩
  intro g x
  let ι := closureIdentification (L := AlgebraicClosure F) k F
  change ι (g.val.val (ι.symm (ι x))) = ι (g.val.val x)
  rw [ι.symm_apply_apply]
