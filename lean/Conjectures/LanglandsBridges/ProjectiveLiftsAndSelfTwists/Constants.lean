import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.FieldTheory.Finite.Basic
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Kummer
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Cyclic

/- 有限常数域与几何函数域。用紧性选出 Frobenius 提升，与几何核一起稠密生成。 -/

section
namespace PL

noncomputable abbrev PGConst (p : ℕ) [Fact p.Prime] (E : Type) [Field E]
    [Algebra (ZMod p) E] := algebraicClosure (ZMod p) E

noncomputable abbrev PGGeo (p : ℕ) [Fact p.Prime] (F E : Type) [Field F] [Field E]
    [Algebra F E] [Algebra (ZMod p) E] :=
  IntermediateField.adjoin F (PGConst p E : Set E)

theorem PGConst.isAlgClosed (p : ℕ) [Fact p.Prime] (E : Type) [Field E]
    [Algebra (ZMod p) E] [IsAlgClosed E] : IsAlgClosed (PGConst p E) :=
  IsAlgClosure.isAlgClosed (ZMod p)

theorem PGGeo.tower (p : ℕ) [Fact p.Prime] (F E : Type) [Field F] [Field E]
    [Algebra F E] [Algebra (ZMod p) E] :
    ∃ _ : Algebra (PGConst p E) (PGGeo p F E),
      IsScalarTower (PGConst p E) (PGGeo p F E) E := by
  let ι := (algebraMap (PGConst p E) E).codRestrict (PGGeo p F E)
    (fun x => IntermediateField.subset_adjoin F _ x.property)
  let inst := ι.toAlgebra
  exact ⟨inst, IsScalarTower.of_algebraMap_eq fun _ => rfl⟩


/-- If a field is generated over D by the image of F and F is finite over R,
the same finite generating family gives a finite extension over D. -/
theorem pgFiniteAfterExtension (R F D L : Type) [Field R] [Field F] [Field D] [Field L]
    [Algebra R F] [Algebra R D] [Algebra R L] [Algebra F L] [Algebra D L]
    [IsScalarTower R F L] [IsScalarTower R D L] [FiniteDimensional R F]
    (hgen : ∀ A : IntermediateField D L, (∀ x, algebraMap F L x ∈ A) → ∀ x, x ∈ A) :
    FiniteDimensional D L := by
  let b := Module.finBasis R F
  let s := Set.range fun i => algebraMap F L (b i)
  let A := IntermediateField.adjoin D s
  have : Finite s := (Set.finite_range _).to_subtype
  have hA : FiniteDimensional D A := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro x ⟨i, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := R) (b i)).algebraMap.tower_top
  have ha (x : F) : algebraMap F L x ∈ A := by
    rw [← b.sum_repr x, map_sum]
    refine A.sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R F L,
      IsScalarTower.algebraMap_apply R D L]
    exact A.mul_mem (A.algebraMap_mem _) (IntermediateField.subset_adjoin D s ⟨i, rfl⟩)
  exact FiniteDimensional.of_surjective A.val.toLinearMap fun x => ⟨⟨x, hgen A ha x⟩, rfl⟩

theorem PGGeo.generated (p : ℕ) [Fact p.Prime] (F E : Type) [Field F] [Field E]
    [Algebra F E] [Algebra (ZMod p) E]
    [Algebra (PGConst p E) (PGGeo p F E)] [IsScalarTower (PGConst p E) (PGGeo p F E) E]
    (D : IntermediateField (PGConst p E) (PGGeo p F E)) (A : IntermediateField D (PGGeo p F E))
    (hA : ∀ x, algebraMap F (PGGeo p F E) x ∈ A) :
    ∀ x, x ∈ A := by
  rintro ⟨x, hx⟩
  refine IntermediateField.adjoin_induction F
    (s := (PGConst p E : Set E)) (motive := fun x h => (⟨x,h⟩ : PGGeo p F E) ∈ A)
    (fun a ha => ?_) hA (fun _ _ _ _ h h' => A.add_mem h h')
    (fun _ _ h => A.inv_mem h) (fun _ _ _ _ h h' => A.mul_mem h h') hx
  let b : PGConst p E := ⟨a, ha⟩
  have hb : algebraMap (PGConst p E) (PGGeo p F E) b =
      (⟨a, IntermediateField.subset_adjoin F _ ha⟩ : PGGeo p F E) := by
    apply Subtype.ext
    exact (IsScalarTower.algebraMap_apply (PGConst p E) (PGGeo p F E) E b).symm
  rw [← hb, IsScalarTower.algebraMap_apply (PGConst p E) D (PGGeo p F E)]
  exact A.algebraMap_mem _

theorem PGGeo.functionField (p : ℕ) [Fact p.Prime] (F E : Type) [Field F] [Field E]
    [Algebra (ZMod p) F] [Algebra (RatFunc (ZMod p)) F]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) F]
    [FiniteDimensional (RatFunc (ZMod p)) F]
    [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]
    [Algebra (PGConst p E) (PGGeo p F E)] [IsScalarTower (PGConst p E) (PGGeo p F E) E] :
    ∃ x : PGGeo p F E, Transcendental (PGConst p E) x ∧
      FiniteDimensional (IntermediateField.adjoin (PGConst p E) {x}) (PGGeo p F E) := by
  let K := PGConst p E
  let L := PGGeo p F E
  have : IsScalarTower (ZMod p) L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hKL : IsScalarTower (ZMod p) K L := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    apply (algebraMap L E).injective
    rw [← IsScalarTower.algebraMap_apply (ZMod p) L E,
      ← IsScalarTower.algebraMap_apply K L E, ← IsScalarTower.algebraMap_apply (ZMod p) K E]
  let φ := (algebraMap F L).comp (algebraMap (RatFunc (ZMod p)) F)
  let x := φ RatFunc.X
  let D := IntermediateField.adjoin K {x}
  have hφ (r : RatFunc (ZMod p)) : φ r ∈ D := by
    have hr : r ∈ IntermediateField.adjoin (ZMod p) {RatFunc.X} := by
      rw [RatFunc.adjoin_X]
      exact IntermediateField.mem_top
    refine IntermediateField.adjoin_induction (ZMod p) (motive := fun y _ => φ y ∈ D)
      ?_ ?_ (fun a b _ _ ha hb => by rw [map_add]; exact D.add_mem ha hb)
      (fun a _ ha => by rw [map_inv₀]; exact D.inv_mem ha)
      (fun a b _ _ ha hb => by rw [map_mul]; exact D.mul_mem ha hb) hr
    · rintro _ rfl
      exact IntermediateField.subset_adjoin K {x} rfl
    · intro z
      dsimp only [φ, RingHom.comp_apply]
      rw [ ← IsScalarTower.algebraMap_apply (ZMod p)
        (RatFunc (ZMod p)) F, ← IsScalarTower.algebraMap_apply (ZMod p) F L,
        IsScalarTower.algebraMap_apply (ZMod p) K L]
      exact D.algebraMap_mem _
  refine ⟨x, ?_, ?_⟩
  · have hX : Transcendental (ZMod p) (algebraMap (RatFunc (ZMod p)) F RatFunc.X) :=
      (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) F).injective).mpr
        RatFunc.transcendental_X
    have hx : Transcendental (ZMod p) x :=
      (transcendental_algebraMap_iff (algebraMap F L).injective).mpr hX
    exact hx.extendScalars K
  · let _ : Algebra (RatFunc (ZMod p)) L := φ.toAlgebra
    let _ : Algebra (RatFunc (ZMod p)) D := (φ.codRestrict D hφ).toAlgebra
    have : IsScalarTower (RatFunc (ZMod p)) F L :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower (RatFunc (ZMod p)) D L :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact pgFiniteAfterExtension (RatFunc (ZMod p)) F D L (PGGeo.generated p F E D)

end PL
end

section
namespace PL

open Polynomial

/-- Linear independence of algebraic constants persists after adjoining
a single transcendental variable. -/
theorem pgConstantIndependent {B K F : Type} [Field B] [Field K] [Field F]
    [Algebra B K] [Algebra B F] [Algebra K F] [IsScalarTower B K F]
    [Algebra.IsAlgebraic B K] [Algebra (RatFunc B) F] [IsScalarTower B (RatFunc B) F]
    {ι : Type} {v : ι → K} (hv : LinearIndependent B v) :
    LinearIndependent (RatFunc B) (fun i => algebraMap K F (v i)) := by
  let _ : Algebra B[X] F :=
    ((algebraMap (RatFunc B) F).comp (algebraMap B[X] (RatFunc B))).toAlgebra
  have : IsScalarTower B[X] (RatFunc B) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let x := algebraMap (RatFunc B) F RatFunc.X
  have hx : Transcendental B x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc B) F).injective).mpr
      RatFunc.transcendental_X
  have heval (q : B[X]) :
      aeval x (q.map (algebraMap B K)) = algebraMap B[X] F q := by
    dsimp only [x]
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
    rfl
  refine (LinearIndependent.iff_fractionRing B[X] (RatFunc B)).mp ?_
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hg i hi
  let P : K[X] := ∑ j ∈ s, (g j).map (algebraMap B K) * C (v j)
  have hP : P = 0 := by
    apply (transcendental_iff_injective.mp (hx.extendScalars K))
    simpa only [P, map_sum, map_zero, map_mul, heval, aeval_C, Algebra.smul_def] using hg
  ext m
  rw [coeff_zero]
  apply hv s (fun j => (g j).coeff m) _ i hi
  simpa only [P, finsetSum_coeff, coeff_mul_C, coeff_map, coeff_zero, Algebra.smul_def]
    using congrArg (fun f : K[X] => f.coeff m) hP

theorem PGConst.finite (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (ZMod p) F] [Algebra (RatFunc (ZMod p)) F]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) F] [FiniteDimensional (RatFunc (ZMod p)) F] :
    Finite (PGConst p F) := by
  let b := Module.Free.chooseBasis (ZMod p) (PGConst p F)
  have h := pgConstantIndependent (F := F) b.linearIndependent
  have := h.finite
  have := b.finiteDimensional_of_finite
  exact Module.finite_of_finite (ZMod p)

end PL
end

section
namespace PL

open IntermediateField

theorem finite_orbit_power (K0 : Type) [Field K0] [Fintype K0]
    {E : Type} [Field E] [Algebra K0 E] (σ : Gal(E/K0)) (x : E) (hx : IsIntegral K0 x) :
    ∃ i : ℕ, σ x = x ^ (Fintype.card K0 ^ i) := by
  let A := IntermediateField.adjoin K0 ({x} : Set E)
  have : FiniteDimensional K0 A := IntermediateField.adjoin.finiteDimensional hx
  have : Finite A := Module.finite_of_finite K0
  let y : A := ⟨x, mem_adjoin_simple_self K0 x⟩
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K0 A).2
    (σ.restrictNormal A)
  refine ⟨i, ?_⟩
  change σ (algebraMap A E y) = (algebraMap A E y) ^ (Fintype.card K0 ^ i.val)
  rw [← AlgEquiv.restrictNormal_commutes, ← hi, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow]

theorem finite_primitive (K0 : Type) [Field K0] [Fintype K0] {E : Type} [Field E]
    [Algebra K0 E] (s : Finset E) (h : ∀ x ∈ s, IsIntegral K0 x) :
    ∃ y : E, IsIntegral K0 y ∧ ∀ x ∈ s, x ∈ IntermediateField.adjoin K0 ({y} : Set E) := by
  let A := IntermediateField.adjoin K0 (s : Set E)
  have : FiniteDimensional K0 A := IntermediateField.finiteDimensional_adjoin h
  obtain ⟨y, hy⟩ := Field.exists_primitive_element_of_finite_bot K0 A
  refine ⟨y, (Algebra.IsIntegral.isIntegral (R := K0) y).algebraMap, ?_⟩
  intro x hx
  let B := IntermediateField.adjoin K0 ({(y : E)} : Set E)
  let z : A := ⟨x, subset_adjoin K0 _ hx⟩
  have hz : z ∈ IntermediateField.adjoin K0 ({y} : Set A) := by
    rw [hy]
    exact IntermediateField.mem_top
  refine IntermediateField.adjoin_induction K0 (x := z) (motive := fun (u : A) _ => (u : E) ∈ B)
    ?_ (fun u => B.algebraMap_mem u) (fun _ _ _ _ ha hb => B.add_mem ha hb)
    (fun _ _ ha => B.inv_mem ha) (fun _ _ _ _ ha hb => B.mul_mem ha hb) hz
  rintro _ rfl
  exact mem_adjoin_simple_self K0 _

end PL
end

section
namespace PL

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem pgTrdegSingle {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : L) [FiniteDimensional (IntermediateField.adjoin K {x}) L] :
    Algebra.trdeg K L ≤ 1 := by
  have : Algebra.IsAlgebraic (Algebra.adjoin K {x}) L :=
    Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin K {x}) L
  simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({x} : Set L)

theorem PGGeo.trdeg (p : ℕ) [Fact p.Prime] (F E : Type) [Field F] [Field E]
    [Algebra (ZMod p) F] [Algebra (RatFunc (ZMod p)) F]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) F]
    [FiniteDimensional (RatFunc (ZMod p)) F]
    [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]
    [Algebra (PGConst p E) (PGGeo p F E)] [IsScalarTower (PGConst p E) (PGGeo p F E) E] :
    Algebra.trdeg (PGConst p E) (PGGeo p F E) ≤ 1 := by
  obtain ⟨x, _, hx⟩ := PGGeo.functionField p F E
  exact pgTrdegSingle x

end PL
end

section
namespace PL

open Polynomial IntermediateField

variable {p : ℕ} [Fact p.Prime] {F E : Type} [Field F] [Field E] [Algebra F E]
    [Algebra (ZMod p) F] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]

-- 有限常数扩张上的元素的极小多项式，其系数仍在常数域中。
theorem lift_one_constant [Normal F E] (ρ : E →ₐ[ZMod p] E)
    (hρ : ∀ y : F, IsIntegral (ZMod p) y → ρ (algebraMap F E y) = algebraMap F E y)
    (x : E) (hx : IsIntegral (ZMod p) x) :
    ∃ s : Gal(E/F), s x = ρ x := by
  have hx' : IsIntegral F x := hx.tower_top
  have he i := Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hx)
    (minpoly.monic hx') (minpoly.dvd_map_of_isScalarTower (ZMod p) F x) i
  have h : IsConjRoot F x (ρ x) := by
    rw [isConjRoot_iff_aeval_eq_zero hx']
    have hh := congrArg ρ (minpoly.aeval F x)
    rw [aeval_def, eval₂_eq_sum_range, map_sum, map_zero] at hh
    rw [aeval_def, eval₂_eq_sum_range, ← hh]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hρ _ (he i)]
  exact h.symm.exists_algEquiv

theorem agree_adjoin {K L : Type} [Field K] [Field L] [Algebra K L]
    (φ ψ : L →ₐ[K] L) (x : L) (he : φ x = ψ x)
    {y : L} (hy : y ∈ IntermediateField.adjoin K ({x} : Set L)) : φ y = ψ y := by
  let M := IntermediateField.adjoin K ({x} : Set L)
  have h : φ.comp M.val = ψ.comp M.val := by
    apply IntermediateField.adjoin_algHom_ext
    rintro z (rfl : z = x)
    exact he
  exact DFunLike.congr_fun h ⟨y, hy⟩

theorem aut_local [Algebra.IsAlgebraic F E] (x : E) :
    IsLocallyConstant (fun g : Gal(E/F) => g x) := by
  have hc : Continuous (fun g : Gal(E/F) => (⟨g, trivial⟩ : (⊤ : Subgroup Gal(E/F)))) :=
    continuous_id.subtype_mk _
  exact (Kum.locally_const ⊤ x).comp_continuous hc

theorem constant_compact [Algebra.IsAlgebraic F E]
    (C : Set Gal(E/F)) (hC : IsCompact C) (ρ : E →ₐ[ZMod p] E)
    (hρ : ∀ x : E, IsIntegral (ZMod p) x → ∃ s ∈ C, s x = ρ x)
    (prim : ∀ S : Finset E, (∀ x ∈ S, IsIntegral (ZMod p) x) →
      ∃ y : E, IsIntegral (ZMod p) y ∧ ∀ x ∈ S, x ∈ IntermediateField.adjoin (ZMod p) {y}) :
    ∃ s ∈ C, ∀ x ∈ PGConst p E, s x = ρ x := by
  classical
  let J := PGConst p E
  let D := fun x : J => {s : Gal(E/F) | s x = ρ x}
  have hD (x : J) : IsClosed (D x) := isOpen_compl_iff.mp (aut_local x.val {ρ x}ᶜ)
  have hi : ∀ u : Finset J, (C ∩ ⋂ i ∈ u, D i).Nonempty := by
    intro u
    obtain ⟨y, hy, hu⟩ := prim (u.image Subtype.val) (by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact mem_algebraicClosure_iff'.mp i.property)
    obtain ⟨s, hs, he⟩ := hρ y hy
    refine ⟨s, hs, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => ?_⟩
    exact agree_adjoin (s.toAlgHom.restrictScalars (ZMod p)) ρ y he
      (hu x (Finset.mem_image_of_mem _ hx))
  obtain ⟨s, hs, he⟩ := hC.inter_iInter_nonempty D hD hi
  exact ⟨s, hs, fun x hx => Set.mem_iInter.mp he (⟨x, hx⟩ : J)⟩

end PL
end

section
namespace PL

open IntermediateField
variable (p : ℕ) [Fact p.Prime] {F E : Type} [Field F] [Field E] [Algebra F E]
    [Algebra (ZMod p) F] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]

omit [Algebra (ZMod p) F] [IsScalarTower (ZMod p) F E] in
theorem fixes_constants (σ : Gal(E/F)) :
    σ ∈ (PGGeo p F E).fixingSubgroup ↔ ∀ x ∈ PGConst p E, σ x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x hx => h x (subset_adjoin F _ hx), ?_⟩
  intro h x hx
  let M := PGGeo p F E
  have he : σ.toAlgHom.comp M.val = M.val := by
    apply IntermediateField.adjoin_algHom_ext
    exact fun a ha => h a ha
  exact DFunLike.congr_fun he ⟨x, hx⟩

theorem preserves_constants (σ : Gal(E/F)) {x : E} (h : x ∈ PGConst p E) :
    σ x ∈ PGConst p E :=
  (map_mem_algebraicClosure_iff (σ.toAlgHom.restrictScalars (ZMod p))).mpr h

theorem mu_constant {x : E} {m : ℕ} (hm : 0 < m) (h : x ^ m = 1) : x ∈ PGConst p E := by
  apply mem_algebraicClosure_iff'.mpr
  apply IsIntegral.of_pow hm
  rw [h]
  exact isIntegral_one

theorem ker_normal : (PGGeo p F E).fixingSubgroup.Normal := by
  constructor
  intro x hx g
  rw [fixes_constants] at hx ⊢
  intro a ha
  change g (x (g.symm a)) = a
  rw [hx _ (preserves_constants p g.symm ha), g.apply_symm_apply]

omit [Algebra (ZMod p) F] [IsScalarTower (ZMod p) F E] in
theorem ker_closed [Algebra.IsAlgebraic F E] :
    IsClosed ((PGGeo p F E).fixingSubgroup : Set Gal(E/F)) := by
  have he : ((PGGeo p F E).fixingSubgroup : Set Gal(E/F)) =
      ⋂ x : PGConst p E, {g : Gal(E/F) | g x = x.val} := by
    ext σ
    simp only [SetLike.mem_coe, fixes_constants, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h x => h x x.property, fun h x hx => h ⟨x, hx⟩⟩
  rw [he]
  exact isClosed_iInter fun x => (aut_local (F := F) x.val).isClosed_fiber x.val

theorem dense_of_const (t : Gal(E/F))
    (h : ∀ g : Gal(E/F), ∃ s ∈ closure (Set.range (fun n : ℕ => t^n)),
      ∀ x ∈ PGConst p E, s x = g x) :
    Dense {g : Gal(E/F) | ∃ h : (PGGeo p F E).fixingSubgroup, ∃ m : ℤ, g = (h : Gal(E/F))*t^m} := by
  intro g
  obtain ⟨s, hs, he⟩ := h g
  have hker : g * s⁻¹ ∈ (PGGeo p F E).fixingSubgroup := by
    rw [fixes_constants]
    intro x hx
    change g (s.symm x) = x
    rw [← he _ (preserves_constants p s.symm hx), s.apply_symm_apply]
  let a : (PGGeo p F E).fixingSubgroup := ⟨_, hker⟩
  have hc : Continuous (fun u : Gal(E/F) => a.val * u) := continuous_const.mul continuous_id
  have hh := mem_closure_image hc.continuousAt hs
  change (g * s⁻¹) * s ∈ _ at hh
  rw [inv_mul_cancel_right] at hh
  refine closure_mono ?_ hh
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨a, n, by rw [zpow_natCast]⟩

end PL
end

section
namespace PL

open IntermediateField

theorem frobenius_generator (p : ℕ) [Fact p.Prime] (F E : Type) [Field F] [Field E]
    [Algebra (ZMod p) F] [Algebra (RatFunc (ZMod p)) F]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) F] [FiniteDimensional (RatFunc (ZMod p)) F]
    [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E]
    [Algebra.IsAlgebraic F E] [IsAlgClosed E] :
    ∃ t : Gal(E/F), ∃ q : ℕ, 1 < q ∧
      (∀ x ∈ PGConst p E, t x = x ^ q) ∧
      Dense {g : Gal(E/F) | ∃ h : (PGGeo p F E).fixingSubgroup, ∃ m : ℤ, g = h.val*t^m} := by
  classical
  have : IsAlgClosure F E := ⟨inferInstance, inferInstance⟩
  have : CompactSpace Gal(E/F) := aut_compact F E
  let K := PGConst p F
  have : Finite K := PGConst.finite p F
  let _ := Fintype.ofFinite K
  let q := Fintype.card K
  have : IsScalarTower (ZMod p) K E := IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply (ZMod p) F E x
  let ρ := (FiniteField.frobeniusAlgHom K E).restrictScalars (ZMod p)
  have hρ : ∀ y : F, IsIntegral (ZMod p) y → ρ (algebraMap F E y) = algebraMap F E y := by
    intro y hy
    exact (FiniteField.frobeniusAlgHom K E).commutes (⟨y,mem_algebraicClosure_iff'.mpr hy⟩ : K)
  obtain ⟨t, _, ht⟩ := constant_compact (C := Set.univ (α := Gal(E/F))) isCompact_univ ρ
    (fun x hx => by
      obtain ⟨s, hs⟩ := lift_one_constant ρ hρ x hx
      exact ⟨s, Set.mem_univ _, hs⟩) (finite_primitive (ZMod p))
  have htx : ∀ x ∈ PGConst p E, t x = x ^ q := ht
  refine ⟨t, q, Fintype.one_lt_card, htx, dense_of_const p t ?_⟩
  intro g
  have hp (i : ℕ) (x : E) (hx : x ∈ PGConst p E) : (t^i) x = x^(q^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ t, AlgEquiv.mul_apply, htx _ hx, map_pow, ih, ← pow_mul, pow_succ q]
  refine constant_compact _ isClosed_closure.isCompact (g.toAlgHom.restrictScalars (ZMod p)) ?_
      (finite_primitive (ZMod p))
  intro x hx
  obtain ⟨i, hi⟩ := finite_orbit_power K (g.restrictScalars K) x hx.tower_top
  refine ⟨t^i, subset_closure ⟨i, rfl⟩, ?_⟩
  exact (hp i x (mem_algebraicClosure_iff'.mpr hx)).trans hi.symm

end PL
end
