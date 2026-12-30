import Conjectures.Liuxiv.GlobalFunctionField
import Conjectures.Liuxiv.GlobalFunctionFieldPlace
import Conjectures.Liuxiv.FunctionFieldLocalFields
import Conjectures.Liuxiv.UnitAtAlmostAllPlaces
import Mathlib.FieldTheory.Finite.Valuation
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Algebra.RestrictedProduct.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units

/-!
# The adele ring of a global function field

Jihao Liu, liuxiv 2612.0205v2, Set-up 2.1(1),(3) and Proposition 2.4, pp. 7–8, 13.
All closed places enter with the same cofinite filter.
-/

noncomputable section
namespace Liuxiv

open Filter
open scoped RestrictedProduct

/-- The ring of adeles, with no distinguished place omitted. -/
abbrev FunctionFieldAdeleRing (k F : Type*) [Field k] [Field F] [Algebra k F] :=
  Πʳ v : GlobalFunctionFieldPlace k F, [v.localField, v.localIntegers]

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

instance localIntegers_open_fact :
    Fact (∀ v : GlobalFunctionFieldPlace k F, IsOpen (v.localIntegers : Set v.localField)) :=
  ⟨fun v => v.localIntegers_open⟩

/-- Extend a valuation subring along a field embedding by dominating its image.
Locality ensures that an inverse of a nonunit cannot enter the contraction. -/
private theorem extendValuationSubring {K : Type*} [Field K] (A : ValuationSubring K)
    (f : K →+* F) : ∃ B : ValuationSubring F, B.comap f = A := by
  let g := f.comp A.subtype
  obtain ⟨B, hm, hl⟩ := IsLocalRing.exists_factor_valuationRing g
  refine ⟨B, le_antisymm ?_ (fun x hx => hm ⟨x, hx⟩)⟩
  intro x hx
  by_contra hn
  have h0 : x ≠ 0 := fun he => hn (he.symm ▸ A.zero_mem)
  let y : A := ⟨x⁻¹, (A.mem_or_inv_mem x).resolve_left hn⟩
  have hlt : A.valuation (y : K) < 1 :=
    A.mem_nonunits_iff.mp ((A.inv_mem_nonunits_iff).2 (.inr hn))
  apply (show ¬ IsUnit y from (A.valuation_lt_one_iff y).2 hlt)
  apply isUnit_of_map_unit (g.codRestrict B.toSubring hm) y
  refine .of_mul_eq_one (⟨f x, hx⟩ : B.toSubring) ?_
  apply Subtype.ext
  change f x⁻¹ * f x = 1
  rw [← map_mul, inv_mul_cancel₀ h0, map_one]

section Principal
variable [Algebra (RatFunc k) F]

/-- There is always a place of F lying over the pole of the chosen parameter. -/
theorem exists_place_above_infty (h : IsGlobalFunctionField k F) :
    ∃ v : GlobalFunctionFieldPlace k F,
      v.valSubring.comap (algebraMap (RatFunc k) F) = (ratFuncInftyPlace k).valSubring := by
  have : Finite k := h.1
  obtain ⟨B, e⟩ := extendValuationSubring (ratFuncInftyPlace k).valSubring
    (algebraMap (RatFunc k) F)
  have hB : B ≠ ⊤ := by
    intro he
    apply (ratFuncInftyPlace k).ne_top
    rw [← e, he]
    rfl
  exact ⟨⟨B, hB, by infer_instance⟩, e⟩

theorem nonempty_place (h : IsGlobalFunctionField k F) :
    Nonempty (GlobalFunctionFieldPlace k F) :=
  (exists_place_above_infty h).nonempty

theorem nontrivial_adeleRing (h : IsGlobalFunctionField k F) :
    Nontrivial (FunctionFieldAdeleRing k F) := by
  obtain ⟨v⟩ := nonempty_place h
  refine ⟨0, 1, fun e => ?_⟩
  exact zero_ne_one (congrArg (fun x : FunctionFieldAdeleRing k F => x v) e :
    (0 : v.localField) = 1)

theorem locallyCompactSpace_adeleRing (h : IsGlobalFunctionField k F) :
    LocallyCompactSpace (FunctionFieldAdeleRing k F) := by
  have : ∀ v : GlobalFunctionFieldPlace k F, CompactSpace v.localIntegers :=
    fun v => v.localIntegers_compactSpace h
  infer_instance

instance adeleRing_locallyCompact [h : Fact (IsGlobalFunctionField k F)] :
    LocallyCompactSpace (FunctionFieldAdeleRing k F) :=
  locallyCompactSpace_adeleRing h.out

theorem eventually_integral (h : IsGlobalFunctionField k F) (x : F) :
    ∀ᶠ v : GlobalFunctionFieldPlace k F in cofinite,
      algebraMap F v.localField x ∈ v.localIntegers := by
  by_cases hx : x = 0
  · exact .of_forall fun v => by rw [hx, map_zero]; exact v.localIntegers.zero_mem
  have he : ∀ᶠ v : GlobalFunctionFieldPlace k F in cofinite, x ∈ v.valSubring :=
    finite_not_mem_valSubring h x hx
  exact he.mono fun v hv => (v.mem_localIntegers_iff x).mpr hv

/-- The principal adele of a global element. -/
def diagonalEmbedding (h : IsGlobalFunctionField k F) : F →+* FunctionFieldAdeleRing k F where
  toFun x := ⟨fun v => algebraMap F v.localField x, eventually_integral h x⟩
  map_zero' := RestrictedProduct.ext _ _ fun v => map_zero (algebraMap F v.localField)
  map_one' := RestrictedProduct.ext _ _ fun v => map_one (algebraMap F v.localField)
  map_add' x y := RestrictedProduct.ext _ _ fun v => map_add (algebraMap F v.localField) x y
  map_mul' x y := RestrictedProduct.ext _ _ fun v => map_mul (algebraMap F v.localField) x y

@[simp] theorem diagonalEmbedding_apply (h : IsGlobalFunctionField k F) (x : F)
    (v : GlobalFunctionFieldPlace k F) :
    diagonalEmbedding h x v = algebraMap F v.localField x := rfl

theorem diagonalEmbedding_injective (h : IsGlobalFunctionField k F) :
    Function.Injective (diagonalEmbedding h) := by
  have := nontrivial_adeleRing h
  exact (diagonalEmbedding h).injective

end Principal

section Integral

variable (k F)

/-- The product of the local integer rings as a subring of the adeles. -/
def integralAdelesHom :
    (∀ v : GlobalFunctionFieldPlace k F, v.localIntegers) →+* FunctionFieldAdeleRing k F where
  toFun := RestrictedProduct.structureMap
    (fun v : GlobalFunctionFieldPlace k F => v.localField)
    (fun v => (v.localIntegers : Set v.localField)) cofinite
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem integralAdelesHom_apply (x : ∀ v : GlobalFunctionFieldPlace k F, v.localIntegers)
    (v : GlobalFunctionFieldPlace k F) : integralAdelesHom k F x v = x v := rfl

theorem integralAdelesHom_isOpenEmbedding :
    Topology.IsOpenEmbedding (integralAdelesHom k F) :=
  RestrictedProduct.isOpenEmbedding_structureMap
    (fun v : GlobalFunctionFieldPlace k F => v.localIntegers_open)

theorem integralAdelesHom_injective : Function.Injective (integralAdelesHom k F) :=
  (integralAdelesHom_isOpenEmbedding k F).injective

theorem isOpen_range_integralAdelesHom : IsOpen (Set.range (integralAdelesHom k F)) :=
  (integralAdelesHom_isOpenEmbedding k F).isOpen_range

theorem mem_range_integralAdelesHom (x : FunctionFieldAdeleRing k F) :
    x ∈ Set.range (integralAdelesHom k F) ↔ ∀ v, x v ∈ v.localIntegers := by
  constructor
  · rintro ⟨y, rfl⟩ v
    exact (y v).property
  · intro hx
    exact ⟨fun v => ⟨x v, hx v⟩, rfl⟩

end Integral

theorem isCompact_range_integralAdelesHom [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) :
    IsCompact (Set.range (integralAdelesHom k F)) := by
  have : ∀ v : GlobalFunctionFieldPlace k F, CompactSpace v.localIntegers :=
    fun v => v.localIntegers_compactSpace h
  exact isCompact_range (integralAdelesHom_isOpenEmbedding k F).continuous

/-- Ideles as a restricted product of multiplicative groups. -/
def ideleGroupEquiv (k F : Type*) [Field k] [Field F] [Algebra k F] :
    (FunctionFieldAdeleRing k F)ˣ ≃*
      Πʳ v : GlobalFunctionFieldPlace k F, [v.localFieldˣ, v.localIntegers.toSubmonoid.units] :=
  RestrictedProduct.unitsEquiv (fun v : GlobalFunctionFieldPlace k F => v.localField)

@[simp] theorem ideleGroupEquiv_apply (x : (FunctionFieldAdeleRing k F)ˣ)
    (v : GlobalFunctionFieldPlace k F) :
    (ideleGroupEquiv k F x v : v.localField) = (x.val v : v.localField) := rfl

section PrincipalUnits
variable [Algebra (RatFunc k) F]

theorem diagonal_mem_range_iff (h : IsGlobalFunctionField k F) (x : F) :
    diagonalEmbedding h x ∈ Set.range (integralAdelesHom k F) ↔
      ∀ v : GlobalFunctionFieldPlace k F, x ∈ v.valSubring := by
  rw [mem_range_integralAdelesHom]
  exact forall_congr' fun v => v.mem_localIntegers_iff x

def diagonalUnitsEmbedding (h : IsGlobalFunctionField k F) : Fˣ →* (FunctionFieldAdeleRing k F)ˣ :=
  Units.map (diagonalEmbedding h).toMonoidHom

@[simp] theorem diagonalUnitsEmbedding_apply (h : IsGlobalFunctionField k F) (x : Fˣ)
    (v : GlobalFunctionFieldPlace k F) :
    (diagonalUnitsEmbedding h x).val v = algebraMap F v.localField x.val := rfl

theorem diagonalUnitsEmbedding_injective (h : IsGlobalFunctionField k F) :
    Function.Injective (diagonalUnitsEmbedding h) := by
  intro x y hxy
  exact Units.ext (diagonalEmbedding_injective h (congrArg Units.val hxy))

end PrincipalUnits

section Example
variable (k : Type*) [Field k] [Finite k]

theorem ratFunc_adeleRing :
    Nontrivial (FunctionFieldAdeleRing k (RatFunc k)) ∧
    IsTopologicalRing (FunctionFieldAdeleRing k (RatFunc k)) ∧
    LocallyCompactSpace (FunctionFieldAdeleRing k (RatFunc k)) := by
  have h := ratFunc_isGlobalFunctionField k inferInstance
  exact ⟨nontrivial_adeleRing h, inferInstance, locallyCompactSpace_adeleRing h⟩

theorem ratFunc_diagonal_X_infty_not_integral :
    diagonalEmbedding (ratFunc_isGlobalFunctionField k inferInstance) RatFunc.X
      (ratFuncInftyPlace k) ∉ (ratFuncInftyPlace k).localIntegers := by
  classical
  rw [diagonalEmbedding_apply, (ratFuncInftyPlace k).mem_localIntegers_iff,
    ← (ratFuncInftyPlace k).valSubring.valuation_le_one_iff, not_le]
  apply (RatFunc.inftyValuation k).isEquiv_valuation_valuationSubring.one_lt_iff_one_lt.mp
  rw [RatFunc.inftyValuation.X]
  simp

theorem ratFunc_diagonal_X_not_integral :
    diagonalEmbedding (ratFunc_isGlobalFunctionField k inferInstance) RatFunc.X ∉
      Set.range (integralAdelesHom k (RatFunc k)) := by
  rw [mem_range_integralAdelesHom]
  exact fun he => ratFunc_diagonal_X_infty_not_integral k (he (ratFuncInftyPlace k))

end Example
end Liuxiv
