import Conjectures.Liuxiv.GlobalFunctionField
import Conjectures.Liuxiv.GlobalFunctionFieldPlace
import Mathlib.Topology.Algebra.Valued.WithVal
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.ValuativeRel.Completion
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.Valuation.Discrete.RankOne

/-!
# Completions at all closed places of a global function field

Jihao Liu, liuxiv 2612.0205v2, Set-up 2.1(1),(3), pp. 7–8.
We use the original value group at every place and compare the residue
fields by lifting modulo the open unit ball.
-/

noncomputable section
namespace Liuxiv.GlobalFunctionFieldPlace

open UniformSpace IsLocalRing
open scoped Valued NNReal

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (p : GlobalFunctionFieldPlace k F)

abbrev localField := p.valSubring.valuation.Completion
abbrev localIntegers := 𝒪[p.localField]
abbrev localResidueField := 𝓀[p.localField]

/-- The diagonal coordinate, first retyping the field and then completing. -/
def toLocal : F →+* p.localField :=
  Completion.coeRingHom.comp (WithVal.equiv p.valSubring.valuation).symm.toRingHom

instance algebraLocalField : Algebra F p.localField := p.toLocal.toAlgebra

theorem toLocal_apply (x : F) : p.toLocal x = algebraMap F p.localField x := rfl

theorem algebraMap_injective : Function.Injective (algebraMap F p.localField) :=
  (algebraMap F p.localField).injective

theorem algebraMap_denseRange : DenseRange (algebraMap F p.localField) := by
  intro y
  apply closure_mono _ (Completion.denseRange_coe (α := WithVal p.valSubring.valuation) y)
  rintro _ ⟨x, rfl⟩
  exact ⟨WithVal.ofVal x, rfl⟩

@[simp] theorem valuation_algebraMap (x : F) :
    Valued.v (algebraMap F p.localField x) = p.valSubring.valuation x :=
  Valued.valuedCompletion_apply (WithVal.toVal p.valSubring.valuation x)

theorem localField_complete : CompleteSpace p.localField := inferInstance

theorem mem_localIntegers_iff (x : F) :
    algebraMap F p.localField x ∈ p.localIntegers ↔ x ∈ p.valSubring := by
  change Valued.v (algebraMap F p.localField x) ≤ 1 ↔ _
  rw [valuation_algebraMap, p.valSubring.valuation_le_one_iff]

def integerMap : p.valSubring →+* p.localIntegers :=
  ((algebraMap F p.localField).comp p.valSubring.subtype).codRestrict p.localIntegers
    fun x => (p.mem_localIntegers_iff x).2 x.property

@[simp] theorem coe_integerMap (x : p.valSubring) :
    (p.integerMap x : p.localField) = algebraMap F p.localField (x : F) := rfl

instance algebraLocalIntegers : Algebra k p.localIntegers :=
  (p.integerMap.comp (algebraMap k p.valSubring)).toAlgebra

def integerAlgHom : p.valSubring →ₐ[k] p.localIntegers where
  __ := p.integerMap
  commutes' _ := rfl

@[simp] theorem coe_integerAlgHom (x : p.valSubring) :
    (p.integerAlgHom x : p.localField) = algebraMap F p.localField (x : F) := rfl

instance integerAlgHom_local : IsLocalHom p.integerAlgHom := by
  constructor
  intro x hx
  by_contra hn
  have hv : p.valSubring.valuation (x : F) < 1 :=
    (p.valSubring.valuation_lt_one_iff x).1 hn
  apply (Valuation.Integer.not_isUnit_iff_valuation_lt_one).2 _ hx
  rw [coe_integerAlgHom, valuation_algebraMap]
  exact hv

def residueHom : p.residueField →ₐ[k] p.localResidueField :=
  ResidueField.mapAlgHom p.integerAlgHom

@[simp] theorem residueHom_residue (x : p.valSubring) :
    p.residueHom (residue p.valSubring x) = residue p.localIntegers (p.integerAlgHom x) := rfl

theorem localIntegers_open : IsOpen (p.localIntegers : Set p.localField) :=
  Valued.isOpen_integer p.localField

private theorem approximation (x : p.localField) :
    ∃ a : F, Valued.v (algebraMap F p.localField a - x) < 1 := by
  have ho : IsOpen {z : p.localField | Valued.v (z - x) < 1} := by
    simpa only [Set.preimage_ofPred_eq, Pi.sub_apply, id_eq, Valuation.restrict_lt_one_iff] using
      (Valued.isOpen_ball p.localField 1).preimage (continuous_id.sub (continuous_const (y := x)))
  exact p.algebraMap_denseRange.exists_mem_open ho ⟨x, by simp⟩

theorem residueHom_surjective : Function.Surjective p.residueHom := by
  intro y
  obtain ⟨x, rfl⟩ := residue_surjective y
  obtain ⟨a, ha⟩ := p.approximation (x : p.localField)
  have hmem : algebraMap F p.localField a ∈ p.localIntegers := by
    have hh : algebraMap F p.localField a - (x : p.localField) ∈ p.localIntegers := ha.le
    simpa only [sub_add_cancel] using p.localIntegers.add_mem hh x.property
  let b : p.valSubring := ⟨a, (p.mem_localIntegers_iff a).1 hmem⟩
  refine ⟨residue p.valSubring b, ?_⟩
  have hm : p.integerAlgHom b - x ∈ maximalIdeal p.localIntegers :=
    (Valuation.mem_maximalIdeal_iff p.localField Valued.v).2 ha
  exact Ideal.Quotient.eq.mpr hm

/-- Reduction identifies the residue fields over the original constants. -/
def localResidueEquiv : p.localResidueField ≃ₐ[k] p.residueField :=
  (AlgEquiv.ofBijective p.residueHom ⟨p.residueHom.injective, p.residueHom_surjective⟩).symm

@[simp] theorem localResidueEquiv_residue (x : p.valSubring) :
    p.localResidueEquiv (residue p.localIntegers (p.integerAlgHom x)) = residue p.valSubring x :=
  p.localResidueEquiv.apply_symm_apply (residue p.valSubring x)

theorem localResidueField_finrank : Module.finrank k p.localResidueField = p.degree :=
  p.localResidueEquiv.toLinearEquiv.finrank_eq

theorem localValuation_surjective :
    Function.Surjective (Valued.v : p.localField → p.valSubring.ValueGroup) := by
  intro γ
  obtain ⟨a, rfl⟩ := p.valSubring.valuation_surjective γ
  exact ⟨algebraMap F p.localField a, p.valuation_algebraMap a⟩

open WithZeroTopology in
/-- The two constructions of the completed valuation agree by density. -/
theorem localValuation_eq_extension :
    (Valued.v : Valuation p.localField p.valSubring.ValueGroup) =
      (WithVal.valuation p.valSubring.valuation).extension := by
  let w := WithVal.valuation p.valSubring.valuation
  have hs : Function.Surjective w.extension := by
    apply (Valuation.extension_surjective_iff w).2
    intro γ
    obtain ⟨a, rfl⟩ := p.valSubring.valuation_surjective γ
    exact ⟨WithVal.toVal p.valSubring.valuation a, rfl⟩
  have hc := Valued.continuous_valuation_of_surjective p.localValuation_surjective
  have hc' := IsValuativeTopology.continuous_valuation_of_surjective w.extension hs
  apply Valuation.ext
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq hc hc'
  | ih a => exact (Valued.valuedCompletion_apply a).trans (w.extension_apply_coe a).symm

theorem localValuation_compatible :
    (Valued.v : Valuation p.localField p.valSubring.ValueGroup).Compatible := by
  rw [p.localValuation_eq_extension]
  infer_instance

private theorem valueGroup_top {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (hv : Function.Surjective v) : v.valueGroup = ⊤ := by
  apply top_unique
  intro g _
  exact MonoidWithZeroHom.mem_valueGroup _ (hv g.val)

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
include h

theorem localValuation_discrete :
    (Valued.v : Valuation p.localField p.valSubring.ValueGroup).IsRankOneDiscrete := by
  have := isDiscreteValuationRing p h
  obtain ⟨g, hg, hlt⟩ :=
    Valuation.IsRankOneDiscrete.exists_generator_lt_one p.valSubring.valuation
  rw [valueGroup_top _ p.valSubring.valuation_surjective] at hg
  exact ⟨g, hg.trans (valueGroup_top _ p.localValuation_surjective).symm, hlt⟩

theorem localIntegers_dvr : IsDiscreteValuationRing p.localIntegers := by
  have := p.localValuation_discrete h
  exact (Valued.v : Valuation p.localField
    p.valSubring.ValueGroup).valuationSubring_isDiscreteValuationRing

theorem localResidueField_finite : Finite p.localResidueField := by
  have : Finite k := h.1
  have := finiteDimensional_residueField p h
  have : Finite p.residueField := Module.finite_of_finite k
  exact Finite.of_injective p.localResidueEquiv p.localResidueEquiv.injective

/-- Completion preserves the residue cardinality qᵥ = q ^ dᵥ. -/
theorem localResidueField_card :
    Nat.card p.localResidueField = Nat.card k ^ p.degree := by
  have : Finite k := h.1
  have := finiteDimensional_residueField p h
  rw [Nat.card_congr p.localResidueEquiv.toEquiv]
  exact Module.natCard_eq_pow_finrank (K := k)

theorem localValuation_nontrivial :
    (Valued.v : Valuation p.localField p.valSubring.ValueGroup).IsNontrivial := by
  have := p.localIntegers_dvr h
  exact (Valuation.isNontrivial_iff_not_a_field _).2
    (IsDiscreteValuationRing.not_a_field p.localIntegers)

open Valued.integer in
theorem localIntegers_compactSpace : CompactSpace p.localIntegers := by
  have := p.localValuation_discrete h
  let : (Valued.v : Valuation p.localField p.valSubring.ValueGroup).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (show (1 : ℝ≥0) < 2 from one_lt_two)
  have hc : CompleteSpace p.localIntegers :=
    (Valued.isClosed_integer p.localField).isComplete.completeSpace_coe
  exact compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mpr
    ⟨hc, p.localIntegers_dvr h, p.localResidueField_finite h⟩

theorem localIntegers_compact : IsCompact (p.localIntegers : Set p.localField) :=
  isCompact_iff_compactSpace.mpr (p.localIntegers_compactSpace h)

theorem localField_isNonarchimedeanLocalField : IsNonarchimedeanLocalField p.localField := by
  have : LocallyCompactSpace p.localField :=
    (p.localIntegers_compact h).locallyCompactSpace_of_mem_nhds_of_addGroup
      (p.localIntegers_open.mem_nhds p.localIntegers.zero_mem)
  have := p.localValuation_compatible
  have : ValuativeRel.IsNontrivial p.localField :=
    (ValuativeRel.isNontrivial_iff_isNontrivial (Valued.v : Valuation p.localField
      p.valSubring.ValueGroup)).2 (p.localValuation_nontrivial h)
  exact IsNonarchimedeanLocalField.mk

theorem exists_uniformizer : ∃ ϖ : p.localIntegers,
    Irreducible ϖ ∧ IsLocalRing.maximalIdeal p.localIntegers = Ideal.span {ϖ} := by
  have := p.localIntegers_dvr h
  obtain ⟨x, hx⟩ := IsDiscreteValuationRing.exists_irreducible p.localIntegers
  exact ⟨x, hx, hx.maximalIdeal_eq⟩

end Liuxiv.GlobalFunctionFieldPlace

namespace Liuxiv

/-- The completion at infinity is a local field with residue degree one. -/
theorem ratFuncInftyPlace_local (k : Type*) [Field k] [Finite k] :
    IsNonarchimedeanLocalField (ratFuncInftyPlace k).localField ∧
    Finite (ratFuncInftyPlace k).localResidueField ∧
    Module.finrank k (ratFuncInftyPlace k).localResidueField = 1 ∧
    (ratFuncInftyPlace k).degree = 1 := by
  have h := ratFunc_isGlobalFunctionField k inferInstance
  exact ⟨(ratFuncInftyPlace k).localField_isNonarchimedeanLocalField h,
    (ratFuncInftyPlace k).localResidueField_finite h,
    (ratFuncInftyPlace k).localResidueField_finrank.trans (ratFuncInftyPlace_degree k),
    ratFuncInftyPlace_degree k⟩

/-- The finite chart at the height-one prime (X), over any base field. -/
def ratFuncZeroPlace (k : Type*) [Field k] : GlobalFunctionFieldPlace k (RatFunc k) := by
  classical
  let w := (Polynomial.idealX k).valuation (RatFunc k)
  have : w.IsTrivialOn k := by
    constructor
    intro a ha
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
    exact ((Polynomial.idealX k).valuation_eq_one_iff_notMem).2
      (Ideal.notMem_of_isUnit _ ((isUnit_iff_ne_zero.mpr ha).map Polynomial.C))
  exact {
    valSubring := w.valuationSubring
    ne_top := by
      rw [Ne, Valuation.valuationSubring_eq_top_iff, not_not]
      exact inferInstanceAs ((Polynomial.idealX k).valuation (RatFunc k)).IsNontrivial
    isTrivialOn := by infer_instance }

theorem ratFuncZeroPlace_valuation_X_lt_one (k : Type*) [Field k] :
    (ratFuncZeroPlace k).valSubring.valuation (RatFunc.X : RatFunc k) < 1 := by
  classical
  let w := (Polynomial.idealX k).valuation (RatFunc k)
  apply w.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.mp
  unfold w
  rw [Polynomial.valuation_X_eq_neg_one]
  simp

theorem ratFuncZeroPlace_local (k : Type*) [Field k] [Finite k] :
    IsNonarchimedeanLocalField (ratFuncZeroPlace k).localField ∧
    Finite (ratFuncZeroPlace k).localResidueField := by
  have h := ratFunc_isGlobalFunctionField k inferInstance
  exact ⟨(ratFuncZeroPlace k).localField_isNonarchimedeanLocalField h,
    (ratFuncZeroPlace k).localResidueField_finite h⟩

end Liuxiv
