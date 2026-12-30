import Conjectures.Liuxiv.FunctionFieldIdeleTopology

/-!
# The divisor homomorphism of the full idele group

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(1),(7), pp. 7, 9. Use all
places, with positive order on a uniformizer. A choice of uniformizers
gives a section, but the divisor itself is canonical.
-/

noncomputable section

namespace Liuxiv.DiscreteValuationOrder

open Valuation.IsRankOneDiscrete

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) [v.IsRankOneDiscrete]

/-- Every nonzero value is a power of the generator strictly below one. -/
theorem exists_order (x : Kˣ) : ∃ n : ℤ, (generator v : Γ) ^ n = v x.val := by
  let y := Units.map (v : K →*₀ Γ).toMonoidHom x
  have h : y ∈ Subgroup.zpowers (generator v) := by
    rw [generator_zpowers_eq_valueGroup]
    exact MonoidWithZeroHom.mem_valueGroup _ ⟨x.val, rfl⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h
  exact ⟨n, (Units.val_zpow_eq_zpow_val (generator v) n).symm.trans (congrArg Units.val hn)⟩

def ord (x : Kˣ) : ℤ := (exists_order v x).choose

theorem pow_ord (x : Kˣ) : (generator v : Γ) ^ ord v x = v x.val :=
  (exists_order v x).choose_spec

theorem pow_strictAnti : StrictAnti (fun n : ℤ => (generator v : Γ) ^ n) :=
  zpow_right_strictAnti₀ (Units.zero_lt _) (generator_lt_one v)

theorem ord_eq_iff (x : Kˣ) (n : ℤ) :
    ord v x = n ↔ v x.val = (generator v : Γ) ^ n := by
  rw [← pow_ord]
  exact (pow_strictAnti v).injective.eq_iff.symm

theorem ord_one : ord v 1 = 0 := by rw [ord_eq_iff, zpow_zero, Units.val_one, map_one]

theorem ord_mul (x y : Kˣ) : ord v (x * y) = ord v x + ord v y := by
  rw [ord_eq_iff, zpow_add₀ (generator_ne_zero v), pow_ord, pow_ord, Units.val_mul, map_mul]

theorem ord_inv (x : Kˣ) : ord v x⁻¹ = -ord v x := by
  rw [eq_neg_iff_add_eq_zero, ← ord_mul, inv_mul_cancel, ord_one]

def ordHom : Kˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (ord v x)
  map_one' := congrArg Multiplicative.ofAdd (ord_one v)
  map_mul' x y := congrArg Multiplicative.ofAdd (ord_mul v x y)

theorem ord_zpow (x : Kˣ) (n : ℤ) : ord v (x ^ n) = n * ord v x := by
  have h := congrArg Multiplicative.toAdd (map_zpow (ordHom v) x n)
  simpa only [ordHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    toAdd_zpow, zsmul_eq_mul, Int.cast_id] using h

theorem ord_nonneg_iff (x : Kˣ) : 0 ≤ ord v x ↔ v x.val ≤ 1 := by
  have h := (pow_strictAnti v).le_iff_ge (a := ord v x) (b := 0)
  simpa only [pow_ord, zpow_zero] using h.symm

theorem ord_pos_iff (x : Kˣ) : 0 < ord v x ↔ v x.val < 1 := by
  have h := (pow_strictAnti v).lt_iff_gt (a := ord v x) (b := 0)
  simpa only [pow_ord, zpow_zero] using h.symm

theorem ord_eq_zero_iff (x : Kˣ) : ord v x = 0 ↔ v x.val = 1 := by
  rw [ord_eq_iff, zpow_zero]

theorem ord_eq_one_iff (x : Kˣ) : ord v x = 1 ↔ v.IsUniformizer x.val := by
  rw [ord_eq_iff, zpow_one, Valuation.IsUniformizer.iff]

theorem exists_order_one : ∃ π : Kˣ, ord v π = 1 := by
  obtain ⟨x, hx⟩ := generator_mem_range K v
  have hx0 : x ≠ 0 := by
    intro he
    exact generator_ne_zero v (hx.symm.trans (he ▸ map_zero _))
  exact ⟨Units.mk0 x hx0, (ord_eq_one_iff v _).2 hx⟩

theorem ord_surjective : Function.Surjective (ord v) := by
  obtain ⟨x, hx⟩ := exists_order_one v
  intro n
  exact ⟨x ^ n, by rw [ord_zpow, hx, mul_one]⟩

theorem ord_eq_zero_iff_mem_units (x : Kˣ) :
    ord v x = 0 ↔ x ∈ v.valuationSubring.toSubmonoid.units := by
  change _ ↔ v x.val ≤ 1 ∧ v (x⁻¹).val ≤ 1
  rw [← ord_nonneg_iff, ← ord_nonneg_iff, ord_inv, neg_nonneg]
  exact le_antisymm_iff.trans and_comm

/-- A local unit times a prescribed uniformizer power, uniquely at the level of orders. -/
theorem decomposition_iff (π x : Kˣ) (hπ : v.IsUniformizer π.val) (n : ℤ) :
    ord v x = n ↔ x / π ^ n ∈ v.valuationSubring.toSubmonoid.units := by
  rw [← ord_eq_zero_iff_mem_units, div_eq_mul_inv, ord_mul, ord_inv, ord_zpow,
      (ord_eq_one_iff v π).2 hπ, mul_one, ← sub_eq_add_neg, sub_eq_zero]

theorem ordHom_ker : (ordHom v).ker = v.valuationSubring.toSubmonoid.units := by
  ext x
  change ord v x = 0 ↔ _
  exact ord_eq_zero_iff_mem_units v x

end Liuxiv.DiscreteValuationOrder
end

noncomputable section
namespace Liuxiv.FunctionFieldIdeleDivisor

open Filter Topology FunctionFieldIdeleTopology DiscreteValuationOrder
open scoped RestrictedProduct

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)

abbrev valuationAt := (Valued.v : Valuation v.localField v.valSubring.ValueGroup)

def ordAt (u : v.localFieldˣ) : ℤ :=
  letI := v.localValuation_discrete h
  ord (valuationAt v) u

theorem ordAt_one : ordAt h v 1 = 0 := by
  have := v.localValuation_discrete h
  exact ord_one (valuationAt v)

theorem ordAt_mul (u z : v.localFieldˣ) :
    ordAt h v (u * z) = ordAt h v u + ordAt h v z := by
  have := v.localValuation_discrete h
  exact ord_mul (valuationAt v) u z

theorem ordAt_zpow (u : v.localFieldˣ) (n : ℤ) :
    ordAt h v (u ^ n) = n * ordAt h v u := by
  have := v.localValuation_discrete h
  exact ord_zpow (valuationAt v) u n

theorem ordAt_eq_one_iff (u : v.localFieldˣ) :
    ordAt h v u = 1 ↔ @Valuation.IsUniformizer _ _ _ _ (valuationAt v)
      (v.localValuation_discrete h) u.val := by
  have := v.localValuation_discrete h
  exact ord_eq_one_iff (valuationAt v) u

theorem ordAt_eq_zero_iff (u : v.localFieldˣ) :
    ordAt h v u = 0 ↔ u ∈ localUnits v := by
  have := v.localValuation_discrete h
  exact ord_eq_zero_iff_mem_units (valuationAt v) u

theorem ordAt_pos_iff (u : v.localFieldˣ) :
    0 < ordAt h v u ↔ valuationAt v u.val < 1 := by
  have := v.localValuation_discrete h
  exact ord_pos_iff (valuationAt v) u

theorem ordAt_nonneg_iff (u : v.localFieldˣ) :
    0 ≤ ordAt h v u ↔ u.val ∈ v.localIntegers := by
  have := v.localValuation_discrete h
  exact ord_nonneg_iff (valuationAt v) u

theorem exists_ordAt_one : ∃ π : v.localFieldˣ, ordAt h v π = 1 := by
  have := v.localValuation_discrete h
  exact exists_order_one (valuationAt v)

variable (x y : (FunctionFieldAdeleRing k F)ˣ)

theorem finite_ord_support :
    (Function.support fun w : GlobalFunctionFieldPlace k F =>
      ordAt h w (ideleGroupEquiv k F x w)).Finite := by
  apply (eventually_cofinite.mp (ideleGroupEquiv k F x).2).subset
  exact fun w hw hw' => hw ((ordAt_eq_zero_iff h w _).2 hw')

def divisor : GlobalFunctionFieldPlace k F →₀ ℤ :=
  Finsupp.ofSupportFinite _ (finite_ord_support h x)

theorem divisor_apply : divisor h x v = ordAt h v (ideleGroupEquiv k F x v) := rfl

theorem divisor_one : divisor h 1 = 0 := by
  ext w
  rw [divisor_apply, map_one]
  exact ordAt_one h w

theorem divisor_mul : divisor h (x * y) = divisor h x + divisor h y := by
  ext w
  rw [Finsupp.add_apply, divisor_apply, divisor_apply, divisor_apply, map_mul]
  exact ordAt_mul h w _ _

theorem divisor_inv : divisor h x⁻¹ = -divisor h x := by
  rw [eq_neg_iff_add_eq_zero, ← divisor_mul, inv_mul_cancel, divisor_one]

def divisorHom : (FunctionFieldAdeleRing k F)ˣ →* Multiplicative (GlobalFunctionFieldPlace k F →₀ ℤ) where
  toFun z := Multiplicative.ofAdd (divisor h z)
  map_one' := congrArg Multiplicative.ofAdd (divisor_one h)
  map_mul' z t := congrArg Multiplicative.ofAdd (divisor_mul h z t)

theorem divisor_eq_zero_iff : divisor h x = 0 ↔ x ∈ integralUnits k F := by
  rw [integralUnits, Subgroup.mem_comap, RestrictedProductLevelSplit.mem_fullLevel,
    DFunLike.ext_iff]
  exact forall_congr' (fun w => ordAt_eq_zero_iff h w _)

theorem divisorHom_ker : (divisorHom h).ker = integralUnits k F := by
  ext z
  exact divisor_eq_zero_iff h z

theorem divisor_locallyConstant :
    IsLocallyConstant (divisor h) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have ho : IsOpen {t : (FunctionFieldAdeleRing k F)ˣ | t * z⁻¹ ∈ integralUnits k F} :=
    (integralUnits_open k F).preimage (continuous_id.mul continuous_const)
  filter_upwards [ho.mem_nhds (show z * z⁻¹ ∈ integralUnits k F by simp)] with t ht
  rw [← sub_eq_zero, sub_eq_add_neg, ← divisor_inv, ← divisor_mul]
  exact (divisor_eq_zero_iff h _).2 ht

/-- Fix one uniformizer at each place, including the places over infinity. -/
def uniformizerAt : v.localFieldˣ := (exists_ordAt_one h v).choose

theorem ordAt_uniformizerAt : ordAt h v (uniformizerAt h v) = 1 :=
  (exists_ordAt_one h v).choose_spec

variable (D E : GlobalFunctionFieldPlace k F →₀ ℤ)

def lift : (FunctionFieldAdeleRing k F)ˣ :=
  (ideleGroupEquiv k F).symm ⟨fun w => uniformizerAt h w ^ D w, by
    apply eventually_cofinite.mpr
    apply D.support.finite_toSet.subset
    intro w hw
    change w ∈ D.support
    rw [Finsupp.mem_support_iff]
    intro he
    apply hw
    change uniformizerAt h w ^ D w ∈ localUnits w
    rw [he, zpow_zero]
    exact (localUnits w).one_mem⟩

theorem lift_apply : ideleGroupEquiv k F (lift h D) v = uniformizerAt h v ^ D v := by
  unfold lift
  erw [MulEquiv.apply_symm_apply]
  rfl

theorem lift_add : lift h (D + E) = lift h D * lift h E := by
  apply (ideleGroupEquiv k F).injective
  rw [map_mul]
  ext w
  rw [RestrictedProduct.mul_apply, lift_apply, lift_apply, lift_apply,
    Finsupp.add_apply, zpow_add]

theorem divisor_lift : divisor h (lift h D) = D := by
  ext w
  rw [divisor_apply, lift_apply, ordAt_zpow, ordAt_uniformizerAt, mul_one]

theorem divisor_surjective : Function.Surjective (divisor h) :=
  fun D => ⟨lift h D, divisor_lift h D⟩

theorem quotient_integral_iff :
    x / y ∈ integralUnits k F ↔ divisor h x = divisor h y := by
  rw [← divisor_eq_zero_iff h, div_eq_mul_inv, divisor_mul, divisor_inv,
    ← sub_eq_add_neg, sub_eq_zero]

theorem quotient_lift : x / lift h (divisor h x) ∈ integralUnits k F :=
  (quotient_integral_iff h _ _).2 (divisor_lift h _).symm

/-- The full group of divisors is the quotient by the integral units.
No choice of a global generator of the divisor group is needed. -/
def quotientEquiv :
    ((FunctionFieldAdeleRing k F)ˣ ⧸ integralUnits k F) ≃*
      Multiplicative (GlobalFunctionFieldPlace k F →₀ ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq (divisorHom_ker h).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (divisorHom h) (fun D =>
      ⟨lift h D.toAdd, congrArg Multiplicative.ofAdd (divisor_lift h D.toAdd)⟩))

theorem quotientEquiv_mk :
    quotientEquiv h (QuotientGroup.mk' (integralUnits k F) x) =
      Multiplicative.ofAdd (divisor h x) := rfl

theorem quotientEquiv_symm :
    (quotientEquiv h).symm (Multiplicative.ofAdd D) =
      QuotientGroup.mk' (integralUnits k F) (lift h D) := by
  apply (quotientEquiv h).injective
  rw [MulEquiv.apply_symm_apply, quotientEquiv_mk, divisor_lift]

omit [Algebra (RatFunc k) F] in
theorem discrete_quotient :
    DiscreteTopology ((FunctionFieldAdeleRing k F)ˣ ⧸ integralUnits k F) :=
  QuotientGroup.discreteTopology (integralUnits_open k F)

include h in
/-- A compact subgroup has trivial image at *every* order, including
the orders at the places above infinity. -/
theorem compact_le_integralUnits (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hc : IsCompact (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    L ≤ integralUnits k F := by
  intro z hz
  rw [← divisor_eq_zero_iff h]
  ext w
  let f : (FunctionFieldAdeleRing k F)ˣ → ℤ := fun t => divisor h t w
  have hcont : Continuous f := ((divisor_locallyConstant h).comp (fun D => D w)).continuous
  have hf := (hc.image hcont).finite_of_discrete
  change f z = 0
  by_contra hn
  have hi : Function.Injective (fun n : ℤ => n * f z) :=
    fun _ _ e => mul_right_cancel₀ hn e
  apply Set.infinite_univ (α := ℤ)
  apply (hf.preimage hi.injOn).subset
  intro n _
  refine ⟨z ^ n, L.zpow_mem hz n, ?_⟩
  change ordAt h w (ideleGroupEquiv k F (z ^ n) w) =
    n * ordAt h w (ideleGroupEquiv k F z w)
  rw [map_zpow]
  exact ordAt_zpow h w _ n

include h in
/-- For a closed subgroup the converse holds, with no open hypothesis. -/
theorem compact_iff_le_integralUnits (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hc : IsClosed (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    IsCompact (L : Set (FunctionFieldAdeleRing k F)ˣ) ↔ L ≤ integralUnits k F :=
  ⟨compact_le_integralUnits h L, fun hle =>
    (integralUnits_compact k F h).of_isClosed_subset hc hle⟩

end Liuxiv.FunctionFieldIdeleDivisor
end
