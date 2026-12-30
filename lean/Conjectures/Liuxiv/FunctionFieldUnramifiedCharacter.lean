import Conjectures.Liuxiv.FunctionFieldIdeleDivisor
import Conjectures.Liuxiv.LatticeCharacterExtension

/-!
# Weighted degrees, unramified characters and their parameters

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(1),(7), pp. 7 and 9.
An idele collecting local uniformizers with signed exponents D has
degree ∑ᵥ [κ(v) : k] D(v). We use all places and identify the parameters modulo the annihilator
of the image. For a split torus over k(t) no redundancy remains.
-/

noncomputable section
namespace Liuxiv.FunctionFieldIdeleDegree

open FunctionFieldIdeleDivisor FunctionFieldIdeleTopology
open scoped BigOperators

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

def weight (v : GlobalFunctionFieldPlace k F) : ℤ →+ ℤ where
  toFun n := (v.degree : ℤ) * n
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

def weighted : (GlobalFunctionFieldPlace k F →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom weight

theorem weighted_apply (D : GlobalFunctionFieldPlace k F →₀ ℤ) :
    weighted D = ∑ v ∈ D.support, (v.degree : ℤ) * D v := rfl

theorem weighted_single (v : GlobalFunctionFieldPlace k F) (n : ℤ) :
    weighted (Finsupp.single v n) = (v.degree : ℤ) * n :=
  Finsupp.liftAddHom_apply_single weight v n

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
variable (x y : (FunctionFieldAdeleRing k F)ˣ)

def degree : ℤ := weighted (divisor h x)

theorem degree_eq_sum :
    degree h x = ∑ v ∈ (divisor h x).support,
      (v.degree : ℤ) * ordAt h v (ideleGroupEquiv k F x v) := rfl

theorem degree_one : degree h 1 = 0 := by rw [degree, divisor_one, map_zero]

theorem degree_mul : degree h (x * y) = degree h x + degree h y := by
  simp only [degree, divisor_mul, map_add]

theorem degree_inv : degree h x⁻¹ = -degree h x := by
  simp only [degree, divisor_inv, map_neg]

def degreeHom : (FunctionFieldAdeleRing k F)ˣ →* Multiplicative ℤ where
  toFun z := Multiplicative.ofAdd (degree h z)
  map_one' := congrArg Multiplicative.ofAdd (degree_one h)
  map_mul' z t := congrArg Multiplicative.ofAdd (degree_mul h z t)

theorem degree_zpow (n : ℤ) : degree h (x ^ n) = n * degree h x := by
  have e := congrArg Multiplicative.toAdd (map_zpow (degreeHom h) x n)
  simpa only [degreeHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    toAdd_zpow, zsmul_eq_mul, Int.cast_id] using e

theorem degree_locallyConstant : IsLocallyConstant (degree h) :=
  (divisor_locallyConstant h).comp weighted

theorem degree_continuous : Continuous (degree h) := (degree_locallyConstant h).continuous

theorem degree_integral (hx : x ∈ integralUnits k F) : degree h x = 0 := by
  rw [degree, (divisor_eq_zero_iff h x).2 hx, map_zero]

theorem degree_lift (D : GlobalFunctionFieldPlace k F →₀ ℤ) :
    degree h (lift h D) = weighted D := by
  rw [degree, divisor_lift]

theorem degree_single (v : GlobalFunctionFieldPlace k F) (n : ℤ) :
    degree h (lift h (Finsupp.single v n)) = (v.degree : ℤ) * n := by
  rw [degree_lift, weighted_single]

theorem degree_uniformizer (v : GlobalFunctionFieldPlace k F) :
    degree h (lift h (Finsupp.single v 1)) = v.degree := by
  rw [degree_single, mul_one]

/-- The image is exactly the subgroup of weighted degrees, without a degree-one
    place hypothesis. -/
theorem range_degree : Set.range (degree h) =
    Set.range (weighted : (GlobalFunctionFieldPlace k F →₀ ℤ) → ℤ) := by
  ext n
  exact ⟨fun ⟨z, hz⟩ => ⟨divisor h z, hz⟩, fun ⟨D, hD⟩ =>
    ⟨lift h D, (degree_lift h D).trans hD⟩⟩

theorem dvd_all_degrees_iff (m : ℤ) :
    (∀ z, m ∣ degree h z) ↔ ∀ v : GlobalFunctionFieldPlace k F, m ∣ (v.degree : ℤ) := by
  constructor
  · intro e v
    rw [← degree_uniformizer h v]
    exact e _
  · intro e z
    rw [degree_eq_sum]
    exact Finset.dvd_sum fun v _ => dvd_mul_of_dvd_left (e v) _

theorem degree_zero_of_compact (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hL : IsCompact (L : Set (FunctionFieldAdeleRing k F)ˣ)) (hx : x ∈ L) :
    degree h x = 0 :=
  degree_integral h x (compact_le_integralUnits h L hL hx)

variable {C : Type*} [Group C] (c : C)

def twist : (FunctionFieldAdeleRing k F)ˣ →* C where
  toFun z := c ^ degree h z
  map_one' := by rw [degree_one, zpow_zero]
  map_mul' z t := by rw [degree_mul, zpow_add]

theorem twist_apply : twist h c x = c ^ degree h x := rfl

theorem twist_locallyConstant : IsLocallyConstant (twist h c) :=
  (degree_locallyConstant h).comp (fun n : ℤ => c ^ n)

theorem twist_single (v : GlobalFunctionFieldPlace k F) (n : ℤ) :
    twist h c (lift h (Finsupp.single v n)) = c ^ ((v.degree : ℤ) * n) := by
  rw [twist_apply, degree_single]

theorem twist_compact (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hL : IsCompact (L : Set (FunctionFieldAdeleRing k F)ˣ)) (hx : x ∈ L) :
    twist h c x = 1 := by
  rw [twist_apply, degree_zero_of_compact h x L hL hx, zpow_zero]

theorem ratFunc_degree_surjective (k : Type*) [Field k] [Finite k] :
    Function.Surjective (degree (ratFunc_isGlobalFunctionField k inferInstance)) := by
  let hk := ratFunc_isGlobalFunctionField k inferInstance
  intro n
  exact ⟨lift hk (Finsupp.single (ratFuncInftyPlace k) n),
    by rw [degree_single, ratFuncInftyPlace_degree, Nat.cast_one, one_mul]⟩

end Liuxiv.FunctionFieldIdeleDegree
end

noncomputable section
namespace Liuxiv.FunctionFieldUnramifiedCharacter

open FunctionFieldIdeleDegree FunctionFieldIdeleDivisor LatticeCharacterExtension

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F)
variable {A ι : Type*} [Group A] (φ : ι → A →* (FunctionFieldAdeleRing k F)ˣ)

/-- Take the degrees of a family of idele-valued characters. In the
application, φ i is evaluation of the i-th rational character on points. -/
def degreeVector : A →* Multiplicative (ι → ℤ) where
  toFun a := Multiplicative.ofAdd (fun i => degree h (φ i a))
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    change degree h (φ i 1) = 0
    rw [map_one, degree_one]
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    funext i
    change degree h (φ i (a * b)) = degree h (φ i a) + degree h (φ i b)
    rw [map_mul, degree_mul]

theorem degreeVector_apply (a : A) (i : ι) :
    (degreeVector h φ a).toAdd i =
      ∑ v ∈ (divisor h (φ i a)).support,
        (v.degree : ℤ) * ordAt h v (ideleGroupEquiv k F (φ i a) v) := rfl

theorem mem_degreeVector_ker (a : A) :
    a ∈ (degreeVector h φ).ker ↔ ∀ i, degree h (φ i a) = 0 := by
  rw [MonoidHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff]
  exact funext_iff

/-- The actual subgroup of the lattice, without a full-image assumption. -/
def degreeQuotient :
    (A ⧸ (degreeVector h φ).ker) ≃* (degreeVector h φ).range :=
  QuotientGroup.quotientKerEquivRange (degreeVector h φ)

theorem degreeQuotient_mk (a : A) :
    (degreeQuotient h φ (QuotientGroup.mk' (degreeVector h φ).ker a)).val =
      degreeVector h φ a := rfl

variable [Fintype ι] {C : Type*} [Field C]

def chi (c : ι → Cˣ) : A →* Cˣ := fromConstants (degreeVector h φ) c

theorem chi_apply (c : ι → Cˣ) (a : A) :
    chi h φ c a =
      ∏ i, c i ^ (∑ v ∈ (divisor h (φ i a)).support,
        (v.degree : ℤ) * ordAt h v (ideleGroupEquiv k F (φ i a) v)) := rfl

theorem trivial_on_ker (c : ι → Cˣ) :
    (degreeVector h φ).ker ≤ (chi h φ c).ker :=
  ker_le_fromConstants _ c

theorem unramified_iff [IsAlgClosed C] (χ : A →* Cˣ) :
    (degreeVector h φ).ker ≤ χ.ker ↔ ∃ c : ι → Cˣ, χ = chi h φ c := by
  rw [character_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, MonoidHom.ext hc⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun _ => rfl⟩

/-- Parameter map to the group of characters of the degree quotient. -/
def parameters : (ι → Cˣ) →* ((A ⧸ (degreeVector h φ).ker) →* Cˣ) where
  toFun := quotientCharacter (degreeVector h φ)
  map_one' := by
    apply QuotientGroup.monoidHom_ext
    apply MonoidHom.ext
    intro a
    change (∏ i, (1 : Cˣ) ^ (degreeVector h φ a).toAdd i) = 1
    simp
  map_mul' c d := by
    apply QuotientGroup.monoidHom_ext
    apply MonoidHom.ext
    intro a
    change (∏ i, (c i * d i) ^ (degreeVector h φ a).toAdd i) =
      (∏ i, c i ^ (degreeVector h φ a).toAdd i) *
        ∏ i, d i ^ (degreeVector h φ a).toAdd i
    simp only [mul_zpow, Finset.prod_mul_distrib]

theorem parameters_mk (c : ι → Cˣ) (a : A) :
    parameters h φ c (QuotientGroup.mk' (degreeVector h φ).ker a) = chi h φ c a := rfl

theorem parameters_surjective [IsAlgClosed C] :
    Function.Surjective (parameters (C := C) h φ) :=
  quotientCharacter_surjective _

theorem parameters_mem_ker (c : ι → Cˣ) :
    c ∈ (parameters h φ).ker ↔
      ∀ n ∈ (degreeVector h φ).range, ∏ i, c i ^ (n.toAdd i) = 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · rintro hc _ ⟨a, rfl⟩
    exact DFunLike.congr_fun hc (QuotientGroup.mk' (degreeVector h φ).ker a)
  · intro hc
    apply QuotientGroup.monoidHom_ext
    exact MonoidHom.ext fun a => hc _ ⟨a, rfl⟩

/-- Only the annihilator of the actual degree image is redundant. -/
def characterEquiv [IsAlgClosed C] :
    ((ι → Cˣ) ⧸ (parameters h φ).ker) ≃* ((A ⧸ (degreeVector h φ).ker) →* Cˣ) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (parameters_surjective h φ)

theorem parameters_injective_of_surjective (hs : Function.Surjective (degreeVector h φ)) :
    Function.Injective (parameters (C := C) h φ) := by
  intro c d e
  apply fromConstants_injective_of_surjective (degreeVector h φ) hs
  exact MonoidHom.ext fun a =>
    DFunLike.congr_fun e (QuotientGroup.mk' (degreeVector h φ).ker a)

section Topology

variable [TopologicalSpace A] (hc : ∀ i, Continuous (φ i))

include hc in
theorem degreeVector_locallyConstant : IsLocallyConstant (degreeVector h φ) := by
  have hs : IsLocallyConstant (fun a => fun i => degree h (φ i a)) := by
    rw [IsLocallyConstant.iff_continuous]
    exact continuous_pi fun i => (degree_continuous h).comp (hc i)
  exact hs.comp Multiplicative.ofAdd

include hc in
theorem degreeVector_ker_open : IsOpen ((degreeVector h φ).ker : Set A) :=
  (degreeVector_locallyConstant h φ hc).isOpen_fiber 1

include hc in
theorem degreeQuotient_discrete [SeparatelyContinuousMul A] :
    DiscreteTopology (A ⧸ (degreeVector h φ).ker) :=
  QuotientGroup.discreteTopology (degreeVector_ker_open h φ hc)

include hc in
theorem chi_locallyConstant (c : ι → Cˣ) : IsLocallyConstant (chi h φ c) :=
  (degreeVector_locallyConstant h φ hc).comp
    (fun n : Multiplicative (ι → ℤ) => ∏ i, c i ^ n.toAdd i)

omit [Fintype ι] in
include hc in
theorem compact_le_ker (L : Subgroup A) (hL : IsCompact (L : Set A)) :
    L ≤ (degreeVector h φ).ker := by
  intro a ha
  apply (mem_degreeVector_ker h φ a).mpr
  intro i
  exact degree_zero_of_compact h _ (L.map (φ i)) (hL.image (hc i)) ⟨a, ha, rfl⟩

include hc in
theorem chi_compact (c : ι → Cˣ) (L : Subgroup A) (hL : IsCompact (L : Set A))
    {a : A} (ha : a ∈ L) : chi h φ c a = 1 :=
  trivial_on_ker h φ c (compact_le_ker h φ hc L hL ha)

end Topology

/-- The coordinate characters of the split torus. -/
def coordinate (k F ι : Type*) [Field k] [Field F] [Algebra k F] (i : ι) :
    (ι → (FunctionFieldAdeleRing k F)ˣ) →* (FunctionFieldAdeleRing k F)ˣ where
  toFun x := x i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem coordinate_continuous (k F ι : Type*) [Field k] [Field F] [Algebra k F] (i : ι) :
    Continuous (coordinate k F ι i) := continuous_apply i

theorem splitTorus_degree_surjective (k ι : Type*) [Field k] [Finite k] :
    Function.Surjective (degreeVector (ratFunc_isGlobalFunctionField k inferInstance)
      (coordinate k (RatFunc k) ι)) := by
  intro n
  choose x hx using fun i : ι => ratFunc_degree_surjective k (n.toAdd i)
  exact ⟨x, Multiplicative.toAdd.injective (funext hx)⟩

theorem splitTorus_parameters_bijective (k ι C : Type*) [Field k] [Finite k] [Fintype ι]
    [Field C] [IsAlgClosed C] :
    Function.Bijective (parameters (C := C) (ratFunc_isGlobalFunctionField k inferInstance)
      (coordinate k (RatFunc k) ι)) :=
  ⟨parameters_injective_of_surjective _ _ (splitTorus_degree_surjective k ι),
    parameters_surjective _ _⟩

end Liuxiv.FunctionFieldUnramifiedCharacter
end
