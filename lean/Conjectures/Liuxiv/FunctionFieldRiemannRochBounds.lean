import Conjectures.Liuxiv.FunctionFieldUnramifiedCharacter
import Conjectures.Liuxiv.PrincipalAdeleDiscreteness

/-!
# Rational sections of a divisor and their one-place increments

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(1),(7),(8), pp. 7 and 9.
These elementary dimension bounds link the adelic quotient to the
weighted degree, using the actual residue field at each closed place.
-/
noncomputable section
namespace Liuxiv.FunctionFieldRiemannRochBounds

open FunctionFieldIdeleDivisor FunctionFieldIdeleDegree
open PrincipalAdeleDiscreteness FunctionFieldIdeleTopology

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F)
variable (D E : GlobalFunctionFieldPlace k F →₀ ℤ)
variable (v : GlobalFunctionFieldPlace k F)

/-- Rational sections, with zero included. -/
def space : Submodule k F := boundedSpace h (lift h D)

def ell : ℕ := Module.finrank k (space h D)

theorem space_finite : (space h D : Set F).Finite :=
  boundedSpace_finite h _

theorem space_finiteDimensional : FiniteDimensional k (space h D) :=
  boundedSpace_finiteDimensional h _

theorem space_divisor (a : (FunctionFieldAdeleRing k F)ˣ) :
    space h (divisor h a) = boundedSpace h a :=
  boundedSpace_eq_of_unit h _ _ (quotient_lift h a)

theorem space_zero : space h 0 = Submodule.span k {(1 : F)} := by
  rw [← divisor_one h, space_divisor, boundedSpace_one]

theorem ell_zero : ell h 0 = 1 := by
  rw [ell, ← divisor_one h, space_divisor, boundedSpace_one_finrank]

theorem ell_principal_translate (x : Fˣ) :
    ell h (D + divisor h (diagonalUnitsEmbedding h x)) = ell h D := by
  have e : divisor h (lift h D * diagonalUnitsEmbedding h x) =
      D + divisor h (diagonalUnitsEmbedding h x) := by
    rw [divisor_mul, divisor_lift]
  rw [ell, ← e, space_divisor, finrank_principal_translate]
  rfl

theorem ell_principal (x : Fˣ) :
    ell h (divisor h (diagonalUnitsEmbedding h x)) = 1 := by
  rw [ell, space_divisor, finrank_principal]

theorem mem_space_unit (x : Fˣ) :
    x.val ∈ space h D ↔
      ∀ w, 0 ≤ D w + divisor h (diagonalUnitsEmbedding h x) w := by
  rw [space, mem_boundedSpace]
  apply forall_congr'
  intro w
  have e := ordAt_nonneg_iff h w
    (ideleGroupEquiv k F (lift h D * diagonalUnitsEmbedding h x) w)
  rw [← divisor_apply, divisor_mul, Finsupp.add_apply, divisor_lift] at e
  exact e.symm

theorem space_mono (he : D ≤ E) : space h D ≤ space h E := by
  intro x hx
  by_cases hz : x = 0
  · exact hz.symm ▸ (space h E).zero_mem
  let u := Units.mk0 x hz
  have hu := (mem_space_unit h D u).mp hx
  exact (mem_space_unit h E u).mpr (fun w => (hu w).trans (add_le_add (he w) le_rfl))

theorem ell_mono (he : D ≤ E) : ell h D ≤ ell h E := by
  have := space_finiteDimensional h E
  exact Submodule.finrank_mono (space_mono h D E he)

/-- Local coefficient after multiplying by a lift of D. -/
def localEntry : space h D →ₗ[k] v.localIntegers where
  toFun x := ⟨(lift h D).val v * algebraMap F v.localField x.val,
    (mem_boundedSpace h (lift h D) x.val).mp x.property v⟩
  map_add' x y := by
    apply Subtype.ext
    change (lift h D).val v * algebraMap F v.localField (x.val + y.val) =
      (lift h D).val v * algebraMap F v.localField x.val +
        (lift h D).val v * algebraMap F v.localField y.val
    rw [RingHom.map_add, mul_add]
  map_smul' c x := by
    apply Subtype.ext
    change (lift h D).val v * algebraMap F v.localField (c • x.val) =
      algebraMap F v.localField (algebraMap k F c) *
        ((lift h D).val v * algebraMap F v.localField x.val)
    rw [Algebra.smul_def, RingHom.map_mul, mul_left_comm]

/-- The leading coefficient, valued in the actual local residue field. -/
def evaluation : space h D →ₗ[k] v.localResidueField :=
  (IsScalarTower.toAlgHom k v.localIntegers v.localResidueField).toLinearMap.comp
    (localEntry h D v)

theorem evaluation_apply (x : space h D) :
    evaluation h D v x = IsLocalRing.residue v.localIntegers (localEntry h D v x) :=
  rfl

theorem mem_space_sub_single (x : Fˣ) (hx : x.val ∈ space h D) :
    x.val ∈ space h (D - Finsupp.single v 1) ↔
      0 < D v + divisor h (diagonalUnitsEmbedding h x) v := by
  classical
  rw [mem_space_unit]
  constructor
  · intro H
    have hp := H v
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at hp
    omega
  · intro hp w
    rw [Finsupp.sub_apply]
    by_cases hw : v = w
    · subst w
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne (Ne.symm hw), sub_zero]
      exact (mem_space_unit h D x).mp hx w

theorem evaluation_eq_zero_iff (x : space h D) :
    evaluation h D v x = 0 ↔ x.val ∈ space h (D - Finsupp.single v 1) := by
  by_cases hz : x.val = 0
  · have h0 : x = 0 := Subtype.ext hz
    subst x
    exact iff_of_true (map_zero _) (space h _).zero_mem
  let y := Units.mk0 x.val hz
  have e := ordAt_pos_iff h v
    (ideleGroupEquiv k F (lift h D * diagonalUnitsEmbedding h y) v)
  rw [← divisor_apply, divisor_mul, Finsupp.add_apply, divisor_lift] at e
  have eq := mem_space_sub_single h D v y x.property
  rw [evaluation_apply, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  exact e.symm.trans eq.symm

theorem space_sub_single_le : space h (D - Finsupp.single v 1) ≤ space h D := by
  apply space_mono
  apply sub_le_self
  exact Finsupp.single_nonneg.mpr zero_le_one

def kernelEquiv :
    LinearMap.ker (evaluation h D v) ≃ₗ[k] space h (D - Finsupp.single v 1) where
  toFun x := ⟨x.val.val, (evaluation_eq_zero_iff h D v x.val).mp x.property⟩
  invFun y :=
    ⟨⟨y.val, space_sub_single_le h D v y.property⟩,
      (evaluation_eq_zero_iff h D v _).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact dimension jump, valid also when the residue image is proper. -/
theorem ell_sub_single_eq :
    ell h D = ell h (D - Finsupp.single v 1) +
      Module.finrank k (LinearMap.range (evaluation h D v)) := by
  have := space_finiteDimensional h D
  have eq := (evaluation h D v).finrank_range_add_finrank_ker
  rw [(kernelEquiv h D v).finrank_eq, add_comm] at eq
  exact eq.symm

theorem ell_sub_single_le :
    ell h D ≤ ell h (D - Finsupp.single v 1) + v.degree := by
  have : Finite v.localResidueField := v.localResidueField_finite h
  have : FiniteDimensional k v.localResidueField := Module.Finite.of_finite
  rw [ell_sub_single_eq h D v, ← v.localResidueField_finrank]
  exact Nat.add_le_add_left (Submodule.finrank_le _) _

theorem ell_add_single_le :
    ell h (D + Finsupp.single v 1) ≤ ell h D + v.degree := by
  have e := ell_sub_single_le h (D + Finsupp.single v 1) v
  rw [add_sub_cancel_right] at e
  exact e

theorem ell_add_single_nat (n : ℕ) :
    (ell h (D + Finsupp.single v (n : ℤ)) : ℤ) ≤
      ell h D + (v.degree : ℤ) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Finsupp.single_add, ← add_assoc, mul_add, mul_one]
    have hle := ell_add_single_le h (D + Finsupp.single v (n : ℤ)) v
    omega

/-- Removing the support one point at a time costs at most the
residue degree per unit of multiplicity. -/
theorem ell_add_effective_le (hE : 0 ≤ E) :
    (ell h (D + E) : ℤ) ≤ ell h D + weighted E := by
  classical
  induction E using Finsupp.induction₂ with
  | zero => simp
  | add_single w b E hw _ ih =>
    have h0 : E w = 0 := Finsupp.notMem_support_iff.mp hw
    have hb : 0 ≤ b := by
      have hp := hE w
      rwa [Finsupp.add_apply, Finsupp.single_eq_same, h0, Finsupp.zero_apply, zero_add] at hp
    have hE' : 0 ≤ E := by
      intro u
      by_cases he : u = w
      · subst u
        rw [Finsupp.zero_apply, h0]
      · have hp := hE u
        rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne he, add_zero] at hp
    have hl := ell_add_single_nat h (D + E) w b.toNat
    rw [Int.toNat_of_nonneg hb] at hl
    rw [← add_assoc, map_add, weighted_single]
    have hi := ih hE'
    omega

theorem ell_effective_le (hD : 0 ≤ D) :
    (ell h D : ℤ) ≤ 1 + weighted D := by
  simpa only [zero_add, ell_zero, Nat.cast_one] using ell_add_effective_le h 0 D hD

theorem ell_le_of_le (hDE : D ≤ E) :
    (ell h E : ℤ) ≤ ell h D + (weighted E - weighted D) := by
  have e := ell_add_effective_le h D (E - D) (sub_nonneg.mpr hDE)
  rwa [add_comm D, sub_add_cancel, map_sub] at e

/-- The constant functions belong to the bounded space exactly for effective divisors. -/
theorem one_mem_space_iff : (1 : F) ∈ space h D ↔ 0 ≤ D := by
  have hh := mem_space_unit h D 1
  rw [map_one, divisor_one] at hh
  change (1 : F) ∈ space h D ↔ ∀ w, 0 ≤ D w
  simpa only [Units.val_one, Finsupp.zero_apply, add_zero] using hh

theorem ell_effective_pos (hD : 0 ≤ D) : 0 < ell h D := by
  have e := ell_mono h 0 D hD
  rw [ell_zero] at e
  exact e

theorem ell_principal_upper (x : Fˣ)
    (hx : 0 ≤ D + divisor h (diagonalUnitsEmbedding h x)) :
    (ell h D : ℤ) ≤ 1 + weighted D + degree h (diagonalUnitsEmbedding h x) := by
  have e := ell_effective_le h _ hx
  rw [ell_principal_translate, map_add, ← add_assoc] at e
  exact e


/-- Equality in the one-place bound is equivalent to prescribing an arbitrary
residue while keeping all the other bounds. -/
theorem ell_sub_single_max_iff :
    ell h D = ell h (D - Finsupp.single v 1) + v.degree ↔
      Function.Surjective (evaluation h D v) := by
  have : Finite v.localResidueField := v.localResidueField_finite h
  have : FiniteDimensional k v.localResidueField := Module.Finite.of_finite
  rw [ell_sub_single_eq h D v, Nat.add_right_inj, ← v.localResidueField_finrank,
    ← LinearMap.range_eq_top]
  exact ⟨Submodule.eq_top_of_finrank_eq, fun e => by rw [e, finrank_top]⟩

theorem space_eq_bot_of_neg (hD : D < 0) : space h D = ⊥ := by
  apply bot_unique
  intro x hx
  have h0 := space_mono h D 0 hD.le hx
  rw [space_zero, Submodule.mem_span_singleton] at h0
  obtain ⟨c, rfl⟩ := h0
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact (⊥ : Submodule k F).zero_mem
  · have hm := (space h D).smul_mem c⁻¹ hx
    rw [inv_smul_smul₀ hc] at hm
    exact False.elim (hD.not_ge ((one_mem_space_iff h D).mp hm))

theorem ell_eq_zero_of_neg (hD : D < 0) : ell h D = 0 := by
  rw [ell, space_eq_bot_of_neg h D hD, finrank_bot]

theorem ell_neg_single :
    ell h (-Finsupp.single v 1) = 0 := by
  apply ell_eq_zero_of_neg
  apply neg_lt_zero.mpr
  refine lt_of_le_of_ne (Finsupp.single_nonneg.mpr zero_le_one) ?_
  intro e
  have he := DFunLike.congr_fun e v
  rw [Finsupp.zero_apply, Finsupp.single_eq_same] at he
  exact zero_ne_one he

theorem evaluation_zero_surjective_iff :
    Function.Surjective (evaluation h 0 v) ↔ v.degree = 1 := by
  rw [← ell_sub_single_max_iff, ell_zero, zero_sub, ell_neg_single, zero_add, eq_comm]

/-- The contribution of an effective divisor not accounted for by the
dimension jump from L(0). This expression also makes sense for arbitrary D. -/
def defect : ℤ := 1 + weighted D - (ell h D : ℤ)

theorem defect_zero : defect h 0 = 0 := by
  simp [defect, ell_zero]

theorem defect_mono (hDE : D ≤ E) : defect h D ≤ defect h E := by
  have e := ell_le_of_le h D E hDE
  unfold defect
  omega

theorem defect_principal_translate (c : Fˣ) :
    defect h (D + divisor h (diagonalUnitsEmbedding h c)) =
      defect h D + degree h (diagonalUnitsEmbedding h c) := by
  rw [defect, defect, ell_principal_translate, map_add, degree]
  omega

end Liuxiv.FunctionFieldRiemannRochBounds
end
