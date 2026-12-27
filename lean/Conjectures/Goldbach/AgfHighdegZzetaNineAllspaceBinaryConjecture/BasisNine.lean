import Conjectures.Goldbach.AgfHighdegZzetaNineInertTwoAndRamifiedThree

-- SPDX-License-Identifier: Apache-2.0
/- The identification with the ring of integers follows the cyclotomic
   argument of @quietsmile, AgfHighdegZzetaNineMitsuiTernaryTheorem/Nine,
   proof repository commit 394f80a4a, Apache 2.0. -/
namespace CycloNine

open NumberField IsCyclotomicExtension Polynomial

noncomputable section

abbrev K := CyclotomicField (3 ^ 2) ℚ
abbrev O := 𝓞 K
abbrev poly : ℤ[X] := X^6 + X^3 + 1
abbrev A := ℤ[X] ⧸ Ideal.span ({poly} : Set ℤ[X])

local instance : IsCyclotomicExtension {3 ^ 2} ℚ K :=
  CyclotomicField.isCyclotomicExtension _ _

def root : K := zeta (3 ^ 2) ℚ K
theorem root_primitive : IsPrimitiveRoot root 9 := zeta_spec (3 ^ 2) ℚ K

def r : O := root_primitive.toInteger

theorem primitive : IsPrimitiveRoot r 9 := root_primitive.toInteger_isPrimitiveRoot

theorem poly_min : poly = minpoly ℤ root := by
  have hz := zeta_spec (3 ^ 2) ℚ K
  change X^6 + X^3 + 1 = minpoly ℤ (zeta (3^2) ℚ K)
  refine Eq.trans ?_ (cyclotomic_eq_minpoly hz (by decide))
  rw [cyclotomic_prime_pow_eq_geom_sum (n := 1) Nat.prime_three]
  simp [Finset.sum_range_succ]
  ring

def model : A ≃+* O := by
  change (ℤ[X] ⧸ Ideal.span ({poly} : Set ℤ[X])) ≃+* O
  rw [poly_min]
  let hz := zeta_spec (3 ^ 2) ℚ K
  exact ((minpoly.equivAdjoin (hz.isIntegral (by decide))).trans
    hz.adjoinEquivRingOfIntegers).toRingEquiv

theorem prime_two : Prime (2 : O) := by
  have h : Prime (Ideal.Quotient.mk (Ideal.span ({poly} : Set ℤ[X])) (C 2)) :=
    Conjectures.Goldbach.AgfHighdegZzetaNineInertTwoAndRamifiedThree.2.2
  have hp : Prime (2 : A) := by simpa only [map_ofNat] using h
  simpa only [map_ofNat] using (MulEquiv.prime_iff model).mpr hp

section


variable {R : Type*} [CommRing R]

/-- The positive power is one in every residue field where z is nonzero.
This construction works at once for all unit offsets, even over a ring
with nilpotent elements. -/
theorem regular_translate [Finite R] (z : R) :
    ∃ b : R, ∀ u : R, IsUnit u → IsUnit (b + z*u) := by
  have rep : ∃ a d : ℕ, 0 < d ∧ z ^ a = z ^ (a + d) := by
    obtain ⟨a,b,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => z ^ n)
    rcases lt_or_gt_of_ne h with lt | gt
    · exact ⟨a,b-a,by omega,by rw [Nat.add_sub_of_le lt.le]; exact e⟩
    · exact ⟨b,a-b,by omega,by rw [Nat.add_sub_of_le gt.le]; exact e.symm⟩
  obtain ⟨a,d,hd,he⟩ := rep
  refine ⟨1 - z^d, fun u hu => ?_⟩
  by_contra hn
  obtain ⟨M,hM,hx⟩ := exists_max_ideal_of_mem_nonunits hn
  let _ := Ideal.Quotient.field M
  let π := Ideal.Quotient.mk M
  have hx' : π (1 - z^d + z*u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [map_add,map_sub,map_pow,map_one,map_mul] at hx'
  by_cases h : π z = 0
  · simp [h,zero_pow hd.ne'] at hx'
  have ee := congrArg π he
  rw [map_pow,map_pow,pow_add] at ee
  have e : π z ^ d = 1 := mul_left_cancel₀ (pow_ne_zero a h) (ee.symm.trans (mul_one _).symm)
  rw [e,sub_self,zero_add] at hx'
  exact (mul_ne_zero h (hu.map π).ne_zero) hx'


end
def t : O := -(r + r^8)
def w : O := r^3
theorem ru : IsUnit r := primitive.isUnit (by decide)
theorem wu : IsUnit w := ru.pow 3
theorem r9 : r^9 = 1 := primitive.pow_eq_one
theorem cycl : r^6 + r^3 + 1 = 0 := by
  have hn : r^3 - 1 ≠ 0 := by
    intro h
    have e := primitive.pow_inj (i := 3) (j := 0) (by decide) (by decide)
      ((sub_eq_zero.mp h).trans (pow_zero _).symm)
    contradiction
  apply mul_left_cancel₀ hn
  linear_combination r9

theorem tr : t*r = -r^2 - 1 := by
  unfold t
  linear_combination -r9

theorem rel : t^3 = 3*t + 1 := by
  apply mul_right_cancel₀ (pow_ne_zero 3 ru.ne_zero)
  calc
    _ = (t*r)^3 := by ring
    _ = (3*(t*r)*r^2 + r^3) := by rw [tr]; linear_combination -cycl
    _ = _ := by ring

theorem tdef : t = r^2 + r^5 - r := by
  unfold t
  linear_combination -r^2 * cycl

theorem sqtr : t^2*r = r^3 + 2*r - r^5 - r^2 := by
  calc
    _ = t*(t*r) := by ring
    _ = -(t*r)*r - t := by linear_combination t * tr
    _ = _ := by rw [tr,tdef]; ring

theorem sqt : t^2 = r^2 - r^4 - r + 2 := by
  apply mul_right_cancel₀ ru.ne_zero
  rw [sqtr]
  ring

theorem wr : w = (t^2-1)*r + t := by
  unfold w
  linear_combination -sqtr - tdef

theorem neSq : t^2-1 ≠ 0 := by
  intro h
  have h' : 2*t = -1 := by linear_combination t*h - rel
  have h'' : (3 : O) = 0 := by linear_combination (2*t-1)*h' - 4*h
  exact (by norm_num : (3 : O) ≠ 0) h''

def powers : Module.Basis (Fin 6) ℤ O :=
  let _ : IsCyclotomicExtension {9} ℚ K := CyclotomicField.isCyclotomicExtension _ _
  let P := root_primitive.integralPowerBasis
  let hd : P.dim = 6 := root_primitive.integralPowerBasis_dim.trans (by decide)
  P.basis.reindex (finCongr hd)

lemma powers_eq (i : Fin 6) : powers i = r ^ i.val := by
  let _ : IsCyclotomicExtension {9} ℚ K := CyclotomicField.isCyclotomicExtension _ _
  unfold powers
  simp only [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    root_primitive.integralPowerBasis_gen]
  rfl

def expansion := powers.equivFun.symm

theorem expansion_eq (v : Fin 6 → ℤ) :
    expansion v = v 0 + (v 1 : O)*r + (v 2 : O)*r^2 + (v 3 : O)*r^3 +
      (v 4 : O)*r^4 + (v 5 : O)*r^5 := by
  rw [expansion, Module.Basis.equivFun_symm_apply]
  simp [Fin.sum_univ_succ,powers_eq,zsmul_eq_mul]
  ring

end
end CycloNine
