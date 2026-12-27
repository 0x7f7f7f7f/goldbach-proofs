import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.Principal
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.Biclique
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.Separation
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.MetricFacts

-- SPDX-License-Identifier: Apache-2.0
/- Coordinates grouped in two triples. The names for the elementary
ring and norm operations follow dhw1225's FieldSupply (2e79e8c715).
Only the real triples use the cubic multiplication law. -/

namespace NineCM
noncomputable section

export Cubic81 (metric_neg metric_prod)
abbrev Triple := CycloNine.Vec

namespace Field
def coords : Triple ≃+ O := CycloNine.coords
def ofTriple : Triple →+ O := coords.toAddMonoidHom
theorem ofTriple_inj : Function.Injective ofTriple := coords.injective
theorem ofTriple_onto : Function.Surjective ofTriple := coords.surjective
theorem ofTriple_def (x y : Cubic81.Triple) :
    ofTriple (x,y) = CycloNine.cubic x + CycloNine.r * CycloNine.cubic y := rfl
end Field

open NineCM.Field

def normForm (x : Triple) : ℤ := Algebra.norm ℤ (ofTriple x)
def good (x : Triple) : Prop := (normForm x).natAbs.Prime
def prod (x y : Triple) : Triple := coords.symm (ofTriple x * ofTriple y)
def one : Triple := coords.symm 1

namespace Field
theorem ofTriple_mul (x y : Triple) : ofTriple (prod x y) = ofTriple x * ofTriple y :=
  coords.apply_symm_apply _
theorem ofTriple_one : ofTriple one = 1 := coords.apply_symm_apply _
theorem norm_eq (x : Triple) : Algebra.norm ℤ (ofTriple x) = normForm x := rfl
end Field

@[simp] theorem one_prod (x : Triple) : prod one x = x := by
  apply ofTriple_inj
  rw [ofTriple_mul,ofTriple_one,one_mul]

theorem prod_comm (x y : Triple) : prod x y = prod y x := by
  apply ofTriple_inj
  rw [ofTriple_mul,ofTriple_mul,mul_comm]

theorem prod_assoc (x y z : Triple) : prod (prod x y) z = prod x (prod y z) := by
  apply ofTriple_inj
  simp only [ofTriple_mul,mul_assoc]

theorem prod_sub (u x y : Triple) : prod u (x-y) = prod u x - prod u y := by
  apply ofTriple_inj
  simp only [map_sub,ofTriple_mul,mul_sub]

theorem prod_add (u x y : Triple) : prod u (x+y) = prod u x + prod u y := by
  apply ofTriple_inj
  simp only [map_add,ofTriple_mul,mul_add]

theorem prod_ne {x y : Triple} (hx : x ≠ 0) (hy : y ≠ 0) : prod x y ≠ 0 := by
  have h (u : Triple) (hu : u ≠ 0) : ofTriple u ≠ 0 :=
    fun e => hu (ofTriple_inj (e.trans (map_zero _).symm))
  intro e
  apply mul_ne_zero (h _ hx) (h _ hy)
  rw [← ofTriple_mul,e,map_zero]

@[simp] theorem norm_one : normForm one = 1 := by rw [normForm,ofTriple_one,map_one]

theorem norm_prod (x y : Triple) : normForm (prod x y) = normForm x * normForm y := by
  rw [normForm,ofTriple_mul,map_mul]
  rfl

theorem norm_ne {x : Triple} (hx : x ≠ 0) : normForm x ≠ 0 := by
  intro h
  have h' : CMGold.nrm (ofTriple x) = 0 := congrArg Int.natAbs h
  exact hx (ofTriple_inj ((CMGold.nrm_eq_zero.mp h').trans (map_zero _).symm))

theorem norm_eq_one (x : Triple) : (normForm x).natAbs = 1 ↔ IsUnit (ofTriple x) := by
  rw [← Ideal.span_singleton_eq_top, ← Ideal.absNorm_eq_one_iff,Ideal.absNorm_span_singleton]
  rfl

theorem inverse_exists {x : Triple} (hx : (normForm x).natAbs = 1) :
    ∃ y, prod y x = one ∧ (normForm y).natAbs = 1 := by
  obtain ⟨u,hu⟩ := (norm_eq_one x).mp hx
  obtain ⟨y,hy⟩ := ofTriple_onto (↑u⁻¹)
  refine ⟨y,ofTriple_inj ?_,(norm_eq_one y).mpr (hy.symm ▸ (u⁻¹).isUnit)⟩
  rw [ofTriple_mul,hy,← hu,Units.inv_mul,ofTriple_one]

theorem good_prime {x : Triple} (h : good x) : Prime (ofTriple x) := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,Nat.irreducible_iff_prime]
  exact Nat.prime_iff.mp h

def Hit (z : Triple) : Prop := ∃ p q : O, Prime p ∧ Prime q ∧ p+q=ofTriple z

theorem hit_of_edge {u x y z : Triple} (hu : (normForm u).natAbs = 1)
    (hx : good x) (hy : good y) (hd : x-y=prod u z) : Hit z := by
  obtain ⟨v,hv,hn⟩ := inverse_exists hu
  have aux (w : Triple) (hw : good w) : Prime (ofTriple (prod v w)) := by
    apply good_prime
    simpa only [good,norm_prod,Int.natAbs_mul,hn,one_mul] using hw
  refine ⟨_,_,aux _ hx,(aux _ hy).neg,?_⟩
  rw [← sub_eq_add_neg,← map_sub,← prod_sub,hd,← prod_assoc,hv,one_prod]

theorem hit_zero : Hit 0 :=
  ⟨2,-2,CycloNine.prime_two,CycloNine.prime_two.neg,by rw [add_neg_cancel,map_zero]⟩

theorem hit_quotient (h : ∀ z, Hit z) (a : CycloNine.A) :
    ∃ p q : CycloNine.A, Prime p ∧ Prime q ∧ p + q = a := by
  obtain ⟨z,hz⟩ := ofTriple_onto (CycloNine.model a)
  obtain ⟨x,y,hx,hy,he⟩ := h z
  let e := CycloNine.model.symm
  exact ⟨e x,e y,(MulEquiv.prime_iff e).mpr hx,(MulEquiv.prime_iff e).mpr hy,
    by rw [← map_add,he,hz]; exact CycloNine.model.symm_apply_apply _⟩

end
end NineCM
