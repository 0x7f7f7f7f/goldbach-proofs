import Mathlib
import Conjectures.Goldbach.AntoQuarticPureThreeVsFiveFrobeniusParity

-- SPDX-License-Identifier: Apache-2.0
-- Includes changes from the Apache-2.0 quartic-2 development (gb_agoc_zfourth2_acct1).
-- Coordinate and edge argument adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FieldSupply.

/-!
# Integral arithmetic for the pure quartic order

A norm prime pair at a unit multiple of a displacement pulls back to
a representation of the displacement.  We write the adjugate using
the relative norm to the quadratic subfield.
-/

namespace Quartic3

abbrev Quad := ℤ × ℤ × ℤ × ℤ

def normForm (v : Quad) : ℤ :=
  let (a,b,c,d) := v
  (a^2 + 3*c^2 - 6*b*d)^2 - 3*(2*a*c - b^2 - 3*d^2)^2

def good (v : Quad) := (normForm v).natAbs.Prime

def one : Quad := (1,0,0,0)

def prod (x y : Quad) : Quad :=
  let (a,b,c,d) := x
  let (e,f,g,h) := y
  (a*e + 3*b*h + 3*c*g + 3*d*f,
   a*f + b*e + 3*c*h + 3*d*g,
   a*g + b*f + c*e + 3*d*h,
   a*h + b*g + c*f + d*e)

def reflect (x : Quad) : Quad := (x.1,-x.2.1,x.2.2.1,-x.2.2.2)

def inverseNumerator (x : Quad) : Quad :=
  let (a,b,c,d) := x
  prod (reflect x) (a^2 + 3*c^2 - 6*b*d,0,-(2*a*c - b^2 - 3*d^2),0)

@[simp] lemma norm_one : normForm one = 1 := by decide

@[simp] lemma norm_neg (x : Quad) : normForm (-x) = normForm x := by
  rcases x with ⟨a,b,c,d⟩
  change normForm (-a,-b,-c,-d) = _
  simp only [normForm]
  ring

theorem good_neg (x : Quad) : good (-x) ↔ good x := by simp [good]

@[simp] lemma reflect_reflect (x : Quad) : reflect (reflect x) = x := by
  simp [reflect]

@[simp] lemma norm_reflect (x : Quad) : normForm (reflect x) = normForm x := by
  rcases x with ⟨a,b,c,d⟩
  simp only [reflect,normForm]
  ring

lemma reflect_add (x y : Quad) : reflect (x+y) = reflect x + reflect y := by
  ext <;> simp [reflect] <;> ring

lemma reflect_prod (x y : Quad) : reflect (prod x y) = prod (reflect x) (reflect y) := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  ext <;> simp only [reflect,prod] <;> ring

@[simp] lemma one_prod (x : Quad) : prod one x = x := by
  rcases x with ⟨a,b,c,d⟩
  simp [prod,one]

lemma prod_comm (x y : Quad) : prod x y = prod y x := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  ext <;> simp only [prod] <;> ring

set_option maxHeartbeats 800000 in
lemma prod_assoc (x y z : Quad) : prod (prod x y) z = prod x (prod y z) := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  rcases z with ⟨i,j,k,l⟩
  ext <;> simp only [prod] <;> ring

lemma prod_sub (u x y : Quad) : prod u (x-y) = prod u x - prod u y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  rcases u with ⟨i,j,k,l⟩
  ext <;> simp only [prod, Prod.mk_sub_mk] <;> ring

set_option maxHeartbeats 1400000 in
theorem norm_prod (x y : Quad) : normForm (prod x y) = normForm x * normForm y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  simp only [prod,normForm]
  ring

theorem norm_expand (a b c d : ℤ) :
    normForm (a,b,c,d) =
      a ^ 4 - 12 * a ^ 2 * b * d - 6 * a ^ 2 * c ^ 2 + 12 * a * b ^ 2 * c + 36 * a * c * d ^ 2 -
      3 * b ^ 4 + 18 * b ^ 2 * d ^ 2 - 36 * b * c ^ 2 * d + 9 * c ^ 4 - 27 * d ^ 4 := by
  simp only [normForm]
  ring

def Admissible (x : Quad) := Even (x.1 + x.2.1 + x.2.2.1 + x.2.2.2)

theorem norm_odd (a b c d : ℤ) : Odd (normForm (a,b,c,d)) ↔ Odd (a+b+c+d) := by
  rw [norm_expand]
  exact Conjectures.Goldbach.AntoQuarticPureThreeVsFiveFrobeniusParity.1.2 a b c d

set_option maxHeartbeats 800000 in
theorem inv_num (x : Quad) :
    prod (inverseNumerator x) x = (normForm x,0,0,0) := by
  rcases x with ⟨a,b,c,d⟩
  ext <;> simp only [prod,normForm,inverseNumerator,reflect] <;> ring

theorem inverse_exists {x : Quad} (hx : (normForm x).natAbs = 1) :
    ∃ y, prod y x = one ∧ (normForm y).natAbs = 1 := by
  suffices ∃ y, prod y x = one by
    obtain ⟨y,hy⟩ := this
    have h := congrArg (fun u => (normForm u).natAbs) hy
    exact ⟨y,hy,by simpa [norm_prod,Int.natAbs_mul,hx] using h⟩
  rcases Int.natAbs_eq_iff.mp hx with h|h
  · exact ⟨inverseNumerator x, by rw [inv_num,h]; rfl⟩
  · refine ⟨prod (-one) (inverseNumerator x), ?_⟩
    rw [prod_assoc,inv_num,h]
    decide

def large (x : Quad) : Prop := good x ∧ 3 ≤ (normForm x).natAbs

def Hit (z : Quad) : Prop := ∃ x y : Quad, large x ∧ large y ∧ x+y=z

lemma large_neg (x : Quad) : large (-x) ↔ large x := by simp [large,good]

theorem large_odd {a b c d : ℤ} (hx : large (a,b,c,d)) : Odd (a+b+c+d) := by
  apply (norm_odd a b c d).mp
  have h := hx.1.odd_of_ne_two (by have := hx.2; omega)
  rcases Int.natAbs_eq_iff.mp (rfl : (normForm (a,b,c,d)).natAbs = _) with h₁|h₁
  · rw [h₁]
    exact_mod_cast h
  · rw [h₁]
    apply Odd.neg
    exact_mod_cast h

lemma Hit.admissible {z : Quad} (hz : Hit z) : Admissible z := by
  obtain ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩,hx,hy,rfl⟩ := hz
  change Even (a+e+(b+f)+(c+g)+(d+h))
  rw [show a+e+(b+f)+(c+g)+(d+h) = a+b+c+d+(e+f+g+h) by ring]
  exact (large_odd hx).add_odd (large_odd hy)

lemma prod_large {u x : Quad} (hu : (normForm u).natAbs = 1)
    (hx : large x) : large (prod u x) := by
  simpa [large,good,norm_prod,Int.natAbs_mul,hu] using hx

theorem hit_of_edge {u x y z : Quad} (hu : (normForm u).natAbs = 1)
    (hx : large x) (hy : large y) (hd : x-y=prod u z) : Hit z := by
  obtain ⟨v,hv,hn⟩ := inverse_exists hu
  refine ⟨prod v x, -(prod v y), prod_large hn hx,
    (large_neg _).mpr (prod_large hn hy), ?_⟩
  rw [← sub_eq_add_neg, ← prod_sub, hd, ← prod_assoc, hv, one_prod]

theorem hit_zero : Hit 0 := by
  let x : Quad := (0,1,0,0)
  have h : large x := by unfold x large good; decide +kernel
  exact ⟨x,-x,h,(large_neg _).mpr h,add_neg_cancel x⟩

end Quartic3
