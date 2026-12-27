import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for the pure quartic field of radicand seven from the Goldbach mini-fleet
-- AntoQuarticPureThreeAllspaceEvenSumConjecture development.
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Coordinate and edge argument adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FieldSupply.


/-!
# Integral arithmetic for the pure quartic order

A norm prime pair at a unit multiple of a displacement pulls back to
a representation of the displacement.  We write the adjugate using
the relative norm to the quadratic subfield.
-/

namespace Quartic7

abbrev Quad := ℤ × ℤ × ℤ × ℤ

def normForm (v : Quad) : ℤ :=
  let (a,b,c,d) := v
  (a^2 + 7*c^2 - 14*b*d)^2 - 7*(2*a*c - b^2 - 7*d^2)^2

def good (v : Quad) := (normForm v).natAbs.Prime

def one : Quad := (1,0,0,0)

def prod (x y : Quad) : Quad :=
  let (a,b,c,d) := x
  let (e,f,g,h) := y
  (a*e + 7*b*h + 7*c*g + 7*d*f,
   a*f + b*e + 7*c*h + 7*d*g,
   a*g + b*f + c*e + 7*d*h,
   a*h + b*g + c*f + d*e)

def reflect (x : Quad) : Quad := (x.1,-x.2.1,x.2.2.1,-x.2.2.2)

def inverseNumerator (x : Quad) : Quad :=
  let (a,b,c,d) := x
  prod (reflect x) (a^2 + 7*c^2 - 14*b*d,0,-(2*a*c - b^2 - 7*d^2),0)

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

set_option maxHeartbeats 1800000 in
theorem norm_prod (x y : Quad) : normForm (prod x y) = normForm x * normForm y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  simp only [normForm,prod]
  ring

def sumCoord (x : Quad) : ℤ := x.1+x.2.1+x.2.2.1+x.2.2.2

theorem norm_odd (x : Quad) : Odd (normForm x) ↔ Odd (sumCoord x) := by
  rcases x with ⟨a,b,c,d⟩
  simp +decide [sumCoord,normForm,Int.odd_add,Int.odd_sub,← Int.not_odd_iff_even,
    Int.odd_mul,Int.odd_pow]
  tauto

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

def Hit (z : Quad) : Prop := ∃ x y : Quad, good x ∧ good y ∧ 3 ≤ (normForm x).natAbs ∧ 3 ≤ (normForm y).natAbs ∧ x+y=z

lemma prod_good {u x : Quad} (hu : (normForm u).natAbs = 1)
    (hx : good x) : good (prod u x) := by
  simpa [good,norm_prod,Int.natAbs_mul,hu] using hx

theorem hit_of_edge {u x y z : Quad} (hu : (normForm u).natAbs = 1)
    (hx : good x) (hy : good y)
    (hx3 : 3 ≤ (normForm x).natAbs) (hy3 : 3 ≤ (normForm y).natAbs)
    (hd : x-y=prod u z) : Hit z := by
  obtain ⟨v,hv,hn⟩ := inverse_exists hu
  refine ⟨prod v x, -(prod v y), prod_good hn hx,
    (good_neg _).mpr (prod_good hn hy), ?_, ?_, ?_⟩
  · simpa [norm_prod,Int.natAbs_mul,hn] using hx3
  · simpa [norm_prod,Int.natAbs_mul,hn] using hy3
  rw [← sub_eq_add_neg, ← prod_sub, hd, ← prod_assoc, hv, one_prod]

theorem hit_zero : Hit 0 := by
  let x : Quad := (0,1,0,0)
  have h : good x := by unfold x good; decide +kernel
  exact ⟨x,-x,h,(good_neg _).mpr h,by decide +kernel,by rw [norm_neg]; decide +kernel,add_neg_cancel x⟩

lemma sum_parity {v : Quad} (hp : good v) (hl : 3 ≤ (normForm v).natAbs) :
    Odd (sumCoord v) := by
  apply (norm_odd v).mp
  rw [← Int.natAbs_odd]
  exact Nat.Prime.odd_of_ne_two hp (by omega)

lemma even_of_hit {z : Quad} (hz : Hit z) : Even (sumCoord z) := by
  obtain ⟨x,y,hx,hy,hx3,hy3,rfl⟩ := hz
  have he : sumCoord (x+y) = sumCoord x + sumCoord y := by simp only [sumCoord, Prod.fst_add, Prod.snd_add]; ring
  rw [he]
  exact (sum_parity hx hx3).add_odd (sum_parity hy hy3)

def poly (a b c d : ℤ) : ℤ :=
  a ^ 4 - 28 * a ^ 2 * b * d - 14 * a ^ 2 * c ^ 2 + 28 * a * b ^ 2 * c + 196 * a * c * d ^ 2 -
  7 * b ^ 4 + 98 * b ^ 2 * d ^ 2 - 196 * b * c ^ 2 * d + 49 * c ^ 4 - 343 * d ^ 4

lemma norm_poly (a b c d : ℤ) : normForm (a,b,c,d) = poly a b c d := by
  simp only [normForm,poly]
  ring

theorem frozen (h : ∀ z : Quad, Even (sumCoord z) → Hit z) : (by
  classical
  exact
    let nmQ7 (a b c d : ℤ) : ℤ :=
      a ^ 4 - 28 * a ^ 2 * b * d - 14 * a ^ 2 * c ^ 2 + 28 * a * b ^ 2 * c + 196 * a * c * d ^ 2 -
      7 * b ^ 4 + 98 * b ^ 2 * d ^ 2 - 196 * b * c ^ 2 * d + 49 * c ^ 4 - 343 * d ^ 4
    ∀ u v w z : ℤ,
      (∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ,
        3 ≤ (nmQ7 a₁ b₁ c₁ d₁).natAbs ∧ (nmQ7 a₁ b₁ c₁ d₁).natAbs.Prime ∧
        3 ≤ (nmQ7 a₂ b₂ c₂ d₂).natAbs ∧ (nmQ7 a₂ b₂ c₂ d₂).natAbs.Prime ∧
        a₁ + a₂ = u ∧ b₁ + b₂ = v ∧ c₁ + c₂ = w ∧ d₁ + d₂ = z) ↔ Even (u + v + w + z)) := by
  change ∀ u v w z : ℤ,
      (∃ a b c d e f g i : ℤ, 3 ≤ (poly a b c d).natAbs ∧ (poly a b c d).natAbs.Prime ∧
        3 ≤ (poly e f g i).natAbs ∧ (poly e f g i).natAbs.Prime ∧
        a + e = u ∧ b + f = v ∧ c + g = w ∧ d + i = z) ↔ Even (u+v+w+z)
  intro u v w z
  simp_rw [← norm_poly]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,i,hl,hp,hl',hp',rfl,rfl,rfl,rfl⟩
    exact even_of_hit (z:=(a,b,c,d)+(e,f,g,i)) ⟨_,_,hp,hp',hl,hl',rfl⟩
  · intro he
    obtain ⟨⟨a,b,c,d⟩,⟨e,f,g,i⟩,hp,hp',hl,hl',heq⟩ := h (u,v,w,z) he
    have eq : a+e=u ∧ b+f=v ∧ c+g=w ∧ d+i=z := by
      simpa only [Prod.mk_add_mk,Prod.mk.injEq] using heq
    exact ⟨a,b,c,d,e,f,g,i,hl,hp,hl',hp',eq⟩

end Quartic7
