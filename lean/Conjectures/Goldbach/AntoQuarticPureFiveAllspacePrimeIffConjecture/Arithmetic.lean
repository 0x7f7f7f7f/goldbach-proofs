import Mathlib
import Conjectures.Goldbach.AntoQuarticPureThreeVsFiveFrobeniusParity
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Coordinate and edge argument adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FieldSupply.



/-!
# The quartic order inside its integral closure

The four coordinates used in this proof are relative to 1, t, φ, tφ with
t⁴ = 5 and 2φ = 1+t². The order in the question has last two coordinates
even. Keeping this distinction permits the ideal sieve in the full ring.
-/

namespace Quartic5

abbrev Quad := ℤ × ℤ × ℤ × ℤ

def normForm (v : Quad) : ℤ :=
  let (a,b,c,d) := v
  let U := a^2+c^2+b^2-4*b*d-d^2
  let V := 2*a*c+c^2-2*b^2-2*b*d-3*d^2
  U^2+U*V-V^2

def good (v : Quad) := (normForm v).natAbs.Prime

def one : Quad := (1,0,0,0)

def prod (x y : Quad) : Quad :=
  let (a,b,c,d) := x
  let (e,f,g,h) := y
  (a*e+c*g-b*f+d*h+2*b*h+2*d*f,
   a*f+c*h+b*e+d*g,
   a*g+c*e+c*g+2*b*f+b*h+d*f+3*d*h,
   a*h+c*f+c*h+b*g+d*e+d*g)

def reflect (x : Quad) : Quad := (x.1,-x.2.1,x.2.2.1,-x.2.2.2)

def inverseNumerator (x : Quad) : Quad :=
  let (a,b,c,d) := x
  let U := a^2+c^2+b^2-4*b*d-d^2
  let V := 2*a*c+c^2-2*b^2-2*b*d-3*d^2
  prod (reflect x) (U+V,0,-V,0)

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

set_option maxHeartbeats 1600000 in
theorem inv_num (x : Quad) :
    prod (inverseNumerator x) x = (normForm x,0,0,0) := by
  rcases x with ⟨a,b,c,d⟩
  ext <;> simp only [prod,normForm,inverseNumerator,reflect] <;> ring


def InOrder (x : Quad) := Even x.2.2.1 ∧ Even x.2.2.2

def power (a b c d : ℤ) : Quad := (a-c,b-d,2*c,2*d)

def Parity (x : Quad) := InOrder x ∧ Even (x.1 + x.2.1)

lemma power_in_order (a b c d : ℤ) : InOrder (power a b c d) :=
  ⟨even_two_mul c,even_two_mul d⟩

lemma power_inj {a b c d e f g h : ℤ} (he : power a b c d = power e f g h) :
    a=e ∧ b=f ∧ c=g ∧ d=h := by
  simp only [power,Prod.mk.injEq] at he
  omega

lemma power_add (a b c d e f g h : ℤ) :
    power a b c d + power e f g h = power (a+e) (b+f) (c+g) (d+h) := by
  ext <;> simp only [power,Prod.fst_add,Prod.snd_add] <;> ring

lemma InOrder.power_exists {x : Quad} (h : InOrder x) : ∃ a b c d, x = power a b c d := by
  rcases x with ⟨a,b,c,d⟩
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  change c = u+u at hu
  change d = v+v at hv
  exact ⟨a+u,b+v,u,v,by simp only [power,Prod.mk.injEq]; omega⟩

lemma InOrder.neg {x : Quad} (hx : InOrder x) : InOrder (-x) := ⟨hx.1.neg,hx.2.neg⟩

lemma InOrder.sub {x y : Quad} (hx : InOrder x) (hy : InOrder y) : InOrder (x-y) :=
  ⟨hx.1.sub hy.1,hx.2.sub hy.2⟩

lemma InOrder.mul {x y : Quad} (hx : InOrder x) (hy : InOrder y) : InOrder (prod x y) := by
  obtain ⟨a,b,c,d,rfl⟩ := hx.power_exists
  obtain ⟨e,f,g,h,rfl⟩ := hy.power_exists
  simp only [InOrder,power,prod]
  exact ⟨⟨(a-c)*g+c*(e-g)+2*c*g+(b-d)*(f-h)+(b-d)*h+d*(f-h)+6*d*h,by ring⟩,
    ⟨(a-c)*h+c*(f-h)+2*c*h+(b-d)*g+d*(e-g)+2*d*g,by ring⟩⟩

lemma InOrder.adj {x : Quad} (hx : InOrder x) : InOrder (inverseNumerator x) := by
  obtain ⟨a,b,c,d,rfl⟩ := hx.power_exists
  let p := power a b c d
  have hr : InOrder (reflect p) := ⟨(power_in_order a b c d).1,(power_in_order a b c d).2.neg⟩
  unfold inverseNumerator
  apply hr.mul
  exact ⟨⟨-2*(a-c)*c-2*c^2+(b-d)^2+2*(b-d)*d+6*d^2,by ring⟩,
    ⟨0,rfl⟩⟩

def Hit (z : Quad) : Prop :=
  ∃ x y : Quad, good x ∧ good y ∧ InOrder x ∧ InOrder y ∧ x+y=z

theorem hit_zero : Hit 0 := by
  let x : Quad := (0,1,0,0)
  have h : good x := by unfold x good; decide
  have hx : InOrder x := ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩
  exact ⟨x,-x,h,(good_neg _).mpr h,hx,hx.neg,add_neg_cancel x⟩

def poly (a b c d : ℤ) : ℤ :=
  a ^ 4 - 20 * a ^ 2 * b * d - 10 * a ^ 2 * c ^ 2 + 20 * a * b ^ 2 * c + 100 * a * c * d ^ 2 -
  5 * b ^ 4 + 50 * b ^ 2 * d ^ 2 - 100 * b * c ^ 2 * d + 25 * c ^ 4 - 125 * d ^ 4

lemma norm_poly (a b c d : ℤ) : normForm (power a b c d) = poly a b c d := by
  simp only [normForm,power,poly]
  ring

lemma odd_of_prime {a b c d : ℤ} (hp : (poly a b c d).natAbs.Prime) :
    Odd (a+b+c+d) := by
  have h := Conjectures.Goldbach.AntoQuarticPureThreeVsFiveFrobeniusParity
  have hn : poly a b c d ≠ 2 ∧ poly a b c d ≠ -2 := h.2.1 a b c d
  apply (h.2.2 a b c d).mp
  rw [← Int.natAbs_odd]
  exact hp.odd_of_ne_two (by omega)

theorem frozen (h : ∀ z : Quad, Parity z → Hit z) : (by
  classical
  exact
    let nmQ5 (a b c d : ℤ) : ℤ :=
      a ^ 4 - 20 * a ^ 2 * b * d - 10 * a ^ 2 * c ^ 2 + 20 * a * b ^ 2 * c + 100 * a * c * d ^ 2 -
      5 * b ^ 4 + 50 * b ^ 2 * d ^ 2 - 100 * b * c ^ 2 * d + 25 * c ^ 4 - 125 * d ^ 4
    ∀ u v w z : ℤ,
      (∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ,
        (nmQ5 a₁ b₁ c₁ d₁).natAbs.Prime ∧ (nmQ5 a₂ b₂ c₂ d₂).natAbs.Prime ∧
        a₁ + a₂ = u ∧ b₁ + b₂ = v ∧ c₁ + c₂ = w ∧ d₁ + d₂ = z) ↔ Even (u + v + w + z)) := by
  change ∀ u v w z : ℤ,
      (∃ a b c d e f g i : ℤ, (poly a b c d).natAbs.Prime ∧
        (poly e f g i).natAbs.Prime ∧
        a + e = u ∧ b + f = v ∧ c + g = w ∧ d + i = z) ↔ Even (u+v+w+z)
  intro u v w z
  constructor
  · rintro ⟨a,b,c,d,e,f,g,i,hp,hp',rfl,rfl,rfl,rfl⟩
    rw [show a+e+(b+f)+(c+g)+(d+i) = a+b+c+d+(e+f+g+i) by ring]
    exact (odd_of_prime hp).add_odd (odd_of_prime hp')
  · intro he
    have hz : Parity (power u v w z) := by
      refine ⟨power_in_order ..,?_⟩
      change Even (u-w+(v-z))
      rw [Int.even_iff] at he ⊢
      omega
    obtain ⟨x,y,hp,hq,hx,hy,heq⟩ := h _ hz
    obtain ⟨a,b,c,d,rfl⟩ := hx.power_exists
    obtain ⟨e,f,g,i,rfl⟩ := hy.power_exists
    rw [power_add] at heq
    exact ⟨a,b,c,d,e,f,g,i,by rwa [← norm_poly],by rwa [← norm_poly],power_inj heq⟩

end Quartic5
