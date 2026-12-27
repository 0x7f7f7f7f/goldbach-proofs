import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.Coordinates
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Based on the embeddings interface of dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FieldSupply.

/-!
# Two real embeddings and a conjugate pair

The weights on absolute values are 1, 1 and 2.  The complex entry in
the product formula is the squared Euclidean norm.
-/

noncomputable section
namespace Quartic5
open Finset

theorem exists_root : ∃ t : ℝ, 1 < t ∧ t < 2 ∧ t^4 = 5 := by
  let g := fun t : ℝ => t^4
  have h : Continuous g := by unfold g; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    h.continuousOn (show (5:ℝ) ∈ Set.Icc (g 1) (g 2) by norm_num [g])
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_,he⟩
  · rintro rfl
    norm_num [g] at he
  · rintro rfl
    norm_num [g] at he

def evalQ {R : Type*} [Field R] [CharZero R] (t : R) : Quad →+ R where
  toFun x := x.1 + x.2.1*t + x.2.2.1*((1+t^2)/2) + x.2.2.2*t*((1+t^2)/2)
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring

lemma evalQ_def {R : Type*} [Field R] [CharZero R] (t : R) (a b c d : ℤ) :
    evalQ t (a,b,c,d) = (a:R)+b*t+c*((1+t^2)/2)+d*t*((1+t^2)/2) := rfl

set_option maxHeartbeats 600000 in
lemma evalQ_mul {R : Type*} [Field R] [CharZero R] {t : R} (h : t^4 = 5) (x y : Quad) :
    evalQ t (prod x y) = evalQ t x * evalQ t y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,k⟩
  simp only [prod,evalQ_def]
  push_cast
  linear_combination -(((2*(b:R)+d)*k+c*g+d*(2*f+k)+(c*k+d*g)*t+d*k*t^2)/4)*h

abbrev ev (t : ℝ) := evalQ t

lemma ev_mul {t : ℝ} (h : t^4 = 5) (x y : Quad) :
    ev t (prod x y) = ev t x * ev t y := evalQ_mul h x y

lemma ev_reflect (t : ℝ) (x : Quad) : ev t (reflect x) = ev (-t) x := by
  rcases x with ⟨a,b,c,d⟩
  simp only [ev,reflect,evalQ_def, Int.cast_neg]
  ring

def complexPlace (t : ℝ) := evalQ ((t:ℂ)*Complex.I)

lemma complexPlace_re (t : ℝ) (a b c d : ℤ) :
    (complexPlace t (a,b,c,d)).re = a + c*((1-t^2)/2) := by
  simp [complexPlace,evalQ_def,pow_succ,div_eq_mul_inv]
  ring_nf
  simp

lemma complexPlace_im (t : ℝ) (a b c d : ℤ) :
    (complexPlace t (a,b,c,d)).im = b*t + d*t*((1-t^2)/2) := by
  simp [complexPlace,evalQ_def,pow_succ,div_eq_mul_inv]
  ring_nf
  simp

lemma complexPlace_mul {t : ℝ} (h : t^4 = 5) (x y : Quad) :
    complexPlace t (prod x y) = complexPlace t x * complexPlace t y := by
  apply evalQ_mul
  rw [mul_pow, ← Complex.ofReal_pow,h]
  norm_num [show Complex.I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq]; norm_num]

def realPlaces (t : ℝ) : Fin 3 → (Quad →+ ℝ) := ![ev t, ev (-t), ev t]

lemma places_mul {t : ℝ} (ht : t^4 = 5) (i : Fin 3) (x y : Quad) :
    realPlaces t i (prod x y) = realPlaces t i x * realPlaces t i y := by
  fin_cases i
  · exact ev_mul ht _ _
  · exact ev_mul (by rw [Even.neg_pow (show Even 4 from ⟨2,rfl⟩),ht] : (-t)^4=5) _ _
  · exact ev_mul ht _ _

def arch (t : ℝ) : Fin 3 → (Quad →+ ℂ) :=
  ![Complex.ofRealHom.toAddMonoidHom.comp (ev t),
    Complex.ofRealHom.toAddMonoidHom.comp (ev (-t)), complexPlace t]

@[simp] lemma arch_zero (t : ℝ) (x : Quad) : arch t 0 x = ev t x := rfl
@[simp] lemma arch_one (t : ℝ) (x : Quad) : arch t 1 x = ev (-t) x := rfl
@[simp] lemma arch_two (t : ℝ) (x : Quad) : arch t 2 x = complexPlace t x := rfl

lemma arch_mul {t : ℝ} (ht : t^4 = 5) (i : Fin 3) (x y : Quad) :
    arch t i (prod x y) = arch t i x * arch t i y := by
  fin_cases i
  · simp [ev_mul ht]
  · simp [ev_mul (by rw [Even.neg_pow (show Even 4 from ⟨2,rfl⟩),ht] : (-t)^4=5)]
  · exact complexPlace_mul ht _ _

theorem places_prod {t : ℝ} (ht : t^4 = 5) (x : Quad) :
    ev t x * ev (-t) x * ‖complexPlace t x‖^2 = (normForm x : ℝ) := by
  rcases x with ⟨a,b,c,d⟩
  let A : ℝ := (a:ℝ)^2+(c:ℝ)^2+(b:ℝ)^2-4*b*d-(d:ℝ)^2
  let B : ℝ := 2*(a:ℝ)*c+(c:ℝ)^2-2*(b:ℝ)^2-2*b*d-3*(d:ℝ)^2
  have hR : ev t (a,b,c,d) * ev (-t) (a,b,c,d) = A + B*((1+t^2)/2) := by
    simp only [ev,evalQ_def,A,B]
    linear_combination (((c:ℝ)^2-4*b*d-2*d^2-d^2*t^2)/4)*ht
  have hC : ‖complexPlace t (a,b,c,d)‖^2 = A + B*((1-t^2)/2) := by
    rw [Complex.sq_norm,Complex.normSq_apply,complexPlace_re,complexPlace_im]
    unfold A B
    linear_combination (((c:ℝ)^2-4*b*d-2*d^2+d^2*t^2)/4)*ht
  rw [hR,hC]
  have h : (normForm (a,b,c,d):ℝ) = A^2+A*B-B^2 := by
    simp only [normForm,A,B]
    push_cast
    rfl
  rw [h]
  linear_combination -(B^2/4)*ht

def mult : Fin 3 → ℕ := ![1,1,2]
lemma mult_pos (i : Fin 3) : 0 < mult i := by fin_cases i <;> decide
lemma mult_le (i : Fin 3) : mult i ≤ 2 := by fin_cases i <;> decide

theorem arch_prod {t : ℝ} (ht : t^4 = 5) (x : Quad) :
    ∏ i, ‖arch t i x‖^(mult i) = |(normForm x:ℝ)| := by
  rw [Fin.prod_univ_three,←places_prod ht,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖complexPlace t x‖)]
  simp [mult]

theorem places_separate {t : ℝ} (ht : t^4 = 5) {x y : Quad} (hne : x ≠ y) :
    1 ≤ ∏ i, ‖arch t i x - arch t i y‖^(mult i) := by
  simp only [← map_sub,arch_prod ht]
  exact_mod_cast Int.one_le_abs (norm_ne (sub_ne_zero.mpr hne))

theorem places_unit {t : ℝ} (ht : t^4 = 5) {x : Quad}
    (hx : (normForm x).natAbs = 1) : ∏ i, ‖arch t i x‖^(mult i) = 1 := by
  rw [arch_prod ht]
  rcases Int.natAbs_eq_iff.mp hx with h'|h' <;> simp [h']

lemma arch_ne {t : ℝ} (ht : t^4=5) {x : Quad} (hx : x ≠ 0) (i : Fin 3) :
    arch t i x ≠ 0 := by
  intro he
  have hn : ∏ j, ‖arch t j x‖^(mult j) = 0 := prod_eq_zero (mem_univ i)
    (by rw [he,norm_zero,zero_pow (mult_pos i).ne'])
  rw [arch_prod ht,abs_eq_zero] at hn
  exact norm_ne hx (by exact_mod_cast hn)

end Quartic5
end

open NumberField
noncomputable section
namespace Quartic5.Field

/-- The quadratic integer φ has no image in the field with two elements. -/
lemma no_two {I : Ideal O} (_hp : I.IsPrime) (h : I.absNorm = 2) : False := by
  classical
  let R := O ⧸ I
  let : Nontrivial R := by
    let : I.IsPrime := _hp
    infer_instance
  have hcard : Nat.card R = 2 := (Ideal.absNorm_eq_natCard I).symm.trans h
  let : Finite R := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let : Fintype R := Fintype.ofFinite R
  have hall : (Finset.univ : Finset R) = {0,1} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton,
      ← Nat.card_eq_fintype_card, hcard]
  have hsplit (x : R) : x = 0 ∨ x = 1 := by
    have hx := Finset.mem_univ x
    rw [hall] at hx
    simpa using hx
  have h2 : (1:R)+1=0 := (hsplit (1+1)).resolve_right (by simp)
  have hq := congrArg (Ideal.Quotient.mk I) golden_rel
  rw [map_pow,map_add,map_one] at hq
  rcases hsplit (Ideal.Quotient.mk I golden) with hi|hi
  · rw [hi,zero_pow (by decide),add_zero] at hq
    exact zero_ne_one hq
  · rw [hi,one_pow,h2] at hq
    exact one_ne_zero hq

lemma even_mem {I : Ideal O} (hp : I.IsPrime) (h : I.absNorm = 2)
    (z : Quad) (_hz : Parity z) : ofQuad z ∈ I := (no_two hp h).elim

end Quartic5.Field
end
