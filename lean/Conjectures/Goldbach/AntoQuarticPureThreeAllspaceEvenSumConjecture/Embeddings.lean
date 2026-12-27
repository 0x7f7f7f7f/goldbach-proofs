import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.ClassOne

-- SPDX-License-Identifier: Apache-2.0
-- Includes changes from the Apache-2.0 quartic-2 development (gb_agoc_zfourth2_acct1).
-- Based on the embeddings interface of dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FieldSupply.

/-!
# Two real embeddings and a conjugate pair

The weights on absolute values are 1, 1 and 2.  The complex entry in
the product formula is the squared Euclidean norm.
-/

noncomputable section
namespace Quartic3
open Finset

theorem exists_root : ∃ t : ℝ, 1 < t ∧ t < 2 ∧ t^4 = 3 := by
  let g := fun t : ℝ => t^4
  have h : Continuous g := by unfold g; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    h.continuousOn (show (3:ℝ) ∈ Set.Icc (g 1) (g 2) by norm_num [g])
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_,he⟩
  · rintro rfl
    norm_num [g] at he
  · rintro rfl
    norm_num [g] at he

def evalQ {R : Type*} [CommRing R] (t : R) : Quad →+ R where
  toFun x := x.1 + x.2.1*t + x.2.2.1*t^2 + x.2.2.2*t^3
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring

lemma evalQ_def {R : Type*} [CommRing R] (t : R) (a b c d : ℤ) :
    evalQ t (a,b,c,d) = (a:R)+b*t+c*t^2+d*t^3 := rfl

set_option maxHeartbeats 600000 in
lemma evalQ_mul {R : Type*} [CommRing R] {t : R} (h : t^4 = 3) (x y : Quad) :
    evalQ t (prod x y) = evalQ t x * evalQ t y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,k⟩
  simp only [prod,evalQ_def]
  push_cast
  linear_combination -((b:R)*k+c*g+d*f+(c*k+d*g)*t+d*k*t^2)*h

abbrev ev (t : ℝ) := evalQ t

lemma ev_mul {t : ℝ} (h : t^4 = 3) (x y : Quad) :
    ev t (prod x y) = ev t x * ev t y := evalQ_mul h x y

lemma ev_reflect (t : ℝ) (x : Quad) : ev t (reflect x) = ev (-t) x := by
  rcases x with ⟨a,b,c,d⟩
  simp only [ev,reflect,evalQ_def, Int.cast_neg]
  ring

def complexPlace (t : ℝ) := evalQ ((t:ℂ)*Complex.I)

lemma complexPlace_re (t : ℝ) (a b c d : ℤ) :
    (complexPlace t (a,b,c,d)).re = a - c*t^2 := by
  simp [complexPlace,evalQ_def,pow_succ]
  ring

lemma complexPlace_im (t : ℝ) (a b c d : ℤ) :
    (complexPlace t (a,b,c,d)).im = b*t - d*t^3 := by
  simp [complexPlace,evalQ_def,pow_succ]
  ring

lemma complexPlace_mul {t : ℝ} (h : t^4 = 3) (x y : Quad) :
    complexPlace t (prod x y) = complexPlace t x * complexPlace t y := by
  apply evalQ_mul
  rw [mul_pow, ← Complex.ofReal_pow,h]
  norm_num [show Complex.I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq]; norm_num]

def realPlaces (t : ℝ) : Fin 3 → (Quad →+ ℝ) := ![ev t, ev (-t), ev t]

lemma places_mul {t : ℝ} (ht : t^4 = 3) (i : Fin 3) (x y : Quad) :
    realPlaces t i (prod x y) = realPlaces t i x * realPlaces t i y := by
  fin_cases i
  · exact ev_mul ht _ _
  · exact ev_mul (by rw [Even.neg_pow (show Even 4 from ⟨2,rfl⟩),ht] : (-t)^4=3) _ _
  · exact ev_mul ht _ _

def arch (t : ℝ) : Fin 3 → (Quad →+ ℂ) :=
  ![Complex.ofRealHom.toAddMonoidHom.comp (ev t),
    Complex.ofRealHom.toAddMonoidHom.comp (ev (-t)), complexPlace t]

@[simp] lemma arch_zero (t : ℝ) (x : Quad) : arch t 0 x = ev t x := rfl
@[simp] lemma arch_one (t : ℝ) (x : Quad) : arch t 1 x = ev (-t) x := rfl
@[simp] lemma arch_two (t : ℝ) (x : Quad) : arch t 2 x = complexPlace t x := rfl

lemma arch_mul {t : ℝ} (ht : t^4 = 3) (i : Fin 3) (x y : Quad) :
    arch t i (prod x y) = arch t i x * arch t i y := by
  fin_cases i
  · simp [ev_mul ht]
  · simp [ev_mul (by rw [Even.neg_pow (show Even 4 from ⟨2,rfl⟩),ht] : (-t)^4=3)]
  · exact complexPlace_mul ht _ _

theorem places_prod {t : ℝ} (ht : t^4 = 3) (x : Quad) :
    ev t x * ev (-t) x * ‖complexPlace t x‖^2 = (normForm x : ℝ) := by
  rcases x with ⟨a,b,c,d⟩
  let A : ℝ := a^2 + 3*(c:ℝ)^2 - 6*(b:ℝ)*d
  let B : ℝ := 2*(a:ℝ)*c - (b:ℝ)^2 - 3*(d:ℝ)^2
  have hR : ev t (a,b,c,d) * ev (-t) (a,b,c,d) = A + B*t^2 := by
    simp only [ev,evalQ_def,A,B]
    linear_combination ((c:ℝ)^2-2*b*d-d^2*t^2)*ht
  have hC : ‖complexPlace t (a,b,c,d)‖^2 = A - B*t^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,complexPlace_re,complexPlace_im]
    unfold A B
    linear_combination ((c:ℝ)^2-2*b*d+d^2*t^2)*ht
  rw [hR,hC,← sq_sub_sq,mul_pow,← pow_mul, show (2:ℕ)*2=4 by decide,ht]
  simp only [normForm,A,B]
  push_cast
  ring

def mult : Fin 3 → ℕ := ![1,1,2]
lemma mult_pos (i : Fin 3) : 0 < mult i := by fin_cases i <;> decide
lemma mult_le (i : Fin 3) : mult i ≤ 2 := by fin_cases i <;> decide

theorem arch_prod {t : ℝ} (ht : t^4 = 3) (x : Quad) :
    ∏ i, ‖arch t i x‖^(mult i) = |(normForm x:ℝ)| := by
  rw [Fin.prod_univ_three,←places_prod ht,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖complexPlace t x‖)]
  simp [mult]

theorem places_separate {t : ℝ} (ht : t^4 = 3) {x y : Quad} (hne : x ≠ y) :
    1 ≤ ∏ i, ‖arch t i x - arch t i y‖^(mult i) := by
  simp only [← map_sub,arch_prod ht]
  exact_mod_cast Int.one_le_abs (norm_ne (sub_ne_zero.mpr hne))

theorem places_unit {t : ℝ} (ht : t^4 = 3) {x : Quad}
    (hx : (normForm x).natAbs = 1) : ∏ i, ‖arch t i x‖^(mult i) = 1 := by
  rw [arch_prod ht]
  rcases Int.natAbs_eq_iff.mp hx with h'|h' <;> simp [h']

lemma arch_ne {t : ℝ} (ht : t^4=3) {x : Quad} (hx : x ≠ 0) (i : Fin 3) :
    arch t i x ≠ 0 := by
  intro he
  have hn : ∏ j, ‖arch t j x‖^(mult j) = 0 := prod_eq_zero (mem_univ i)
    (by rw [he,norm_zero,zero_pow (mult_pos i).ne'])
  rw [arch_prod ht,abs_eq_zero] at hn
  exact norm_ne hx (by exact_mod_cast hn)

end Quartic3
end
