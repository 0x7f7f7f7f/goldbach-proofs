import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.QuarticNorm

/-! The two real places carry signed scalars. The complex place carries
a full phase in the linear action and a squared modulus in the product
formula. -/

noncomputable section
open Finset
namespace Qrt2

def ev (t : ℝ) : Triple →+ ℝ where
  toFun x := x.1 + x.2.1*t + x.2.2.1*t^2 + x.2.2.2*t^3
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring

lemma ev_def (t : ℝ) (a b c d : ℤ) :
    ev t (a,b,c,d) = (a:ℝ)+b*t+c*t^2+d*t^3 := rfl

lemma ev_mul {t : ℝ} (h : t^4 = 2) (x y : Triple) :
    ev t (prod x y) = ev t x * ev t y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,k⟩
  simp only [prod,ev_def]
  push_cast
  linear_combination -((b:ℝ)*k+c*g+d*f+(c*k+d*g)*t+d*k*t^2)*h

def imPlace (t : ℝ) : Triple →+ ℂ where
  toFun x := ⟨x.1 - x.2.2.1*t^2,x.2.1*t - x.2.2.2*t^3⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' := by
    intro x y
    apply Complex.ext <;> simp <;> ring

theorem im_def (t : ℝ) (a b c d : ℤ) :
    imPlace t (a,b,c,d) = ⟨(a:ℝ)-c*t^2,b*t-d*t^3⟩ := rfl

lemma im_mul {t : ℝ} (h : t^4 = 2) (x y : Triple) :
    imPlace t (prod x y) = imPlace t x * imPlace t y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,k⟩
  simp only [prod,im_def]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> push_cast
  · linear_combination -((b:ℝ)*k+c*g+d*f-d*k*t^2)*h
  · linear_combination -((c:ℝ)*k+d*g)*t*h

def realPlaces (t : ℝ) (i : Fin 2) : Triple →+ ℝ := ev (if i=0 then t else -t)
def values (t : ℝ) (x : Triple) : Fin 3 → ℝ :=
  ![ev t x, ev (-t) x, Complex.normSq (imPlace t x)]

lemma places_mul {t : ℝ} (h : t^4 = 2) (i : Fin 3) (x y : Triple) :
    values t (prod x y) i = values t x i * values t y i := by
  fin_cases i
  · exact ev_mul h _ _
  · exact ev_mul (t:=-t) (by simpa only [show (-t)^4 = t^4 by ring] using h) _ _
  · change Complex.normSq (imPlace t (prod x y)) = _
    rw [im_mul h,map_mul]
    rfl

lemma places_one (t : ℝ) (i : Fin 3) : values t one i = 1 := by
  have him : imPlace t one = 1 := by apply Complex.ext <;> simp [one,im_def]
  fin_cases i <;> simp [values,him] <;> simp [one,ev_def]

lemma places_neg (t : ℝ) (x : Triple) (i : Fin 3) :
    |values t (-x) i| = |values t x i| := by
  fin_cases i <;> simp [values]

theorem places_prod {t : ℝ} (h : t^4 = 2) (x : Triple) :
    ∏ i : Fin 3, values t x i = (normForm x : ℝ) := by
  rw [Fin.prod_univ_three]
  rcases x with ⟨a,b,c,d⟩
  let u := (a:ℝ)^2+2*c^2-2*2*b*d
  let v := 2*(a:ℝ)*c-b^2-2*d^2
  have h1 : ev t (a,b,c,d)*ev (-t) (a,b,c,d) = u+v*t^2 := by
    simp only [ev_def,u,v]
    linear_combination ((c:ℝ)^2-2*b*d-d^2*t^2)*h
  have h2 : Complex.normSq (imPlace t (a,b,c,d)) = u-v*t^2 := by
    simp only [im_def,Complex.normSq_apply,u,v]
    linear_combination ((c:ℝ)^2-2*b*d+d^2*t^2)*h
  change ev t (a,b,c,d) * ev (-t) (a,b,c,d) * Complex.normSq (imPlace t (a,b,c,d)) = _
  rw [h1,h2]
  simp only [normForm]
  push_cast
  calc
    _ = u^2-2*v^2 := by linear_combination -(v^2)*h
    _ = _ := by unfold u v;ring

theorem places_separate {t : ℝ} (h : t^4 = 2) {x y : Triple} (hne : x ≠ y) :
    1 ≤ ∏ i : Fin 3, |values t (x-y) i| := by
  rw [← Finset.abs_prod,places_prod h]
  exact_mod_cast Int.one_le_abs (norm_ne (sub_ne_zero.mpr hne))

theorem places_unit {t : ℝ} (h : t^4 = 2) {x : Triple}
    (hx : (normForm x).natAbs = 1) : ∏ i : Fin 3, |values t x i| = 1 := by
  rw [← Finset.abs_prod,places_prod h]
  rcases Int.natAbs_eq_iff.mp hx with h'|h' <;> simp [h']

lemma complex_value (t : ℝ) (x : Triple) : values t x 2 = ‖imPlace t x‖ ^ 2 :=
  (Complex.sq_norm _).symm

theorem ev_inj {t : ℝ} (h : t^4 = 2) : Function.Injective (ev t) := by
  intro x y he
  by_contra hn
  have hp := places_separate h hn
  have hz : values t (x-y) 0 = 0 := (map_sub (ev t) x y).trans (sub_eq_zero.mpr he)
  rw [Fin.prod_univ_three,hz,abs_zero,zero_mul,zero_mul] at hp
  exact not_le_of_gt zero_lt_one hp

end Qrt2
end
