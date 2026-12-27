import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BasisNine

namespace CycloNine
noncomputable section

abbrev C3 := ℤ × ℤ × ℤ
abbrev Vec := C3 × C3

def cubic (x : C3) : O := x.1 + (x.2.1 : O)*t + (x.2.2 : O)*t^2

def realize (v : Vec) : O := cubic v.1 + r * cubic v.2

@[simp] theorem cubic_zero : cubic 0 = 0 := by simp [cubic]

theorem cubic_add (x y : C3) : cubic (x+y) = cubic x + cubic y := by
  simp only [cubic,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

theorem cubic_sub (x y : C3) : cubic (x-y) = cubic x - cubic y := by
  simp only [cubic,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  ring

theorem cubic_neg (x : C3) : cubic (-x) = -cubic x := by
  simpa using cubic_sub 0 x

def coeff : Vec ≃ (Fin 6 → ℤ) where
  toFun := fun ((a,b,c),(d,e,f)) => ![a+2*c-e,-b-c+d+2*f,b+c-e-f,f,-c,b-f]
  invFun := fun v =>
    ((v 0+v 4+v 5-v 2,v 5+v 3,-v 4),(v 1+v 5-v 3-v 4,v 5-v 4-v 2,v 3))
  left_inv := by
    rintro ⟨⟨a,b,c⟩,d,e,f⟩
    ext <;> simp <;> ring
  right_inv := by
    intro v
    funext i
    fin_cases i <;> simp <;> ring

theorem realize_eq (v : Vec) : realize v = expansion (coeff v) := by
  rcases v with ⟨⟨a,b,c⟩,d,e,f⟩
  rw [expansion_eq]
  simp [realize,cubic,coeff]
  linear_combination (b:O) * tdef + (c:O) * sqt + (e:O) * tr + (f:O) * sqtr

def coords : Vec ≃+ O :=
  AddEquiv.ofBijective
    ({ toFun := realize
       map_zero' := by simp [realize]
       map_add' := by
         intro x y
         simp only [realize,Prod.fst_add,Prod.snd_add,cubic_add]
         ring } : Vec →+ O)
    (by
      change Function.Bijective realize
      rw [show realize = expansion ∘ coeff from funext realize_eq]
      exact expansion.bijective.comp coeff.bijective)

theorem coords_eq (v : Vec) : coords v = cubic v.1 + r * cubic v.2 := rfl

theorem cubic_inj : Function.Injective cubic := by
  intro a b h
  have h' : coords (a,0) = coords (b,0) := by simp [coords_eq,h]
  exact congrArg Prod.fst (coords.injective h')

def byT (x : C3) : C3 := (x.2.2,x.1+3*x.2.2,x.2.1)

theorem byT_eq (x : C3) : cubic (byT x) = t*cubic x := by
  simp [byT,cubic]
  linear_combination -(x.2.2:O) * rel

def frame (z : O) (v : Vec) := z * (cubic v.1 + w * cubic v.2)

lemma frame_eq (z : O) (v : Vec) :
    frame z v = z * coords (v.1 + byT v.2, byT (byT v.2) - v.2) := by
  simp only [frame,coords_eq,cubic_add,cubic_sub,byT_eq]
  rw [wr]
  ring

theorem frame_inj {z : O} (hz : z ≠ 0) : Function.Injective (frame z) := by
  intro x y h
  rw [frame_eq,frame_eq] at h
  have e := coords.injective (mul_left_cancel₀ hz h)
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  have hc (a : C3) : cubic (byT (byT a) - a) = (t^2-1)*cubic a := by
    rw [cubic_sub,byT_eq,byT_eq]
    ring
  have h2 := congrArg cubic e2
  rw [hc,hc] at h2
  have h' := cubic_inj (mul_left_cancel₀ neSq h2)
  rw [h'] at e1
  exact Prod.ext (add_right_cancel e1) h'

end
end CycloNine
