import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.Hexagon
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.Coordinates

namespace CycloNine
noncomputable section

def rot (d : Fin 3) : O := w^d.val

lemma w3 : w^3 = 1 := by
  unfold w
  rw [← pow_mul]
  exact r9

lemma wrel : w^2 + w + 1 = 0 := by
  unfold w
  rw [← pow_mul]
  exact cycl

lemma rot_ne (d : Fin 3) : rot d ≠ 0 := (wu.pow d.val).ne_zero

lemma rot_next (d : Fin 3) : rot (d+1) = rot d * w := by
  fin_cases d
  · change w^1 = w^0*w
    ring
  · change w^2 = w^1 * w
    ring
  · change w^0 = w^2 * w
    rw [← pow_succ,w3,pow_zero]

lemma red_advance (i : Fin 3) : red (i+1) = w*red i := by
  fin_cases i
  · change -r^2 = r^3 * -r^8
    linear_combination r^2 * r9
  · change -r^5 = r^3 * -r^2
    ring
  · change -r^8 = r^3 * -r^5
    ring

lemma blue_back (i : Fin 3) : blue i = w*blue (i+1) := by
  fin_cases i
  · change r = r^3 * r^7
    linear_combination -r * r9
  · change r^7 = r^3 * r^4
    ring
  · change r^4 = r^3 * r
    ring

/-- Each colour class is joined to the other by three perfect matchings,
one in each of the three lines spanned by 1, w and w² over the real subfield. -/
theorem matching (i d : Fin 3) :
    red (i+2*d) - blue i = rot d * side (i+d) := by
  rw [← straight]
  fin_cases d
  · simp [rot]
  · change red (i+2*1) - blue i = w^1 * (red (i+1) - blue (i+1))
    rw [show i+2*1 = i+1+1 by revert i;decide,red_advance,pow_one,mul_sub,
        ← blue_back]
  · change red (i+2*2) - blue i = w^2 * (red (i+2) - blue (i+2))
    rw [show i+2*2 = i+2+1+1 by revert i;decide,red_advance,red_advance,
        show i+2 = i+1+1 by revert i;decide,sq w,mul_sub, mul_assoc w w, mul_assoc w w,
        ←blue_back, ←blue_back]

theorem opposite (j d : Fin 3) :
    red j - blue (j+d) = rot d * side (j+2*d) := by
  have he : ∀ i d : Fin 3, i+d+2*d = i ∧ i+d+d = i+2*d := by decide
  simpa only [(he j d).1,(he j d).2] using matching (j+d) d

lemma delta_unit (i d : Fin 3) : IsUnit (red (i+2*d)-blue i) := by
  rw [matching]
  exact (wu.pow d.val).mul (side_unit _)

def ray (z : O) (d : Fin 3) (x : C3) : O := z * rot d * cubic x

theorem ray_injective {z : O} (hz : z ≠ 0) (d : Fin 3) :
    Function.Injective (ray z d) :=
  fun _ _ h => cubic_inj (mul_left_cancel₀ (mul_ne_zero hz (rot_ne d)) h)

theorem two_rays_next {z : O} (hz : z ≠ 0) (d : Fin 3) :
    Function.Injective (fun v : Vec => ray z d v.1 + ray z (d+1) v.2) := by
  have he (v : Vec) : ray z d v.1 + ray z (d+1) v.2 = frame (z*rot d) v := by
    unfold ray frame
    rw [rot_next]
    ring
  intro x y h
  exact frame_inj (mul_ne_zero hz (rot_ne d)) ((he x).symm.trans (h.trans (he y)))

theorem two_rays {z : O} (hz : z ≠ 0) {i j : Fin 3} (hij : i ≠ j) :
    Function.Injective (fun v : Vec => ray z i v.1 + ray z j v.2) := by
  have h : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1 := by decide
  rcases h i j hij with rfl | rfl
  · exact two_rays_next hz _
  intro x y he
  have e : x.swap = y.swap := two_rays_next hz j (by
    simpa only [Prod.fst_swap,Prod.snd_swap,add_comm] using he)
  exact Prod.swap_injective e

end
end CycloNine
