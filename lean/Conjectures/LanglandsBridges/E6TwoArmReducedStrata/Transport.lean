import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Arms
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Congruence
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Swap

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] {a b : ℕ} {x w r x' w' r' : Vec k}

theorem divs_br (hx : divs a x) (hr : divs b r) : divs (a+b) (br x r) := by
  intro i
  rw [pow_add]
  fin_cases i <;> simp [br] <;>
    repeat' first | exact mul_dvd_mul (hx _) (hr _) | apply dvd_add

theorem vcong_br (hx : vcong a x x') (hr : vcong a r r') :
    vcong a (br x r) (br x' r') := by
  have h (i j : Fin 8) := (hx i).mul (hr j)
  have row (i j p q u v s t : Fin 8) :=
    (((h i j).add (h p q)).add (h u v)).add (h s t)
  intro i
  fin_cases i <;> simp [br] <;> exact row _ _ _ _ _ _ _ _

theorem vcong_arm (hx : vcong a x x') (hw : vcong a w w') :
    vcong a (arm x w) (arm x' w') := by
  have h (i j : Fin 8) := (hx i).mul (hx j)
  have hX (i : Fin 8) := (Cong.refl a X).mul (hx i)
  intro i
  fin_cases i
  · exact ((hx 0).pow 2).add (hx 1)
  · exact (h 0 1).add (hx 2)
  · exact ((h 0 2).add (hx 3)).add (hx 4)
  · exact ((hw 0).add (h 0 3)).add (hx 5)
  · exact (h 0 4).add (hx 5)
  · exact ((hw 1).add (h 0 5)).add (hx 6)
  · exact (((hX 0).add (hw 2)).add (h 0 6)).add (hx 7)
  · exact ((((hX 1).add (hw 4)).add (h 1 6)).add (h 2 5)).add (h 3 4)

theorem vcong_middle (hx : vcong a x x') (hw : vcong a w w') :
    vcong a (middle x w) (middle x' w') := by
  have h (i j : Fin 8) := (hw i).mul (hx j)
  have hX (i : Fin 8) := (Cong.refl a X).mul (hw i)
  intro i
  fin_cases i
  · exact (h 0 0).add (hw 1)
  · exact (h 1 0).add (hw 2)
  · exact ((h 2 0).add (hw 3)).add (hw 4)
  · exact (h 3 0).add (hw 5)
  · exact (((h 0 4).add (h 1 2)).add (h 2 1)).add (hw 5)
  · exact (((h 0 5).add (h 1 3)).add (h 3 1)).add (hw 6)
  · exact ((((hX 0).add (h 0 6)).add (h 2 3)).add (h 3 2)).add (hw 7)
  · exact (((hX 1).add (h 1 6)).add (h 2 5)).add (h 3 4)

private theorem vcong_sw (hw : vcong a w w') : vcong a (sw w) (sw w') := by
  intro i
  fin_cases i <;> simp [sw] <;> exact hw _

theorem vcong_other (hx : vcong a x x') (hw : vcong a w w') (hr : vcong a r r') :
    vcong a (other x w r) (other x' w' r') :=
  vcong_sw (hw.add (vcong_br hx hr))

theorem vcong_joint (hx : vcong a x x') (hw : vcong a w w') (hr : vcong a r r') :
    vcong a (joint x w r) (joint x' w' r') :=
  (vcong_middle hx hw).add (vcong_br (vcong_arm hx hw) hr)

theorem good_middle (hg : good a b x w r) : divs a (middle x w) := by
  have ht : divs a (joint x w r) :=
    fun i => (pow_dvd_pow X (Nat.le_add_right a b)).trans (hg.2.1 i)
  have hr : divs 0 r := fun i => by simp
  have hd : divs a (br (arm x w) r) := by simpa using divs_br hg.1 hr
  intro i
  simpa only [joint, Pi.add_apply, add_sub_cancel_right] using dvd_sub (ht i) (hd i)

private theorem change_right (hg : good a b x w r) (hr : vcong b r r') :
    good a b x w r' := by
  refine ⟨hg.1, ?_, ?_⟩
  · have hd : divs b (r - r') := fun i => hr i
    have h : vcong (a+b) (joint x w r) (joint x w r') := by
      intro i
      change X ^ (a+b) ∣ (joint x w r - joint x w r') i
      rw [joint, joint, add_sub_add_left_eq_sub, ← br_sub_right]
      exact divs_br hg.1 hd i
    exact h.divs_iff.mp hg.2.1
  · have ho := vcong_other (vcong.refl b x) (vcong.refl b w) hr
    exact (vcong_arm hr ho).divs_iff.mp hg.2.2

private theorem change_middle (hg : good a b x w r) (hw : vcong (a+b) w w') :
    good a b x w' r := by
  have h₁ := vcong_arm (vcong.refl a x) (hw.mono (by omega))
  have h₂ := vcong_joint (vcong.refl _ x) hw (vcong.refl _ r)
  have ho := vcong_other (vcong.refl b x) (hw.mono (by omega)) (vcong.refl b r)
  have h₃ := vcong_arm (vcong.refl b r) ho
  exact ⟨h₁.divs_iff.mp hg.1, h₂.divs_iff.mp hg.2.1, h₃.divs_iff.mp hg.2.2⟩

theorem transport [CharP k 2] (hg : good a b x w r) (hx : vcong a x x')
    (hr : vcong b r r') (hw : vcong (a+b) w' (w + br (x - x') r')) :
    good a b x' w' r' := by
  have hz := (good_swap a b x w r').mp (change_right hg hr)
  have he : other x' (w + br (x - x') r') r' = other x w r' := by
    rw [other, other, br_sub_left, add_assoc, sub_add_cancel]
  apply change_middle _ hw.symm
  rw [good_swap, he]
  exact change_right hz hx

end ETS
