import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Arms

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] {a : ℕ} {x : Vec k}

theorem sw_sw (w : Vec k) : sw (sw w) = w := by
  funext i
  fin_cases i <;> rfl

theorem sw_add (x w : Vec k) : sw (x + w) = sw x + sw w := by
  funext i
  fin_cases i <;> rfl

theorem sw_sub (x w : Vec k) : sw (x - w) = sw x - sw w := by
  rw [eq_sub_iff_add_eq, ← sw_add, sub_add_cancel]

theorem sw_br (x r : Vec k) : sw (br x r) = br r x := by
  funext i
  fin_cases i <;> simp [sw, br] <;> ring

theorem br_add_left (x w r : Vec k) : br (x + w) r = br x r + br w r := by
  funext i
  fin_cases i <;> simp [br] <;> ring

theorem br_add_right (x w r : Vec k) : br x (w + r) = br x w + br x r := by
  rw [← sw_br, br_add_left, sw_add, sw_br, sw_br]

theorem br_sub_left (x w r : Vec k) : br (x - w) r = br x r - br w r := by
  rw [eq_sub_iff_add_eq, ← br_add_left, sub_add_cancel]

theorem br_sub_right (x w r : Vec k) : br x (w - r) = br x w - br x r := by
  rw [eq_sub_iff_add_eq, ← br_add_right, sub_add_cancel]

theorem divs_sw (h : divs a x) : divs a (sw x) := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 4
  · exact h 3
  · exact h 5
  · exact h 6
  · exact h 7

theorem divs_sw_iff (a : ℕ) (x : Vec k) : divs a (sw x) ↔ divs a x := by
  refine ⟨fun h => ?_, divs_sw⟩
  simpa only [sw_sw] using divs_sw h

theorem other_other [CharP k 2] (x w r : Vec k) : other r (other x w r) x = w := by
  rw [other, other, sw_add, sw_sw, sw_br]
  funext i
  rw [Pi.add_apply, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end ETS
