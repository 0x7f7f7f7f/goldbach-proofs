import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.SwapBasic

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] [CharP k 2]

set_option maxHeartbeats 4000000 in
theorem joint_swap (x w r : Vec k) : joint x w r = sw (joint r (other x w r) x) := by
  have htwo : (2 : Pol k) = 0 := by exact_mod_cast CharP.cast_eq_zero (Pol k) 2
  rw [joint, joint, sw_add, sw_br]
  funext i
  fin_cases i <;> simp [arm, middle, br, other, sw] <;>
    ring_nf <;> simp only [htwo, mul_zero, add_zero]

theorem good_swap (a b : ℕ) (x w r : Vec k) :
    good a b x w r ↔ good b a r (other x w r) x := by
  rw [good, good, other_other, joint_swap x w r, divs_sw_iff, Nat.add_comm a b]
  exact ⟨fun h => ⟨h.2.2, h.2.1, h.1⟩, fun h => ⟨h.2.2, h.2.1, h.1⟩⟩

end ETS
