import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail379Part787Part788Upper4609838.Interval

theorem Conjectures.OddPerfect.ZelinskyZ12Tail379Part787Part788Upper4609838 : (∀ x y u v : ℕ, 787 ≤ x → x < 788 → 4609838 ≤ y → x < y → y < u → u < v →
 x.Prime → y.Prime → u.Prime → v.Prime →
 96645*x*y*u*v ≠ 96768*(x-1)*(y-1)*(u-1)*(v-1)+3) := by
  intro x y u v hx hx' hy hxy hyu huv px py pu pv
  have h : ∀ k ∈ Finset.Ico 787 788, Nat.Prime k → k = 787 := by decide +kernel
  obtain rfl : x = 787 := h x (Finset.mem_Ico.mpr ⟨hx,hx'⟩) px
  refine Conjectures.OddPerfect.ZelinskyZ12Tail379Part787Part788Upper4609838.excludeRow (d:=379) (x:=787) (t:=76059648) (p:=25353205) (a:=4609838) (b:=6914514)
    (by unfold Conjectures.OddPerfect.ZelinskyZ12Tail379Part787Part788Upper4609838.CorrectRow; decide +kernel) Conjectures.OddPerfect.ZelinskyZ12Tail379Part787Part788Upper4609838.segment hxy hyu huv px py pu pv ?_
  dsimp only
  intro hlo hhi
  exact ⟨hy,lt_of_le_of_lt hhi (by decide +kernel)⟩
