import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12Tail283Part2674Part2678Lower4441527.Interval

theorem Conjectures.OddPerfect.ZelinskyZ12Tail283Part2674Part2678Lower4441527 : (∀ x y u v : ℕ, 2674 ≤ x → x < 2678 → y < 4441527 → x < y → y < u → u < v →
 x.Prime → y.Prime → u.Prime → v.Prime →
 72165*x*y*u*v ≠ 72192*(x-1)*(y-1)*(u-1)*(v-1)+3) := by
  intro x y u v hx hx' hy hxy hyu huv px py pu pv
  have h : ∀ k ∈ Finset.Ico 2674 2678, Nat.Prime k → k = 2677 := by decide +kernel
  obtain rfl : x = 2677 := h x (Finset.mem_Ico.mpr ⟨hx,hx'⟩) px
  refine Conjectures.OddPerfect.ZelinskyZ12Tail283Part2674Part2678Lower4441527.excludeRow (d:=283) (x:=2677) (t:=193185792) (p:=64395235) (a:=2220527) (b:=4441527)
    (by unfold Conjectures.OddPerfect.ZelinskyZ12Tail283Part2674Part2678Lower4441527.CorrectRow; decide +kernel) Conjectures.OddPerfect.ZelinskyZ12Tail283Part2674Part2678Lower4441527.segment hxy hyu huv px py pu pv ?_
  dsimp only
  intro hlo hhi
  exact ⟨le_trans (by decide +kernel) hlo, hy⟩
