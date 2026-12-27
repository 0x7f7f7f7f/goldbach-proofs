import Conjectures.GaussianBeal.FourthDifference.DiffFactor
import Conjectures.GaussianBeal.FourthDifference.QuartHeight
import Conjectures.GaussianBeal.FourthDifference.DiffTable
import Conjectures.GaussianBeal.FourthDifference.DiffCover
import Conjectures.GaussianBeal.FourthDifference.DiffReduce

namespace QuartDiff
open GaussianBealOdd

variable {a b c : G} {p : ℕ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem certificates (hp : Nat.Prime p) (hl : 5 ≤ p) (hu : p < 21) :
    ∃ gs, good p gs = true := by
  have h : ∀ i : Fin 21, Nat.Prime i.val → 5 ≤ i.val →
      i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 := by decide +kernel
  have k : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 := h ⟨p,hu⟩ hp hl
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,cert5⟩
  · exact ⟨_,cert7⟩
  · exact ⟨_,cert11⟩
  · exact ⟨_,cert13⟩
  · exact ⟨_,cert17⟩
  · exact ⟨_,cert19⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem solve (s : Solution a b c p 4 4) (hp : Nat.Prime p) (hl : 5 ≤ p) : False := by
  obtain ⟨_,hb,hc⟩ := QuarticBound.difference s hl
  exact eliminate s hp hl hb hc (certificates hp hl)

end QuartDiff
