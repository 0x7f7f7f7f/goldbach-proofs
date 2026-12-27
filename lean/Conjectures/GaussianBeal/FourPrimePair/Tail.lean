import Conjectures.GaussianBeal.FourPrimePair.Range

namespace Gaussian47

private theorem joinRows {f : ℕ → Bool} {i j m n : ℕ} (t : ℕ)
    (h : G33.spanB f i m = true) (k : G33.spanB f j n = true)
    (e : i + m = j) (e' : m + n = t) : G33.spanB f i t = true := by
  subst j t
  exact concat h k

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certTailPart0 : G33.spanB batch 17 2 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certTailPart1 : G33.spanB batch 19 4 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certTailPart2 : G33.spanB batch 23 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certTailPart3 : G33.spanB batch 29 8 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certTailPart4 : G33.spanB batch 37 10 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certTailPart5 : G33.spanB batch 47 14 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certTailPart6 : G33.spanB batch 61 22 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certTailPart7 : G33.spanB batch 83 20 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem certTail : G33.spanB batch 17 86 = true := by
  exact joinRows 86 certTailPart0
    (joinRows 84 certTailPart1
    (joinRows 80 certTailPart2
    (joinRows 74 certTailPart3
    (joinRows 66 certTailPart4
    (joinRows 56 certTailPart5
    (joinRows 42 certTailPart6
    certTailPart7 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl

end Gaussian47
