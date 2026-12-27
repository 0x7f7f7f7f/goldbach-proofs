import Conjectures.GaussianBeal.FourPrimePair.Range

namespace Gaussian47

private theorem joinRows {f : ℕ → Bool} {i j m n : ℕ} (t : ℕ)
    (h : G33.spanB f i m = true) (k : G33.spanB f j n = true)
    (e : i + m = j) (e' : m + n = t) : G33.spanB f i t = true := by
  subst j t
  exact concat h k

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certBothPart0 : G33.spanB (fun i => G33.spanB (fun j => sept (coord 4 i j)) 0 9) 0 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certBothPart1 : G33.spanB (fun i => G33.spanB (fun j => sept (coord 4 i j)) 0 9) 1 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certBothPart2 : G33.spanB (fun i => G33.spanB (fun j => sept (coord 4 i j)) 0 9) 2 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certBothPart3 : G33.spanB (fun i => G33.spanB (fun j => sept (coord 4 i j)) 0 9) 3 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certBothPart4 : G33.spanB (fun i => G33.spanB (fun j => sept (coord 4 i j)) 0 9) 4 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certBothPart5 : G33.spanB (fun i => G33.spanB (fun j => sept (coord 4 i j)) 0 9) 5 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certBothPart6 : G33.spanB (fun i => G33.spanB (fun j => sept (coord 4 i j)) 0 9) 6 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certBothPart7 : G33.spanB (fun i => G33.spanB (fun j => sept (coord 4 i j)) 0 9) 7 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem certBothPart8 : G33.spanB (fun i => G33.spanB (fun j => sept (coord 4 i j)) 0 9) 8 1 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem certBoth : square 4 sept = true := by
  unfold square
  rw [show 2 * (4:ℕ) + 1 = 9 by decide]
  exact joinRows 9 certBothPart0
    (joinRows 8 certBothPart1
    (joinRows 7 certBothPart2
    (joinRows 6 certBothPart3
    (joinRows 5 certBothPart4
    (joinRows 4 certBothPart5
    (joinRows 3 certBothPart6
    (joinRows 2 certBothPart7
    certBothPart8 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl

end Gaussian47
