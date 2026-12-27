import Conjectures.GaussianBeal.FourPrimePair.Range

namespace Gaussian47

private theorem joinRows {f : ℕ → Bool} {i j m n : ℕ} (t : ℕ)
    (h : G33.spanB f i m = true) (k : G33.spanB f j n = true)
    (e : i + m = j) (e' : m + n = t) : G33.spanB f i t = true := by
  subst j t
  exact concat h k

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert7by11Part0 : G33.spanB (row 7 11) 0 9 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert7by11Part1 : G33.spanB (row 7 11) 9 7 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert7by11Part2 : G33.spanB (row 7 11) 16 7 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert7by11Part3 : G33.spanB (row 7 11) 23 7 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert7by11Part4 : G33.spanB (row 7 11) 30 7 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert7by11Part5 : G33.spanB (row 7 11) 37 7 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert7by11Part6 : G33.spanB (row 7 11) 44 7 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cert7by11 : grid 7 11 = true := by
  unfold grid
  rw [show 2 * radius 11 + 1 = 51 by decide]
  exact joinRows 51 cert7by11Part0
    (joinRows 42 cert7by11Part1
    (joinRows 35 cert7by11Part2
    (joinRows 28 cert7by11Part3
    (joinRows 21 cert7by11Part4
    (joinRows 14 cert7by11Part5
    cert7by11Part6 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert11by11Part0 : G33.spanB (row 11 11) 0 8 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert11by11Part1 : G33.spanB (row 11 11) 8 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert11by11Part2 : G33.spanB (row 11 11) 14 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert11by11Part3 : G33.spanB (row 11 11) 20 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert11by11Part4 : G33.spanB (row 11 11) 26 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert11by11Part5 : G33.spanB (row 11 11) 32 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert11by11Part6 : G33.spanB (row 11 11) 38 6 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert11by11Part7 : G33.spanB (row 11 11) 44 7 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cert11by11 : grid 11 11 = true := by
  unfold grid
  rw [show 2 * radius 11 + 1 = 51 by decide]
  exact joinRows 51 cert11by11Part0
    (joinRows 43 cert11by11Part1
    (joinRows 37 cert11by11Part2
    (joinRows 31 cert11by11Part3
    (joinRows 25 cert11by11Part4
    (joinRows 19 cert11by11Part5
    (joinRows 13 cert11by11Part6
    cert11by11Part7 rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl

end Gaussian47
