import Conjectures.GaussianBeal.FourPrimePair.Range

namespace Gaussian47

private theorem joinRows {f : ℕ → Bool} {i j m n : ℕ} (t : ℕ)
    (h : G33.spanB f i m = true) (k : G33.spanB f j n = true)
    (e : i + m = j) (e' : m + n = t) : G33.spanB f i t = true := by
  subst j t
  exact concat h k

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert7by13Part0 : G33.spanB (row 7 13) 0 11 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert7by13Part1 : G33.spanB (row 7 13) 11 9 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert7by13Part2 : G33.spanB (row 7 13) 20 11 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cert7by13 : grid 7 13 = true := by
  unfold grid
  rw [show 2 * radius 13 + 1 = 31 by decide]
  exact joinRows 31 cert7by13Part0
    (joinRows 20 cert7by13Part1
    cert7by13Part2 rfl rfl) rfl rfl

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert11by13Part0 : G33.spanB (row 11 13) 0 11 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert11by13Part1 : G33.spanB (row 11 13) 11 9 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert11by13Part2 : G33.spanB (row 11 13) 20 11 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cert11by13 : grid 11 13 = true := by
  unfold grid
  rw [show 2 * radius 13 + 1 = 31 by decide]
  exact joinRows 31 cert11by13Part0
    (joinRows 20 cert11by13Part1
    cert11by13Part2 rfl rfl) rfl rfl

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert13by13Part0 : G33.spanB (row 13 13) 0 11 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert13by13Part1 : G33.spanB (row 13 13) 11 9 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cert13by13Part2 : G33.spanB (row 13 13) 20 11 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cert13by13 : grid 13 13 = true := by
  unfold grid
  rw [show 2 * radius 13 + 1 = 31 by decide]
  exact joinRows 31 cert13by13Part0
    (joinRows 20 cert13by13Part1
    cert13by13Part2 rfl rfl) rfl rfl

end Gaussian47
