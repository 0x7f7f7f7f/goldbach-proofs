import Conjectures.GaussianBeal.CubeFiveFive.Sweep

namespace G355
open GaussianBealOdd
open G355F (div5 spanB readSpan)

def delta (j u v : ℕ) : G := div5 j ^ 2 * (⟨u,v⟩:G)^3

def counts (j u : ℕ) := (([[0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 20, 19, 18, 17, 15, 13, 11, 8, 2], [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 10, 9, 7, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 10, 9, 7, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 3, 4, 5, 6, 7, 7, 6, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD j []).getD u 0

def Case (j u : ℕ) := ∀ v < counts j u, Safe j (delta j u v)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem countOK : spanB (fun j => spanB (fun u => spanB (fun v =>
    decide (484051592 < N (div5 j)^2 * (u^2+v^2)^3) ||
      decide (v < counts j u)) 0 (u+1)) 1 28) 0 4 = true := by decide +kernel

theorem count_bound {j u v : ℕ} (hj : j < 4) (hu : 0 < u) (he : v ≤ u)
    (h : N (div5 j)^2 * (u^2+v^2)^3 ≤ 484051592) : u < 29 ∧ v < counts j u := by
  have hl : u < 29 := by
    by_contra! big
    have h1 := Nat.pow_le_pow_left big 2
    have h2 : 29^2 ≤ u^2+v^2 := by omega
    have h3 := Nat.pow_le_pow_left h2 3
    have h4 := Nat.le_mul_of_pos_left ((u^2+v^2)^3) (pow_pos (G355F.div5_pos hj) 2)
    omega
  have h0 := readSpan countOK (Nat.zero_le j) (by omega)
  have h1 := readSpan h0 (show 1 ≤ u by omega) (by omega)
  have h2 := readSpan h1 (Nat.zero_le v) (by omega)
  rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h2
  exact ⟨hl,h2.resolve_left (not_lt.mpr h)⟩

end G355
