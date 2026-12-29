import Conjectures.TriangleLogSaving.Hd04.SWStretch
import Conjectures.TriangleLogSaving.Hd04.SWGrid
import Conjectures.TriangleLogSaving.Hd04.SWCut

open Finset

namespace HD04.SW

theorem aligned_iff {b d t N : ℕ} (ha : Aligned b d N) (hs : Stable b d t) (j : ℕ) :
    (j*t)^16 ≤ N ↔ 20*(j*t) ≤ b*d := by
  constructor
  · intro h
    apply hs
    apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (Nat.zero_le _)
    rw [mul_pow 20]
    exact (Nat.mul_le_mul_left _ h).trans ha.2
  · intro h
    have h1 := (Nat.pow_le_pow_left h 16).trans ha.1
    rw [mul_pow 20] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by decide)

theorem f_aligned {b d C t N : ℕ} (ha : Aligned b d N) (hs : Stable b d t) :
    f N C t = (cut b d C t : ℝ) := by
  unfold f cut
  have h : C.divisors.filter (fun j => (j*t)^16 ≤ N) =
      C.divisors.filter (fun j => 20*(j*t) ≤ b*d) := by
    ext j
    simp only [mem_filter, aligned_iff ha hs]
  rw [h, Int.cast_sum]

theorem f_corrected {R b d r m n C t : ℕ}
    (hu : b+1 ≤ 25*R) (hr : 1 ≤ r) (hC : 0 < C) (ht : d < 2*t)
    (hm : m.Prime) (hm' : 4*R < m) (ha : Aligned b d (m*r*n)) (hs : Stable b d t) :
    f (m*r*n) (m*r*C) t = (cut b d (r*C) t : ℝ) := by
  rw [f_aligned ha hs, Nat.mul_assoc m r C, cut_large (Nat.mul_pos hr hC) ht hu hm hm']

end HD04.SW
