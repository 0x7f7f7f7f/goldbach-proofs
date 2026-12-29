import Conjectures.TriangleLogSaving.Hd04.WTBase
import Conjectures.TriangleLogSaving.Hd04.Sites

open Finset

namespace HD04.Cell

variable {Y a b u d k n : ℕ} {D : Finset ℕ}

private theorem large_aux {m i j r : ℕ} (hy : 2 ≤ Y)
    (hn : n ≤ Y^m) (hr : Y^i ≤ r) (hij : m < i*j) : n < r^j := by
  have h : Y^m < Y^(i*j) := Nat.pow_lt_pow_right hy hij
  rw [pow_mul] at h
  exact (hn.trans_lt h).trans_le (Nat.pow_le_pow_left hr j)

private theorem tag_bounds (x : Part Y D a b u) (hy : 2 ≤ Y)
    (hl : 1 < k) (hk : k ≤ Y) (hn : Y^2000 ≤ n) (hu : n ≤ Y^2001) :
    1 < k*x.h ∧ k*x.h ≤ Y^52 ∧ (k*x.h)^16 ≤ n ∧ n < x.r^16 := by
  have hh : k*x.h ≤ Y^26 := by
    rw [show 26=1+25 by decide,pow_add,pow_one]
    exact Nat.mul_le_mul hk x.pkt.hhi
  refine ⟨hl.trans_le (Nat.le_mul_of_pos_right _ x.pkt.hpos),
    powUp hh hy (by decide),?_,?_⟩
  · have h := Nat.pow_le_pow_left hh 16
    rw [← pow_mul] at h
    exact (powUp h hy (by decide : 26*16 ≤ 2000)).trans hn
  · exact large_aux hy hu x.pkt.rlo.le (by decide)

theorem tag_prime (x : Part Y D a b u) (hy : 2 ≤ Y)
    (hd : 2*Y^125 ≤ d) (ht : Thin Y d D)
    (hl : 1 < k) (hk : k ≤ Y) (hn : Y^2000 ≤ n) (hu : n ≤ Y^2001) :
    wt n (x.tag k) = SW.f n (k*x.h) x.t := by
  obtain ⟨hl',hw,h1,h2⟩ := tag_bounds x hy hl hk hn hu
  have eq : x.tag k = x.t*(k*x.h)*x.r := by unfold Part.tag Part.seed; ac_rfl
  exact wt_prime eq hl' (ht.shape x.t x.ht).2.2 (hw.trans_lt (ht.large hy hd x.t x.ht))
    h1 x.pkt.rp h2

theorem tag_one (x : Part Y {1} a b u) (hy : 2 ≤ Y)
    (hl : 1 < k) (hk : k ≤ Y) (hn : Y^2000 ≤ n) (hu : n ≤ Y^2001) :
    wt n (x.tag k) = 0 := by
  obtain ⟨hl',_,h1,h2⟩ := tag_bounds x hy hl hk hn hu
  have eq : x.tag k = (k*x.h)*x.r := by
    unfold Part.tag Part.seed
    rw [mem_singleton.mp x.ht,one_mul]
    ac_rfl
  exact wt_plain eq hl' h1 x.pkt.rp h2

end HD04.Cell
