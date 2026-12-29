import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Scale
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeWeightValue

noncomputable section
namespace EG02

private theorem seed_size {Y Z d P t r p h n : ℕ} (s : Scale Y Z d P)
    (pkt : Packet Y t r p h) (hu : n ≤ 75*Z*Y^2000) :
    2^16*n < (3*d)^16 ∧ n < r^16 := by
  rw [mul_assoc, ← s.dval] at hu
  have hn : 2^16*n < (3*d)^16 := by
    rw [mul_pow]
    refine (Nat.mul_le_mul_left _ hu).trans_lt ?_
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos s.dpos)
  have hr : 3*d ≤ r := by
    have he := Nat.mul_le_mul ((by decide : 3 ≤ 200).trans s.ybig) s.dup
    rw [mul_comm Y, ← pow_succ] at he
    exact (he.trans_lt (powBelow pkt.rlo s.hy (by decide : 126+1 ≤ 400))).le
  exact ⟨hn, ((Nat.le_mul_of_pos_left n (by decide : 0 < 2^16)).trans_lt hn).trans_le
    (Nat.pow_le_pow_left hr 16)⟩

private theorem seed_small {Y Z d P a h : ℕ} (s : Scale Y Z d P)
    (ha : a ≤ Y) (hh : h ≤ Y^25) : 9*(a*h) ≤ Y^52 := by
  have hu := Nat.mul_le_mul ha hh
  rw [mul_comm Y, ← pow_succ] at hu
  have hv := Nat.mul_le_mul ((by decide : 9 ≤ 200).trans s.ybig) hu
  rw [mul_comm Y, ← pow_succ] at hv
  exact powUp hv s.hy (by decide)

theorem seed_good {Y Z d P t r p h n A a : ℕ} {D : Finset ℕ}
    (s : Scale Y Z d P) (v : Thin Y d D) (ht : t ∈ D) (pkt : Packet Y t r p h)
    (hd : d^16 ≤ n) (hu : n ≤ 75*Z*Y^2000) (ha : 0 < a) (ha' : a ≤ Y)
    (hA : A = 3*a*(t*r*h)) (ho : Odd A) : wt n A = -1 := by
  obtain ⟨hl,htd,i,j,hi,hj,hlo,hij,htij⟩ := v.shape _ ht
  obtain ⟨hn,hr⟩ := seed_size s pkt hu
  have h3 : 3 < i := ((by decide : 3 ≤ 200).trans
    (s.ybig.trans (Nat.le_self_pow (by decide : 52 ≠ 0) Y))).trans_lt hlo
  refine wt_good n A d t i j r (a*h) (by rw [hA]; ring) ho hd hn hl htd htij hi hj
    h3 hij pkt.rp hr ?_ (Nat.mul_pos ha pkt.hpos)
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right j ((seed_small s ha' pkt.hhi).trans hlo.le)).trans ?_
  rwa [← htij]

theorem seed_zero {Y Z d P r p h n A a : ℕ}
    (s : Scale Y Z d P) (pkt : Packet Y 1 r p h)
    (hd : d^16 ≤ n) (hu : n ≤ 75*Z*Y^2000) (ha : 0 < a) (ha' : a ≤ Y)
    (hA : A = 3*a*(1*r*h)) : wt n A = 0 := by
  refine wt_zero n A d r (a*h) (by rw [hA]; ring) hd pkt.rp (seed_size s pkt hu).2
    ?_ (Nat.mul_pos ha pkt.hpos)
  exact (powUp (seed_small s ha' pkt.hhi) s.hy (by decide : 52 ≤ 125)).trans
    ((Nat.le_mul_of_pos_left _ Nat.zero_lt_two).trans s.dlow)

end EG02
