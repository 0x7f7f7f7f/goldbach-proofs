import Conjectures.TriangleLogSaving.Ek01.Scale
import Conjectures.TriangleLogSaving.Ek01.CubeWeightValue

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section
namespace EK01

variable {Y Z d P t r p h n A g : ℕ} {D : Finset ℕ}

private theorem seed_size (s : Scale Y Z d P) (pkt : Packet Y t r p h)
    (hl : 140*Z*Y^2000 ≤ n) (hu : n ≤ 250*Z*Y^2000) :
    (35*d)^16 ≤ n ∧ 2^16*n < (105*d)^16 ∧ n < r^16 := by
  rw [mul_assoc, ← s.dval] at hl hu
  have hlo : (35*d)^16 ≤ n := by
    refine le_trans ?_ hl
    rw [mul_pow, mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have hhi : 2^16*n < (105*d)^16 := by
    refine (Nat.mul_le_mul_left _ hu).trans_lt ?_
    rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos s.dpos)
  have hr : 105*d ≤ r := by
    have he := Nat.mul_le_mul ((by decide : 105 ≤ 200).trans s.ybig) s.dup
    rw [mul_comm Y, ← pow_succ] at he
    exact (he.trans_lt (powBelow pkt.rlo s.hy (by decide : 126+1 ≤ 400))).le
  exact ⟨hlo,hhi,((Nat.le_mul_of_pos_left n (by decide : 0 < 2^16)).trans_lt hhi).trans_le
    (Nat.pow_le_pow_left hr 16)⟩

private theorem seed_small (s : Scale Y Z d P)
    (hg : g ≤ Y) (hh : h ≤ Y^25) : 9*(g*h) ≤ Y^52 := by
  have hu := Nat.mul_le_mul hg hh
  rw [mul_comm Y, ← pow_succ] at hu
  have hv := Nat.mul_le_mul ((by decide : 9 ≤ 200).trans s.ybig) hu
  rw [mul_comm Y, ← pow_succ] at hv
  exact powUp hv s.hy (by decide)

private theorem seed_eval {m : ℕ} (s : Scale Y Z d P)
    (v : Thin Y d D) (ht : t ∈ D) (pkt : Packet Y t r p h)
    (hl : 140*Z*Y^2000 ≤ n) (hu : n ≤ 250*Z*Y^2000) (hg : 1 < g) (hg' : g ≤ Y)
    (hA : A = g*(t*r*h)) (hm : m = 35 ∨ m = 105)
    (he : Nat.ModEq Q g (m*5)) (hc : h.Coprime Q) :
    wt n A = -(∑ k ∈ m.divisors.erase 105, (μ k : ℝ)) := by
  obtain ⟨hd,htd,i,j,hi,hj,hlo,hij,htij⟩ := v.shape _ ht
  obtain ⟨hn,hhi,hr⟩ := seed_size s pkt hl hu
  have htlo := (Nat.pow_le_pow_left (Nat.mul_le_mul_left 35 htd) 16).trans hn
  have hthi : n < (105*t)^16 := by
    apply Nat.lt_of_mul_lt_mul_left
    refine hhi.trans_le ?_
    rw [← mul_pow, mul_left_comm 2]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hd.le) _
  exact wt_short hA htij hi hj hij pkt.rp hr htlo hthi hg pkt.hpos
    ((seed_small s hg' pkt.hhi).trans_lt hlo) hm he hc

theorem seed_good (s : Scale Y Z d P)
    (v : Thin Y d D) (ht : t ∈ D) (pkt : Packet Y t r p h)
    (hl : 140*Z*Y^2000 ≤ n) (hu : n ≤ 250*Z*Y^2000) (hg : 1 < g) (hg' : g ≤ Y)
    (hA : A = g*(t*r*h)) (hm : Nat.ModEq Q g 525) (hc : h.Coprime Q) :
    wt n A = -1 := by
  rw [seed_eval s v ht pkt hl hu hg hg' hA (Or.inr (rfl : 105 = 105)) hm hc, Cube.small_105]

theorem seed_blank (s : Scale Y Z d P)
    (v : Thin Y d D) (ht : t ∈ D) (pkt : Packet Y t r p h)
    (hl : 140*Z*Y^2000 ≤ n) (hu : n ≤ 250*Z*Y^2000) (hg : 1 < g) (hg' : g ≤ Y)
    (hA : A = g*(t*r*h)) (hm : Nat.ModEq Q g 175) (hc : h.Coprime Q) :
    wt n A = 0 := by
  rw [seed_eval s v ht pkt hl hu hg hg' hA (Or.inl (rfl : 35 = 35)) hm hc, Cube.small_35,
    neg_zero]

theorem seed_zero (s : Scale Y Z d P) (pkt : Packet Y 1 r p h)
    (hl : 140*Z*Y^2000 ≤ n) (hu : n ≤ 250*Z*Y^2000) (hg : 1 < g) (hg' : g ≤ Y)
    (hA : A = g*(1*r*h)) : wt n A = 0 := by
  obtain ⟨hn,_,hr⟩ := seed_size s pkt hl hu
  refine wt_zero (C := g*h) (by rw [hA]; ring)
    (hg.trans_le (Nat.le_mul_of_pos_right _ pkt.hpos)) pkt.rp hr ?_
  have hd : g*h ≤ d := calc
    _ ≤ 9*(g*h) := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ Y^125 := powUp (seed_small s hg' pkt.hhi) s.hy (by decide)
    _ ≤ d := (Nat.le_mul_of_pos_left _ Nat.zero_lt_two).trans s.dlow
  exact (Nat.pow_le_pow_left (hd.trans (Nat.le_mul_of_pos_left _ (by decide))) 16).trans hn

end EK01
