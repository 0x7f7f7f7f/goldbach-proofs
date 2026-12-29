import Mathlib.NumberTheory.Bertrand
import Conjectures.TriangleLogSaving.Ec03.PrimeWindow

open Finset Filter Real
noncomputable section
namespace EC03

theorem powUp {x y n m : ℕ} (h : x ≤ y^n) (hy : 2 ≤ y) (hle : n ≤ m) :
    x ≤ y^m := h.trans (Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le hy) hle)

theorem powBelow {x y n m : ℕ} (h : y^n < x) (hy : 2 ≤ y) (hle : m ≤ n) :
    y^m < x := (Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le hy) hle).trans_lt h

structure Scale (Y Z d P : ℕ) : Prop where
  big : 10000 * Z^3 ≤ Y
  z : 4 ≤ Z
  logs : 2002 + 75*(Z:ℝ) ≤ log Y
  supply : PrimeSupply Y
  dlow : 2*Y^125 ≤ d
  dup : d ≤ Y^126
  dval : d^16 = Z * Y^2000
  plow : 100 * Y^2000 < P
  pup : P ≤ 200 * Y^2000

namespace Scale
variable {Y Z d P : ℕ} (s : Scale Y Z d P)
include s

theorem zpos : 0 < Z := (by decide : 0 < 4).trans_le s.z
theorem zone : 1 ≤ Z := s.zpos
theorem scaleZ : 10000*Z ≤ Y :=
  (Nat.mul_le_mul_left 10000 (Nat.le_self_pow (by decide : 3 ≠ 0) Z)).trans s.big
theorem ybig : 200 ≤ Y := by
  have := s.scaleZ
  have := s.z
  omega
theorem hy : 2 ≤ Y := le_trans (by decide) s.ybig
theorem ypos : 0 < Y := Nat.zero_lt_two.trans_le s.hy
theorem ypow (m : ℕ) : 0 < Y^m := Nat.pow_pos s.ypos
theorem dpos : 0 < d := (Nat.mul_pos Nat.zero_lt_two (s.ypow 125)).trans_le s.dlow
theorem hlog : 1 ≤ log Y := by linarith [s.logs,Nat.cast_nonneg (α := ℝ) Z]
theorem plarge : P ≤ Y^2001 := by
  refine s.pup.trans ((Nat.mul_le_mul_right _ s.ybig).trans ?_)
  rw [mul_comm, ← pow_succ]
theorem mod_lt (x : ℕ) (hx : x ≤ 100*Y^2000) : x < P := hx.trans_lt s.plow

end Scale
end EC03
