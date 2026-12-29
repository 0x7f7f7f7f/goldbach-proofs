import Mathlib.NumberTheory.Bertrand
import Conjectures.TriangleLogSaving.Ek01.SmallMod
import Conjectures.TriangleLogSaving.Ek01.Packets

open Finset Filter Real
noncomputable section
namespace EK01


/-- For fixed Z all the size conditions below hold on a tail of the integers. -/
structure Scale (Y Z d P : ℕ) : Prop where
  big : 10000 * Z^3 ≤ Y
  rangeQ : 16*Q*Z ≤ Y
  z : 4 ≤ Z
  err : 2 * 10^30 * Z^9 * 200000000^8 ≤ Y
  logs : 2002 + 250*(Z:ℝ) ≤ log Y
  supply : PrimeSupply Y
  dlow : 2*Y^125 ≤ d
  dup : d ≤ Y^126
  dval : (32*d)^16 = Z * Y^2000
  plow : 100 * Y^2000 < P
  pup : P ≤ 200 * Y^2000

namespace Scale
variable {Y Z d P : ℕ}

theorem eventually (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ Y : ℕ in atTop, ∃ P : ℕ, P.Prime ∧ Scale Y ((32*k)^16) (k*Y^125) P := by
  let Z := (32*k)^16
  have hz : 4 ≤ Z :=
    (show 4 ≤ 2^16 by decide).trans (Nat.pow_le_pow_left (by omega : 2 ≤ 32*k) 16)
  have hlim : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [primeSupply_eventually, eventually_ge_atTop k,
    eventually_ge_atTop (10000 * Z^3), eventually_ge_atTop (16*Q*Z), eventually_ge_atTop (2*10^30*Z^9*200000000^8),
    hlim.eventually (eventually_ge_atTop (2002 + 250*(Z:ℝ)))] with Y hs hy hb hq he hlg
  have h : 0 < Y := Nat.zero_lt_two.trans_le (hk.trans hy)
  have powpos (m : ℕ) : 0 < Y^m := Nat.pow_pos h
  obtain ⟨P,hP,hlo,hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (100 * Y^2000)
      (Nat.mul_pos (by decide) (powpos 2000)).ne'
  refine ⟨P,hP,hb,hq,hz,he,hlg,hs,Nat.mul_le_mul_right _ hk,?_,?_,hlo,?_⟩
  · refine (Nat.mul_le_mul_right _ hy).trans ?_
    rw [mul_comm, ← pow_succ]
  · rw [← mul_assoc,mul_pow,← pow_mul]
  · rw [← mul_assoc] at hhi
    exact hhi

variable (s : Scale Y Z d P)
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
theorem pupper : P ≤ Y^2010 :=
  powUp s.plarge s.hy (by decide)
theorem dset : ∃ D, Thin Y d D :=
  thin_exists s.hy s.dlow s.dup s.hlog s.supply

theorem mod_lt (x : ℕ) (hx : x ≤ 100*Y^2000) : x < P := hx.trans_lt s.plow

theorem rangeSize {a m : ℕ} (ha : a ≤ Z) (hm : m ≤ Y^1990) :
    16*Q*a*m ≤ Y^2000 := by
  have h1 : 16*Q*a ≤ Y := (Nat.mul_le_mul_left _ ha).trans s.rangeQ
  have h2 := Nat.mul_le_mul h1 hm
  rw [mul_comm Y, ← pow_succ] at h2
  exact powUp h2 s.hy (by decide)

end Scale

end EK01
