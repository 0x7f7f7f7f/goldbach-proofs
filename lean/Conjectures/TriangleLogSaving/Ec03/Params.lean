import Conjectures.TriangleLogSaving.Ec03.Scale
import Conjectures.TriangleLogSaving.Ec03.MertNarrow

open Filter Real Finset
namespace EC03

structure Params (U R Y Z d P : ℕ) : Prop where
  sc : Scale Y Z d P
  huge : 10^20 ≤ U
  zeq : Z = U^800
  rmin : 10000 * Z^3 ≤ R
  rmax : R^20 ≤ Y
  rdvd : R^8 ∣ Y^2000
  llo : (U:ℝ)^1000 / 2 ≤ log Y
  lhi : log Y ≤ (U:ℝ)^1000
  tiny : 37 / (R:ℝ)^2 ≤ 1 / (U:ℝ)^10000
  narrow : ∀ x : ℝ, (Y:ℝ)^400 ≤ x → x ≤ (Y:ℝ)^1600 →
    1 / (10000*(U:ℝ)^999) ≤
      mass ((Ioc ⌊x/(R:ℝ)^6⌋₊ ⌊x/(R:ℝ)^5⌋₊).filter Nat.Prime)

namespace Params

variable {U R Y Z d P : ℕ} (a : Params U R Y Z d P)
include a

theorem rbig : 200 ≤ R := by
  have := a.sc.z
  have h := Nat.le_self_pow (by decide : 3 ≠ 0) Z
  have := a.rmin
  omega

theorem rpos : 0 < R := lt_of_lt_of_le (by decide) a.rbig
theorem upos : 0 < U := lt_of_lt_of_le (by decide) a.huge

theorem rbound {k : ℕ} (hk : k ≤ 20) : R^k ≤ Y :=
  (Nat.pow_le_pow_right a.rpos hk).trans a.rmax

theorem zR : 10000 * Z ≤ R :=
  (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) Z)).trans a.rmin

end Params
end EC03
