import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Base
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace EG02
variable {Y Z d P : ℕ}

theorem Cube.edge_top (s : Scale Y Z d P) {n : ℕ} (hn : n ≤ 75*Z*Y^2000) :
    n ≤ Y^2001 := by
  have h : 75*Z ≤ Y := (Nat.mul_le_mul_right Z (by decide : 75 ≤ 10000)).trans s.scaleZ
  refine hn.trans ((Nat.mul_le_mul_right _ h).trans ?_)
  rw [mul_comm Y, ← pow_succ]

private theorem lower_base {m n : ℕ} (h : Y^m ≤ n) (hm : m ≠ 0) : Y ≤ n :=
  (Nat.le_self_pow hm Y).trans h

theorem log_bounds (s : Scale Y Z d P) (n : ℕ) (hlo : Y^2000 ≤ n)
    (hn : n ≤ 75*Z*Y^2000) :
    Real.log Y ≤ 1 + Real.log n ∧ 1 + Real.log n ≤ 2002 * Real.log Y := by
  have hy : 0 < (Y : ℝ) := Nat.cast_pos.mpr s.ypos
  have hy' : Y ≤ n := lower_base hlo (by decide)
  have hln := Real.log_le_log hy (Nat.cast_le.mpr hy')
  have hnpos : 0 < (n : ℝ) := hy.trans_le (Nat.cast_le.mpr hy')
  have hln' := Real.log_le_log hnpos (Nat.cast_le.mpr (Cube.edge_top s hn))
  rw [Nat.cast_pow, Real.log_pow, show ((2001 : ℕ) : ℝ) = 2001 by norm_num] at hln'
  exact ⟨by linarith only [hln], by linarith only [hln', s.hlog]⟩

namespace Cube

theorem edge_exp (s : Scale Y Z d P) {n : ℕ} (hlo : Y^2000 ≤ n)
    (hn : n ≤ 75*Z*Y^2000) :
    Real.exp ((1 + Real.log n)^(3/50 : ℝ)) ≤ Y := by
  have hy : 0 < (Y : ℝ) := Nat.cast_pos.mpr s.ypos
  have hs : 2002 ≤ Real.log Y := by linarith only [s.logs, Nat.cast_nonneg (α := ℝ) Z]
  have hl := log_bounds s n hlo hn
  have h0 : 0 ≤ Real.log Y := zero_le_one.trans s.hlog
  rw [← Real.le_log_iff_exp_le hy]
  calc
    _ ≤ (1 + Real.log n)^(1/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (s.hlog.trans hl.1) (by norm_num)
    _ = Real.sqrt (1 + Real.log n) := (Real.sqrt_eq_rpow _).symm
    _ ≤ Real.sqrt ((Real.log Y)^2) := by
      apply Real.sqrt_le_sqrt
      rw [sq]
      exact hl.2.trans (mul_le_mul_of_nonneg_right hs h0)
    _ = Real.log Y := Real.sqrt_sq h0

theorem edge_floor (s : Scale Y Z d P) {n : ℕ} (hlo : Y^2000 ≤ n)
    (hn : n ≤ 75*Z*Y^2000) :
    ⌊(n : ℝ)/(1 + Real.log n)^12⌋₊ < Y^2000 := by
  have hl := (log_bounds s n hlo hn).1
  have h1 := s.hlog.trans hl
  have hL : 75 * (Z : ℝ) < (1 + Real.log n)^12 := by
    refine (show 75 * (Z : ℝ) < 1 + Real.log n by linarith only [s.logs, hl]).trans_le ?_
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 12)
  have hpow : 0 < ((Y^2000 : ℕ) : ℝ) := Nat.cast_pos.mpr (s.ypow 2000)
  have hcast : (n : ℝ) ≤ 75 * (Z : ℝ) * ((Y^2000 : ℕ) : ℝ) := by
    have he := (Nat.cast_le (α := ℝ)).mpr hn
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at he
    exact he
  have hpos : 0 < (1 + Real.log n)^12 := pow_pos (zero_lt_one.trans_le h1) _
  apply (Nat.floor_lt (div_nonneg (Nat.cast_nonneg _) hpos.le)).mpr
  rw [div_lt_iff₀ hpos, mul_comm _ ((1 + Real.log n)^12)]
  exact hcast.trans_lt (mul_lt_mul_of_pos_right hL hpow)

end Cube
end EG02
