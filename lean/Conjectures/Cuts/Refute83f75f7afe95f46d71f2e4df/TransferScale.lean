import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
After fixing the slopes, each summed error is eventually at most one.
The elementary logarithm bound is sufficient for the transfer error.
-/

open Filter
noncomputable section
namespace EG02.Transfer

private theorem transfer_error_small {N Z Y L : ℝ} (hY : 0 < Y) (hL : 0 ≤ L) (hLY : L ≤ Y)
    (h : N * 4 * (10 ^ 14) ^ 3 * Z ^ 2 ≤ Y) :
    N * (4 * (10 ^ 14 * L) ^ 3 * Z ^ 2 * (1 / Y ^ 4)) ≤ 1 := by
  calc
    _ = N * 4 * (10 ^ 14) ^ 3 * Z ^ 2 * L ^ 3 / Y ^ 4 := by ring
    _ ≤ 1 := by
      refine (div_le_iff₀ (by positivity : 0 < Y ^ 4)).mpr ?_
      calc
        _ ≤ Y * Y ^ 3 := mul_le_mul h (pow_le_pow_left₀ hL hLY 3) (by positivity) hY.le
        _ = _ := by ring

private theorem frequency_error_small {N Z Y : ℝ} (hY : 1 ≤ Y)
    (h : N * 10 * N ^ 2 * (20 * Z ^ 2 + 1) ^ 2 * 1000 ^ 2 ≤ Y) :
    N * 10 * N ^ 2 * (20 * Z ^ 2 + 1) ^ 2 * (1000 / Y) ^ 2 ≤ 1 := by
  have hy : 0 < Y := zero_lt_one.trans_le hY
  rw [div_pow, ← mul_div_assoc]
  refine (div_le_iff₀ (by positivity : 0 < Y ^ 2)).mpr (h.trans ?_)
  rw [one_mul, sq]
  exact le_mul_of_one_le_right hy.le hY

private theorem grow {N Y n : ℕ} (h : N ≤ Y) (hn : n ≠ 0) : N ≤ 100 * Y ^ n :=
  (h.trans (Nat.le_self_pow hn _)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem ample_scale (N Z : ℕ) :
    ∀ᶠ Y : ℕ in atTop,
      40 * Z ^ 2 ≤ 100 * Y ^ 2000 ∧
      1 ≤ 10 ^ 14 * Real.log Y ∧
      (N : ℝ) * (4 * (10 ^ 14 * Real.log Y) ^ 3 * (Z : ℝ) ^ 2 * (1 / (Y : ℝ) ^ 4)) ≤ 1 ∧
      (N : ℝ) * 10 * (N : ℝ) ^ 2 * (20 * (Z : ℝ) ^ 2 + 1) ^ 2 *
        (1000 / (Y : ℝ)) ^ 2 ≤ 1 := by
  have ht : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun Y : ℕ => Real.log Y) atTop atTop := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop (40 * Z ^ 2), ht.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((N : ℝ) * 4 * (10 ^ 14) ^ 3 * (Z : ℝ) ^ 2)),
    ht.eventually (eventually_ge_atTop
      ((N : ℝ) * 10 * (N : ℝ) ^ 2 * (20 * (Z : ℝ) ^ 2 + 1) ^ 2 * 1000 ^ 2))]
      with Y hZ hY hlog h₁ h₂
  have hy : 0 < (Y : ℝ) := zero_lt_one.trans_le hY
  have hlog₀ : 0 ≤ Real.log Y := zero_le_one.trans hlog
  refine ⟨?_, ?_, transfer_error_small hy hlog₀ ?_ h₁, frequency_error_small hY h₂⟩
  · exact grow hZ (by decide : 2000 ≠ 0)
  · exact hlog.trans (le_mul_of_one_le_left hlog₀ (by norm_num))
  · exact (Real.log_le_sub_one_of_pos hy).trans (sub_le_self _ zero_le_one)

end EG02.Transfer
