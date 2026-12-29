import Conjectures.PaperProblems.CycleEdgeBudget.EGPiece.Constants
import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Thresholds

namespace CyclePartitionProof

/-!
# The seven rational low scales

The eighth power in the entropy certificate saves one eighth of a
unit in the base-two logarithm. It absorbs the two spare incidences.
All row checks below are rational.
-/

namespace EGThirtySeven

private structure Row (p H : ℝ) (u R d : ℕ) : Prop where
  large : 2^60 ≤ H
  fits : H ≤ 2^R
  pos : 0 < p
  small : p ≤ 1/256
  divisor : 17 ≤ 8*d
  balance : H*d = 2^u
  cut : (2^R / H)^8 ≤ 2^(8*d-17)
  power : 2^32 * ((2:ℝ)^R)^3 ≤ p^4 * H^5
  room : 2^22 * ((R:ℝ)+1)^2 * 2^R ≤ p * H^2

variable {p H : ℝ} {u R d : ℕ}

private theorem Row.margin (c : Row p H u R d) :
    H * (2 + Real.logb 2 (2^R / H)) + 2 ≤ 2^u := by
  have pos : 0 < H := by linarith only [c.large]
  have ht := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) c.cut
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one, Nat.cast_sub c.divisor, Nat.cast_mul] at ht
  norm_num at ht
  rw [← c.balance]
  linarith only [mul_le_mul_of_nonneg_left ht pos.le,c.large]

private theorem Row.bounds (c : Row p H u R d) (r : ℝ) (hr : H ≤ r) (hy : r ≤ 2^R) :
    EGScale.PieceBounds p H r := by
  have hh : 0 < H := by linarith only [c.large]
  have hr' := hh.trans_le hr
  have hp := c.pos
  refine ⟨c.large,hr,hp,c.small,?_,?_⟩
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hr'.le, mul_pow _ (Real.sqrt _), Real.sq_sqrt hh.le]
    calc
      _ = (2:ℝ)^32 * r^3 := by ring
      _ ≤ (2:ℝ)^32 * ((2:ℝ)^R)^3 := by gcongr
      _ ≤ p^4 * H^5 := c.power
      _ = _ := by ring
  · have hu : 2*r ≤ 2^(R+1) := by rw [pow_succ,mul_comm]; gcongr
    have hlog : Real.log (2*r) ≤ (R:ℝ)+1 := by
      have hl := Real.log_le_log (by positivity : 0 < 2*r) hu
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hl
      exact hl.trans (mul_le_of_le_one_right (by positivity)
        (by linarith only [Real.log_two_lt_d9]))
    have h0 : 0 ≤ Real.log (2*r) := Real.log_nonneg (by linarith only [hr,c.large])
    exact (le_div_iff₀ hr').mpr (le_trans (by gcongr) c.room)

private theorem splitPower (n : ℕ) :
    (2 : ℝ)^n = 2^(n % 128) * (2^128)^(n/128) := by
  rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem row (i : ℕ) (hi : i < 7) :
    Row (sample i) (lowHeight i) (bottom i) (lowSize i) (divisor i) := by
  interval_cases i <;> constructor <;>
    norm_num [sample,lowHeight,lowSize,bottom,divisor]
  all_goals
    norm_num [splitPower 270, splitPower 289, splitPower 319, splitPower 411,
      splitPower 415, splitPower 559, splitPower 799, splitPower 1191]

theorem low (i : ℕ) (hi : i < 7) :
    0 < lowHeight i ∧ lowHeight i ≤ 2 ^ lowSize i ∧
    lowHeight i * (2 + Real.logb 2 (2 ^ lowSize i / lowHeight i)) + 2 ≤ 2 ^ bottom i ∧
    ∀ r : ℝ, lowHeight i ≤ r → r ≤ 2 ^ lowSize i →
      EGScale.PieceBounds (sample i) (lowHeight i) r := by
  have c := row i hi
  exact ⟨by linarith only [c.large], c.fits, c.margin, c.bounds⟩

end EGThirtySeven

end CyclePartitionProof
