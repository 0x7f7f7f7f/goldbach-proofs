import Mathlib

namespace CyclePartitionProof

/-!
# Lower parameters for the seven-transition profile

The degree exponents are integral and the expansion thresholds are
rational. The eighth exponent starts the geometric tail.
-/

namespace EGThirtySeven

def bottom : ℕ → ℕ
  | 0 => 74
  | 1 => 85
  | 2 => 100
  | 3 => 121
  | 4 => 151
  | 5 => 197
  | 6 => 270
  | _ => 390

def divisor : ℕ → ℕ
  | 0 => 27
  | 1 => 34
  | 2 => 42
  | 3 => 54
  | 4 => 72
  | 5 => 102
  | _ => 151

noncomputable def sample : ℕ → ℝ
  | 0 => 1/256
  | 1 => 13/5120
  | 2 => 6/5120
  | 3 => 1/2048
  | _ => 1/4096

noncomputable def price (i : ℕ) : ℝ := 1 + 119 * sample i

noncomputable def lowHeight (i : ℕ) : ℝ := 2 ^ bottom i / divisor i

def lowSize (i : ℕ) := 9 + bottom (i+1) + 2*i

theorem sample_tail (j : ℕ) : sample (j+7) = ((2 : ℝ)^12)⁻¹ := by
  change (1 : ℝ)/4096 = _
  norm_num

theorem price_pos (i : ℕ) : 0 < price i := by
  by_cases h : 7 ≤ i
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 7, price, sample_tail]
    positivity
  · have h' := lt_of_not_ge h
    interval_cases i <;> norm_num [price, sample]

end EGThirtySeven

end CyclePartitionProof
