import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Base
import Mathlib.Analysis.SpecificLimits.Normed

namespace P61
noncomputable section

def bit (u : Bool) : ℝ := if u then 1 else 0

theorem bit_nonneg (u : Bool) : 0 ≤ bit u := by cases u <;> norm_num [bit]
theorem bit_le_one (u : Bool) : bit u ≤ 1 := by cases u <;> norm_num [bit]

def point (α : ℝ) (ε : ℕ → Bool) : ℝ :=
  (α - 1) * ∑' k : ℕ, bit (ε k) * α⁻¹ ^ (k + 1)

def prefixSum (x : ℝ) (ε : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | n + 1 => prefixSum x ε n * x + bit (ε n)

def past (q : ℝ) (ε : ℕ → Bool) (t : ℕ) : ℝ :=
  (1 + q) * prefixSum (-q) ε t - 1 / 2

def future (r : ℝ) (ε : ℕ → Bool) (t : ℕ) : ℝ :=
  (1 - r) * ∑' j : ℕ, bit (ε (t + j)) * r ^ j

def futureN (r : ℝ) (ε : ℕ → Bool) (t L : ℕ) : ℝ :=
  (1 - r) * ∑ j ∈ Finset.range L, bit (ε (t + j)) * r ^ j

variable {q r α : ℝ} (ε : ℕ → Bool)

theorem prefixSum_eq (x : ℝ) (t : ℕ) :
    prefixSum x ε t = ∑ j ∈ Finset.range t, bit (ε (t - 1 - j)) * x ^ j := by
  induction t with
  | zero => simp [prefixSum]
  | succ t ih =>
    rw [prefixSum, ih, Finset.sum_mul, Finset.sum_range_succ']
    simp [pow_succ, mul_assoc, Nat.sub_sub, Nat.add_comm]

@[simp] theorem past_zero : past q ε 0 = -(1 / 2 : ℝ) := by simp [past, prefixSum]

theorem past_step (t : ℕ) :
    past q ε (t + 1) = -q * past q ε t + (1 + q) * (bit (ε t) - 1 / 2) := by
  unfold past
  rw [prefixSum]
  ring

theorem future_summable (hr : 0 ≤ r) (hr' : r < 1) (t : ℕ) :
    Summable (fun j : ℕ => bit (ε (t + j)) * r ^ j) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (bit_nonneg _) (pow_nonneg hr j))
    (fun j => ?_) (summable_geometric_of_lt_one hr hr')
  exact mul_le_of_le_one_left (pow_nonneg hr _) (bit_le_one _)

theorem future_mem (hr : 0 ≤ r) (hr' : r < 1) (t : ℕ) :
    future r ε t ∈ Set.Icc (0 : ℝ) 1 := by
  have h := sub_pos.mpr hr'
  refine ⟨mul_nonneg h.le (tsum_nonneg fun j =>
    mul_nonneg (bit_nonneg _) (pow_nonneg hr j)), ?_⟩
  have he := (future_summable ε hr hr' t).tsum_le_tsum
    (fun j => mul_le_of_le_one_left (pow_nonneg hr j) (bit_le_one _))
    (summable_geometric_of_lt_one hr hr')
  rw [tsum_geometric_of_lt_one hr hr'] at he
  exact (mul_le_mul_of_nonneg_left he h.le).trans (mul_inv_cancel₀ h.ne').le

theorem future_split (hr : 0 ≤ r) (hr' : r < 1) (t L : ℕ) :
    future r ε t = futureN r ε t L + r ^ L * future r ε (t + L) := by
  unfold future futureN
  rw [← (future_summable ε hr hr' t).sum_add_tsum_nat_add L, mul_add]
  congr 1
  rw [mul_left_comm (r ^ L)]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [Nat.add_comm j L, ← add_assoc, pow_add]
  ring

theorem future_tail (hr : 0 ≤ r) (hr' : r < 1) (t L : ℕ) :
    |future r ε t - futureN r ε t L| ≤ r ^ L := by
  rw [future_split ε hr hr' t L, add_sub_cancel_left]
  have hf := future_mem ε hr hr' (t + L)
  have hp := pow_nonneg hr L
  rw [abs_of_nonneg (mul_nonneg hp hf.1)]
  exact mul_le_of_le_one_right hp hf.2

theorem future_step (hr : 0 ≤ r) (hr' : r < 1) (t : ℕ) :
    future r ε t = (1 - r) * bit (ε t) + r * future r ε (t + 1) := by
  simpa [futureN] using future_split ε hr hr' t 1

theorem point_eq_future (hα : 1 < α) : point α ε = future α⁻¹ ε 0 := by
  have ha : α ≠ 0 := by linarith
  unfold point future
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [Nat.zero_add, pow_succ]
  field_simp

theorem point_split (hα : 1 < α) (t : ℕ) :
    point α ε * α ^ t = (α - 1) * prefixSum α ε t + future α⁻¹ ε t := by
  have ha : 0 < α := by linarith
  induction t with
  | zero => simp [point_eq_future ε hα, prefixSum]
  | succ t ih =>
    rw [pow_succ, ← mul_assoc, ih, prefixSum,
      future_step ε (inv_pos.mpr ha).le (inv_lt_one_of_one_lt₀ hα)]
    field_simp
    ring

namespace Base

def tracePow (B : Base) : ℕ → ℤ
  | 0 => 2
  | 1 => B.a
  | j + 2 => (B.a : ℤ) * tracePow B (j + 1) + B.b * tracePow B j

variable (B : Base)

theorem trace_eq : ∀ j : ℕ, (B.tracePow j : ℝ) = B.α ^ j + (-B.q) ^ j
  | 0 => by norm_num [tracePow]
  | 1 => by simp [tracePow, B.hα]
  | j + 2 => by
    rw [tracePow, Int.cast_add, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast, trace_eq (j + 1), trace_eq j,
      pow_add _ j 2, pow_add _ j 2, B.alpha_quad, B.neg_q_quad,
      pow_succ, pow_succ]
    ring

theorem trace_step (j : ℕ) :
    (B.α - 1) * B.α ^ j - (1 + B.q) * (-B.q) ^ j =
      ((B.tracePow (j + 1) - B.tracePow j : ℤ) : ℝ) := by
  rw [Int.cast_sub, B.trace_eq, B.trace_eq, pow_succ, pow_succ]
  ring

theorem prefix_integral (t j : ℕ) :
    ∃ z : ℤ, (B.α - 1) * B.α ^ j * prefixSum B.α ε t -
      (1 + B.q) * (-B.q) ^ j * prefixSum (-B.q) ε t = (z : ℝ) := by
  induction t generalizing j with
  | zero => exact ⟨0, by simp [prefixSum]⟩
  | succ t ih =>
    obtain ⟨z, hz⟩ := ih (j + 1)
    rw [pow_succ, pow_succ] at hz
    rw [prefixSum, prefixSum]
    cases h : ε t with
    | false =>
      refine ⟨z, ?_⟩
      rw [← hz]
      norm_num [bit]
      ring
    | true =>
      refine ⟨z + (B.tracePow (j + 1) - B.tracePow j), ?_⟩
      rw [Int.cast_add, ← hz, ← B.trace_step]
      norm_num [bit]
      ring

theorem orbit (t : ℕ) :
    ∃ z : ℤ, point B.α ε * B.α ^ t =
      (z : ℝ) + (past B.q ε t + 1 / 2 + future B.α⁻¹ ε t) := by
  obtain ⟨z, hz⟩ := B.prefix_integral ε t 0
  refine ⟨z, ?_⟩
  simp only [pow_zero, mul_one] at hz
  rw [point_split ε (by linarith [B.alpha_ge]), ← hz, past]
  ring

theorem fract_orbit (t : ℕ) :
    Int.fract (point B.α ε * B.α ^ t) =
      Int.fract (past B.q ε t + 1 / 2 + future B.α⁻¹ ε t) := by
  obtain ⟨z, hz⟩ := B.orbit ε t
  rw [hz, Int.fract_intCast_add]

end Base

end
end P61
