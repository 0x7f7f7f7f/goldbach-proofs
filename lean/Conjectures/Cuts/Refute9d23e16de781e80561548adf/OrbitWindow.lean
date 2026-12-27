import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Orbit
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.Join
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Finset

namespace P61
noncomputable section

def state (q : ℝ) (u : ℕ → Bool) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | t + 1 => -q * state q u x t + (1 + q) * (bit (u t) - 1 / 2)

theorem state_sub (q : ℝ) (u : ℕ → Bool) (x y : ℝ) (t : ℕ) :
    state q u x t - state q u y t = (-q) ^ t * (x - y) := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rw [state, state, add_sub_add_right_eq_sub, ← mul_sub, ih, pow_succ]
    ring

theorem past_on_word (q : ℝ) (ε u : ℕ → Bool) (a Q t : ℕ)
    (hw : ∀ i < Q, ε (a + i) = u i) (ht : t ≤ Q) :
    past q ε (a + t) = state q u (past q ε a) t := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rw [← Nat.add_assoc, past_step, ih (by omega), hw t (by omega), state]

theorem past_error {q : ℝ} (hq : 0 ≤ q) (ε u : ℕ → Bool) (a Q t : ℕ) (x C : ℝ)
    (hw : ∀ i < Q, ε (a + i) = u i) (ht : t ≤ Q) (hc : |past q ε a - x| ≤ C) :
    |past q ε (a + t) - state q u x t| ≤ C * q ^ t := by
  rw [past_on_word q ε u a Q t hw ht, state_sub, abs_mul, abs_pow,
    abs_neg, abs_of_nonneg hq, mul_comm]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hq _)

theorem futureN_on_word (r : ℝ) (ε u : ℕ → Bool) (a Q t L : ℕ)
    (hw : ∀ i < Q, ε (a + i) = u i) (ht : t + L ≤ Q) :
    futureN r ε (a + t) L = futureN r u t L := by
  unfold futureN
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_assoc, hw (t + i) (by have := mem_range.mp hi; omega)]

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem e_int (z : ℤ) : e (z : ℝ) = 1 := by
  unfold e
  convert Complex.exp_int_mul_two_pi_mul_I z using 2
  push_cast
  ring

theorem e_int_shift (k z : ℤ) (x : ℝ) :
    e (k * ((z : ℝ) + x)) = e (k * x) := by
  rw [mul_add, e_add, ← Int.cast_mul, e_int, one_mul]

theorem e_lipschitz (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : e x - e y = (e (x - y) - 1) * e y := by
    rw [sub_mul, one_mul, ← e_add, sub_add_cancel]
  rw [h, norm_mul, norm_e, mul_one]
  have he := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - y))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    mul_comm Complex.I] at he
  exact he

theorem e_mul_lipschitz (k x y : ℝ) :
    ‖e (k * x) - e (k * y)‖ ≤ 2 * Real.pi * |k| * |x - y| := by
  simpa only [← mul_sub, abs_mul, mul_assoc] using e_lipschitz (k * x) (k * y)

namespace Base

variable (B : Base)

theorem past_bound (ε : ℕ → Bool) (a : ℕ) : |past B.q ε a| ≤ 7 := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    have hb : |bit (ε a) - 1 / 2| ≤ 1 / 2 := by
      cases ε a <;> norm_num [bit]
    rw [past_step]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos B.q_pos,
      abs_of_pos (by linarith [B.q_pos] : 0 < 1 + B.q)]
    have hq := B.q_pos
    nlinarith [B.hq₂]

theorem r_pos : 0 < B.α⁻¹ := inv_pos.mpr B.alpha_pos

theorem r_lt_one : B.α⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [B.alpha_ge])

theorem phase_error (ε u : ℕ → Bool) (a Q t L : ℕ) (k : ℤ) (x C : ℝ)
    (hw : ∀ i < Q, ε (a + i) = u i) (ht : t + L ≤ Q) (hc : |past B.q ε a - x| ≤ C) :
    ‖e (k * (point B.α ε * B.α ^ (a + t))) -
      e (k * (state B.q u x t + 1 / 2 + futureN B.α⁻¹ u t L))‖ ≤
        2 * Real.pi * |(k : ℝ)| * (C * B.q ^ t + B.α⁻¹ ^ L) := by
  obtain ⟨z, hz⟩ := B.orbit ε (a + t)
  rw [hz, e_int_shift]
  refine (e_mul_lipschitz _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [add_sub_add_comm, add_sub_add_right_eq_sub, ← futureN_on_word _ ε u a Q t L hw ht]
  exact (abs_add_le _ _).trans (add_le_add
    (past_error B.q_pos.le ε u a Q t x C hw (by omega) hc)
    (future_tail ε B.r_pos.le B.r_lt_one (a + t) L))

end Base

end
end P61
