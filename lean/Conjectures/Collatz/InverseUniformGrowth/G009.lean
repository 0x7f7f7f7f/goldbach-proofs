import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
section
 
noncomputable section
namespace MathFind.Prefix

open Finset Complex
open scoped Real

variable {N : ℕ} [NeZero N]

def phase (a : ZMod N) : ℂ := exp (a.val * (2 * π * I) / N)

omit [NeZero N] in
theorem phase_zero : phase (0 : ZMod N) = 1 := by simp [phase]

theorem phase_nat (k : ℕ) : phase (k : ZMod N) = exp (k * (2 * π * I) / N) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have he : ((k % N : ℕ) : ℂ) + N * ((k / N : ℕ) : ℂ) = (k : ℂ) := by
    exact_mod_cast Nat.mod_add_div k N
  have h : (k : ℂ) * (2 * π * I) / N =
      (k % N : ℕ) * (2 * π * I) / N + (k / N : ℕ) * (2 * π * I) := by
    field_simp
    linear_combination -he
  rw [phase, ZMod.val_natCast, h, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

theorem phase_add (a b : ZMod N) : phase (a+b) = phase a * phase b := by
  calc
    _ = phase ((a.val + b.val : ℕ) : ZMod N) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    _ = _ := by
      rw [phase_nat, Nat.cast_add, add_mul, add_div, exp_add]
      rfl

theorem phase_natural_mul (a : ZMod N) (k : ℕ) : phase ((k : ZMod N) * a) = (phase a)^k := by
  induction k with
  | zero => simp [phase_zero]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

omit [NeZero N] in
theorem phase_norm (a : ZMod N) : ‖phase a‖ = 1 := by
  have h : ((a.val * (2 * π * I) / N) : ℂ) =
      (((a.val : ℝ) * (2 * π) / N : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [phase, h, norm_exp_ofReal_mul_I]

theorem phase_eq_one_iff (a : ZMod N) : phase a = 1 ↔ a = 0 := by
  constructor
  · intro h
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have ht : (2 * π * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    obtain ⟨k, hk⟩ := exp_eq_one_iff.mp h
    have hk' : (a.val : ℂ) = (N : ℂ) * k := by
      apply mul_right_cancel₀ ht
      rw [(div_eq_iff hn).mp hk]
      ring
    have hi : (a.val : ℤ) = (N : ℤ) * k := by exact_mod_cast hk'
    have hz : (a.val : ZMod N) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact_mod_cast (show (N : ℤ) ∣ (a.val : ℤ) from ⟨k, hi⟩)
    rwa [ZMod.natCast_zmod_val] at hz
  · rintro rfl
    exact phase_zero

theorem character_sum (a : ZMod N) (m : ℕ) (hm : (m : ZMod N)*a = 0) :
    ∑ q ∈ range m, phase ((q : ZMod N) * a) = if a = 0 then (m : ℂ) else 0 := by
  split
  next h => simp [h, phase_zero]
  next h =>
    simp only [phase_natural_mul]
    have h1 : phase a ^ m = 1 := by rw [← phase_natural_mul, hm, phase_zero]
    have hg := geom_sum_mul (phase a) m
    rw [h1, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr ((phase_eq_one_iff a).not.mpr h))

end MathFind.Prefix
end
end
