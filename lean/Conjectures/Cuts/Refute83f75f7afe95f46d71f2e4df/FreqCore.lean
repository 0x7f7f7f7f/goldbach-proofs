import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Base
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

namespace Freq

theorem ofReal_avg (f : ZMod P → ℝ) :
    ((𝔼 x, f x : ℝ) : ℂ) = 𝔼 x, (f x : ℂ) := by
  simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]

theorem norm_sq_as_mul (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem char_conj (x : ZMod P) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  rfl

theorem sum_wave (t : ZMod P) :
    ∑ i : ZMod P, ZMod.stdAddChar (t * i) = if t = 0 then (P : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar P h)

theorem avg_wave (t : ZMod P) :
    (𝔼 i : ZMod P, ZMod.stdAddChar (t * i)) = if t = 0 then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_wave, ZMod.card]
  split_ifs
  · exact div_self (NeZero.ne _)
  · simp

theorem inversion (f : ZMod P → ℝ) (x : ZMod P) :
    (f x : ℂ) = ∑ i : ZMod P, coeff f i * ZMod.stdAddChar (i * x) := by
  have he (y i : ZMod P) :
      (f y : ℂ) * ZMod.stdAddChar (-(y*i)) * ZMod.stdAddChar (i*x) =
      (f y : ℂ) * ZMod.stdAddChar ((x-y)*i) := by
    rw [mul_assoc, ← AddChar.map_add_eq_mul, show -(y*i)+i*x = (x-y)*i by ring]
  simp_rw [coeff, expect_mul, he]
  rw [← expect_sum_comm]
  simp_rw [← Finset.mul_sum, sum_wave, sub_eq_zero, mul_ite, mul_zero]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  simp

theorem energy_synthesis {I : Type} [Fintype I] (a : I → ℂ) (v : I → ZMod P)
    (hv : Function.Injective v) :
    (𝔼 x, ‖∑ i : I, a i * ZMod.stdAddChar (v i * x)‖ ^ 2 : ℝ) =
    ∑ i : I, ‖a i‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [ofReal_avg, Complex.ofReal_sum]
  have he (x : ZMod P) (i j : I) :
      a i * ZMod.stdAddChar (v i * x) * (conj (a j) * ZMod.stdAddChar (-(v j * x))) =
      (a i * conj (a j)) * ZMod.stdAddChar ((v i - v j) * x) := by
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]
  simp_rw [norm_sq_as_mul, map_sum, map_mul, char_conj, Finset.sum_mul, Finset.mul_sum, he,
    expect_sum_comm, ← mul_expect, avg_wave, sub_eq_zero, hv.eq_iff]
  simp

theorem energy_coeff (f : ZMod P → ℝ) :
    (∑ i : ZMod P, ‖coeff f i‖ ^ 2) = 𝔼 x, (f x)^2 := by
  rw [← energy_synthesis (coeff f) id Function.injective_id]
  refine expect_congr rfl fun x _ => ?_
  simp only [id_eq, ← inversion, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem energy_le_one (f : ZMod P → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (∑ i : ZMod P, ‖coeff f i‖ ^ 2) ≤ 1 := by
  rw [energy_coeff]
  apply expect_le univ_nonempty
  intro x _
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2

def delta (f : ZMod P → ℝ) (h x : ZMod P) : ℝ := f x * f (x+h)

theorem delta_energy (f : ZMod P → ℝ) (hf : ∀ x, |f x| ≤ 1) (h : ZMod P) :
    (∑ i : ZMod P, ‖coeff (delta f h) i‖ ^ 2) ≤ 1 := by
  apply energy_le_one
  intro x
  rw [delta, abs_mul]
  exact (mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end Freq

end EG02
