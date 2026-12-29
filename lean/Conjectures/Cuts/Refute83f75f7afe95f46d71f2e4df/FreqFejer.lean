import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqCore
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqKernel

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

namespace Freq

def Short (Z : ℕ) (i : ZMod P) : Prop :=
  ∃ t : ℤ, |t| ≤ (Z : ℤ) ∧ (t : ZMod P) = i

private theorem kernel_expand (Z : ℕ) (x : ZMod P) :
    (kernel Z x : ℂ) =
      (∑ j ∈ range Z, ∑ l ∈ range Z, ZMod.stdAddChar (((j : ZMod P)-(l : ZMod P))*x)) / (Z : ℂ) := by
  simp only [kernel, Complex.ofReal_div, norm_sq_as_mul, Complex.ofReal_natCast, map_sum,
    char_conj]
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]

theorem coeff_kernel (Z : ℕ) (i : ZMod P) :
    coeff (kernel Z) i =
      (∑ j ∈ range Z, ∑ l ∈ range Z, if (j : ZMod P)-l=i then (1 : ℂ) else 0) /
      (Z : ℂ) := by
  have he (x j l : ZMod P) :
      ZMod.stdAddChar ((j-l)*x) * ZMod.stdAddChar (-(x*i)) =
      ZMod.stdAddChar ((j-l-i)*x) := by
    rw [← AddChar.map_add_eq_mul, show (j-l)*x + -(x*i) = (j-l-i)*x by ring]
  simp only [coeff, kernel_expand, div_mul_eq_mul_div, Finset.sum_mul, he]
  rw [← expect_div]
  simp only [expect_sum_comm, avg_wave, sub_eq_zero]

theorem kernel_mean (Z : ℕ) (hZ : 1 ≤ Z) (hP : Z ≤ P) :
    (𝔼 x : ZMod P, kernel Z x) = 1 := by
  apply Complex.ofReal_injective
  rw [ofReal_avg, Complex.ofReal_one]
  have he : (𝔼 x : ZMod P, (kernel Z x : ℂ)) = coeff (kernel Z) (0 : ZMod P) := by
    simp [coeff]
  rw [he, coeff_kernel]
  have hsum (j : ℕ) (hj : j ∈ range Z) :
      (∑ l ∈ range Z, if (j : ZMod P) - l = 0 then (1 : ℂ) else 0) = 1 := by
    rw [sum_eq_single_of_mem j hj]
    · simp
    intro l hl hlj
    apply ite_eq_right
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hP),
      Nat.mod_eq_of_lt ((mem_range.mp hl).trans_le hP)]
    exact Ne.symm hlj
  rw [sum_congr rfl hsum]
  have hz : (Z : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hZ
  simp [hz]

theorem coeff_kernel_le (Z : ℕ) (hZ : 1 ≤ Z) (hP : Z ≤ P) (i : ZMod P) :
    ‖coeff (kernel Z) i‖ ≤ 1 := by
  have hm := kernel_mean Z hZ hP
  refine le_trans ?_ hm.le
  rw [coeff, Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast,
    Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  refine sum_le_sum fun x _ => ?_
  simp [ZMod.stdAddChar_apply, abs_of_nonneg (kernel_nonneg Z x)]

theorem short_of_kernel_ne_zero (Z : ℕ) (i : ZMod P)
    (hi : coeff (kernel Z) (-i) ≠ 0) : Short Z i := by
  by_contra h
  apply hi
  rw [coeff_kernel]
  have he : (∑ j ∈ range Z, ∑ l ∈ range Z,
      if (j : ZMod P)-l = -i then (1 : ℂ) else 0) = 0 := by
    refine sum_eq_zero fun j hj => sum_eq_zero fun l hl => ite_eq_right fun hi' => ?_
    apply h
    refine ⟨(l : ℤ) - j, ?_, ?_⟩
    · rw [abs_le]
      have hj' := mem_range.mp hj
      have hl' := mem_range.mp hl
      omega
    · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← neg_sub, hi', neg_neg]
  rw [he, zero_div]

end Freq

end EG02
