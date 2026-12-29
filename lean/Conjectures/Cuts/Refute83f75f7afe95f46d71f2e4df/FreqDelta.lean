import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqCore
import Mathlib.Algebra.Field.ZMod

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

namespace Freq

theorem coeff_delta (f : ZMod P → ℝ) (a i d : ZMod P) :
    coeff (delta f (a*d)) i =
      ∑ j, (coeff f (i+j) * conj (coeff f j)) *
        ZMod.stdAddChar ((-(a*j))*d) := by
  have hf (x : ZMod P) : (f (x+a*d) : ℂ) =
      ∑ j, conj (coeff f j) * ZMod.stdAddChar (-(j*(x+a*d))) := by
    simpa only [Complex.conj_ofReal, map_sum, map_mul, char_conj] using
      congrArg (fun t : ℂ => conj t) (inversion f (x+a*d))
  have he (x j : ZMod P) :
      (f x : ℂ) * (conj (coeff f j) * ZMod.stdAddChar (-(j*(x+a*d)))) *
        ZMod.stdAddChar (-(x*i)) =
      (f x : ℂ) * ZMod.stdAddChar (-(x*(i+j))) * conj (coeff f j) *
        ZMod.stdAddChar ((-(a*j))*d) := by
    calc
      _ = (f x : ℂ) * conj (coeff f j) *
          (ZMod.stdAddChar (-(j*(x+a*d))) * ZMod.stdAddChar (-(x*i))) := by ring
      _ = _ := by
        rw [← AddChar.map_add_eq_mul, show -(j*(x+a*d)) + -(x*i) =
          -(x*(i+j)) + (-(a*j))*d by ring, AddChar.map_add_eq_mul]
        ring
  conv_lhs =>
    unfold coeff delta
    simp only [Complex.ofReal_mul, hf, Finset.mul_sum, Finset.sum_mul, he]
  rw [expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← expect_mul, ← expect_mul]
  rfl

theorem coeff_delta_mean_sq (f : ZMod P → ℝ) (a i : ZMod P) (ha : a ≠ 0) :
    (𝔼 d, ‖coeff (delta f (a*d)) i‖ ^ 2) =
      ∑ j, ‖coeff f (i+j)‖ ^ 2 * ‖coeff f j‖ ^ 2 := by
  have hv : Function.Injective (fun j : ZMod P => -(a*j)) := by
    intro j j' hj
    exact mul_left_cancel₀ ha (neg_injective hj)
  simp_rw [coeff_delta]
  rw [energy_synthesis (fun j => coeff f (i+j) * conj (coeff f j)) _ hv]
  simp only [norm_mul, RCLike.norm_conj, mul_pow]

theorem coeff_delta_small (f : ZMod P → ℝ) (hf : ∀ x, |f x| ≤ 1) (η : ℝ)
    (hη : ∀ i, ‖coeff f i‖ ≤ η) (a i : ZMod P) (ha : a ≠ 0) :
    (𝔼 d, ‖coeff (delta f (a*d)) i‖ ^ 2) ≤ η ^ 2 := by
  rw [coeff_delta_mean_sq f a i ha]
  calc
    _ ≤ ∑ j, η ^ 2 * ‖coeff f j‖ ^ 2 := by
      refine sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hη _) _) (sq_nonneg _)
    _ ≤ η ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (energy_le_one f hf)

end Freq

end EG02
