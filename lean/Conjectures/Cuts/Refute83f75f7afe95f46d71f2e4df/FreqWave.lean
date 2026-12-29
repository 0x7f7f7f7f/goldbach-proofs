import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqCore
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

namespace Freq

private theorem char_angle (t : ℤ) :
    ZMod.stdAddChar (t : ZMod P) =
    Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) / P : ℝ) : ℂ)) := by
  rw [ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

theorem chord_upper (t : ℤ) :
    ‖ZMod.stdAddChar (t : ZMod P) - 1‖ ≤ 8 * |(t : ℝ)| / P := by
  rw [char_angle]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg
    (show (0 : ℝ) ≤ 2*Real.pi by positivity),
    abs_of_nonneg (Nat.cast_nonneg P : (0 : ℝ) ≤ P)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)) (by positivity)

theorem chord_lower (t : ℤ) (ht : |t| * 2 ≤ (P : ℤ)) :
    4 * |(t : ℝ)| / P ≤ ‖ZMod.stdAddChar (t : ZMod P) - 1‖ := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have hp' := Real.pi_pos
  have ht' : |(t : ℝ)| * 2 ≤ (P : ℝ) := by exact_mod_cast ht
  have hs : |Real.pi * (t : ℝ) / P| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hp', div_le_div_iff₀ hp (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left ht' hp'.le]
  rw [char_angle, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * (t : ℝ) / P / 2 = Real.pi * (t : ℝ) / P by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hs)
    (show (0 : ℝ) ≤ 2 by norm_num))
  rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hp']
  exact le_of_eq (by field_simp; ring)

def wave (i : ZMod P) (b : ℕ) : ℂ :=
  ZMod.stdAddChar ((b : ZMod P)*i)

def prog (i : ZMod P) (b : ℕ) : ℂ :=
  wave i b * ∑ j ∈ range ((P-1)/b), wave i b ^ j

theorem wave_unit (i : ZMod P) (b : ℕ) : ‖wave i b‖ = 1 := by
  simp [wave, ZMod.stdAddChar_apply]

theorem prog_trivial (i : ZMod P) (b : ℕ) :
    ‖prog i b‖ ≤ (((P-1)/b : ℕ) : ℝ) := by
  rw [prog, norm_mul, wave_unit, one_mul]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, wave_unit]

theorem prog_geom (i : ZMod P) (b : ℕ) :
    ‖prog i b‖ * ‖wave i b - 1‖ = ‖wave i b ^ ((P-1)/b) - 1‖ := by
  rw [prog, norm_mul, wave_unit, one_mul, ← norm_mul, geom_sum_mul]

def close (i : ZMod P) (T b : ℕ) : Prop :=
  (((b : ZMod P) * i).valMinAbs).natAbs * T < P

theorem prog_far (i : ZMod P) (T b : ℕ) (hT : 0 < T) (hf : ¬ close i T b) :
    ‖prog i b‖ ≤ (T : ℝ) := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  let t := ((b : ZMod P) * i).valMinAbs
  have hl : 4 * |(t : ℝ)| / P ≤ ‖wave i b - 1‖ := by
    have hs : |t| * 2 ≤ (P : ℤ) := by
      rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_le]
      exact ⟨(ZMod.valMinAbs_mem_Ioc _).1.le, (ZMod.valMinAbs_mem_Ioc _).2⟩
    have hh := chord_lower (P := P) t hs
    simpa [t, wave] using hh
  have hfa : (P : ℝ) ≤ |(t : ℝ)| * T := by
    have hnat : P ≤ t.natAbs * T := Nat.le_of_not_gt hf
    simpa using (Nat.cast_le (α := ℝ)).mpr hnat
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hr : 4 ≤ (T : ℝ) * ‖wave i b - 1‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl ht.le)
    rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith
  have hpos : 0 < ‖wave i b - 1‖ := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hh]
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  rw [prog_geom]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, wave_unit, one_pow, norm_one]
  linarith

end Freq

end EG02
