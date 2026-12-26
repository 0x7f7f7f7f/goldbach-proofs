import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1_01_RationalPrimes

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
/- Use the two ideal estimates at the field ℚ. The higher powers are
   removed before passing to the logarithmic variable. -/
noncomputable section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2C1

open NumberField Real
open ErAnalyticCut.PNT

private theorem large_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → 3 ≤ exp x →
      |W x - exp x| ≤ C * exp (x / 2) * (1 + x)^2 := by
  obtain ⟨c, hc, psi⟩ := Conjectures.Bsd.ClosureErArithmeticRoot.G2C1Erh.ea14IdealPsi
  obtain ⟨h, hh, high⟩ := Conjectures.Bsd.ClosureErArithmeticRoot.G2C1Erh.ea14HigherNorms
  let D := log |(discr ℚ : ℝ)|
  let B := c + h + 1
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 ≤ D := G2C1EAOne.disc_nonneg ℚ
  refine ⟨B * D + B, by positivity, ?_⟩
  intro x hx hX
  have hl : 1 ≤ log (2 * exp x) :=
    (le_log_iff_exp_le (by positivity)).mpr (by linarith [exp_one_lt_d9])
  have hu : log (2 * exp x) ≤ 1 + x := by
    rw [log_mul (by norm_num) (exp_pos x).ne', log_exp]
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl₂ := pow_le_pow_left₀ (by linarith : 0 ≤ log (2 * exp x)) hu 2
  have hl₁ : log (2 * exp x) ≤ (1 + x)^2 := hu.trans (by nlinarith)
  have hmain := G2C1EAOne.absorb (sqrt_nonneg (exp x)) hl
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ ℚ)) hD hc hh
    (psi ℚ (exp x) hX) (high ℚ (exp x) hX)
  rw [rational_log_sum]
  rw [Module.finrank_self, Nat.cast_one, mul_one, ← exp_half] at hmain
  refine hmain.trans ?_
  calc
    _ ≤ exp (x / 2) * ((1 + x)^2 * (B * D) + B * (1 + x)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hl₁ (mul_nonneg hB.le hD))
        (mul_le_mul_of_nonneg_left hl₂ hB.le)) (exp_pos _).le
    _ = _ := by ring

/-- The effective prime estimate with the frozen normalization, including x = 0. -/
theorem unconditional_pntEffective : ErAnalyticCut.PNT.Effective := by
  obtain ⟨C, hC, large⟩ := large_bound
  let K := max C (W 2 + 3)
  have hk : C ≤ K := le_max_left _ _
  refine ⟨K, hC.trans_le hk, ?_⟩
  intro x hx
  rcases le_or_gt 3 (exp x) with hX | hX
  · exact (large x hx hX).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (exp_pos _).le) (sq_nonneg _))
  · have hx₂ : x ≤ 2 := by linarith [add_one_le_exp x]
    have hsmall : |W x - exp x| ≤ W 2 + 3 := by
      rw [abs_le]
      constructor <;> linarith [W_mono hx₂, W_nonneg x, exp_pos x]
    have hunit : 1 ≤ exp (x / 2) * (1 + x)^2 :=
      one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity))
        (one_le_pow₀ (by linarith))
    rw [mul_assoc]
    exact (hsmall.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (hC.trans_le hk).le hunit)

end Conjectures.Bsd.ClosureErArithmeticRoot.G2C1
