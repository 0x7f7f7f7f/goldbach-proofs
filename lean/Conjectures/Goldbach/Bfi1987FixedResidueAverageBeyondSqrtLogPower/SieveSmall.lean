import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SieveScales
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High Sampling.Cubes
open scoped BigOperators Classical

lemma fee_absorb {f N U Z T R B : ℝ} (hf : f ≤ Z) (hz : 0 ≤ Z) (hn : 0 ≤ N)
    (hu : 0 ≤ U) (hN : N ≤ 64 * U) (ht : 0 < T) (hr : 0 < R) (hb : 0 < B)
    (h : Z * 64 * (R * T^2) ≤ B) :
    f * (N * (1/B)) ≤ (1/R)*U/T^2 := by
  rw [← mul_assoc,← mul_div_assoc,mul_one,div_mul_eq_mul_div,one_mul,div_div]
  have h₁ := mul_le_mul hf hN hn hz
  rw [div_le_div_iff₀ hb (by positivity)]
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
  simpa only [mul_comm,mul_left_comm,mul_assoc] using
    mul_le_mul_of_nonneg_right h hu

namespace RangeData
variable {F : Family} {z L U N : ℕ} {C M : ℝ}
variable (r : RangeData F z L U N C)
include r

lemma fee_le : Sampling.Arc.fee N * (N * (1/(z:ℝ)^300000000)) ≤
    (1/(z:ℝ)^1000)*U/((z^100000000:ℕ):ℝ)^2 := by
  have hz0 : (0:ℝ) < z := Nat.cast_pos.mpr r.zp
  rw [Nat.cast_pow]
  apply fee_absorb r.fee hz0.le (by positivity) (by positivity)
    (by exact_mod_cast r.right) (by positivity) (by positivity) (by positivity)
  have h1 := (Under.base hz0.le le_rfl).mul (Under.base (by norm_num) r.z64)
  have h2 := (Under.self hz0.le 1000).mul ((Under.self hz0.le 100000000).pow 2)
  exact ((h1.mul h2).mono r.z1 (by decide : _ ≤ 300000000)).hi

lemma small [NeZero N] [Fact N.Prime] (hm : 1 ≤ M)
    (hf : ∀ n ∈ Icc L U, ‖F.rem (cutoff z) n‖ ≤ M) :
    gowersNorm 3 (liftSlice N L U M (F.rem (cutoff z))) ≤ 1/(z:ℝ)^100 := by
  have hz := r.z64
  have hz0 : (0:ℝ) < z := Nat.cast_pos.mpr r.zp
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hR : 2 ≤ (z:ℝ)^1000 :=
    (show (2:ℝ) ≤ z by linarith).trans (le_self_pow₀ r.z1 (by decide))
  have hRE : (8*(8*((z:ℝ)^1000)^2)^2)^100 ≤ (z:ℝ)^500000 := by
    have h8 := Under.base (by norm_num : (0:ℝ) ≤ 8) (show (8:ℝ) ≤ z by linarith)
    have h0 := h8.mul ((Under.self hz0.le 1000).pow 2)
    exact (((h8.mul (h0.pow 2)).pow 100).mono r.z1 (by decide : _ ≤ 500000)).hi
  have hT : ((z:ℝ)^500000)^200 ≤ ((z^100000000:ℕ):ℝ) := by
    rw [Nat.cast_pow,← pow_mul]
  have ht : (z^100000000)^2 < N := by
    rw [← pow_mul]
    exact lt_of_le_of_lt ((pow_le_pow_right₀ r.zp (by decide : 100000000*2 ≤ 1000000000000)).trans
      (r.first.trans r.valid)) r.un
  have hk : (z:ℝ) ≤ (z:ℝ)^500000 := le_self_pow₀ r.z1 (by decide)
  have hN : (N:ℝ) ≤ (z:ℝ)^500000 * U := by
    refine (show (N:ℝ) ≤ 64*U by exact_mod_cast r.right).trans ?_
    exact mul_le_mul_of_nonneg_right (r.z64.trans hk) (Nat.cast_nonneg _)
  have hδ : 1/(z:ℝ)^300000000 ≤ 1/((z:ℝ)^500000)^165 := by
    rw [← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ r.z1 (by decide))
  have h := liftSlice_small hR hRE hT ht r.left hN r.divisor hk (zero_lt_one.trans_le hm) hf
    (r.test _ (by decide) (by decide : 100000000 ≤ 8000000000)) (r.fourier hm) hδ r.fee_le
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
  rw [div_pow,one_pow,← pow_mul]
  exact h.trans (range_absorb r.cost.lo (by positivity) (by positivity) hm (Nat.cast_nonneg _) hn
    (Nat.cast_le.mpr r.un.le) ((r.cost.mul (Under.self hz0.le (100*8))).mono r.z1
      (by decide : _ ≤ 1000)).hi)

end RangeData
end Conjectures.Goldbach.Maynard11over21.Single
