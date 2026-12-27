import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SievePowers
-- SPDX-License-Identifier: Apache-2.0

/- Two tests at different precisions. The larger cutoff serves only
to obtain a uniform Fourier estimate on the cyclic group. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High Sampling.Cubes
open scoped BigOperators Classical

def cutoff (z : ℕ) := z^16000000000
def start (z : ℕ) := z^1000000000000

structure RangeData (F : Family) (z L U N : ℕ) (C : ℝ) : Prop where
  large : 64 ≤ z
  first : start z ≤ L
  valid : L ≤ U
  left : 8*U ≤ N
  right : N ≤ 64*U
  grh : LambdaAP C
  co : C ≤ z
  fee : Sampling.Arc.fee N ≤ z
  toll_le : toll U ≤ z
  log_le : Real.log U ≤ z
  mix : F.normMass ≤ (z:ℝ)^2
  weigh : ∀ b ∈ F.s, ‖F.β b‖ ≤ z
  mass : F.mass * F.high ≤ (z:ℝ)^2 * N
  high : start z ≤ F.high
  low : start z ≤ F.low
  log_mix : Real.log (2*(cutoff z:ℝ)*F.high+2) ≤ z
  divisor : ∀ n : ℕ, 0 < n → n ≤ N → n.divisors.card ≤ z
  split : F.splitAt (z^8000000000)
  rough : F.rough (cutoff z)
  short : ∀ d, ‖sieveC (cutoff z) d‖ ≤ (z:ℝ)^3

lemma range_absorb {R M C U N B : ℝ} (_hc : 0 ≤ C) (hr : 0 < R) (hb : 0 < B)
    (hm : 1 ≤ M) (hu : 0 ≤ U) (hn : 0 < N) (hl : U ≤ N) (h : C * B ≤ R) :
    C * (1/R*U) / M / N ≤ 1/B := by
  have hm' := zero_lt_one.trans_le hm
  rw [div_le_iff₀ hn,div_le_iff₀ hm',div_mul_eq_mul_div,one_mul,← mul_div_assoc,
    div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,div_le_div_iff₀ hr hb,mul_right_comm]
  exact (mul_le_mul h hl hu hr.le).trans (by
    rw [mul_comm R,mul_assoc]; exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hr.le hm) hn.le)

namespace RangeData
variable {F : Family} {z L U N : ℕ} {C M : ℝ}
variable (r : RangeData F z L U N C)
include r

lemma z64 : (64:ℝ) ≤ z := by exact_mod_cast r.large
lemma z1 : 1 ≤ (z:ℝ) := by linarith only [r.z64]
lemma zp : 0 < z := lt_of_lt_of_le (by decide) r.large
lemma up : 1 < U :=
  (one_lt_pow₀ (show 1 < z from lt_of_lt_of_le (by decide) r.large)
    (by decide : (1000000000000:ℕ) ≠ 0)).trans_le (r.first.trans r.valid)
lemma un : U < N := by have := r.up; have := r.left; omega

lemma cost : Under z 9 (F.cost U z ((z:ℝ)^3)) :=
  goodCost r.z64 (Real.log_nonneg (by exact_mod_cast r.up.le)) r.log_le r.toll_le r.mix

lemma test (t : ℕ) (ht : 0 < t) (ht' : t ≤ 8000000000) :
    Tested L U (z^t) (F.cost U z ((z:ℝ)^3)) (F.rem (cutoff z)) := by
  have hz : 1 < z := lt_of_lt_of_le (by decide) r.large
  have h1 := pow_le_pow_right₀ hz.le ht'
  have h2 := pow_lt_pow_right₀ hz (by omega : t < 1000000000000)
  have h3 : z^t * cutoff z ≤ start z := by
    rw [cutoff,start,← pow_add]
    exact pow_le_pow_right₀ hz.le (by omega)
  have h4 : F.splitAt (z^t) := r.split.imp_right fun h b hb => h1.trans (h b hb)
  have h0 := r.zp
  exact F.rem_tested (by positivity) (h2.trans_le r.first) r.up (h3.trans r.first)
    (h2.le.trans r.low) h4 (by positivity) r.weigh (by positivity) r.short

lemma major_le :
    F.majorCost C ((z:ℝ)^3) ((z:ℝ)^400000000) (cutoff z) (z^8000000000) ≤
      (1/(z:ℝ)^300000000) * N := by
  refine goodMajor r.z64 r.grh.pos r.co ?_ ?_ ?_ r.log_mix r.mass
  · rw [cutoff,Nat.cast_pow]
  · rw [Nat.cast_pow]
  · simpa only [start,Nat.cast_pow] using Nat.cast_le (α:=ℝ) |>.mpr r.high

lemma rawFourier [NeZero N] (k : ZMod N) :
    ‖∑ n ∈ Icc L U, F.rem (cutoff z) n * character k n‖ ≤ (1/(z:ℝ)^300000000) * N := by
  have hz := r.z64
  have hz0 : 0 < (z:ℝ) := by linarith
  have hR : 2 ≤ (z:ℝ)^400000000 := (show (2:ℝ) ≤ z by linarith).trans
    (le_self_pow₀ r.z1 (by decide))
  have hD : (z^8000000000)^2 ≤ cutoff z := by rw [cutoff,← pow_mul]
  have hT : 16*(8*((z:ℝ)^400000000)^2)^9 ≤ ((z^8000000000:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    have h₁ := Under.base (by norm_num : (0:ℝ) ≤ 16) (show (16:ℝ) ≤ z by linarith)
    have h₂ := Under.base (by norm_num : (0:ℝ) ≤ 8) (show (8:ℝ) ≤ z by linarith)
    exact ((h₁.mul ((h₂.mul ((Under.self hz0.le 400000000).pow 2)).pow 9)).mono r.z1
      (by decide : _ ≤ 8000000000)).hi
  refine (F.fourier k r.grh hD r.rough r.short hR (zero_lt_one.trans r.up) hT
    (r.test _ (by decide) le_rfl)).trans (max_le ?_ r.major_le)
  have hp : F.cost U z ((z:ℝ)^3) * (z:ℝ)^300000000 ≤ (z:ℝ)^400000000 :=
    ((r.cost.mul (Under.self hz0.le 300000000)).mono r.z1 (by decide : _ ≤ 400000000)).hi
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [← div_le_iff₀ hn, ← div_one (F.cost U z ((z:ℝ)^3) * _)]
  exact range_absorb r.cost.lo (by positivity) (by positivity) le_rfl (by positivity) hn
    (Nat.cast_le.mpr r.un.le) hp

lemma fourier [NeZero N] (hm : 1 ≤ M) (k : ZMod N) :
    ‖coeff (liftSlice N L U M (F.rem (cutoff z))) k‖ ≤ 1/(z:ℝ)^300000000 := by
  rw [liftSlice_coeff r.un (zero_lt_one.trans_le hm),div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos N) : (0:ℝ) < N)]
  exact (div_le_self (norm_nonneg _) hm).trans (r.rawFourier k)

end RangeData
end Conjectures.Goldbach.Maynard11over21.Single
