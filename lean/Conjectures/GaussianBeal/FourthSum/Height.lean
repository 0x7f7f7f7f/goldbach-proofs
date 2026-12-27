import Conjectures.GaussianBeal.FourthSum.Global

-- Both fourth powers have even imaginary part, hence so does their sum.
-- Apply the cyclic comparison with the larger norm in the first slot.
noncomputable section

namespace FourthSumHeight
open GaussCross (cross_two cross_three cross_away two w2 j2 f2 r2)
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma cap {A B C : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hle : B ≤ A)
    (tri : Real.sqrt C ≤ Real.sqrt A + Real.sqrt B)
    (H : rA * log A - (0.45)*log 2 - (9/110)*log 3 ≤
      log 2 / 2 + log (Real.sqrt (Real.sqrt C) + Real.sqrt (Real.sqrt B)) / 6 +
        log 3 / 4 - 0.3028927) : A < 2 ^ 124 := by
  have hb1 := Real.sqrt_le_sqrt hle
  have hb2 := Real.sqrt_le_sqrt hb1
  have hc2 : Real.sqrt (Real.sqrt C) ≤ 3/2 * Real.sqrt (Real.sqrt A) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    linarith only [tri, hb1, Real.sqrt_nonneg A]
  have l := Real.log_le_log (by positivity)
    (show Real.sqrt (Real.sqrt C) + Real.sqrt (Real.sqrt B) ≤
      5/2 * Real.sqrt (Real.sqrt A) by linarith only [hb2, hc2])
  rw [log_mul (by positivity) (by positivity), log_sqrt (Real.sqrt_nonneg _), log_sqrt ha.le] at l
  have h5 : log (5/2) ≤ log 2 + 1/4 := by
    rw [show (5:ℝ)/2 = 2*(5/4) by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)]
  apply (Real.log_lt_log_iff ha (by positivity : (0:ℝ) < 2^124)).mp
  rw [Real.log_pow, Nat.cast_ofNat]
  unfold rA at H
  linarith only [H,l,h5,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma regularSum {a b c : GaussianInt} {r : ℕ} (h : a ^ 4 + b ^ 4 = c ^ r) :
    FiveN.Regular c r := by
  by_cases h2 : 2 ∣ gN c
  · exact Or.inr h2
  have hn : ¬2 ∣ gN (c ^ r) := by
    rw [gN_pow]
    exact fun hd => h2 (Nat.prime_two.dvd_of_dvd_pow hd)
  have q (x : GaussianInt) : (2:ℤ) ∣ (x ^ 4).im := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul]
    exact ⟨(x^2).re * (x^2).im, by simp [sq]; ring⟩
  have hi : (2:ℤ) ∣ (c ^ r).im := by
    rw [← h]
    exact dvd_add (q a) (q b)
  exact Or.inl ⟨h2, fun hr => hn (two_dvd_gN_iff.mpr (dvd_sub hr hi)), hi⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma heavy {a b c : GaussianInt} {r : ℕ} (hr : 5 ≤ r)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a ^ 4 + b ^ 4 = c ^ r) (hle : gN b ^ 4 ≤ gN a ^ 4) :
    gN a ^ 4 < 2^124 := by
  have a0 : a ≠ 0 := gN_pos_iff.mp (by omega)
  have b0 : b ≠ 0 := gN_pos_iff.mp (by omega)
  have c0 : c ≠ 0 := gN_pos_iff.mp (by omega)
  have H := ineq_X rfl le_rfl (by omega : 4 ≤ r) a0 b0 c0 ab ac bc (regularSum he) he
  have tri := norm_add_le (embG Complex.I Complex.I_sq (a^4)) (embG Complex.I Complex.I_sq (b^4))
  rw [← map_add, he, embG_complex_norm, embG_complex_norm, embG_complex_norm] at tri
  have ha' : (0:ℝ) < gN (a^4) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero 4 a0)
  have hb' : (0:ℝ) < gN (b^4) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero 4 b0)
  have hc' : (0:ℝ) < gN (c^r) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero r c0)
  rw [← gN_pow, ← gN_pow] at hle
  have hh := cap ha' hb' hc' (Nat.cast_le.mpr hle) tri H
  rw [gN_pow] at hh
  exact_mod_cast hh

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem bound {r : ℕ} {a b c : GaussianInt} (hr : 5 ≤ r)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a ^ 4 + b ^ 4 = c ^ r) :
    a.norm.natAbs ^ 4 < 2^124 ∧ b.norm.natAbs ^ 4 < 2^124 := by
  change gN a ^ 4 < 2^124 ∧ gN b ^ 4 < 2^124
  rcases le_total (gN b ^ 4) (gN a ^ 4) with le|le
  · have q := heavy hr ha hb hc ab ac bc he le
    exact ⟨q,le.trans_lt q⟩
  · have q := heavy hr hb ha hc ab.symm bc ac ((add_comm _ _).trans he) le
    exact ⟨le.trans_lt q,q⟩

end FourthSumHeight
end
