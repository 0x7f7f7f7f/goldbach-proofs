import Conjectures.GaussianBeal.FourFiveLarge.Global

/-
Write the equation as (-b)^5 + c^r = a^4, then distinguish the
larger of the two terms on the left. The fourth power already has even
imaginary part. The triangle inequality bounds the archimedean sum by
5/2 times the fourth root of the larger squared norm.
-/

noncomputable section

namespace G45Large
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
    (H : rA * log A - (17/44)*log 2 - (9/110)*log 3 ≤
      log 2 / 2 + log (Real.sqrt (Real.sqrt C) + Real.sqrt (Real.sqrt B)) / 6 +
        log 3 / 4 - 0.3028927) : A < 2 ^ 103 := by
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
  apply (Real.log_lt_log_iff ha (by positivity : (0:ℝ) < 2^103)).mp
  rw [Real.log_pow, Nat.cast_ofNat]
  unfold rA at H
  linarith only [H,l,h5,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma regularQuartic (c : GaussianInt) : FiveN.Regular c 4 := by
  by_cases h : 2 ∣ gN c
  · exact Or.inr h
  have hn : ¬2 ∣ gN (c^4) := by
    rw [gN_pow]
    exact fun hd => h (Nat.prime_two.dvd_of_dvd_pow hd)
  have hi : (2:ℤ) ∣ (c^4).im := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul]
    exact ⟨(c^2).re * (c^2).im, by simp [sq]; ring⟩
  exact Or.inl ⟨h, fun hr => hn (two_dvd_gN_iff.mpr (dvd_sub hr hi)), hi⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma heavy {a b c : GaussianInt} {l m : ℕ} (hl : l = 5 ∨ 7 ≤ l) (hm : 5 ≤ m)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a ^ l + b ^ m = c ^ 4) (le : gN b ^ m ≤ gN a ^ l) :
    gN a ^ l < 2^103 := by
  have a0 : a ≠ 0 := gN_pos_iff.mp (by omega)
  have b0 : b ≠ 0 := gN_pos_iff.mp (by omega)
  have c0 : c ≠ 0 := gN_pos_iff.mp (by omega)
  have H := ineq_X hl hm le_rfl a0 b0 c0 ab ac bc (regularQuartic c) he
  have tri := norm_add_le (embG Complex.I Complex.I_sq (a^l)) (embG Complex.I Complex.I_sq (b^m))
  rw [← map_add, he, embG_complex_norm, embG_complex_norm, embG_complex_norm] at tri
  have ha' : (0:ℝ) < gN (a^l) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero l a0)
  have hb' : (0:ℝ) < gN (b^m) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero m b0)
  have hc' : (0:ℝ) < gN (c^4) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero 4 c0)
  rw [← gN_pow, ← gN_pow] at le
  have hh := cap ha' hb' hc' (Nat.cast_le.mpr le) tri H
  rw [gN_pow] at hh
  exact_mod_cast hh

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem bound {r : ℕ} {a b c : GaussianInt} (hr : 7 ≤ r) (_pr : r.Prime)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (he : a ^ 4 + b ^ 5 = c ^ r) :
    b.norm.natAbs ^ 5 < 2^103 ∧ c.norm.natAbs ^ r < 2^103 := by
  have h : (-b)^5 + c^r = a^4 := by rw [← he]; ring
  have neg : gN (-b) = gN b := by simp [gN]
  have hb' : 2 ≤ gN (-b) := by rw [neg]; exact hb
  change gN b ^ 5 < 2^103 ∧ gN c ^ r < 2^103
  rw [← neg]
  rcases le_total (gN c ^ r) (gN (-b) ^ 5) with le|le
  · have q := heavy (.inl rfl) (by omega : 5 ≤ r) hb' hc ha bc.neg_left ab.symm.neg_left ac.symm h le
    exact ⟨q,le.trans_lt q⟩
  · have q := heavy (.inr hr) (by decide : 5 ≤ 5) hc hb' ha bc.symm.neg_right ac.symm
      ab.symm.neg_left ((add_comm _ _).trans h) le
    exact ⟨le.trans_lt q,q⟩

end G45Large
end
