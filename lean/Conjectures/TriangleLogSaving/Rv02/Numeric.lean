import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TriangleRv02

open Finset

set_option maxRecDepth 8192 in
/-- Squaring gives a spare eighth power, enough to pay for all logarithmic
losses before summing the reciprocal over integers. -/
private lemma spare_eighth {H p : ℝ} (hH : 1 ≤ H) (hp : 1 ≤ p)
    (ht : H^384 < p) :
    H^34 * (p ^ (-(9/16):ℝ))^2 ≤ p⁻¹ := by
  have h0 : 0 ≤ H := zero_le_one.trans hH
  have p0 : 0 < p := zero_lt_one.trans_le hp
  have h : H^34 ≤ p ^ (1/8:ℝ) := calc
    _ ≤ H^48 := pow_le_pow_right₀ hH (by decide)
    _ = (H^384) ^ (1/8:ℝ) := by
      rw [← Real.rpow_natCast_mul h0, show (384:ℕ) * (1/8:ℝ) = ((48:ℕ):ℝ) by norm_num,
        Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg h0 _) ht.le (by norm_num)
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  rw [← Real.rpow_mul_natCast p0.le, ← Real.rpow_add p0,
    show (1/8:ℝ) + (-(9/16):ℝ)*((2:ℕ):ℝ) = -1 by norm_num, Real.rpow_neg_one]

set_option maxRecDepth 8192 in
private lemma single_tail {C H p k : ℝ} (hc : 0 ≤ C) (hH : 1 ≤ H) (hp : 1 ≤ p)
    (hu : p ≤ k) (ht : H^384 < p) :
    (C * H^17 * (1 + k * p ^ (-(9/16):ℝ)))^2 ≤ (4*C^2*k^2)*p⁻¹ := by
  have h0 : 0 ≤ H := zero_le_one.trans hH
  have p0 : 0 < p := zero_lt_one.trans_le hp
  have k0 : 0 ≤ k := p0.le.trans hu
  have h1 : 1 ≤ k * p ^ (-(9/16):ℝ) := calc
    1 = p * p ^ (-1:ℝ) := by rw [Real.rpow_neg_one, mul_inv_cancel₀ p0.ne']
    _ ≤ _ := mul_le_mul hu (Real.rpow_le_rpow_of_exponent_le hp (by norm_num))
      (Real.rpow_nonneg p0.le _) k0
  calc
    _ ≤ (C * H^17 * (2 * (k * p ^ (-(9/16):ℝ))))^2 := by
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
      linarith only [h1]
    _ = (4*C^2*k^2) * (H^34 * (p ^ (-(9/16):ℝ))^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (spare_eighth (H := H) (p := p) hH hp ht) (by positivity)

private lemma index_lt {q K : ℕ} (h : (q+1)^2 ≤ K) : q < K := by
  have hq : q+1 ≤ (q+1)^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact hq.trans h

set_option maxRecDepth 8192 in
theorem tail (C ε : ℝ) (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (K : ℕ) (E h : ℝ), N ≤ K → 4*K ≤ E → Real.log K ≤ h →
      ∀ s : Finset ℕ, (∀ q ∈ s, (q+1)^2 ≤ K ∧ Real.log K ^ 384 < ((q+1:ℕ):ℝ)) →
      (∑ q ∈ s, (C * Real.log K ^ 17 * (1 + K * ((q+1:ℕ):ℝ) ^ (-(9/16):ℝ)))^2)
        ≤ ε * (E*h/Real.pi)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_ge (Real.exp (max 1 (8*C^2/ε)))
  refine ⟨N, ?_⟩
  intro K E h hK hE hh s hs
  have ht := hN.trans (Nat.cast_le.mpr hK)
  have hlog := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le ht)).mpr ht
  obtain ⟨hH,hC⟩ := max_le_iff.mp hlog
  have h0 : 0 ≤ Real.log K := zero_le_one.trans hH
  have hscale : (K:ℝ) * Real.log K ≤ E*h/Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    calc
      _ ≤ K * Real.log K * 4 := mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by positivity)
      _ = (4*K)*Real.log K := by ring
      _ ≤ _ := mul_le_mul hE hh h0 (le_trans (by positivity) hE)
  have hsub : s ⊆ range K := fun q hq => mem_range.mpr (index_lt (hs q hq).1)
  have hsum : (∑ q ∈ s, (((q+1:ℕ):ℝ))⁻¹) ≤ 2*Real.log K := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    apply le_trans _ (show 1 + Real.log K ≤ 2*Real.log K by linarith only [hH])
    simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log K
  calc
    _ ≤ ∑ q ∈ s, (4*C^2*(K:ℝ)^2) * (((q+1:ℕ):ℝ))⁻¹ := by
      refine sum_le_sum fun q hq => single_tail (H := Real.log K)
        (p := ((q+1:ℕ):ℝ)) (k := (K:ℝ)) hc hH ?_ ?_ (hs q hq).2
      · exact_mod_cast (show 1 ≤ q+1 from Nat.succ_pos q)
      · exact Nat.cast_le.mpr (index_lt (hs q hq).1)
    _ ≤ (4*C^2*K^2) * (2*Real.log K) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (8*C^2) * ((K:ℝ)^2 * Real.log K) := by ring
    _ ≤ (Real.log K * ε) * ((K:ℝ)^2 * Real.log K) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hC) (by positivity)
    _ = ε * ((K:ℝ)*Real.log K)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale 2) he.le

end TriangleRv02
