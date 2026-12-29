import Conjectures.TriangleLogSaving.Ek04.Params
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds

open Filter Real

namespace EK04.Calibrate

theorem polynomial (c k : ℕ) (hc : 0 < c) :
    ∀ᶠ U : ℕ in atTop, c*U^k ≤ 2^U := by
  have hc' : 0 < (c:ℝ) := Nat.cast_pos.mpr hc
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)
  filter_upwards [hlim.eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/c by positivity))] with U hU
  change (U:ℝ)^k/2^U < 1/c at hU
  have he := (div_lt_div_iff₀ (by positivity : (0:ℝ) < 2^U) hc').mp hU
  rw [one_mul,mul_comm] at he
  exact_mod_cast he.le

theorem pow_limits {U k : ℕ} (hu : 20 ≤ U) (hk : 2 ≤ k) :
    (2^U)^20 ≤ 2^(U^k) ∧ (2^U)^8 ∣ (2^(U^k))^2000 := by
  have hl : U*20 ≤ U^k := by
    have h1 : U*20 ≤ U^2 := by rw [sq]; exact Nat.mul_le_mul_left U hu
    exact h1.trans (Nat.pow_le_pow_right (by omega) hk)
  have h2 : U*8 ≤ U^k := by omega
  rw [← pow_mul,← pow_mul,← pow_mul]
  exact ⟨Nat.pow_le_pow_right (by decide) hl,
    pow_dvd_pow _ (h2.trans (Nat.le_mul_of_pos_right _ (by decide)))⟩

theorem log_limits {Y U k : ℕ} (hy : Y = 2^(U^k)) :
    (U:ℝ)^k/2 ≤ log Y ∧ log Y ≤ (U:ℝ)^k := by
  have hl : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have hu : log 2 ≤ 1 := by linarith only [log_two_lt_d9]
  rw [hy,Nat.cast_pow, log_pow, Nat.cast_pow, Nat.cast_ofNat]
  have h : 0 ≤ (U:ℝ)^k := by positivity
  constructor
  · exact (show (U:ℝ)^k/2 = (U:ℝ)^k*(1/2) by ring).trans_le
      (mul_le_mul_of_nonneg_left hl h)
  · exact mul_le_of_le_one_right h hu

theorem log_needed {U m k : ℕ} (hu : 10000 ≤ U) (hm : 1 ≤ m) (hk : m < k) :
    2002 + 75*((U^m:ℕ):ℝ) ≤ (U:ℝ)^k/2 := by
  have h0 : 0 < U := by omega
  have h1 := Nat.le_self_pow (show m ≠ 0 by omega) U
  have h2 := Nat.mul_le_mul_left (U^m) hu
  have h3 : U^m*U ≤ U^k := by rw [← pow_succ]; exact Nat.pow_le_pow_right h0 hk
  have hh : (2002 + 75*U^m)*2 ≤ U^k := by omega
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast hh

theorem tiny_bound {U R k : ℕ} (hu : 0 < U) (hr : 0 < R) (h : 37*U^k ≤ R) :
    37/(R:ℝ)^2 ≤ 1/(U:ℝ)^k := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h.trans (Nat.le_self_pow (by decide : 2 ≠ 0) R)

theorem scale_prime (Y : ℕ) (hy : 0 < Y) :
    ∃ P : ℕ, P.Prime ∧ 100*Y < P ∧ P ≤ 200*Y := by
  obtain ⟨P,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul
    (100*Y) (Nat.mul_pos (by decide) hy).ne'
  rw [← mul_assoc] at hu
  exact ⟨P,hp,hl,hu⟩

end EK04.Calibrate
