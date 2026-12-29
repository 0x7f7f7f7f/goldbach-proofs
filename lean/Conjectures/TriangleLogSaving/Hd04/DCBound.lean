import Conjectures.TriangleLogSaving.Hd04.DCLoss

open Finset Filter Real

namespace HD04.DC

theorem inv_eventually (c : ℝ) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, (Y:ℝ)⁻¹ ≤ c := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/c)),
    eventually_ge_atTop (2:ℕ)] with Y h hy
  change 1/c ≤ (Y:ℝ) at h
  rw [← one_div,div_le_iff₀ (by positivity)]
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp h

private theorem log_ratio {Y : ℕ} (hy : 2 ≤ Y) :
    (log Y)^2 * ((Y:ℝ)^52)⁻¹ ≤ (Y:ℝ)⁻¹ := by
  have hh : 1 ≤ (Y:ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hy' : 0 < (Y:ℝ) := by positivity
  have hl : log Y ≤ (Y:ℝ) := by linarith [log_le_sub_one_of_pos hy']
  have h2 := pow_le_pow_left₀ (log_nonneg hh) hl 2
  rw [← div_eq_mul_inv, ← one_div (Y:ℝ),div_le_div_iff₀ (by positivity) hy',one_mul]
  calc
    _ ≤ (Y:ℝ)^2*Y := mul_le_mul_of_nonneg_right h2 hy'.le
    _ = (Y:ℝ)^3 := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hh (by decide)

private theorem error_control {A h k l w : ℝ} (ha : 0 < A)
    (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hu : h ≤ A/4096) (ku : k ≤ A/4096) (lu : l ≤ A/4096) (wu : w^2 ≤ 64) :
    4*l + 4*w^2*h + 8*w^2*k ≤ A/2 := by
  linarith [mul_le_mul_of_nonneg_right wu hh,mul_le_mul_of_nonneg_right wu hk]

theorem total_bound {A : ℝ} {Y d H R : ℕ} {D : Finset ℕ}
    (ha : 0 < A) (hH : 1 ≤ H) (hy : 2 ≤ Y)
    (hu : (H:ℝ)⁻¹ ≤ A/4096) (ku : mass (band_primes R) ≤ A/4096)
    (yu : (Y:ℝ)⁻¹ ≤ A/4096)
    (hd : 2*Y^125 ≤ d) (hD : Thin Y d D) (hm : mass D * log Y ≤ 8) :
    ((bad (2*Y^2000) H R D).card:ℝ)*(log Y)^2 ≤ (A/2)*(Y:ℝ)^4000 := by
  have hw : (mass D * log Y)^2 ≤ 64 := by
    have hlog : 0 ≤ log Y := log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
    have h := pow_le_pow_left₀ (mul_nonneg (mass_nn D) hlog) hm 2
    norm_num at h
    exact h
  have ht := error_control ha (by positivity) (mass_nn _) hu ku ((log_ratio hy).trans yu) hw
  refine (mul_le_mul_of_nonneg_right (bad_card hy hd hD hH (2*Y^2000) R)
    (sq_nonneg (log Y))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (Y:ℝ)^4000))
  apply le_of_eq
  push_cast
  ring

end HD04.DC
