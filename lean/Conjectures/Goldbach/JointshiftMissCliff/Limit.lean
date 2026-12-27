import Mathlib
open Filter

theorem shiftLog304 (C : ℝ) (hc : 0 < C) : ∀ᶠ n : ℕ in atTop,
    C * ((3*(n:ℝ))^(7/20:ℝ)) * Real.log n ^ 2 ≤ (⌊(n:ℝ)^(2/5:ℝ)⌋₊ : ℝ) := by
  have ht := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/20 by norm_num)).bound
    (show 0 < 1 / (2 * C * (3:ℝ)^(7/20:ℝ)) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht, eventually_ge_atTop 1] with n hlo hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : Real.log n ^ 2 ≤ (1 / (2*C*(3:ℝ)^(7/20:ℝ))) * (n:ℝ)^(1/20:ℝ) := by
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (Real.log n)),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le (1/20:ℝ))] using hlo
  have hp : 1 ≤ ⌊(n:ℝ)^(2/5:ℝ)⌋₊ := Nat.floor_pos.mpr (Real.one_le_rpow hn' (by norm_num))
  have hp' : (1:ℝ) ≤ ⌊(n:ℝ)^(2/5:ℝ)⌋₊ := by exact_mod_cast hp
  calc
    _ ≤ C * ((3*(n:ℝ))^(7/20:ℝ)) * ((1 / (2*C*(3:ℝ)^(7/20:ℝ))) * (n:ℝ)^(1/20:ℝ)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = ((n:ℝ)^(7/20:ℝ) * (n:ℝ)^(1/20:ℝ)) / 2 := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hn0.le]
      field_simp
    _ = (n:ℝ)^(2/5:ℝ) / 2 := by
      rw [← Real.rpow_add hn0, show (7/20:ℝ) + 1/20 = 2/5 by norm_num]
    _ ≤ _ := by linarith only [hp',Nat.lt_floor_add_one ((n:ℝ)^(2/5:ℝ))]
