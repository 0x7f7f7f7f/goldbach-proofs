import Conjectures.Cuts.Refute9d23e16de781e80561548adf.GroupIntegralZero

namespace P61.Base
noncomputable section

variable (B : Base) {i : ℕ × ℤ} {j : ℕ}

theorem small_chord_lower {x : ℝ} (hx : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖1 - e x‖ := by
  have hp := Real.pi_pos
  have h : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hp]
    nlinarith
  have hs := Real.mul_abs_le_abs_sin h
  rw [abs_mul, abs_of_pos hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hs
  rw [norm_sub_rev, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  linarith

theorem firstFactor_lower (hs : |B.mu i| * B.α⁻¹ ^ (j+1) ≤ 1 / 4) :
    ‖B.firstAmplitude j i‖ * (2 * |B.mu i| * B.α⁻¹ ^ (j+1)) ≤ ‖B.firstFactor j i‖ := by
  rw [firstFactor, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hr : B.α⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) B.alpha_gt_two.le
  have hpos := B.r_pos
  have ha : |B.mu i * (1 - B.α⁻¹) * B.α⁻¹ ^ (j+1)| =
      (1 - B.α⁻¹) * (|B.mu i| * B.α⁻¹ ^ (j+1)) := by
    rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr B.r_lt_one),
      abs_of_pos (pow_pos hpos _)]
    ring
  have h₀ := mul_nonneg (abs_nonneg (B.mu i)) (pow_nonneg hpos.le (j+1))
  have ht : |B.mu i * (1 - B.α⁻¹) * B.α⁻¹ ^ (j+1)| ≤ 1 / 2 := by
    rw [ha]
    exact (mul_le_of_le_one_left h₀ (by linarith)).trans (hs.trans (by norm_num))
  apply le_trans _ (small_chord_lower ht)
  rw [ha, mul_assoc 2]
  nlinarith only [mul_le_mul_of_nonneg_right hr h₀]

theorem firstFactor_mass (hi : B.Valid i) (hs : |B.mu i| * B.α⁻¹ ^ (j+1) ≤ 1 / 4) :
    B.α⁻¹ ^ (j+1) ≤ B.mass i ^ 2 * ‖B.firstFactor j i‖ := by
  have hm : 1 ≤ B.mass i * |B.mu i| :=
    (inv_le_iff_one_le_mul₀' (zero_lt_one.trans_le (B.one_le_mass hi))).mp
      (B.inv_mass_le_abs_mu hi)
  have ha := one_le_mul_of_one_le_of_one_le (B.firstAmplitude_chord j hi) hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (B.firstFactor_lower hs) (sq_nonneg _))
  calc
    _ ≤ (2 * B.mass i * ‖B.firstAmplitude j i‖ * (B.mass i * |B.mu i|)) * B.α⁻¹ ^ (j+1) :=
      le_mul_of_one_le_left (pow_nonneg B.r_pos.le _) ha
    _ = _ := by ring

theorem firstFactor_pos (hi : B.Valid i) (hs : |B.mu i| * B.α⁻¹ ^ (j+1) ≤ 1 / 4) :
    0 < ‖B.firstFactor j i‖ := by
  have hp := (pow_pos B.r_pos _).trans_le (B.firstFactor_mass hi hs)
  exact pos_of_mul_pos_right hp (sq_nonneg _)

theorem firstFactor_inv (hi : B.Valid i) (hs : |B.mu i| * B.α⁻¹ ^ (j+1) ≤ 1 / 4) :
    ‖B.firstFactor j i‖⁻¹ ≤ B.mass i ^ 2 * B.α ^ (j+1) := by
  have hm := B.firstFactor_mass hi hs
  rw [inv_pow] at hm
  rw [inv_le_iff_one_le_mul₀ (B.firstFactor_pos hi hs), mul_right_comm]
  exact (inv_le_iff_one_le_mul₀ (pow_pos B.alpha_pos _)).mp hm

namespace Initial

variable {B} {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {H : ℕ → ℝ → ℝ}
  {δ κ : ℝ} {A : ℕ → ℝ}

theorem firstFactor_relative (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    (hi : B.Valid i) (hs : |B.mu i| * B.α⁻¹ ^ (j+1) ≤ 1 / 4) (d : ℕ) (y : ℝ) :
    ‖B.firstAmplitude j i * (B.alternating v p H).response 0 j d i y /
      B.firstFactor j i - 1‖ ≤ 2 * Real.pi * B.α⁻¹ := by
  have hp := B.firstFactor_pos hi hs
  rw [div_sub_one (norm_pos_iff.mp hp), norm_div, div_le_iff₀ hp]
  refine (h.firstFactor_error s j d i y).trans ?_
  have hr := B.r_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (B.firstFactor_lower hs)
    (by positivity : 0 ≤ 2 * Real.pi * B.α⁻¹))
  rw [show j + 2 = (j + 1) + 1 by omega, pow_succ _ (j+1)]
  exact le_of_eq (by ring)

theorem firstFactor_weighted (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    (hi : B.Valid i) (hs : |B.mu i| * B.α⁻¹ ^ (j+1) ≤ 1 / 4) (d : ℕ) (y : ℝ)
    {a : ℂ} {w R : ℝ} (hw : 0 ≤ w) (ha : ‖a‖ * w ≤ R) :
    ‖a * (B.firstAmplitude j i * (B.alternating v p H).response 0 j d i y /
      B.firstFactor j i - 1)‖ * w ≤ R * (2 * Real.pi * B.α⁻¹) := by
  rw [norm_mul, mul_right_comm]
  exact mul_le_mul ha (h.firstFactor_relative s hi hs d y) (norm_nonneg _)
    ((mul_nonneg (norm_nonneg _) hw).trans ha)

end Initial
end
end P61.Base
