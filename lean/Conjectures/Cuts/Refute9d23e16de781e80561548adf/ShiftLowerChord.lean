import Conjectures.Cuts.Refute9d23e16de781e80561548adf.InterpolationBounds

namespace P61.Base
noncomputable section

private theorem lower_chord_sin (x : ℝ) :
    ‖1 - e x‖ = 2 * |Real.sin (Real.pi * x)| := by
  rw [norm_sub_rev, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]

private theorem lower_chord_round (x : ℝ) :
    4 * |x - (round x : ℝ)| ≤ ‖1 - e x‖ := by
  let u := round x
  have hx := abs_sub_round x
  have hb : |Real.pi * (x - (u : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    unfold u
    nlinarith [Real.pi_pos]
  have hs := Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne',
    mul_sub, mul_comm Real.pi (u : ℝ), Real.sin_sub_int_mul_pi, abs_mul, abs_zpow,
    abs_neg, abs_one, one_zpow, one_mul] at hs
  rw [lower_chord_sin]
  unfold u at hs
  linarith

private theorem lower_chord_abs {x y : ℝ} (h : |x| = |y|) :
    ‖1 - e x‖ = ‖1 - e y‖ := by
  rw [lower_chord_sin, lower_chord_sin]
  rcases abs_eq_abs.mp h with h | h
  · rw [h]
  · rw [h, mul_neg, Real.sin_neg, abs_neg]

theorem shiftLowerLocal (B : Base) {d : ℕ} {k : ℤ} (hd : 0 < d) (hk : k ≠ 0) :
    1 ≤ B.mass (d, k) * ‖1 - e (B.lam (d, k))‖ := by
  let x := B.lam (d, k)
  let u := round x
  have hk₁ : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |k| from Int.add_one_le_of_lt (abs_pos.mpr hk))
  have hkm : |(k : ℝ)| ≤ |x| := by
    change _ ≤ B.mass (d, k)
    rw [B.mass_eq]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith [B.alpha_ge]))
  have hu : |(u : ℝ)| ≤ |x| + 1 / 2 := by
    have h := abs_sub x (x - (u : ℝ))
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add le_rfl (abs_sub_round x))
  have hg := B.interpolation_gap (Nat.ne_of_gt hd) hk u
  have hz : B.lam (0, u) = (u : ℝ) := by simp [lam]
  rw [hz] at hg
  change 1 ≤ |x - (u : ℝ)| * _ at hg
  change 1 ≤ |x| * ‖1 - e x‖
  calc
    _ ≤ |x - (u : ℝ)| * (|(k : ℝ)| + |(u : ℝ)|) := hg
    _ ≤ |x - (u : ℝ)| * (4 * |x|) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |x| * (4 * |x - (u : ℝ)|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (lower_chord_round x) (abs_nonneg _)

theorem shiftLowerChord (B : Base) {i : ℕ × ℤ} {ℓ : ℕ}
    (hi : i.2 ≠ 0) (hj : ℓ < i.1) :
    (B.mass i)⁻¹ ≤ ‖1 - e (B.lam i / B.α ^ ℓ)‖ := by
  have hp : 0 < B.α := B.alpha_pos
  have hm : 0 < B.mass i := by
    rw [B.mass_eq]
    exact mul_pos (by positivity) (abs_pos.mpr (Int.cast_ne_zero.mpr hi))
  let d := i.1 - ℓ
  have he : |B.lam i / B.α ^ ℓ| = |B.lam (d, i.2)| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < B.α ^ ℓ)]
    change B.mass i / B.α ^ ℓ = B.mass (d, i.2)
    rw [B.mass_eq, B.mass_eq, div_eq_iff (by positivity : B.α ^ ℓ ≠ 0)]
    change B.α ^ i.1 * |(i.2 : ℝ)| = B.α ^ d * |(i.2 : ℝ)| * B.α ^ ℓ
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hj.le]
  have hle : B.mass (d, i.2) ≤ B.mass i := by
    change |B.lam (d, i.2)| ≤ |B.lam i|
    rw [← he, abs_div, abs_of_pos (by positivity : 0 < B.α ^ ℓ)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith [B.alpha_ge]))
  rw [lower_chord_abs he, inv_le_iff_one_le_mul₀ hm, mul_comm]
  exact (B.shiftLowerLocal (Nat.sub_pos_of_lt hj) hi).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

end
end P61.Base
