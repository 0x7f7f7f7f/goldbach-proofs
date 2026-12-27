import Conjectures.TriangleLogSaving.Rv03.UpperLayer
import Conjectures.TriangleLogSaving.Rv03.UpperGrid

noncomputable section
namespace TriangleRv03.Upper
open MeasureTheory Set

variable {ι : Type} [Fintype ι]

private lemma interpolate {r C d b : ℝ}
    (hr : 0 < r) (hC : 0 < C) (hb : 0 < b)
    (h : d ≤ C*r ∧ b*d ≤ C*r^2) :
    d ≤ r ^ (15/8:ℝ) * (C * b ^ (-(7/8):ℝ)) := by
  have h0 := div_pos hr hb
  have hrewrite : r ^ (15/8:ℝ) * (C * b ^ (-(7/8):ℝ)) = C*r * (r/b) ^ (7/8:ℝ) := by
    rw [Real.div_rpow hr.le hb.le, Real.rpow_neg hb.le,
      show (15/8:ℝ) = 1+7/8 by norm_num, Real.rpow_add hr, Real.rpow_one]
    ring
  rw [hrewrite]
  rcases le_total b r with hbr|hrb
  · exact h.1.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (one_le_div hb |>.2 hbr) (by norm_num)))
  · have hlow : d ≤ C*r * (r/b) := by
      rw [← mul_div_assoc, le_div_iff₀ hb]
      nlinarith [h.2]
    have hle := Real.rpow_le_rpow_of_exponent_ge h0
      ((div_le_one hb).2 hrb) (show (7/8:ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at hle
    exact hlow.trans (mul_le_mul_of_nonneg_left hle (by positivity))

private lemma scale_char {F : (ι → ℝ) → ℂ} {H y C : ℝ} (hH : 0 < H)
    (he : ∀ u v : ℝ, ‖∫ x in Icc (0 : ι → ℝ) 1,
      Complex.exp (Complex.I * ((u * (F x).re + v * (F x).im : ℝ) : ℂ))‖ ≤
      C / ((1 + |u| / H)^2 * (1 + |y| * |v| / H^2)^2)) :
    let G := fun x => (H : ℂ) * F x
    ∀ u v : ℝ, ‖∫ x in Icc (0 : ι → ℝ) 1,
      Complex.exp (Complex.I * ((u * (G x).re + v * (G x).im : ℝ) : ℂ))‖ ≤
      C / ((1+|u|)^2 * (1+|y/H| * |v|)^2) := by
  intro G u v
  have hu : |u*H|/H = |u| := by rw [abs_mul, abs_of_pos hH, mul_div_cancel_right₀ _ hH.ne']
  have hv : |y| * |v*H| / H^2 = |y/H| * |v| := by
    rw [abs_mul, abs_div, abs_of_pos hH]
    field_simp
  have ht := he (u*H) (v*H)
  rw [hu,hv] at ht
  simpa only [G, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.mul_im, add_zero, ← mul_assoc] using ht

theorem scaled {F : (ι → ℝ) → ℂ} {H y C : ℝ} (hf : Continuous F)
    (hH : 1 ≤ H) (hC : 1 ≤ C) (hy : y ≠ 0) (hy' : |y| ≤ 1)
    (he : ∀ u v : ℝ, ‖∫ x in Icc (0 : ι → ℝ) 1,
      Complex.exp (Complex.I * ((u * (F x).re + v * (F x).im : ℝ) : ℂ))‖ ≤
      C / ((1 + |u| / H)^2 * (1 + |y| * |v| / H^2)^2)) :
    let μ := volume.restrict (Icc (0 : ι → ℝ) 1)
    let f := fun x => ‖F x‖ ^ (-(7/4):ℝ)
    Integrable f μ ∧
      (∫ x, f x ∂μ) ≤ (16 * (gridCost * C)) * H^3 * |y| ^ (-(7/8):ℝ) := by
  intro μ f
  have hH0 := zero_lt_one.trans_le hH
  have hC0 := zero_lt_one.trans_le hC
  have hg := one_le_mul_of_one_le_of_one_le gridCost_one hC
  have hg' := zero_lt_one.trans_le hg
  have hM := one_le_mul_of_one_le_of_one_le hg (one_le_pow₀ hH (n := 3))
  have hu : μ univ = 1 := by
    simp [μ, Real.volume_Icc_pi]
  have hb : 0 < |y| := abs_pos.mpr hy
  have hM' := one_le_mul_of_one_le_of_one_le hM
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hy' (by norm_num : -(7/8:ℝ) ≤ 0))
  rw [show (16 * (gridCost * C)) * H^3 * |y| ^ (-(7/8):ℝ)
        = 16 * (gridCost * C * H^3 * |y| ^ (-(7/8):ℝ)) by ring]
  apply layer hu (fun x => ‖F x‖) (fun x => norm_nonneg _) hf.norm.aemeasurable hM'
  intro r hr _
  apply interpolate hr (zero_lt_one.trans_le hM) hb
  let G := fun x => (H:ℂ) * F x
  have hG : Continuous G := continuous_const.mul hf
  have h₁ := grid_small hG (mul_pos hH0 hr) hC0 (scale_char hH0 he)
  let d := μ.real {x | ‖F x‖ ≤ r}
  have hd : volume.real {x : ι → ℝ | x ∈ Icc (0 : ι → ℝ) 1 ∧ ‖G x‖ ≤ H*r} = d := by
    unfold d μ
    rw [measureReal_restrict_apply' measurableSet_Icc]
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, G, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hH0, mul_le_mul_iff_right₀ hH0, and_comm]
  change d ≤ _ ∧ |y| * d ≤ _
  change volume.real _ ≤ _ ∧ |y/H| * volume.real _ ≤ _ at h₁
  rw [hd, abs_div, abs_of_pos hH0] at h₁
  constructor
  · apply h₁.1.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hH (by decide : (3:ℕ) ≠ 0)) hg'.le) hr.le
  · have ht := mul_le_mul_of_nonneg_left h₁.2 hH0.le
    rw [← mul_assoc, mul_div_cancel₀ _ hH0.ne'] at ht
    exact ht.trans_eq (by ring)

end TriangleRv03.Upper
end
