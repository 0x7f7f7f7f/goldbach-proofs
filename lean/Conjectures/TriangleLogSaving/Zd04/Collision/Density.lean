import Conjectures.TriangleLogSaving.Zd04.Collision.Kernel

open MeasureTheory ZetaWindow

namespace HalfLog.Collision

/- Normalize once. A positive multiple of the perturbation fits below
the normalized lower bound simultaneously at every real point. -/
theorem positive_shift
    (hbase : ∃ b : ℝ → ℝ, ker b ∧ ∃ c : ℝ, 0 < c ∧
      ∀ x : ℝ, c * Real.exp (-|x|) ≤ b x)
    {w : ℝ → ℝ} (hw : ker w) :
    ∃ f : ℝ → ℝ, ker f ∧ prob f ∧ ∃ a : ℝ, 0 < a ∧
      ∀ x, 0 < f x ∧ 0 < f x + a * w x := by
  obtain ⟨b, hb, c, hc, hlow⟩ := hbase
  have hbpos (x : ℝ) : 0 < b x := (mul_pos hc (Real.exp_pos _)).trans_le (hlow x)
  have hmass : 0 < ∫ x, b x :=
    integral_pos_of_integrable_nonneg_ne_zero (hb.2.1.1 0).continuous (integrable hb)
      (fun x ↦ (hbpos x).le) (hbpos 0).ne'
  let d := (∫ x, b x)⁻¹
  have hd : 0 < d := inv_pos.mpr hmass
  let f (x : ℝ) := d * b x
  have hf : ker f := scale hb d
  have hfpos (x : ℝ) : 0 < f x := mul_pos hd (hbpos x)
  have hp : prob f := by
    refine ⟨fun x ↦ (hfpos x).le, integrable hf, ?_⟩
    unfold f d
    rw [integral_const_mul, inv_mul_cancel₀ hmass.ne']
  obtain ⟨C, hC, hbound⟩ := value_bound hw
  let a := d * c / (C + 1)
  have ha : 0 < a := div_pos (mul_pos hd hc) (by positivity)
  have hlt : a * C < d * c := by
    have heq : a * (C + 1) = d * c := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨f, hf, hp, a, ha, fun x ↦ ⟨hfpos x, ?_⟩⟩
  have hsmall : -(a * w x) < f x := calc
    -(a * w x) = a * (-w x) := (mul_neg _ _).symm
    _ ≤ a * |w x| := mul_le_mul_of_nonneg_left (neg_le_abs _) ha.le
    _ ≤ a * (C * Real.exp (-|x|)) := mul_le_mul_of_nonneg_left (hbound x) ha.le
    _ < d * c * Real.exp (-|x|) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
    _ ≤ f x := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlow x) hd.le
  linarith

end HalfLog.Collision
