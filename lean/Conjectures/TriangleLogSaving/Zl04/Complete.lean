import Conjectures.TriangleLogSaving.Zl04.Defs
import Conjectures.TriangleLogSaving.Zl04.Transfer

noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology

namespace PhiCone

/- Only the approximants need to be integrable for the auxiliary measure.
On the Lebesgue side the error is controlled by the half-exponential weight. -/
private lemma cost_sub (b : ℝ) (f : ℝ → ℝ) (hf : full f) :
    Integrable (fun x => w b x * f x) ∧ (∫ x, w b x * f x) = cost f - b := by
  obtain ⟨⟨hc, hd⟩, _, ⟨_, hi, hm⟩, _⟩ := hf
  obtain ⟨D, hD, h⟩ := hd 0
  simp only [iteratedDeriv_zero] at h
  have hw : Integrable (fun x => Real.cosh (x/2) * f x) := by
    simpa only [w, sub_zero, add_zero] using (weighted hD.le (hc 0).continuous h 0 0).1
  simp only [w, sub_mul]
  refine ⟨hw.sub (hi.const_mul b), ?_⟩
  rw [integral_sub hw (hi.const_mul b), integral_const_mul, hm, mul_one, cost]

private lemma error_bound {b ε : ℝ} (hε : 0 < ε) {f g : ℝ → ℝ}
    (hf : Integrable (fun x => w b x * f x)) (hg : Integrable (fun x => w b x * g x))
    (h : ∀ x, |g x - f x| ≤ ε * Real.exp (-|x|)) :
    (∫ x, w b x * g x) - (∫ x, w b x * f x) ≤ (1+|b|)*ε*4 := by
  rw [← integral_sub hg hf]
  refine (integral_mono (hg.sub hf) (halfInt.const_mul ((1+|b|)*ε)) (fun x => ?_)).trans_eq ?_
  · simp only [Pi.sub_apply, ← mul_sub]
    refine (le_abs_self _).trans ?_
    simpa only [add_zero, abs_zero, zero_div, Real.exp_zero, mul_one] using
      weighted_le (f := fun y => g y - f y) hε.le h b 0 x
  rw [integral_const_mul, halfIntegral]

theorem complete (b : ℝ) (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    (hs : ∀ t : ℝ, Integrable (fun x => phi (x-t)) μ ∧
      (∫ x, phi (x-t) ∂μ) = ∫ x, (Real.cosh (x/2)-b) * phi (x-t))
    (f : ℝ → ℝ) (hf : full f) (ha : approx f) :
    b ≤ cost f := by
  obtain ⟨hi, ht⟩ := transfer μ b hs (by
    obtain ⟨C, hC, h⟩ := weighted_all b
    refine ⟨C, hC, fun t => ?_⟩
    simpa [w, sub_eq_add_neg] using h (-t) 0)
  obtain ⟨hfi, hfc⟩ := cost_sub b f hf
  let A := ∫ x : ℝ, Real.exp (-|x|) ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => (Real.exp_pos _).le
  have hbound (ε : ℝ) (hε : 0 < ε) : b - cost f ≤ ε * (A + (1+|b|)*4) := by
    obtain ⟨r, hc, hd, he⟩ := ha ε hε
    obtain ⟨hr, hw, hEq⟩ := ht r hc hd
    have hl : -ε * A ≤ ∫ x, orb r x ∂μ := by
      unfold A
      rw [← integral_const_mul]
      refine integral_mono (hi.const_mul (-ε)) hr (fun x => ?_)
      change -ε * Real.exp (-|x|) ≤ orb r x
      linarith [(abs_le.mp (he x)).1, hf.2.2.1.1 x]
    have hu := error_bound (g := orb r) hε hfi hw he
    change (∫ x, orb r x ∂μ) = ∫ x, w b x * orb r x at hEq
    rw [hEq] at hl
    rw [hfc] at hu
    linarith
  by_contra! h
  let D := A + (1+|b|)*4
  have hD : 0 < D := by unfold D; positivity
  have hε : 0 < (b - cost f) / (2*D) := div_pos (sub_pos.mpr h) (by positivity)
  have hbad := hbound _ hε
  change b - cost f ≤ (b - cost f) / (2*D) * D at hbad
  rw [show (b - cost f) / (2*D) * D = (b - cost f) / 2 by field_simp] at hbad
  linarith

end PhiCone
