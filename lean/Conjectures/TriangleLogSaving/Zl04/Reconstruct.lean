import Conjectures.TriangleLogSaving.Zl04.Divide
import Conjectures.TriangleLogSaving.Ze01.Inverse

/- Apply allezgavin's ZE.invert from Ze01.Inverse on the dilated strip.
The Gaussian supplies the vertical decay needed by the inversion theorem. -/
noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology

namespace PhiCone

private lemma verticalMajor (a b δ : ℝ) (ha : |a| ≤ 2) (hd : 0 < δ) :
    Real.exp (δ / 2 * (b / 3)^2 + δ * (a/3 * (a/3) - b/3 * (b/3))) *
      (1 + b^2) ≤ Real.exp δ * (1 + 18/δ) := by
  let v := δ / 18 * b^2
  have hv : 0 ≤ v := by unfold v; positivity
  have hb : b^2 ≤ 18 / δ * Real.exp v := by
    calc
      b^2 = 18 / δ * v := by unfold v; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp v]) (by positivity)
  have hp : 1 + b^2 ≤ Real.exp v * (1 + 18/δ) := by
    linarith [Real.add_one_le_exp v]
  refine (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  have haa : a^2 ≤ 9 := by nlinarith
  unfold v
  linarith [mul_le_mul_of_nonneg_left haa hd.le]

private lemma transDilate (r : ℝ → ℝ) (z : ℂ) :
    trans (fun x => r (x/3)/3) (z+1/2) = ZE.lap r (3*z) := by
  unfold ZetaWindow.trans ZE.lap
  rw [add_sub_cancel_right]
  let g := fun y : ℝ => Complex.exp (3*z*y) * (r y : ℂ)
  calc
    _ = ∫ x : ℝ, g (x/3) / 3 := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      unfold g
      push_cast
      rw [show 3*z*((x:ℂ)/3) = z*x by ring]
      ring
    _ = ∫ y, g y := by
      rw [integral_div, Measure.integral_comp_div, Complex.real_smul]
      norm_num

theorem reconstruct (Q : ℂ → ℂ)
    (hq : AnalyticOnNhd ℂ Q {z : ℂ | |z.re| < 1})
    (he : ∀ z : ℂ, Q (-z) = Q z) (hr : ∀ z : ℂ, Q (star z) = star (Q z))
    (hb : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.re| ≤ 3/4 →
      ‖Q z‖ ≤ M * Real.exp (δ * z.im^2)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (C : ℝ) (r : ℝ → ℝ), 0 < C ∧ Continuous r ∧
      (∀ x : ℝ, |r x| ≤ C * Real.exp (-(2/3)*|x|)) ∧
      ∀ t : ℝ, trans r (Complex.I*t + 1/2) =
        Q (Complex.I*t) * Complex.exp (-δ * (t:ℂ)^2) := by
  obtain ⟨M, hM, hm⟩ := hb (δ/2) (by positivity)
  let H (z : ℂ) := Q (z/3) * Complex.exp (δ * (z/3)^2)
  let D := M * (Real.exp δ * (1 + 18/δ))
  have hD : 0 < D := by unfold D; positivity
  have hre (z : ℂ) : (z/3).re = z.re/3 := by
    simp
  have him (z : ℂ) : (z/3).im = z.im/3 := by
    simp
  have hs : ZE.Strip H := by
    intro z hz
    have h : |(z/3).re| < 1 := by
      rw [hre, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      linarith
    exact ((hq (z/3) h).comp (f := fun z : ℂ => z/3) (by fun_prop)).mul (by fun_prop)
  have hsym : ZE.RealEven H := by
    constructor
    · intro z _
      unfold H
      rw [neg_div, he, neg_sq]
    · intro z _
      unfold H
      have h : star z / 3 = star (z/3) := by simp
      rw [h, hr]
      simp [← Complex.exp_conj, Complex.conj_ofNat]
  have hu : ∀ z : ℂ, |z.re| ≤ 2 → ‖H z‖ ≤ D / (1+z.im^2) := by
    intro z hz
    have h : |(z/3).re| ≤ 3/4 := by
      rw [hre, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      linarith
    unfold H
    rw [norm_mul, Complex.norm_exp]
    refine (mul_le_mul_of_nonneg_right (hm _ h) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, le_div_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM.le
    rw [Complex.re_ofReal_mul, pow_two (z/3), Complex.mul_re, hre, him]
    exact verticalMajor _ _ _ hz hδ
  obtain ⟨B, hB, hi⟩ := ZE.invert
  obtain ⟨r, hc, _, hd, ht⟩ := hi H D hD hs hsym hu
  refine ⟨B*D/3, fun x => r (x/3)/3, by positivity, by fun_prop, ?_, ?_⟩
  · intro x
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    refine (div_le_div_of_nonneg_right (hd (x/3)) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3),
      show -(2*(|x|/3)) = -(2/3)*|x| by ring]
    ring
  · intro t
    rw [transDilate, ht _ (by norm_num [Complex.mul_re, Complex.mul_im])]
    unfold H
    rw [
      show 3*(Complex.I*(t:ℂ))/3 = Complex.I*t by ring, mul_pow, Complex.I_sq]
    congr 2
    ring

end PhiCone
