import Conjectures.TriangleLogSaving.Zj01.Avoid
import Conjectures.TriangleLogSaving.Zj01.Point
import Conjectures.TriangleLogSaving.Zj01.Layer
import Conjectures.TriangleLogSaving.Zj01.Lower

theorem Conjectures.TriangleLogSaving.Zj01 : (let I₀ := Set.Icc (0:ℝ) 1
let L := fun z : ℂ => Real.log ‖z‖
let D := fun (a b : ℂ) (z : ℂ) =>
  (L (z+a)-L z)^2 + |L (z+a+b)-L (z+a)-L (z+b)+L z|
∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  (∀ (Z : ℝ → ℂ) (M r : ℝ), Measurable Z → 0 < M → 0 < r →
    (∀ (u s : ℝ), 0 < s →
      (∫ x in I₀, if |(Z x).re-u| ≤ s then (1:ℝ) else 0) ≤ M*s) →
    ∀ a b : ℂ, ‖a‖ ≤ r → ‖b‖ ≤ r →
      MeasureTheory.IntegrableOn (fun x => D a b (Z x)) I₀ ∧
      (∫ x in I₀, D a b (Z x)) ≤ C*M*r) ∧
  ∀ r : ℝ, 0 < r → r ≤ 1/4 →
    c*r ≤ ∫ x in I₀, |L ((x:ℂ)+r+r)-2*L ((x:ℂ)+r)+L (x:ℂ)|) := by
  intro I₀ L D
  obtain ⟨C,hC,h⟩ := ZJ.layer
  obtain ⟨c,hc,lo⟩ := ZJ.lower
  refine ⟨80 * C,c,by positivity,hc,?_,lo⟩
  intro Z M r hZ hM hr hs a b ha hb
  let f := fun (w : ℂ) x => ZJ.H r (Z x + w).re
  let μ := MeasureTheory.volume.restrict ZJ.I₀
  have hf (w : ℂ) : MeasureTheory.Integrable (f w) μ ∧
      (∫ x, f w x ∂μ) ≤ C*M*r := by
    simpa only [f,μ,MeasureTheory.IntegrableOn,Complex.add_re,sub_neg_eq_add] using
      h Z M r hZ hM hr hs (-w.re)
  let g := fun x => 20 * (f 0 x + f a x + f b x + f (a+b) x)
  have hg : MeasureTheory.Integrable g μ :=
    ((((hf 0).1.add (hf a).1).add (hf b).1).add (hf (a+b)).1).const_mul _
  have hle : ∀ᵐ x ∂μ, ZJ.D a b (Z x) ≤ g x := by
    have hh := ZJ.avoid hZ hM hs
    filter_upwards [hh 0, hh a, hh b, hh (a+b)] with x h0 h1 h2 h3
    rw [add_zero] at h0
    rw [← add_assoc] at h3
    simpa only [g,f,add_zero,add_assoc] using ZJ.point r hr a b (Z x) ha hb h0 h1 h2 h3
  have hint : MeasureTheory.Integrable (fun x => ZJ.D a b (Z x)) μ := by
    apply hg.mono' (ZJ.meas hZ a b).aestronglyMeasurable
    filter_upwards [hle] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ ZJ.D a b (Z x) by unfold ZJ.D; positivity)]
    exact hx
  refine ⟨hint, (MeasureTheory.integral_mono_ae hint hg hle).trans ?_⟩
  dsimp only [g]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (f := fun x => f 0 x + f a x + f b x) (((hf 0).1.add (hf a).1).add (hf b).1) (hf (a+b)).1,
    MeasureTheory.integral_add (f := fun x => f 0 x + f a x) ((hf 0).1.add (hf a).1) (hf b).1,
    MeasureTheory.integral_add (hf 0).1 (hf a).1]
  linarith only [(hf 0).2, (hf a).2, (hf b).2, (hf (a+b)).2]
