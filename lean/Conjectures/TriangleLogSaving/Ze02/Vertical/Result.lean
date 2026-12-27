import Conjectures.TriangleLogSaving.Ze02.Vertical.Quotient
import Conjectures.TriangleLogSaving.Ze02.Vertical.Gaussian
import Conjectures.TriangleLogSaving.Ze02.Vertical.Reflection
import Conjectures.TriangleLogSaving.Ze02.Strip.Result
import Conjectures.TriangleLogSaving.Ze02.Axis.Result
import Conjectures.TriangleLogSaving.Ze02.Chirp.Pulse
import Conjectures.TriangleLogSaving.Ze02.Mobius.Zeta

/- Cancellation of the nontrivial zeros removes all the poles needed
   for the symmetric line comparison. No restriction on their position
   inside the critical strip is used. -/
noncomputable section
open MeasureTheory Set ZetaWindow HalfLog
open scoped Real
namespace GridStability

private def productFactor (s : ℂ) :=
  -(π:ℂ)^2 * Complex.Gammaℝ (s+2) * Complex.Gammaℝ (3-s)

private lemma symmetric_factor (s : ℂ) : productFactor (1-s) = productFactor s := by
  unfold productFactor
  rw [show 1-s+2 = 3-s by ring, show 3-(1-s) = s+2 by ring, mul_right_comm]

private lemma product_growth {Q : ℂ → ℂ} {B : ℝ} (hB : 0 < B)
    (hb : ∀ s : ℂ, |s.re-1/2| ≤ 3/4 → ‖Q s‖ ≤ Real.exp (B*(1+s.im^2))) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ, |s.re-1/2| ≤ 3/4 →
      ‖productFactor s * Q s‖ ≤ Real.exp (A*(1+s.im^2)) := by
  obtain ⟨M, hM, hm⟩ := gamma_pair.2.1
  refine ⟨M+B, by positivity, fun s hs => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul ((hm _ hs).trans (show M ≤ Real.exp M by linarith [Real.add_one_le_exp M]))
    (hb _ hs) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_nonneg hM.le (sq_nonneg s.im)]

theorem zeta_duality {f W : ℝ → ℝ} {C : ℝ} (hf : ker f) (hC : 0 < C)
    (hw : envelope W C) (hline : ∀ s : ℂ, line s → Integrable (weight W s) ∧
      trans f s = riemannZeta s * (∫ r : ℝ, weight W s r)) :
    dual (profile W) := by
  obtain ⟨Q, hq, he⟩ := band_quotient hf
  obtain ⟨B, hB, hb⟩ := strip_bound xi_diff hq he (bounded_factors hf) (xi_floor zeta_floor)
  obtain ⟨A, hA, ha⟩ := product_growth hB hb
  obtain ⟨hc, hd⟩ := pulse_regular hC hw
  have hmem (s : ℂ) (hs : line s) : s ∈ band ∧ 1-s ∈ band := by
    simp [band, show s.re = 5/4 from hs]
    norm_num
  have hne (s : ℂ) (hs : line s) : xi s ≠ 0 :=
    xi_ne (by rw [show s.re = 5/4 from hs]; norm_num)
  have hp : AnalyticOnNhd ℂ productFactor band := gamma_pair.1
  apply dual_of_axis hc hd
  refine even_of_strip (L := axis W) (F := fun s => productFactor s * Q s) ?_ ?_
    (hp.mul hq) ?_ hA ha
  · have hg : Continuous (fun x : ℝ => pulse W (Complex.I * Real.exp (2*x))) :=
      hc.comp_continuous (by fun_prop) (fun x => by
        change 0 ≤ (Complex.I * (Real.exp (2*x) : ℂ)).im
        rw [Complex.I_mul_im, Complex.ofReal_re]
        exact (Real.exp_pos _).le)
    exact (show Continuous (fun x : ℝ => (Real.exp (x/2) : ℂ)) by fun_prop).mul hg
  · intro s hs
    obtain ⟨hi, hl⟩ := hline s hs
    obtain ⟨hint, ht⟩ := axis_transform hw.1.continuous hs hi
    refine ⟨hint, ht.trans ?_⟩
    have hid : productFactor s * riemannZeta s = xi s * (Complex.Gammaℝ (1-s) / 2) :=
      gamma_pair.2.2 s hs
    apply mul_left_cancel₀ (hne s hs)
    rw [he s (hmem s hs).1] at hl
    linear_combination -(productFactor s) * hl - (∫ r : ℝ, weight W s r) * hid
  · intro s hs
    rw [symmetric_factor]
    congr 1
    apply mul_right_cancel₀ (hne s hs)
    rw [← he s (hmem s hs).1, ← trans_sym hf.1 s, he (1-s) (hmem s hs).2, xi_sym]

end GridStability
