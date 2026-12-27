import Conjectures.TriangleLogSaving.Zd04.WaveMellin.Contour
import Conjectures.TriangleLogSaving.Zd04.Regular.Wave

noncomputable section
open MeasureTheory Filter Set Complex ZetaWindow
open scoped Topology ComplexConjugate
namespace HalfLog

namespace WaveMellin

private lemma packet_split (g : ℂ → ℂ) (s : ℂ) (x : ℝ) :
    Complex.exp ((s - 1/2) * x) * packet g x =
      (Complex.exp (s*x) * innerWave g x +
        conj (Complex.exp (conj s*x) * innerWave g x)) / 2 := by
  change Complex.exp ((s - 1/2) * x) * ((Real.exp (x/2) * (innerWave g x).re : ℝ) : ℂ) = _
  rw [ofReal_mul, ofReal_exp, ofReal_div, ofReal_ofNat, ← mul_assoc, ← Complex.exp_add,
    show (s - 1/2) * x + (x : ℂ)/2 = s*x by ring, Complex.re_eq_add_conj,
    map_mul, ← Complex.exp_conj, map_mul, conj_ofReal, starRingEnd_self_apply]
  ring

private lemma xi_eq (s : ℂ) (hs : Strip s) :
    xi s = s * (s-1) * completedRiemannZeta s / 2 := by
  have h : 1 < s.re := lt_trans (by norm_num) hs.1
  have h0 := Complex.ne_zero_of_one_lt_re h
  have h1 : 1 - s ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [← he, Complex.one_re] at h
    exact lt_irrefl _ h)
  rw [xi, completedRiemannZeta_eq]
  field_simp
  ring

theorem packet_strip (hw : WaveBound) {g : ℂ → ℂ} (hg : flat g) {s : ℂ} (hs : Strip s) :
    s * (s-1) * trans (packet g) s = (coeff g s + conj (coeff g (conj s))) * xi s := by
  have hs' : Strip (conj s) := by simpa [Strip] using hs
  obtain ⟨hi, hval⟩ := inner_integral hw hg hs
  obtain ⟨hi', hval'⟩ := inner_integral hw hg hs'
  have hj : Integrable (fun x : ℝ => conj (Complex.exp (conj s*x) * innerWave g x)) := by
    exact hi'.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
      hi'.aestronglyMeasurable) (ae_of_all _ fun x => (Complex.norm_conj _).le)
  unfold ZetaWindow.trans
  simp_rw [packet_split]
  rw [integral_div, integral_add hi hj, integral_conj, hval, hval', completedRiemannZeta_conj,
    map_mul, starRingEnd_self_apply, xi_eq s hs]
  ring

end WaveMellin

open WaveMellin in
theorem packet_mellin {g : ℂ → ℂ} (hg : flat g) (hd : Differentiable ℂ (trans (packet g))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ s : ℂ, s * (s-1) * trans (packet g) s = F s * xi s := by
  let F := fun s : ℂ => coeff g s + conj (coeff g (conj s))
  have hf : Differentiable ℂ F := by
    intro s
    have hstar : DifferentiableAt ℂ (conj ∘ coeff g ∘ conj) s :=
      differentiableAt_conj_conj_iff.mpr (coeff_diff hg (conj s))
    exact (coeff_diff hg s).add hstar
  have hx : Differentiable ℂ xi := by
    unfold xi
    exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul
      differentiable_completedZeta₀).add_const 1).div_const 2
  have hl : Differentiable ℂ (fun s : ℂ => s * (s - 1) * trans (packet g) s) :=
    (differentiable_id.mul (differentiable_id.sub_const 1)).mul hd
  refine ⟨F, hf, ?_⟩
  suffices he : (fun s : ℂ => s * (s - 1) * trans (packet g) s) =
      (fun s => F s * xi s) from congrFun he
  apply (Complex.analyticOnNhd_univ_iff_differentiable.mpr hl).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (hf.mul hx)) (z₀ := (4 : ℂ))
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 3 < (4 : ℂ).re by norm_num)),
    Complex.continuous_re.continuousAt.eventually
    (gt_mem_nhds (show (4 : ℂ).re < 5 by norm_num))] with s hs hl'
  exact packet_strip HalfLog.wave_bound hg ⟨hs, hl'⟩

end HalfLog
