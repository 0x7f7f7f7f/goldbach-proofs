import Conjectures.Cuts.Refute00d052e310529964f4462881.Wave

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform ComplexConjugate ContDiff Topology
namespace Mesh

namespace Gauss

theorem bell_norm (u : ℝ) : ‖bell u‖ = Real.exp (-π*u^2) := by
  rw [bell, Complex.norm_exp, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  simp

theorem bell_even (u : ℝ) : bell (-u) = bell u := by
  simp [bell]

theorem bell_integrable : Integrable bell := by
  refine (integrable_exp_neg_mul_sq Real.pi_pos).mono'
    (Continuous.aestronglyMeasurable (by unfold bell; fun_prop)) ?_
  exact ae_of_all _ fun u => (bell_norm u).le

theorem bell_sq : (∫ u : ℝ, bell u)^2 = (1 - Complex.I) / 2 := by
  have h : 0 < ((π:ℂ) * (1 + Complex.I)).re := by simpa using Real.pi_pos
  have hg := integral_gaussian_sq_complex h
  rw [← neg_mul] at hg
  unfold bell
  refine hg.trans ?_
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : 1 + Complex.I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

end Gauss

theorem bell_ne : (∫ u : ℝ, bell u) ≠ 0 := by
  intro hz
  have h : 1 - Complex.I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
  apply div_ne_zero h (by norm_num : (2:ℂ) ≠ 0)
  simpa [hz] using Gauss.bell_sq.symm

end Mesh

end

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform ComplexConjugate ContDiff Topology
namespace Mesh.Gauss

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis, cis, cis, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem cis_conj (x : ℝ) : conj (cis x) = cis (-x) := by
  rw [cis, cis, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, mul_neg, neg_mul]

theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_cont : Continuous cis := by unfold cis; fun_prop

theorem phase_quarter :
    cis (-(π/4)) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
  rw [cis, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.sin_pi_div_four,
    Real.cos_pi_div_four, Complex.ofReal_neg]
  ring

theorem bell_phase :
    (∫ u : ℝ, bell u) = cis (-(π/4)) * conj (∫ u : ℝ, bell u) := by
  let d := ∫ u : ℝ, bell u
  have hs : d^2 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * cis (-(π/4)) := by
    rw [show d^2 = _ from bell_sq, phase_quarter, ← mul_assoc, ← Complex.ofReal_mul,
      show Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1/2 by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]]
    push_cast
    ring
  have hn : ‖d‖ ^ 2 = Real.sqrt 2 / 2 := by
    rw [← norm_pow, hs, norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  change d = cis (-(π/4)) * conj d
  apply mul_left_cancel₀ (show d ≠ 0 from bell_ne)
  rw [← sq, hs, mul_left_comm d, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    hn, mul_comm]

def gain (w : ℝ) : ℂ := cis (angle w) / (∫ u : ℝ, bell u)

theorem gain_phase (w s : ℝ) :
    gain w * cis (-π*(s-w)^2) =
      conj (gain (-w) * cis (π*(s^2+2*(-w)*s))) := by
  unfold gain
  rw [map_mul, map_div₀, cis_conj, cis_conj, div_mul_eq_mul_div, div_mul_eq_mul_div]
  have hc : conj (∫ u : ℝ, bell u) ≠ 0 := by
    intro hz
    apply bell_ne
    simpa using congrArg (starRingEnd ℂ) hz
  apply (div_eq_div_iff bell_ne hc).mpr
  conv_rhs => rw [bell_phase]
  rw [← mul_assoc, ← cis_add, ← cis_add, ← cis_add]
  congr 2
  unfold angle
  ring

end Mesh.Gauss

end

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform ComplexConjugate ContDiff Topology
namespace Mesh.Gauss

def point (w t x : ℝ) : ℂ :=
  cis (π*(2*(t+w/2)*x - (t-w/2)^2)) * ground (x - (t-w/2))

theorem ground_even (x : ℝ) : ground (-x) = ground x := by simp [ground]

theorem ground_norm (x : ℝ) : ‖ground x‖ = Real.exp (-π*x^2) := by
  rw [ground, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem ground_fourier : 𝓕 ground = ground := by
  have hg := fourier_gaussian_pi (b := 1) (by norm_num)
  have he : ground = fun x : ℝ => Complex.exp (-(π:ℂ) * 1 * (x:ℂ)^2) := by
    funext x
    simp [ground, Complex.ofReal_exp]
  rw [he, hg]
  simp

theorem fourier_apply (g : ℝ → ℂ) (s : ℝ) :
    𝓕 g s = ∫ x : ℝ, cis (-2*π*x*s) * g x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [cis, smul_eq_mul]

theorem bell_ground (u : ℝ) : bell u = cis (-π*u^2) * ground u := by
  rw [bell, cis, ground, Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem point_eq (w t x : ℝ) :
    point w t x = cis (π*(x^2+2*w*x)) * bell (t - x - w/2) := by
  rw [point, bell_ground, ← mul_assoc, ← cis_add,
    show t - x - w/2 = -(x - (t-w/2)) by ring, ground_even]
  congr 2
  ring

theorem point_norm (w t x : ℝ) :
    ‖point w t x‖ = Real.exp (-π*(x - (t-w/2))^2) := by
  rw [point, norm_mul, cis_norm, one_mul, ground_norm]

theorem point_le_one (w t x : ℝ) : ‖point w t x‖ ≤ 1 := by
  rw [point_norm, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)

theorem point_flip (w t x : ℝ) : point w (-t) (-x) = point (-w) t x := by
  rw [point_eq, point_eq, show -t - -x - w/2 = -(t - x - -w/2) by ring, bell_even]
  congr 2
  ring

theorem point_zero : point 0 0 = ground := by
  funext x
  simp [point, cis]

private theorem point_fourier_aux (w t s : ℝ) :
    𝓕 (point w t) s =
      cis (π*(2*(t+w/2-s)*(t-w/2) - (t-w/2)^2)) * ground (s - (t+w/2)) := by
  rw [fourier_apply]
  conv_rhs =>
    rw [← ground_fourier, fourier_apply]
  rw [← integral_add_right_eq_self
    (fun x : ℝ => cis (-2*π*x*s) * point w t x) (t-w/2), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [point]
  rw [add_sub_cancel_right, ← mul_assoc, ← cis_add, ← mul_assoc, ← cis_add]
  congr 2
  ring

theorem point_fourier (w t s : ℝ) :
    𝓕 (point w t) s = cis (-π*(s-w)^2) * conj (bell (t - s + w/2)) := by
  rw [point_fourier_aux, bell_ground, map_mul, cis_conj,
    show conj (ground (t-s+w/2)) = ground (t-s+w/2) from Complex.conj_ofReal _,
    ← mul_assoc, ← cis_add, show t - s + w/2 = -(s - (t+w/2)) by ring, ground_even]
  congr 2
  ring

end Mesh.Gauss

end
