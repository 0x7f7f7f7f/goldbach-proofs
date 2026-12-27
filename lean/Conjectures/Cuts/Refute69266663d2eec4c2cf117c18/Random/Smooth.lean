import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic

/- Fourier decay of compact profiles with a bounded exponential tilt.
All constants can be chosen independently of the tilt. -/

open MeasureTheory
open scoped ContDiff FourierTransform
noncomputable section
namespace Annulus.Random

structure Smooth (f : ℝ → ℝ) : Prop where
  diff : ContDiff ℝ ∞ f
  supp : Function.support f ⊆ Set.Icc (-1 : ℝ) 1

variable {f : ℝ → ℝ}

def tilt (f : ℝ → ℝ) (h t : ℝ) : ℂ := (Real.exp (h*t) * f t : ℝ)
def freq (s : ℝ) : ℝ := 2 * Real.pi * s
def ft (f : ℝ → ℝ) (h : ℝ) : ℝ → ℂ := 𝓕 (tilt f h)
def bell (s : ℝ) := (1 + s^2)⁻¹

lemma bell_pos (s : ℝ) : 0 < bell s := by unfold bell; positivity
lemma bell_le (s : ℝ) : bell s ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
lemma bell_int : Integrable bell := integrable_inv_one_add_sq
lemma bell_val : (∫ s : ℝ, bell s) = Real.pi := integral_univ_inv_one_add_sq

lemma Smooth.derivative (hf : Smooth f) : Smooth (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp hf.diff).2,support_deriv_subset.trans
    (closure_minimal hf.supp isClosed_Icc)⟩

lemma Smooth.tilt_diff (hf : Smooth f) (h : ℝ) : ContDiff ℝ ∞ (tilt f h) := by
  have := hf.diff
  exact Complex.ofRealCLM.contDiff.comp ((show ContDiff ℝ ∞ (fun t => Real.exp (h*t)) by fun_prop).mul hf.diff)

lemma Smooth.tilt_deriv (hf : Smooth f) (h : ℝ) :
    deriv (tilt f h) = (h:ℂ) • tilt f h + tilt (deriv f) h := by
  funext s
  have hx := (((hasDerivAt_id' s).const_mul h).exp.mul
    ((contDiff_infty_iff_deriv.mp hf.diff).1 s).hasDerivAt).ofReal_comp
  rw [show deriv (tilt f h) s = _ from hx.deriv]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,tilt]
  push_cast
  ring

lemma Smooth.cont_family (hf : Smooth f) (k : ℕ) :
    Continuous (fun p : ℝ × ℝ => iteratedDeriv k (tilt f p.1) p.2) := by
  induction k generalizing f with
  | zero =>
    have := hf.diff.continuous
    simp only [iteratedDeriv_zero,tilt]
    fun_prop
  | succ k ih =>
    have he (p : ℝ × ℝ) :
        iteratedDeriv (k+1) (tilt f p.1) p.2 =
          (p.1:ℂ) * iteratedDeriv k (tilt f p.1) p.2 +
            iteratedDeriv k (tilt (deriv f) p.1) p.2 := by
      have hh : ContDiff ℝ k (tilt f p.1) := (hf.tilt_diff _).of_le (by simp)
      have hg : ContDiff ℝ k (tilt (deriv f) p.1) := (hf.derivative.tilt_diff _).of_le (by simp)
      have hs : ContDiff ℝ k ((p.1:ℂ) • tilt f p.1) := by fun_prop
      rw [iteratedDeriv_succ',hf.tilt_deriv,iteratedDeriv_add hs.contDiffAt hg.contDiffAt,
        iteratedDeriv_const_smul hh.contDiffAt,smul_eq_mul]
    simp only [he]
    exact (Complex.continuous_ofReal.comp continuous_fst |>.mul (ih hf)).add (ih hf.derivative)

lemma Smooth.tilt_supp (hf : Smooth f) (h : ℝ) (k : ℕ) :
    tsupport (iteratedDeriv k (tilt f h)) ⊆ Set.Icc (-1:ℝ) 1 := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero]
    refine closure_minimal ?_ isClosed_Icc
    intro s hs
    apply hf.supp
    intro he
    exact hs (by simp [tilt,he])
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

lemma Smooth.int_tilt (hf : Smooth f) (h : ℝ) (k : ℕ) :
    Integrable (iteratedDeriv k (tilt f h)) := by
  exact ((hf.tilt_diff h).continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hf.tilt_supp h k))

lemma Smooth.total (hf : Smooth f) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ h ∈ Set.Icc (0:ℝ) 2,
      (∫ t : ℝ, ‖iteratedDeriv k (tilt f h) t‖) ≤ A := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 2 ×ˢ Set.Icc (-1:ℝ) 1) (hf.cont_family k).continuousOn
  refine ⟨2*(|C|+1),by positivity,fun h hh => ?_⟩
  have he (t : ℝ) (ht : t ∉ Set.Icc (-1:ℝ) 1) :
      ‖iteratedDeriv k (tilt f h) t‖ = 0 := by
    apply norm_eq_zero.mpr
    by_contra hn
    exact ht (hf.tilt_supp h k (subset_closure
      (show t ∈ Function.support (iteratedDeriv k (tilt f h)) from hn)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  calc
    _ ≤ ∫ _t in Set.Icc (-1:ℝ) 1, (|C| + 1) := by
      refine setIntegral_mono_on (hf.int_tilt h k).norm.integrableOn
        (integrableOn_const (by simp)) measurableSet_Icc fun t ht => ?_
      exact (hC (h,t) ⟨hh,ht⟩).trans (by linarith [le_abs_self C])
    _ = _ := by norm_num [Real.volume_real_Icc]

theorem Smooth.poly_decay (hf : Smooth f) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ h ∈ Set.Icc (0:ℝ) 2, ∀ s : ℝ,
     (1 + |s| ^ n) * ‖ft f h s‖ ≤ A := by
  obtain ⟨C,hc,hC⟩ := hf.total n
  obtain ⟨D,hd,hD⟩ := hf.total 0
  refine ⟨D + ((2*Real.pi)^n)⁻¹*C,by positivity,fun h hh s => ?_⟩
  have hu := Real.one_add_pow_mul_norm_fourier_le ((hf.tilt_diff h).of_le
    (show (n : WithTop ℕ∞) ≤ ∞ by simp)) (fun k _ => hf.int_tilt h k) s
  simp only [iteratedDeriv_zero] at hD
  exact hu.trans (add_le_add (hD h hh)
    (mul_le_mul_of_nonneg_left (hC h hh) (by positivity)))

lemma shift_growth (k : ℕ) (s : ℝ) :
    (1+s^2) * (1+|freq s|)^k ≤ 2*(1+2*Real.pi)^k * (1+|s|^(k+2)) := by
  have he : |freq s| = 2*Real.pi*|s| := by
    rw [freq,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  rw [he]
  by_cases hs : |s| ≤ 1
  · have hs2 : 1+s^2 ≤ 2 := by nlinarith [sq_abs s,abs_nonneg s]
    calc
      _ ≤ 2*(1+2*Real.pi)^k := mul_le_mul hs2 (pow_le_pow_left₀ (by positivity)
        (by nlinarith [Real.pi_pos]) k) (by positivity) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  · have h1 : 1 ≤ |s| := le_of_not_ge hs
    calc
      _ ≤ (2*|s|^2) * ((1+2*Real.pi)*|s|)^k := by
        gcongr
        · nlinarith [sq_abs s]
        · linarith
      _ = 2*(1+2*Real.pi)^k * |s|^(k+2) := by rw [mul_pow,pow_add]; ring
      _ ≤ _ := by gcongr; linarith

theorem Smooth.decay (hf : Smooth f) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ h ∈ Set.Icc (0:ℝ) 2, ∀ s : ℝ,
      ‖ft f h s‖ * (1+|freq s|)^k ≤ A * bell s := by
  obtain ⟨D,hd,hD⟩ := hf.poly_decay (k+2)
  refine ⟨2*(1+2*Real.pi)^k*D,by positivity,fun h hh s => ?_⟩
  rw [bell,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = (1+s^2) * (1+|freq s|)^k * ‖ft f h s‖ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (shift_growth k s) (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hD h hh s) (by positivity))

end Annulus.Random
