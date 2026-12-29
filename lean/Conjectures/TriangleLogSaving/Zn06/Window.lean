import Conjectures.TriangleLogSaving.Zn06.Early
import Conjectures.TriangleLogSaving.Zn06.Remote

/- A short two-sided low-pass kernel. The factor multiplying it later has
   a strictly positive delay, keeping the corrected density causal. -/
noncomputable section
open MeasureTheory ZE Set
open scoped Real ComplexConjugate
namespace OneSide

def raw (b x : ℝ) := ∫ t in Icc (-b) b, ix (point 0 t) x
def window (a b x : ℝ) := cut (a*x) * (raw b x).re / ang
def strip (a : ℝ) (z : ℂ) (t : ℝ) := lap cut ((z-point 0 t)/a) / (a * (ang:ℂ))

variable {a b : ℝ}

lemma raw_real (b x : ℝ) : ((raw b x).re : ℂ) = raw b x := by
  apply Complex.conj_eq_iff_re.mp
  unfold raw
  rw [← integral_indicator measurableSet_Icc,← integral_conj]
  refine Eq.trans ?_ (integral_neg_eq_self _ volume)
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  have h : -t ∈ Icc (-b) b ↔ t ∈ Icc (-b) b := by simp only [mem_Icc]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  by_cases ht : t ∈ Icc (-b) b
  · rw [indicator_of_mem ht,indicator_of_mem (h.mpr ht)]
    simp [ix,point,← Complex.exp_conj]
  rw [indicator_of_notMem ht,indicator_of_notMem (mt h.mp ht),map_zero]

lemma window_box (ha : 0 < a) (b : ℝ) : Box (window a b) (1/a) := by
  have hc : Continuous (raw b) :=
    continuous_parametric_integral_of_continuous
      (f := fun x t => ix (point 0 t) x) (by unfold ix point Function.uncurry; fun_prop) isCompact_Icc
  have hd := cut.continuous
  refine ⟨by unfold window; fun_prop,fun x hx => ?_⟩
  have h : 1 ≤ |a*x| := by
    rw [abs_mul,abs_of_pos ha,mul_comm]
    exact ((div_lt_iff₀ ha).mp hx).le
  simp [window,cut_zero h]

lemma select_integral (ha : 0 < a) (z : ℂ) :
    (∫ x, select a z x) = lap cut (z/a) / a := by
  unfold lap
  rw [div_eq_inv_mul,← Complex.ofReal_inv,← Complex.real_smul,← abs_of_pos (inv_pos.mpr ha),
    ← Measure.integral_comp_mul_left]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [select]
  rw [Complex.ofReal_mul,show z/(a:ℂ)*(a*x) = z*x by have := Complex.ofReal_ne_zero.mpr ha.ne'; field_simp]

lemma window_lap (ha : 0 < a) (b : ℝ) (z : ℂ) :
    lap (window a b) z = ∫ t in Icc (-b) b, strip a z t := by
  let f (x t : ℝ) := select a z x * ix (point 0 t) x
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (-b) b) := integrableOn_const (by simp)
  have hf : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Icc (-b) b))) := by
    have hc : Continuous (Function.uncurry f) := by
      have := select_cont a z
      unfold Function.uncurry f ix point
      fun_prop
    refine ((select_int ha z).norm.mul_prod hi).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    dsimp only [Function.uncurry,f]
    rw [norm_mul,ix_norm]
    simp
  have he (x : ℝ) : Complex.exp (z*x) * (window a b x:ℂ) = (∫ t in Icc (-b) b, f x t) / ang := by
    unfold f window
    rw [integral_const_mul,Complex.ofReal_div,Complex.ofReal_mul,raw_real]
    unfold raw select
    ring
  have hh (t : ℝ) : (∫ x, f x t) / ang = strip a z t := by
    have he' : (fun x => f x t) = select a (z-point 0 t) := by
      funext x
      unfold f select ix
      rw [mul_right_comm,← Complex.exp_add]
      ring_nf
    rw [he',select_integral ha,strip]; ring
  simp_rw [lap,he,integral_div,integral_integral_swap hf,← hh,integral_div]

lemma window_change (ha : 0 < a) (b y : ℝ) : lap (window a b) (point 0 y) =
    ∫ t in Icc (-b) b, lap cut (point 0 ((y-t)/a)) / (a*(ang:ℂ)) := by
  rw [window_lap ha]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [strip]
  rw [show point 0 y-point 0 t = point 0 (y-t) by unfold point; push_cast; ring,point_div]

lemma strip_bd (ha : 0 < a) (z : ℂ) (t : ℝ) :
    ‖strip a z t‖ ≤ 2 * Real.exp (|z.re|/a) / a := by
  have hi := (box_l1 cut.continuous cut_box.supp zero_le_one
    (D := 1) (fun x _ => by rw [Real.norm_eq_abs,abs_of_nonneg cut.nonneg]; exact cut.le_one)).2
  have hb : (∫ x, |cut x|) ≤ 2 := by simpa using hi
  rw [strip,norm_div,norm_mul,Complex.norm_of_nonneg ha.le,Complex.norm_of_nonneg ang_pos.le]
  apply (div_le_div_of_nonneg_left (norm_nonneg _) ha (le_mul_of_one_le_right ha.le ang_ge)).trans
  apply div_le_div_of_nonneg_right _ ha.le
  apply (cut_box.bound _).trans
  rw [Complex.div_ofReal_re,Complex.sub_re,point_re,sub_zero,mul_one,abs_div,abs_of_pos ha]
  gcongr

lemma window_bd (ha : 0 < a) (hb : 0 ≤ b) (z : ℂ) :
    ‖lap (window a b) z‖ ≤ 4*(b/a) * Real.exp (|z.re|/a) := by
  rw [window_lap ha]
  apply (norm_setIntegral_le_of_norm_le_const (by simp : volume (Icc (-b) b) < ⊤)
    (fun t _ => strip_bd ha z t)).trans
  rw [Real.volume_real_Icc_of_le (by linarith)]
  exact le_of_eq (by ring)

end OneSide
