import Conjectures.TriangleLogSaving.Zn06.Combine

noncomputable section
open MeasureTheory ZE Filter
open scoped Topology ContDiff Real
namespace OneSide

def cut : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

lemma cut_one {x : ℝ} (hx : |x| ≤ 1/2) : cut x = 1 :=
  cut.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq,cut] using hx)

lemma cut_zero {x : ℝ} (hx : 1 ≤ |x|) : cut x = 0 :=
  cut.zero_of_le_dist (by simpa [Real.dist_eq,cut] using hx)

lemma cut_box : Box cut 1 := ⟨cut.continuous,fun _ hx => cut_zero hx.le⟩
lemma cut_smooth : ContDiff ℝ ∞ cut := cut.contDiff

def select (a : ℝ) (w : ℂ) (x : ℝ) := Complex.exp (w*x) * cut (a*x)
def center (q : ℝ) := point (1/2) q
def pulse (a q : ℝ) := select a (-center q)
def spec (a q : ℝ) (z : ℂ) := lap cut ((z-center q)/a) / (a * (ang : ℂ))

variable {a q : ℝ}

lemma select_cont (a : ℝ) (w : ℂ) : Continuous (select a w) := by
  have := cut.continuous
  unfold select
  fun_prop

lemma select_vanish (ha : 0 < a) (w : ℂ) (x : ℝ) (hx : 1/a < |x|) : select a w x = 0 := by
  have h : 1 ≤ |a*x| := by
    rw [abs_mul,abs_of_pos ha,mul_comm]
    exact ((div_lt_iff₀ ha).mp hx).le
  simp [select,cut_zero h]

lemma select_int (ha : 0 < a) (w : ℂ) : Integrable (select a w) :=
  (select_cont _ _).integrable_of_hasCompactSupport (compact (select_vanish ha w))

lemma select_norm (a : ℝ) (w : ℂ) (x : ℝ) :
    ‖select a w x‖ ≤ Real.exp (w.re*x) := by
  rw [select,norm_mul, Complex.norm_exp,Complex.norm_of_nonneg cut.nonneg]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_le_of_le_one_right (Real.exp_pos _).le cut.le_one

lemma small_exp {x : ℝ} {w : ℂ} (hw : |w.re| ≤ 1) (hx : |x| ≤ 1) :
    Real.exp (w.re*x) ≤ 3 := by
  have ht : |w.re*x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg x) hw).trans hx
  linarith [(abs_le.mp (Real.abs_exp_sub_one_le ht)).2]

lemma select_pair (ha : 0 < a) (q : ℝ) (z : ℂ) :
    spec a q z * ang = ∫ x : ℝ, Complex.exp (z*x) * pulse a q x := by
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  have hπ := Complex.ofReal_ne_zero.mpr ang_pos.ne'
  rw [spec,show ∀ u : ℂ, u/(a * (ang : ℂ)) * ang = (a:ℂ)⁻¹ * u from fun u => by field_simp]
  rw [lap, ← Complex.ofReal_inv, ← Complex.real_smul, ← abs_of_pos (inv_pos.mpr ha),
    ← Measure.integral_comp_mul_left]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [pulse,select]
  rw [← mul_assoc,← Complex.exp_add,Complex.ofReal_mul]
  congr 2
  field_simp
  ring

lemma spec_an (ha : 0 < a) (q : ℝ) (z : ℂ) : AnalyticAt ℂ (spec a q) z := by
  have hc := cut_box.analytic ((z-center q)/a)
  have hh : AnalyticAt ℂ (fun s : ℂ => (s-center q)/a) z := by fun_prop
  exact (AnalyticAt.comp (f := fun s : ℂ => (s-center q)/a) hc hh).div analyticAt_const (mul_ne_zero (by exact_mod_cast ha.ne')
    (by exact_mod_cast ang_pos.ne'))

lemma spec_pair (ha : 0 < a) (q b : ℝ) : Pair b (spec a q) (pulse a q) := by
  have hc : Continuous (fun t => spec a q (point b t)) :=
    (continuous_iff_continuousAt.mpr (fun z => (spec_an ha q z).continuousAt)).comp
      (by unfold point; fun_prop : Continuous (point b))
  refine recover_pair (select_cont _ _) ?_ hc ?_ (fun t => select_pair ha q _)
  · have hh : (fun x : ℝ => Complex.exp ((b:ℂ)*x) * pulse a q x) = select a (b-center q) := by
      funext x
      simp [pulse,select,sub_mul,Complex.exp_sub,Complex.exp_neg,div_eq_mul_inv,mul_assoc]
    rw [hh]
    exact select_int ha _
  obtain ⟨D,hD,hd⟩ := cut_box.rapid cut_smooth 2
  let R := Real.exp (|(b-1/2)/a| *1)
  have hline (t : ℝ) :
      ‖spec a q (point b t)‖ * (1+((t-q)/a)^2) ≤
        ((∫ x, |cut x|) + D) * R / (a*ang) := by
    let z := (point b t-center q)/a
    have hr : z.re = (b-1/2)/a := by simp [z,center,point,Complex.div_ofReal_re]
    have hz : z.im = (t-q)/a := by simp [z,center,point,Complex.div_ofReal_im]
    have hi : z.im^2 ≤ ‖z‖^2 := by nlinarith [mul_self_le_mul_self (abs_nonneg _) (Complex.abs_im_le_norm z),sq_abs z.im]
    have hu := hd z
    have hv := cut_box.bound z
    rw [hr] at hu hv
    rw [spec,norm_div,norm_mul,Complex.norm_of_nonneg ha.le,Complex.norm_of_nonneg ang_pos.le,
      div_mul_eq_mul_div, ← hz]
    apply div_le_div_of_nonneg_right _ (mul_pos ha ang_pos).le
    rw [mul_add,mul_one,add_mul]
    exact add_le_add hv ((mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans hu)
  let g (t : ℝ) := spec a q (point b (a*t + q))
  have hg : Integrable g := integrable_quad (by unfold g; exact hc.comp (by fun_prop))
    (((∫ x, |cut x|)+D) * R / (a*ang)) (by
      intro t
      simpa [g,add_sub_cancel_right,mul_div_cancel_left₀ _ ha.ne'] using hline (a*t+q))
  exact ((integrable_comp_mul_left_iff (fun t => spec a q (point b (t+q))) ha.ne').mp hg).comp_sub_right q
    |>.congr (ae_of_all _ fun t => by simp)

end OneSide
