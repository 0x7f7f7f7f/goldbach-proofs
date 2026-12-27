import Conjectures.Cuts.Refute00d052e310529964f4462881.Slow.Control
import Conjectures.Cuts.Refute00d052e310529964f4462881.Slow.Scale
import Conjectures.Cuts.Refute00d052e310529964f4462881.Gauss.Kernel

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Slow

variable {T x : ℝ}

theorem adjunct_env (h : 1 ≤ T) : Envelope (adjunct T) := by
  constructor
  · have hr : Continuous (rad T) := by
      unfold rad
      exact (continuous_const.max continuous_id.abs).rpow_const
        (fun x => Or.inr (by norm_num))
    have hg : Continuous (gap T) := by
      have hb := (base_pos h).ne'
      unfold gap
      fun_prop
    have ha := (amp_env h).cont
    unfold adjunct adjust phaseD dist knob size
    fun_prop (disch := intro z; have hr' := rad_pos h z; have hg' := gap_pos h z; positivity)
  intro j
  obtain ⟨C,hC,hc⟩ := (amp_env h).decay j
  refine ⟨C*10, by positivity, fun x => ?_⟩
  rw [adjunct, abs_mul, mul_right_comm]
  exact mul_le_mul (hc x) (adjust_ten h x) (abs_nonneg _) hC.le

theorem weight_integrable : Integrable weight := Gauss.bell_integrable.div_const _

theorem weight_moment : Integrable (fun u : ℝ => weight u * (u:ℂ)) := by
  have hm := integrable_mul_exp_neg_mul_sq Real.pi_pos
  have he : Integrable (fun u : ℝ => bell u * (u:ℂ)) := by
    refine hm.norm.mono' (by unfold bell; fun_prop) ?_
    filter_upwards with u
    simp only [norm_mul, Gauss.bell_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (mul_comm _ _)
  exact (he.div_const (∫ u : ℝ, bell u)).congr (ae_of_all _ fun u => by unfold weight; ring)

theorem weight_total : ∫ u : ℝ, weight u = 1 := by
  unfold weight
  rw [integral_div, div_self bell_ne]

theorem weight_centered : ∫ u : ℝ, weight u * (u:ℂ) = 0 := by
  have he := integral_neg_eq_self (μ := volume) (fun u : ℝ => weight u * (u:ℂ))
  have hg : (fun u : ℝ => weight (-u) * ((-u:ℝ):ℂ)) = fun u => -(weight u * (u:ℂ)) := by
    ext u : 1
    simp [weight, Gauss.bell_even]
  rw [hg, integral_neg] at he
  exact neg_eq_self.mp he

def bill (u : ℝ) := ‖weight u‖ * Real.exp (349*|u|)

theorem bill_integrable : Integrable bill := by
  have hp := Real.pi_gt_three
  have hc := norm_pos_iff.mpr bell_ne
  have hi := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).mul_const
    (Real.exp 40000 / ‖∫ u : ℝ, bell u‖)
  refine hi.mono' (by unfold bill weight bell; fun_prop) ?_
  filter_upwards with u
  simp only [bill, weight, norm_div, Gauss.bell_norm, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ Real.exp (-π*u^2) / ‖∫ u : ℝ, bell u‖ *
      Real.exp (349*|u|) by positivity)]
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ hc.le
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (sq_nonneg u),
    sq_nonneg (|u|-100), sq_abs u, abs_nonneg u]

def cost (freq : ℝ) := expense * Real.exp (349*|freq/2|) * (∫ u, bill u)

set_option maxRecDepth 4096 in
theorem cost_nn (freq : ℝ) : 0 ≤ cost freq := by
  have ht : 0 ≤ ∫ u, bill u := integral_nonneg (fun u => by unfold bill; positivity)
  have := expense_pos
  unfold cost
  positivity

theorem weighted_envelope {F : ℝ → ℝ} (hF : Envelope F) (x freq : ℝ) :
    Integrable (fun u : ℝ => weight u * (F (x+freq/2+u) : ℂ)) := by
  obtain ⟨C,hC,hc⟩ := hF.decay 0
  refine (weight_integrable.norm.mul_const C).mono' ?_ ?_
  · have hf := hF.cont
    unfold weight bell
    fun_prop
  filter_upwards with u
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (by simpa using hc (x+freq/2+u)) (norm_nonneg _)

def affineTerm (c d freq u : ℝ) : ℂ := weight u * (↑(c+d*(freq/2+u)) : ℂ)

theorem affine_split (c d freq : ℝ) : affineTerm c d freq =
    fun u => weight u * (↑(c+d*(freq/2)):ℂ) + weight u*(u:ℂ)*d := by
  funext u
  unfold affineTerm
  push_cast
  ring

theorem affine_integrable (c d freq : ℝ) : Integrable (affineTerm c d freq) := by
  rw [affine_split]
  exact (weight_integrable.mul_const _).add (weight_moment.mul_const _)

theorem affine_total (c d freq : ℝ) : ∫ u, affineTerm c d freq u = (↑(c+d*(freq/2)):ℂ) := by
  rw [affine_split, integral_add (weight_integrable.mul_const _) (weight_moment.mul_const _),
    integral_mul_const, integral_mul_const, weight_total, weight_centered]
  ring

end Mesh.Slow

end

noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
namespace Mesh.Slow

variable {T x : ℝ}

set_option maxRecDepth 4096 in
theorem estimate_blur (h : 1 ≤ T) (x freq c d : ℝ) {F : ℝ → ℝ} (hF : Envelope F)
    (happ : ∀ y : ℝ, |F y / amp T x - (c+d*(y-x))| ≤
      expense * Real.exp (349*|y-x|) * (size T x/base T)) :
    ‖blur F freq x / (amp T x : ℂ) - (↑(c+d*(freq/2)):ℂ)‖ ≤ cost freq * (size T x/base T) := by
  let k := expense * Real.exp (349*|freq/2|) * (size T x/base T)
  have hc : cost freq * (size T x/base T) = ∫ u, bill u * k := by
    unfold cost k
    rw [integral_mul_const]
    ring
  rw [hc, blur, ← integral_div, ← affine_total,
    ← integral_sub ((weighted_envelope hF x freq).div_const _) (affine_integrable c d freq)]
  refine norm_integral_le_of_norm_le (bill_integrable.mul_const k) ?_
  filter_upwards with u
  have hm := happ (x+freq/2+u)
  rw [show x+freq/2+u-x = freq/2+u by ring] at hm
  have he : Real.exp (349*|freq/2+u|) ≤ Real.exp (349*|freq/2|)*Real.exp (349*|u|) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [abs_add_le (freq/2) u]
  have hb := base_pos h
  have hs := size_pos h x
  have hp := expense_pos
  have hstep := hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hp.le)
    (by positivity))
  rw [affineTerm, mul_div_assoc, ← mul_sub, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hstep (norm_nonneg _)).trans ?_
  unfold bill k
  exact le_of_eq (by ring)

theorem blur_amp (h : 1 ≤ T) (hx : 0 ≤ x) (freq : ℝ) :
    ‖blur (amp T) freq x / (amp T x : ℂ) - (↑(1+phaseD T x*(freq/2)):ℂ)‖ ≤
      cost freq * (size T x/base T) :=
  estimate_blur h x freq 1 (phaseD T x) (amp_env h) (fun y => (global_control h hx y).1)

theorem blur_adjunct (h : 1 ≤ T) (hx : 0 ≤ x) (freq : ℝ) :
    ‖blur (adjunct T) freq x / (amp T x : ℂ) - (adjust T x:ℂ)‖ ≤
      cost freq * (size T x/base T) := by
  simpa only [zero_mul, add_zero] using estimate_blur h x freq (adjust T x) 0 (adjunct_env h)
    (fun y => by simpa only [zero_mul, add_zero] using (global_control h hx y).2)

end Mesh.Slow

end
