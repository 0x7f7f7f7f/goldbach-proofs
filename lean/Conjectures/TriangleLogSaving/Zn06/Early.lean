import Conjectures.TriangleLogSaving.Zn06.Parameters
import Conjectures.TriangleLogSaving.Zn06.Capture

noncomputable section
open MeasureTheory ZE Filter
open scoped Real ContDiff
namespace OneSide

def early (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := cut (a*x) * f x
def charge (f : ℝ → ℝ) := (∫ x, paid f x)-1

structure Proper (T : ℝ) (f : ℝ → ℝ) : Prop where
  fast : ZE.fast 2 f
  prob : ZE.prob f
  pos : Causal.posSupp f
  kill : ∀ s, ZE.zero s → T < |s.im| → kills f s

variable {T u a δ : ℝ} {f : ℝ → ℝ}

lemma Proper.mem (h : Proper T f) : charge f ∈ Causal.values T :=
  ⟨f,h.fast,h.prob,h.pos,h.kill,rfl⟩

lemma Proper.nonneg (h : Proper T f) : 0 ≤ charge f := by
  rw [OneSide.charge,sub_nonneg,← h.prob.2.2]
  refine integral_mono h.prob.2.1 (paid_int h.fast h.prob) (fun x => ?_)
  rcases lt_or_ge x 0 with hx|hx
  · simp [paid,h.pos _ hx]
  exact le_mul_of_one_le_left (h.prob.1 x) (Real.one_le_exp_iff.mpr (by linarith))

lemma Proper.early_box (h : Proper T f) (ha : 0 < a) : Box (early a f) (1/a) := by
  have hc := cut.continuous
  have hf := h.fast.1
  refine ⟨by unfold early; fun_prop,fun x hx => ?_⟩
  have hh : 1 ≤ |a*x| := by
    rw [abs_mul,abs_of_pos ha,mul_comm]
    exact ((div_lt_iff₀ ha).mp hx).le
  simp [early,cut_zero hh]

lemma Proper.mass_early (h : Proper T f) (ha : 0 < a) :
    1 - 4*a*charge f ≤ ∫ x, early a f x := by
  have hi := (h.early_box ha).int
  have he (x : ℝ) : f x - early a f x ≤ 4*a*(paid f x - f x) := by
    rcases lt_or_ge x 0 with hx|hx
    · simp [early,paid,h.pos x hx]
    have hh : 1-cut (a*x) ≤ 2*a*x := by
      by_cases hv : a*x ≤ 1/2
      · rw [cut_one (by rwa [abs_of_nonneg (mul_nonneg ha.le hx)]),sub_self]
        positivity
      linarith [cut.nonneg' (a*x)]
    have ht : x ≤ 2*(Real.exp (x/2)-1) := by linarith [Real.add_one_le_exp (x/2)]
    unfold early paid
    have hn := h.prob.1 x
    linear_combination (f x) * hh + (2*a*f x) * ht
  have hh := integral_mono (h.prob.2.1.sub hi)
    (((paid_int h.fast h.prob).sub h.prob.2.1).const_mul (4*a)) he
  rw [integral_sub' h.prob.2.1 hi,integral_const_mul,
    integral_sub' (paid_int h.fast h.prob) h.prob.2.1,h.prob.2.2] at hh
  unfold charge
  linarith

lemma Proper.mean_early (h : Proper T f) (ha : 0 < a) : mean (early a f) ≤ 2*charge f := by
  have he (x : ℝ) : x * early a f x ≤ 2 * (paid f x - f x) := by
    rcases lt_or_ge x 0 with hx|hx
    · simp [early,paid,h.pos x hx]
    have ht : x ≤ 2*(Real.exp (x/2)-1) := by linarith [Real.add_one_le_exp (x/2)]
    unfold early paid
    have hl := mul_le_of_le_one_right hx (cut.le_one (x := a*x))
    have hn := mul_le_mul_of_nonneg_right (hl.trans ht) (h.prob.1 x)
    linarith
  have hh := integral_mono (h.early_box ha).moment.int
    (((paid_int h.fast h.prob).sub h.prob.2.1).const_mul 2) he
  rw [integral_const_mul,integral_sub' (paid_int h.fast h.prob) h.prob.2.1,h.prob.2.2] at hh
  exact hh

lemma lap_early (a q : ℝ) (f : ℝ → ℝ) :
    lap (early a f) (point 0 q) = avg f (pulse a (-q)) 0 := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [early,weighted,pulse,select]
  rw [add_zero,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_exp,mul_mul_mul_comm,
    ← Complex.exp_add]
  unfold center point
  push_cast
  ring_nf

lemma point_re (a b : ℝ) : (point a b).re = a := by simp [point]
lemma point_im (a b : ℝ) : (point a b).im = b := by simp [point]

lemma point_div (y b : ℝ) : point 0 y / b = point 0 (y/b) := by
  unfold point
  push_cast
  ring

lemma high_decay {g : ℝ → ℝ} (hg : Law g 2) (hd : ContDiff ℝ ∞ g) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, T^4 ≤ |q| →
      ‖lap (dil (T^2) g) (point 0 q)‖ ≤ 1/T^2 := by
  obtain ⟨D,hD,h⟩ := hg.toBox.rapid hd 2
  filter_upwards [eventually_ge_atTop D] with T ht q hq
  have hp : 0 < T := by linarith
  rw [lap_dil (by positivity),point_div]
  have hi : T^2 ≤ ‖point 0 (q/T^2)‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    rw [point_im,abs_div,abs_of_pos (by positivity : 0 < T^2)]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hh := h (point 0 (q/T^2))
  rw [point_re,abs_zero,zero_mul,Real.exp_zero,mul_one] at hh
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < T^2 by positivity)
  rw [mul_assoc,← sq,one_mul]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 2)
    (norm_nonneg (lap g (point 0 (q/T^2))))).trans
  exact (show ‖lap g (point 0 (q/T^2))‖ * ‖point 0 (q/T^2)‖^2 ≤ D by
    exact hh).trans (by nlinarith)

end OneSide
