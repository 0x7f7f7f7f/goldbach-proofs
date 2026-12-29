import Conjectures.TriangleLogSaving.Zn06.Box
import Conjectures.TriangleLogSaving.Zk04.Defs

/- The comparison problem uses compact probability densities, with a variable
   endpoint. Additivity of the first moment is essential. -/
noncomputable section
open MeasureTheory ZE
open scoped Real Convolution
namespace OneSide

structure Law (f : ℝ → ℝ) (R : ℝ) : Prop extends Box f R where
  pos : Causal.posSupp f
  pp : prob f

def mean (f : ℝ → ℝ) := ∫ x, x * f x
def dil (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := a * f (a*x)
def conv (f g : ℝ → ℝ) (x : ℝ) := ∫ y, f y * g (x-y)
def normed (m : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x / m

variable {R S : ℝ} {f g : ℝ → ℝ}

lemma Box.moment (hf : Box f R) : Box (fun x => x * f x) R :=
  ⟨continuous_id.mul hf.cont,fun x hx => by simp [hf.supp _ hx]⟩

lemma Law.mean_nonneg (h : Law f R) : 0 ≤ mean f := by
  refine integral_nonneg (fun x => ?_)
  rcases lt_or_ge x 0 with hx|hx
  · simp [h.pos x hx]
  exact mul_nonneg hx (h.pp.1 _)

lemma Law.mean_le (h : Law f R) : mean f ≤ R := by
  have hi := h.toBox.moment.int
  rw [mean]
  apply (integral_mono hi (h.int.const_mul R) (fun x => ?_)).trans
  · rw [integral_const_mul,h.pp.2.2,mul_one]
  · by_cases hx : R < |x|
    · simp [h.supp x hx]
    exact mul_le_mul_of_nonneg_right ((le_abs_self x).trans (le_of_not_gt hx)) (h.pp.1 x)

lemma Law.cap (h : Law f R) (z : ℂ) (hz : z.re = 0) : ‖lap f z‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le h.pp.2.1 (ae_of_all _ fun x => ?_)).trans h.pp.2.2.le
  rw [norm_mul,Complex.norm_exp,Complex.norm_of_nonneg (h.pp.1 _)]
  simp [hz]

lemma Law.bound (h : Law f R) (z : ℂ) : ‖lap f z‖ ≤ Real.exp (|z.re| * R) := by
  have hh := h.toBox.bound z
  simpa only [abs_of_nonneg (h.pp.1 _),h.pp.2.2,one_mul] using hh

lemma law_of_mass (h : Box f R) (hp : Causal.posSupp f) (hn : ∀ x, 0 ≤ f x)
    {m : ℝ} (he : (∫ x, f x) = m) (hm : 0 < m) : Law (normed m f) R := by
  have hc : Box (normed m f) R :=
    ⟨h.cont.div_const _,fun x hx => by simp [normed,h.supp x hx]⟩
  refine ⟨hc,fun x hx => by simp [normed,hp _ hx],
    fun x => div_nonneg (hn x) hm.le,hc.int,?_⟩
  unfold normed
  rw [integral_div,he,div_self hm.ne']

lemma mean_normed (m : ℝ) (f : ℝ → ℝ) : mean (normed m f) = mean f / m := by
  simp only [mean,normed, ← mul_div_assoc, integral_div]

lemma lap_normed (m : ℝ) (f : ℝ → ℝ) (z : ℂ) : lap (normed m f) z = lap f z / m := by
  simp only [lap,normed,Complex.ofReal_div,← mul_div_assoc,integral_div]

lemma Law.scale {a : ℝ} (h : Law f R) (ha : 0 < a) : Law (dil a f) (R/a) := by
  have hc : Continuous (dil a f) := continuous_const.mul (h.cont.comp (by fun_prop))
  have hs (x : ℝ) (hx : R/a < |x|) : dil a f x = 0 := by
    rw [dil,h.supp,mul_zero]
    rw [abs_mul,abs_of_pos ha,mul_comm]
    exact (div_lt_iff₀ ha).mp hx
  have hh : Box (dil a f) (R/a) := ⟨hc,hs⟩
  refine ⟨hh,fun x hx => by simp [dil,h.pos _ (mul_neg_of_pos_of_neg ha hx)],
    fun x => mul_nonneg ha.le (h.pp.1 _),hh.int,?_⟩
  unfold OneSide.dil
  rw [integral_const_mul, Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr ha),
    smul_eq_mul,h.pp.2.2,mul_one,mul_inv_cancel₀ ha.ne']

lemma mean_dil {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) : mean (dil a f) = mean f / a := by
  have he (x : ℝ) : x * dil a f x = (a*x) * f (a*x) := by unfold dil; ring
  simp_rw [mean,he]
  rw [Measure.integral_comp_mul_left (fun x => x * f x),abs_of_pos (inv_pos.mpr ha),
    smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma lap_dil {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (z : ℂ) : lap (dil a f) z = lap f (z/a) := by
  have he (x : ℝ) : Complex.exp (z*x) * (dil a f x : ℂ) =
      (a : ℂ) * (Complex.exp ((z/a)*(a*x:ℝ)) * (f (a*x) : ℂ)) := by
    rw [dil,Complex.ofReal_mul,Complex.ofReal_mul]
    have hn := Complex.ofReal_ne_zero.mpr ha.ne'
    rw [show z/(a:ℂ)*(a*x) = z*x by field_simp]
    ring
  simp_rw [lap,he]
  rw [integral_const_mul,Measure.integral_comp_mul_left
    (fun x => Complex.exp ((z/a)*(x:ℂ)) * (f x : ℂ)),abs_of_pos (inv_pos.mpr ha),Complex.real_smul,
    Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast ha.ne'),one_mul]

lemma conv_pos (hf : Causal.posSupp f) (hg : Causal.posSupp g) : Causal.posSupp (conv f g) := by
  intro x hx
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun y => ?_
  rcases lt_or_ge y 0 with hy|hy
  · simp [hf y hy]
  simp [hg (x-y) (by linarith)]

lemma Box.conv (hf : Box f R) (hg : Box g S) : Box (conv f g) (R+S) := by
  refine ⟨hg.cp.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hf.int.locallyIntegrable hg.cont,fun x hx => ?_⟩
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun y => ?_
  rcases lt_or_ge R |y| with hy|hy
  · simp [hf.supp _ hy]
  have h : S < |x-y| := by linarith [abs_sub_abs_le_abs_sub x y]
  simp [hg.supp _ h]

lemma conv_mass (hf : Integrable f) (hg : Integrable g) :
    (∫ x, conv f g x) = (∫ x, f x) * (∫ x, g x) :=
  integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hg

lemma Law.conv (hf : Law f R) (hg : Law g S) : Law (conv f g) (R+S) := by
  have hc := hf.toBox.conv hg.toBox
  refine ⟨hc,conv_pos hf.pos hg.pos,fun x =>
    integral_nonneg (fun y => mul_nonneg (hf.pp.1 _) (hg.pp.1 _)),hc.int,?_⟩
  rw [conv_mass hf.int hg.int,hf.pp.2.2,hg.pp.2.2,mul_one]

lemma lap_conv {z : ℂ}
    (hf : Integrable (fun x : ℝ => Complex.exp (z*x) * (f x : ℂ)))
    (hg : Integrable (fun x : ℝ => Complex.exp (z*x) * (g x : ℂ))) :
    lap (conv f g) z = lap f z * lap g z := by
  apply Eq.trans _ (integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hf hg)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [conv]
  rw [← integral_complex_ofReal,← integral_const_mul,convolution_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [mul_mul_mul_comm,← Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_sub]
  ring_nf

lemma mean_conv (hf : Law f R) (hg : Law g S) : mean (conv f g) = mean f + mean g := by
  let p := fun x => x*f x
  let q := fun y => y*g y
  have hp : Box p R := hf.toBox.moment
  have hq : Box q S := hg.toBox.moment
  have hl (x : ℝ) : x * conv f g x = conv p g x + conv f q x := by
    have hi : Integrable (fun y => p y * g (x-y)) := by
      have h := hp.cont
      have h' := hg.cont
      exact (show Continuous (fun y => p y * g (x-y)) by fun_prop).integrable_of_hasCompactSupport
        (compact (R := R) (by intro y hy; simp [hp.supp _ hy]))
    have hj : Integrable (fun y => f y * q (x-y)) := by
      have h := hf.cont
      have h' := hq.cont
      exact (show Continuous (fun y => f y * q (x-y)) by fun_prop).integrable_of_hasCompactSupport
        (compact (R := R) (by intro y hy; simp [hf.supp _ hy]))
    unfold conv
    rw [← integral_const_mul,← integral_add hi hj]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [p,q]; ring)
  unfold mean
  simp_rw [hl]
  rw [integral_add (hp.conv hg.toBox).int (hf.toBox.conv hq).int,
    conv_mass hp.int hg.int,conv_mass hf.int hq.int,hf.pp.2.2,hg.pp.2.2,one_mul,mul_one]

end OneSide
