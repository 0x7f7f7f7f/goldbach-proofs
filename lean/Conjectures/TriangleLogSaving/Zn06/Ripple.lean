import Conjectures.TriangleLogSaving.Zn06.Shape
import Conjectures.TriangleLogSaving.Zn06.Stop

noncomputable section
open MeasureTheory Filter ZE
open scoped Real ContDiff
namespace OneSide

def residual (w k : ℝ → ℝ) (x : ℝ) := w x - conv w k x
def profile (v : ℝ → ℝ) (j : ℕ) (y : ℝ) := ‖lap v (point 0 y)‖ * (4+|y|)^j
def amp (T u : ℝ) := 1/(T*u^6)

structure Ripple (T a A : ℝ) (v : ℝ → ℝ) : Prop where
  box : Box v (2/a)
  int : Integrable (fun y => lap v (point 0 y))
  small : (∫ y, ‖lap v (point 0 y)‖) ≤ A
  third : Integrable (profile v 3)
  deriv : (∫ y, profile v 3 y) ≤ A*T^3

variable {δ T u a r R : ℝ} {n : ℕ} {g w v : ℝ → ℝ}

lemma residual_box (hw : Law w (1/a)) (ha : 0 < a) {k} (hk : Box k (1/a)) :
    Box (residual w k) (2/a) := by
  have hh := hw.toBox.conv hk
  refine ⟨hw.cont.sub hh.cont,fun x hx => ?_⟩
  rw [residual,hw.supp _ (lt_of_le_of_lt (by gcongr; norm_num) hx),
    hh.supp _ (by rwa [show 1/a+1/a = 2/a by ring]),sub_zero]

lemma lap_residual {k : ℝ → ℝ} (hw : Law w (1/a)) (hk : Box k (1/a)) (z : ℂ) :
    lap (residual w k) z = lap w z * (1-lap k z) := by
  have hi := (hw.toBox.conv hk).lap_int z
  rw [mul_one_sub,← lap_conv (hw.toBox.lap_int z) (hk.lap_int z)]
  simp only [lap,residual,Complex.ofReal_sub,mul_sub,integral_sub (hw.toBox.lap_int z) hi]

lemma residual_cap (hd : 0 < δ) (hd' : δ ≤ 1/8) (n : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ T a, Size δ T u a n →
      ∀ w : ℝ → ℝ, Shape δ r T u a g w →
      ∀ y : ℝ, ‖lap (residual w (mask δ T a)) (point 0 y)‖ ≤
        5/(T^2*u^7) * ‖lap g (point 0 (y/T))‖ := by
  filter_upwards [passband hd n] with u hp T a h w hw y
  have hu := h.up
  have ht := h.tp
  have hm : 1 ≤ u := by linarith [h.big]
  rw [lap_residual (k := mask δ T a) hw.law (window_box h.ap _) _,norm_mul,mul_comm]
  rcases le_total |y| ((1-3*δ)*T) with hy|hy
  · apply mul_le_mul ((hp T a h y hy).trans ?_) (hw.full _) (norm_nonneg _) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hh : T^2*u^7 ≤ T^2*T^7 := by have := h.ut; gcongr
    rw [← pow_add] at hh
    exact (hh.trans (pow_le_pow_right₀ (by linarith [h.ut]) (by decide : 2+7 ≤ 12))).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hb : ‖1-lap (mask δ T a) (point 0 y)‖ ≤ 5*u := by
    apply (norm_sub_le _ _).trans
    have hx := mask_bound h hd hd' (point 0 y)
    rw [point_re,abs_zero,zero_div,Real.exp_zero,mul_one] at hx
    rw [norm_one]
    linarith
  refine (mul_le_mul hb (hw.high _ hy) (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

private lemma grow_moment (j : ℕ) (hg : Law g 2) (hs : ContDiff ℝ ∞ g) :
    Integrable (profile g j) := by
  have hb := ((hg.toBox.freq_int hs).norm.add (hg.toBox.freq_moment hs j)).const_mul (8^j : ℝ)
  have hc := hg.toBox.freq_cont
  have hp : Continuous (profile g j) := by unfold profile; fun_prop
  refine hb.mono' hp.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  dsimp only [profile,Pi.add_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖lap g (point 0 y)‖ * (4+|y|)^j)]
  rcases le_total |y| 1 with hy|hy
  · have hh : (4+|y|)^j ≤ (8:ℝ)^j := by gcongr; linarith
    rw [mul_comm]
    exact mul_le_mul hh (le_add_of_nonneg_right (by positivity)) (norm_nonneg _) (by positivity)
  have hh : (4+|y|)^j ≤ (8*|y|)^j := by gcongr; linarith
  rw [mul_pow] at hh
  refine (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)

private lemma moment_at (j : ℕ) (hg : Law g 2) (hs : ContDiff ℝ ∞ g) :
    ∀ᶠ u : ℝ in atTop, ∀ T a, Size δ T u a n → ∀ v : ℝ → ℝ, Box v (2/a) →
      (∀ y : ℝ, ‖lap v (point 0 y)‖ ≤ 5/(T^2*u^7) * ‖lap g (point 0 (y/T))‖) →
      Integrable (profile v j) ∧ (∫ y, profile v j y) ≤ amp T u*T^j := by
  have hi := grow_moment j hg hs
  filter_upwards [eventually_ge_atTop (5 * ∫ y, profile g j y)] with u hu T a h v hv he
  have ht := h.tp
  have hp := h.up
  have hc := hv.freq_cont
  have hc' : Continuous (profile v j) := by unfold profile; fun_prop
  have hh := (hi.comp_div ht.ne').const_mul (5/(T^2*u^7)*T^j)
  have hb (y : ℝ) : profile v j y ≤ 5/(T^2*u^7)*T^j * profile g j (y/T) := by
    have hq : 4+|y| ≤ T*(4+|y/T|) := by
      rw [abs_div,abs_of_pos ht,mul_add,mul_div_cancel₀ _ ht.ne']
      linarith [h.ut,h.big]
    unfold profile
    refine (mul_le_mul (he y) (pow_le_pow_left₀ (by positivity) hq j)
      (by positivity) (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring
  have hj := hh.mono' hc'.aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold profile; positivity : 0 ≤ profile v j y)]
    exact hb y)
  refine ⟨hj,(integral_mono hj hh hb).trans ?_⟩
  rw [integral_const_mul,Measure.integral_comp_div (profile g j),abs_of_pos ht,smul_eq_mul,amp]
  field_simp
  exact hu

lemma ripple (hd : 0 < δ) (hd' : δ ≤ 1/8) (hg : Law g 2) (hs : ContDiff ℝ ∞ g) (n : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ T a, Size δ T u a n →
      ∀ w : ℝ → ℝ, Shape δ r T u a g w →
        Ripple T a (amp T u) (residual w (mask δ T a)) := by
  filter_upwards [residual_cap (g := g) (r := r) hd hd' n, moment_at (δ := δ) (n := n) 0 hg hs,
    moment_at (δ := δ) (n := n) 3 hg hs] with u hh h₀ h₃ T a h w hw
  have hv := residual_box hw.law h.ap (k := mask δ T a) (window_box h.ap _)
  have he := hh T a h w hw
  obtain ⟨hi,hl⟩ := h₀ T a h _ hv he
  obtain ⟨hj,hm⟩ := h₃ T a h _ hv he
  unfold profile at hi hl
  simp only [pow_zero,mul_one] at hi hl
  exact ⟨hv,(integrable_norm_iff hv.freq_cont.aestronglyMeasurable).mp hi,hl,hj,hm⟩

end OneSide
