import Conjectures.TriangleLogSaving.Zn06.Pass

noncomputable section
open MeasureTheory Filter ZE Set
open scoped Real
namespace OneSide

variable {δ T u a : ℝ} {n : ℕ}

private lemma outside (h : Size δ T u a n) (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (hu : 2/δ^2 ≤ u) (z : ℂ) (hz : (1-δ)*T ≤ |z.im|)
    {t : ℝ} (ht : t ∈ Icc (-((1-2*δ)*T)) ((1-2*δ)*T)) :
    δ*u ≤ ‖(z-point 0 t)/a‖ ∧ 1+z.im^2 ≤ T^3 * ‖(z-point 0 t)/a‖^2 := by
  have hp := h.tp
  have ha := h.ap
  have hv : 1 ≤ |z.im| := by nlinarith [h.big,h.ut]
  have hx := abs_le.mpr ht
  let w := (z-point 0 t)/a
  have hw : |z.im-t| ≤ ‖w‖*a := by
    rw [← div_le_iff₀ ha]
    apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Complex.div_ofReal_im,Complex.sub_im,point_im,abs_div,abs_of_pos ha]
  have hh := (abs_sub_abs_le_abs_sub z.im t).trans hw
  constructor
  · rw [← mul_le_mul_iff_left₀ ha,mul_right_comm,mul_assoc,h.rel]
    linarith
  have hh' : δ*|z.im| ≤ ‖w‖*T := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h.atT (norm_nonneg w))
    nlinarith [mul_nonneg (show 0 ≤ 1-δ by linarith) (sub_nonneg.mpr hz),
      mul_nonneg (sq_nonneg δ) hp.le]
  have hδ : 2 ≤ T*δ^2 := (div_le_iff₀ (by positivity)).mp (hu.trans h.ut)
  apply le_of_mul_le_mul_right _ (show 0 < δ^2 by positivity)
  calc
    _ ≤ 2*z.im^2*δ^2 := by
      gcongr
      nlinarith [sq_abs z.im]
    _ = 2*(δ*|z.im|)^2 := by rw [mul_pow,sq_abs]; ring
    _ ≤ (T*δ^2)*(‖w‖*T)^2 := by gcongr
    _ = _ := by unfold w; ring

def mask (δ T a : ℝ) := window a ((1-2*δ)*T)

theorem stopband (hd : 0 < δ) (hd' : δ ≤ 1/8) (n m : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ T a, Size δ T u a n →
      ∀ z : ℂ, (1-δ)*T ≤ |z.im| →
        ‖lap (mask δ T a) z‖ * ((1+z.im^2)^m * T^(m+10)) ≤ Real.exp (|z.re|/a) := by
  filter_upwards [cut_box.remote cut_smooth hd (n*(4*m+12)) (2*m),
    eventually_ge_atTop (2/δ^2)] with u hf hu T a h z hz
  let b := (1-2*δ)*T
  have ht := h.tp
  have ha := h.ap
  have hb : 0 ≤ b := by unfold b; nlinarith
  have ht' : 2 ≤ T := by linarith [h.big,h.ut]
  let D := (1+z.im^2)^m * T^(m+10)
  have hdv : 0 < D := by unfold D; positivity
  have hx (t : ℝ) (hbt : t ∈ Icc (-b) b) :
      ‖strip a z t‖ ≤ Real.exp (|z.re|/a) / (D*T^2) := by
    obtain ⟨h₁,h₂⟩ := outside h hd hd' hu z hz hbt
    let w := (z-point 0 t)/a
    have hh := hf _ h₁
    rw [Complex.div_ofReal_re,Complex.sub_re,point_re,sub_zero,abs_div,abs_of_pos ha,
      mul_one,pow_mul u,← h.pow] at hh
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ hh
    have hv : ‖strip a z t‖ ≤ ‖lap cut w‖ := by
      rw [strip,norm_div,norm_mul,Complex.norm_of_nonneg ha.le,Complex.norm_of_nonneg ang_pos.le]
      exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (by linarith [h.big,h.le]) ang_ge)
    rw [mul_assoc (‖lap cut _‖)]
    apply mul_le_mul hv _ (by positivity) (by positivity)
    unfold D
    calc
      _ ≤ (T^3*‖w‖^2)^m * T^(m+10) * T^2 := by gcongr
      _ = ‖w‖^(2*m) * T^(4*m+12) := by
        rw [mul_pow,← pow_mul,← pow_mul,show 4*m+12 = 3*m+(m+10)+2 by omega,
          pow_add T (3*m+(m+10)),pow_add T (3*m)]
        ring
  rw [mask,window_lap ha]
  refine (mul_le_mul_of_nonneg_right (norm_setIntegral_le_of_norm_le_const (by simp)
    hx) hdv.le).trans ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  have he : b - -b ≤ T^2 := by unfold b; nlinarith
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (show 0 ≤ Real.exp (|z.re|/a)/(D*T^2) by positivity)) hdv.le).trans
  field_simp
  exact le_rfl

lemma mask_bound (h : Size δ T u a n) (hd : 0 < δ) (hd' : δ ≤ 1/8) (z : ℂ) :
    ‖lap (mask δ T a) z‖ ≤ 4*u * Real.exp (|z.re|/a) := by
  have ht := h.tp
  have ha := h.ap
  apply (window_bd h.ap (by nlinarith : 0 ≤ (1-2*δ)*T) z).trans
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (Real.exp_pos _).le
  rw [div_le_iff₀ ha,mul_comm u,h.rel]
  nlinarith

end OneSide
