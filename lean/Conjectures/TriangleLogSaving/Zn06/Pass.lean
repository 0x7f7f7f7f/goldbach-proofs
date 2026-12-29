import Conjectures.TriangleLogSaving.Zn06.Window

noncomputable section
open MeasureTheory Filter ZE Set
open scoped Real ContDiff
namespace OneSide

variable {δ T u a b R : ℝ} {n : ℕ} {f : ℝ → ℝ}

lemma inorm (y : ℝ) : ‖point 0 y‖ = |y| := by simp [point]

lemma Box.freq_cont (h : Box f R) : Continuous (fun y => lap f (point 0 y)) :=
  (continuous_iff_continuousAt.mpr (fun z => (h.analytic z).continuousAt)).comp
    (by unfold point; fun_prop : Continuous (point 0))

lemma Box.freq_moment (h : Box f R) (hd : ContDiff ℝ ∞ f) (k : ℕ) :
    Integrable (fun y => ‖lap f (point 0 y)‖ * |y|^k) := by
  obtain ⟨C,_,hc⟩ := h.rapid hd k
  obtain ⟨D,_,hd⟩ := h.rapid hd (k+2)
  apply integrable_quad (h.freq_cont.norm.mul (by fun_prop)) (C+D)
  intro y
  specialize hc (point 0 y)
  specialize hd (point 0 y)
  rw [point_re,inorm,abs_zero,zero_mul,Real.exp_zero,mul_one] at hc hd
  rw [pow_add,sq_abs,← mul_assoc] at hd
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖lap f (point 0 y)‖ * |y|^k),mul_add,mul_one]
  exact add_le_add hc hd

lemma Box.freq_int (h : Box f R) (hd : ContDiff ℝ ∞ f) :
    Integrable (fun y => lap f (point 0 y)) := by
  apply Integrable.mono' (h.freq_moment hd 0) h.freq_cont.aestronglyMeasurable
  exact ae_of_all _ fun y => by simp

lemma cut_area : (∫ y : ℝ, lap cut (point 0 y)) = ang := by
  have hc := cut.continuous
  have h := recover (g := fun x => (cut x:ℂ)) (by fun_prop) cut_box.int.ofReal
    (cut_box.freq_int cut_smooth) (fun y => by simp [lap,point]) 0
  have he : cut 0 = 1 := cut_one (by norm_num)
  simpa [he] using h

private lemma lost_area (ha : 0 < a) (y b : ℝ) :
    1 - lap (window a b) (point 0 y) =
      (∫ t in (Icc (-b) b)ᶜ, lap cut (point 0 ((y-t)/a))) / (a*(ang:ℂ)) := by
  have hi := ((cut_box.freq_int cut_smooth).comp_div ha.ne').comp_sub_left y
  have he : (∫ t : ℝ, lap cut (point 0 ((y-t)/a))) = a*(ang:ℂ) := by
    rw [integral_sub_left_eq_self (fun t : ℝ => lap cut (point 0 (t/a))) volume y,
      Measure.integral_comp_div (fun t => lap cut (point 0 t)),abs_of_pos ha,Complex.real_smul,cut_area]
  have hh := integral_add_compl (measurableSet_Icc (a := -b) (b := b)) hi
  change (∫ t in Icc (-b) b, lap cut (point 0 ((y-t)/a))) +
    (∫ t in (Icc (-b) b)ᶜ, lap cut (point 0 ((y-t)/a))) = _ at hh
  rw [he] at hh
  have hp := Complex.ofReal_ne_zero.mpr ang_pos.ne'
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [window_change ha,integral_div]
  field_simp
  linear_combination -hh

lemma passband (hd : 0 < δ) (n : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ T a, Size δ T u a n →
      ∀ y : ℝ, |y| ≤ (1-3*δ)*T →
        ‖1-lap (window a ((1-2*δ)*T)) (point 0 y)‖ ≤ 1/T^12 := by
  filter_upwards [cut_box.remote cut_smooth hd (n*12) 0,
    cut_box.remote cut_smooth hd (n*12) 2] with u h₁ h₂ T a h y hy
  let b := (1-2*δ)*T
  have ht := h.tp
  have ha := h.ap
  let S := (Icc (-b) b)ᶜ
  have hb (t : ℝ) (ht' : t ∈ S) :
      ‖lap cut (point 0 ((y-t)/a))‖ ≤ 2/T^12 * (1+((y-t)/a)^2)⁻¹ := by
    have ht'' : b < |t| := lt_of_not_ge fun hh => ht' (abs_le.mp hh)
    have hz : δ*u ≤ ‖point 0 ((y-t)/a)‖ := by
      rw [inorm,abs_div,abs_of_pos ha,le_div_iff₀ ha,mul_right_comm,mul_assoc,h.rel]
      unfold b at ht''
      linarith [abs_sub_abs_le_abs_sub t y,abs_sub_comm y t]
    have hc := h₁ _ hz
    have he := h₂ _ hz
    rw [point_re,abs_zero,zero_mul,Real.exp_zero,pow_zero,mul_one,pow_mul,← h.pow] at hc
    rw [point_re,abs_zero,zero_mul,Real.exp_zero,inorm,sq_abs,pow_mul,← h.pow] at he
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    linarith
  let H (t : ℝ) := 2/T^12 * (1+((y-t)/a)^2)⁻¹
  have hi : Integrable H :=
    ((integrable_inv_one_add_sq.comp_div ha.ne').comp_sub_left y).const_mul _
  have hv : ‖∫ t in S, lap cut (point 0 ((y-t)/a))‖ ≤ 2/T^12 * (a*π) := by
    refine (norm_integral_le_of_norm_le hi.integrableOn
      ((ae_restrict_iff' measurableSet_Icc.compl).2 (ae_of_all _ hb))).trans ?_
    apply (setIntegral_le_integral hi (ae_of_all _ (by intro t; unfold H; positivity))).trans
    unfold H
    rw [integral_const_mul,integral_sub_left_eq_self
      (fun t : ℝ => (1+(t/a)^2)⁻¹) volume y,
      Measure.integral_comp_div (fun t : ℝ => (1+t^2)⁻¹),abs_of_pos ha,smul_eq_mul,
      integral_univ_inv_one_add_sq]
  rw [lost_area ha,norm_div,norm_mul,Complex.norm_of_nonneg ha.le,
    Complex.norm_of_nonneg ang_pos.le,div_le_iff₀ (mul_pos ha ang_pos)]
  exact hv.trans_eq (by unfold ang; ring)

end OneSide
