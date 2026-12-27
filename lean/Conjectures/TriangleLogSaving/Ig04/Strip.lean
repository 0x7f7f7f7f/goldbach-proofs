import Conjectures.TriangleLogSaving.Ig04.FirstRoot

noncomputable section
namespace Ig04Core
open Filter Set Metric
open scoped Topology Real ComplexConjugate NNReal

variable {r M T : ℝ} {s z : ℂ}

lemma Chamber.far (h : Chamber r M) : ∀ᶠ T : ℝ in atTop, Far r M T := by
  have ht₂ : Tendsto (fun T : ℝ => 6 * κ / T^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  have ht₃ : Tendsto (fun T : ℝ => 5 * κ / T^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0))
  have hr := h.rad
  have hp := loss_zero_pos beta_pos
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (10*M), eventually_ge_atTop (2 * π / r),
    ht₃.eventually (gt_mem_nhds (sub_pos.mpr beta_gt)),
    ht₃.eventually (gt_mem_nhds (show 0 < r / 2 by positivity)),
    ht₂.eventually (gt_mem_nhds (show (0:ℝ) < 0.1 by norm_num)),
    ht₂.eventually (gt_mem_nhds (show 0 < Ig04Core.loss β 0 / 4 by positivity)),
    ht₂.eventually (gt_mem_nhds (show 0 < Ig04Core.loss β 0 * r^2 / 16 by positivity))] with
      T hT hM h1 h2 h3 h4 h5 h6
  exact ⟨hT,hM,by rw [div_le_iff₀ hr] at h1; linarith,by linarith,h3.le,h4.le,h5.le,h6.le⟩

lemma Chamber.line_upper (h : Chamber r M) (f : Far r M T) (hx : β - 5 * κ / T^3 ≤ s.re)
    (he : 1 + seedM T s = 0) :
    line T s.re ≤ 5.5 * κ / T^2 := by
  have hu := root_left f.pos he
  have hp := f.pos
  have hmem : (s.re:ℂ) ∈ closedBall (β:ℂ) r := by
    rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith [f.depth,h.rad]
  apply (h.line_bounds f (s := s) hmem hu).2.trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show β - s.re ≤ 5 * κ / T^3 by linarith) hp.le)
    (by norm_num : (0:ℝ) ≤ 1.1)).trans_eq
  field_simp
  ring

lemma Chamber.in_ball (h : Chamber r M) (f : Far r M T)
    (hx : β - 5 * κ / T^3 ≤ s.re) (he : 1 + seedM T s = 0) :
    s ∈ closedBall (β : ℂ) r := by
  have hu := root_left f.pos he
  have hs : 0 < s.re := by linarith [f.floor]
  have hp := f.pos
  have hmem : (s.re:ℂ) ∈ closedBall (β:ℂ) r := by
    rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith [f.depth,h.rad]
  have hl : Ig04Core.loss β 0 / 2 ≤ Ig04Core.loss s.re s.im := (h.loss _ hmem).trans (loss_ge ..)
  have hbound : gap s.re s.im * s.im^2 ≤ 6 * κ / T^2 := by
    apply (mass_le hs he).trans ((h.line_upper f hx he).trans ?_)
    exact div_le_div_of_nonneg_right (by linarith [kappa_pos]) (sq_nonneg _)
  have hb : 0 < s.re^2 + s.im^2 := by positivity
  rw [gap,div_mul_eq_mul_div, div_le_iff₀ hb] at hbound
  have hb₁ := mul_le_mul_of_nonneg_right f.low (sq_nonneg s.im)
  have hb₂ : 6 * κ / T^2 * s.re^2 ≤ Ig04Core.loss β 0 * r^2 / 16 := by
    apply le_trans _ f.tiny
    exact mul_le_of_le_one_right (by have := kappa_pos; positivity) (by nlinarith [beta_lt])
  have hh : s.im^2 ≤ (r/2)^2 := by
    apply le_of_mul_le_mul_left _ (loss_zero_pos beta_pos)
    linarith only [hbound,hb₁,hb₂,mul_le_mul_of_nonneg_right hl (sq_nonneg s.im)]
  have ht : |s.im| ≤ r / 2 := by
    apply le_of_sq_le_sq _ (by linarith [h.rad])
    rwa [sq_abs]
  rw [mem_closedBall,dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_im,Complex.ofReal_re,sub_zero,
    abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith [f.depth]

lemma Chamber.angle (h : Chamber r M) (f : Far r M T)
    (hx : β - 5 * κ / T^3 ≤ s.re) (he : 1 + seedM T s = 0) :
    |s.im * T| ≤ 2.5 * π := by
  have hs : 0 < s.re := by linarith [f.floor]
  have hl := (h.close _ (h.in_ball f hx he)).1
  have hq := (mul_le_mul_of_nonneg_right hl (sq_nonneg s.im)).trans
    ((mass_le hs he).trans (h.line_upper f hx he))
  rw [le_div_iff₀ (sq_pos_of_pos f.pos), κ] at hq
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ v_pos
  linarith only [hq, mul_pos v_pos (sq_pos_of_pos Real.pi_pos)]

lemma Chamber.upper_branch (h : Chamber r M) (f : Far r M T)
    (hx : β - 5 * κ / T^3 ≤ s.re) (he : 1 + seedM T s = 0) (hi : 0 ≤ s.im) :
    node T s = s := by
  have hs : 0 < s.re := by linarith [f.floor]
  have hex : Complex.exp (expo T s) = Complex.exp (-(π * Complex.I)) := by
    rw [← seedM_exp hs, Complex.exp_neg_pi_mul_I]
    linear_combination he
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hex
  have ha := (abs_le.mp (h.angle f hx he)).2
  have hq := abs_le.mp ((Complex.abs_im_le_norm _).trans (h.low s (h.in_ball f hx he)))
  have hb := congrArg Complex.im hn
  simp only [expo,Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.sub_im,Complex.neg_im,
    Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,Complex.intCast_im,
    Complex.intCast_re,show (2:ℂ).im = 0 by simp,show (2:ℂ).re = 2 by simp] at hb
  have hz : n = 0 := by
    rcases lt_trichotomy n 0 with hl|hh|hu
    · have ht : (n:ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      exfalso
      linarith only [hb,ha,hq.1,Real.pi_pos,mul_le_mul_of_nonneg_right ht Real.pi_pos.le]
    · exact hh
    have ht : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exfalso
    linarith only [hb,hq.2,Real.pi_pos,mul_le_mul_of_nonneg_right ht Real.pi_pos.le,
      mul_nonneg hi f.pos.le]
  rw [node_eq f.pos]
  simpa [hz] using hn

lemma Chamber.deep (h : Chamber r M) (f : Far r M T)
    (hz : z ∈ closedBall (β : ℂ) r) (ez : node T z = z) : β - 2 * κ / T^3 ≤ z.re := by
  obtain ⟨he,hi,hh⟩ := h.root f hz ez
  have hp := f.pos
  have hx := root_left hp he
  have hs := (h.basic hz).1
  have hm := mass_eq hs he
  have hg := (h.close _ hz).2
  have hq : gap z.re z.im * z.im^2 ≤ 1.4 * κ / T^2 := by
    apply (mul_le_mul_of_nonneg_right hg (sq_nonneg z.im)).trans
    rw [le_div_iff₀ (sq_pos_of_pos hp),κ]
    have ht := pow_le_pow_left₀ (mul_nonneg hi.le hp.le) hh 2
    linarith only [mul_le_mul_of_nonneg_left ht v_pos.le, mul_pos v_pos (sq_pos_of_pos Real.pi_pos)]
  have he' : 0.9 ≤ Real.exp (-line T z.re) := by
    have h₀ : 1.4 * κ / T^2 ≤ 6 * κ / T^2 :=
      div_le_div_of_nonneg_right (by linarith [kappa_pos]) (sq_nonneg T)
    linarith [f.small]
  have hr := (h.line_bounds f (s := z) (h.real_mem hz) hx).1
  have hl : 0 ≤ line T z.re :=
    (mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hx) hp.le)).trans hr
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (line T z.re)) (Real.exp_pos (-line T z.re)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at ht
  have hu : 0.81 * ((β - z.re) * T) ≤ 1.4 * κ / T^2 := by
    linarith only [ht,hm,hq,hr,mul_le_mul_of_nonneg_right he' hl]
  rw [le_div_iff₀ (sq_pos_of_pos hp)] at hu
  rw [sub_le_comm,le_div_iff₀ (pow_pos hp _)]
  linarith only [hu,kappa_pos]

end Ig04Core
