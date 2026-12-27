import Conjectures.TriangleLogSaving.Za01.Sector.Normalize

noncomputable section
namespace ZetaWindow.Sector

private theorem normalized_large {d : ℕ} {Q : ℂ → ℂ} {C ε δ : ℝ}
    (hs : ∀ s, Q (1-s) = Q s) (hc : 0 < C)
    (hb : ∀ s : ℂ, 4 ≤ s.re →
      ‖Q s‖ ≤ C * (1+‖s‖)^d * Real.exp (4*s.im^2/s.re))
    (he : 0 < ε) (hδ : δ ≤ 1/2) (hδε : δ ≤ ε/8)
    {z : ℂ} (hz : 0 ≤ z.re) (hside : z.re ≤ δ*‖z‖) (hr : 8 ≤ ‖z‖) :
    ‖normalized d Q z‖ ≤ C * 3^d * Real.exp (ε*z.re) := by
  obtain ⟨s, eq, hre, him, hn⟩ := choose_right hs z
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hz] at hnorm
  have hx : ‖z‖ ≤ 2*s.re := by
    linarith [mul_le_mul_of_nonneg_right hδ (norm_nonneg z)]
  have hs4 : 4 ≤ s.re := by linarith
  have hden : 1+‖s‖ ≤ 3*‖1+z‖ := by
    linarith [(denominator hz).1, (denominator hz).2]
  have he' : 4*s.im^2/s.re ≤ ε*z.re := by
    rw [him, div_le_iff₀ (by linarith : 0 < s.re)]
    have hx' : 4*z.re ≤ ε*s.re := by
      linarith [mul_le_mul_of_nonneg_right hδε (norm_nonneg z),
        mul_le_mul_of_nonneg_left hx he.le]
    linarith [mul_le_mul_of_nonneg_right hx' hz]
  rw [normalized, norm_div, norm_pow, eq,
    div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one (denominator hz).1) d)]
  refine (hb s hs4).trans ?_
  calc
    _ ≤ C * (3*‖1+z‖)^d * Real.exp (ε*z.re) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hden d) hc.le)
        (Real.exp_le_exp.mpr he') (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem normalized_bounded {d : ℕ} {Q : ℂ → ℂ}
    (hd : Differentiable ℂ Q) (hs : ∀ s, Q (1-s) = Q s) (hg : growth Q)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 4 ≤ s.re →
      ‖Q s‖ ≤ C * (1+‖s‖)^d * Real.exp (4*s.im^2/s.re)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 ≤ z.re → ‖normalized d Q z‖ ≤ C := by
  obtain ⟨A, ha, hA⟩ := normalized_growth d hg
  obtain ⟨B, hb1, hB⟩ := normalized_small d hg
  obtain ⟨C, hc, hC⟩ := hb
  let M := max B (C*3^d)
  have hm : 1 ≤ M := hb1.trans (le_max_left _ _)
  refine ⟨M, lt_of_lt_of_le zero_lt_one hm, fun z hz =>
    bounded (normalized_diff d hd) ha hm hA ?_ hz⟩
  intro ε he
  let δ := min (1/2) (ε/8)
  refine ⟨δ, by unfold δ; positivity, (min_le_left _ _).trans (by norm_num), ?_⟩
  intro w hw hside
  rcases le_total ‖w‖ 8 with hr | hr
  · exact (hB w hw hr).trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (by linarith : 0 ≤ M)
        (Real.one_le_exp_iff.mpr (mul_nonneg he.le hw))))
  · exact (normalized_large hs hc hC he (min_le_left _ _) (min_le_right _ _)
      hw hside hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

theorem polynomial_bound {d : ℕ} {Q : ℂ → ℂ}
    (hd : Differentiable ℂ Q) (hs : ∀ s, Q (1-s) = Q s) (hg : growth Q)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 4 ≤ s.re →
      ‖Q s‖ ≤ C * (1+‖s‖)^d * Real.exp (4*s.im^2/s.re)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖Q (1/2+z)‖ ≤ C*(1+‖z‖)^d := by
  obtain ⟨C, hc, hC⟩ := normalized_bounded hd hs hg hb
  have right (w : ℂ) (hw : 0 ≤ w.re) : ‖Q (rotate w)‖ ≤ C*(1+‖w‖)^d := by
    have h := hC w hw
    rw [normalized, norm_div, norm_pow,
      div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one (denominator hw).1) d)] at h
    apply h.trans
    have hl : ‖1+w‖ ≤ 1+‖w‖ := by simpa only [norm_one] using norm_add_le (1:ℂ) w
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hl d) hc.le
  have both (w : ℂ) : ‖Q (rotate w)‖ ≤ C*(1+‖w‖)^d := by
    rcases le_total 0 w.re with hw | hw
    · exact right w hw
    · have h := right (-w) (by simpa using hw)
      rwa [rotate_neg, hs, norm_neg] at h
  refine ⟨C, hc, fun z => ?_⟩
  have h := both (-Complex.I*z)
  rwa [rotate, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul,
    norm_mul, norm_neg, Complex.norm_I, one_mul] at h

end ZetaWindow.Sector
