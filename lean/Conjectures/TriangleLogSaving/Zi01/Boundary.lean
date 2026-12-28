import Conjectures.TriangleLogSaving.Zi01.Base

noncomputable section
open MeasureTheory Complex Filter Topology
namespace ZI

private theorem radial_sq (w : ℂ) (hw : ‖w‖ = 1) (r : ℝ) :
    r * ‖1 - w‖ ^ 2 ≤ ‖1 - (r : ℂ) * w‖ ^ 2 := by
  have hs : normSq w = 1 := by rw [← Complex.sq_norm, hw, one_pow]
  simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal,
    map_one, hs, one_mul, map_mul, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.conj_re]
  nlinarith [sq_nonneg (1 - r)]

private theorem radial_dom (w : ℂ) (hw : ‖w‖ = 1) (hne : 1 - w ≠ 0)
    (r : ℝ) (hr : 1 / 4 < r) (hr' : r < 1) :
    |Real.log ‖1 - (r : ℂ) * w‖| ≤ |Real.log ‖1 - w‖| + Real.log 2 := by
  have hpos := norm_pos_iff.mpr hne
  have hlo : ‖1 - w‖ / 2 ≤ ‖1 - (r : ℂ) * w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith [radial_sq w hw r, mul_le_mul_of_nonneg_right hr.le (sq_nonneg ‖1 - w‖)]
  have hhi : ‖1 - (r : ℂ) * w‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < r by linarith)]
    linarith
  have hhalf : 0 < ‖1 - w‖ / 2 := by positivity
  have hl := Real.log_le_log hhalf hlo
  rw [Real.log_div hpos.ne' (by norm_num)] at hl
  exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log ‖1 - w‖)],
    (Real.log_le_log (hhalf.trans_le hlo) hhi).trans (le_add_of_nonneg_left (abs_nonneg _))⟩

theorem extend (hin : ∀ (z : ℂ), ‖z‖ < 1 → ∀ (m : ℕ), 1 ≤ m → cf (L z) m = -(z^m) / (2 * (m:ℂ)))
    (z : ℂ) (hz : ‖z‖ ≤ 1)
    (hint : IntegrableOn (L z) (Set.Icc (0:ℝ) 1))
    (hne : ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1), 1 - z * e t ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) : cf (L z) m = -(z^m) / (2 * (m:ℂ)) := by
  rcases hz.eq_or_lt with hz | hz
  swap
  · exact hin z hz m hm
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, 1 / 4 < r ∧ r < 1 :=
    ((eventually_gt_nhds (show (1 / 4 : ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hrad : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝[<] 1) (𝓝 z) := by
    have h : Tendsto Complex.ofReal (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) : ℂ)) :=
      continuous_ofReal.continuousWithinAt
    simpa only [Complex.ofReal_one, one_mul] using h.mul_const z
  have hlim : Tendsto (fun r : ℝ => cf (L ((r : ℂ) * z)) m) (𝓝[<] 1)
      (𝓝 (cf (L z) m)) := by
    unfold cf
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => ‖L z t‖ + Real.log 2) ?_ ?_ ?_ ?_
    · filter_upwards with r
      have hmeas : Measurable (L ((r : ℂ) * z)) :=
        (continuous_const.sub (continuous_const.mul e_cont)).norm.measurable.log
      exact ((continuous_ofReal.measurable.comp hmeas).mul
        (e_cont.comp (continuous_const.mul continuous_id')).measurable).aestronglyMeasurable
    · filter_upwards [hr] with r h
      filter_upwards [hne] with t ht
      simp only [norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, L, mul_assoc]
      exact radial_dom (z * e t) (by rw [norm_mul, hz, e_norm, mul_one]) ht r h.1 h.2
    · exact hint.norm.add (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := Real.log 2))
    · filter_upwards [hne] with t ht
      have htend := (tendsto_const_nhds.sub (hrad.mul_const (e t))).norm.log
        (norm_ne_zero_iff.mpr ht)
      exact (continuous_ofReal.continuousAt.tendsto.comp htend).mul_const _
  refine tendsto_nhds_unique hlim ?_
  refine (((hrad.pow m).neg).div_const (2 * (m : ℂ))).congr' ?_
  filter_upwards [hr] with r h
  refine (hin _ ?_ m hm).symm
  rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
    (show 0 < r from lt_trans (by norm_num) h.1)]
  exact h.2

end ZI
