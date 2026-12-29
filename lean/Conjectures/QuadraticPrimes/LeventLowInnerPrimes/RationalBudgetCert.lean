import Mathlib

noncomputable section

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

/-
  Pure rational and real constant certificates for Path B of QP-0038
  (R4 equations (47)-(52) plus fixed-parameter margin eta = 10^-9 from Minor #5).
  Zero community dependencies; uses only Mathlib.
-/

/-- Partial sum L_6(z) = 2 * sum_{j=0}^5 z^(2j+1) / (2j+1) for log((1+z)/(1-z)). -/
def logSeriesSix (z : ℝ) : ℝ :=
  2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7 + z ^ 9 / 9 + z ^ 11 / 11)

/-- Elementary derivative identity for log((1+z)/(1-z)) - L_6(z). -/
lemma hasDerivAt_logRatio_sub_series (z : ℝ) (hz : |z| < 1) :
    HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t)) - logSeriesSix t)
      (2 * z ^ 12 / (1 - z ^ 2)) z := by
  have h1 : 0 < 1 + z := by linarith [(abs_lt.mp hz).1]
  have h2 : 0 < 1 - z := by linarith [(abs_lt.mp hz).2]
  have hne : 1 - z ^ 2 ≠ 0 := by
    have : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [this]
    exact mul_ne_zero h2.ne' h1.ne'
  have h12 : (1 + z) / (1 - z) ≠ 0 := div_ne_zero h1.ne' h2.ne'
  have hd_ratio : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t)) (2 / (1 - z) ^ 2) z := by
    have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 z := (hasDerivAt_id z).const_add 1
    have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := (hasDerivAt_id z).const_sub 1
    have hd := hnum.div hden h2.ne'
    have hval : (1 * (1 - z) - (1 + z) * (-1)) / (1 - z) ^ 2 = 2 / (1 - z) ^ 2 := by ring
    rwa [hval] at hd
  have hd_log : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - z ^ 2)) z := by
    have hd := hd_ratio.log h12
    have hval : 2 / (1 - z) ^ 2 / ((1 + z) / (1 - z)) = 2 / (1 - z ^ 2) := by
      field_simp [h1.ne', h2.ne', hne]
      ring
    rwa [hval] at hd
  have hd_ser : HasDerivAt logSeriesSix
      (2 * (1 + z ^ 2 + z ^ 4 + z ^ 6 + z ^ 8 + z ^ 10)) z := by
    unfold logSeriesSix
    have h1' : HasDerivAt (fun t : ℝ => t) 1 z := hasDerivAt_id z
    have h3' : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (z ^ 2) z := by
      simpa [mul_div_assoc] using (hasDerivAt_pow 3 z).div_const (3 : ℝ)
    have h5' : HasDerivAt (fun t : ℝ => t ^ 5 / 5) (z ^ 4) z := by
      simpa [mul_div_assoc] using (hasDerivAt_pow 5 z).div_const (5 : ℝ)
    have h7' : HasDerivAt (fun t : ℝ => t ^ 7 / 7) (z ^ 6) z := by
      simpa [mul_div_assoc] using (hasDerivAt_pow 7 z).div_const (7 : ℝ)
    have h9' : HasDerivAt (fun t : ℝ => t ^ 9 / 9) (z ^ 8) z := by
      simpa [mul_div_assoc] using (hasDerivAt_pow 9 z).div_const (9 : ℝ)
    have h11' : HasDerivAt (fun t : ℝ => t ^ 11 / 11) (z ^ 10) z := by
      simpa [mul_div_assoc] using (hasDerivAt_pow 11 z).div_const (11 : ℝ)
    exact (((((h1'.add h3').add h5').add h7').add h9').add h11').const_mul 2
  have hd := hd_log.sub hd_ser
  have hval : 2 / (1 - z ^ 2) - 2 * (1 + z ^ 2 + z ^ 4 + z ^ 6 + z ^ 8 + z ^ 10)
      = 2 * z ^ 12 / (1 - z ^ 2) := by
    field_simp [hne]
    ring
  rwa [hval] at hd

/-- Lower bound: L_6(z) <= log((1+z)/(1-z)) for 0 <= z < 1. -/
theorem logSeriesSix_le_logRatio {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    logSeriesSix z ≤ Real.log ((1 + z) / (1 - z)) := by
  let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - logSeriesSix t
  have hmono : MonotoneOn g (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · intro t ht
      have hlt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hasDerivAt_logRatio_sub_series t hlt).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hasDerivAt_logRatio_sub_series t hlt).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [(hasDerivAt_logRatio_sub_series t hlt).deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
  have hg0 : g 0 = 0 := by
    simp [g, logSeriesSix]
  have hle := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  rw [hg0] at hle
  linarith

/-- Upper bound: log((1+z)/(1-z)) <= L_6(z) + 2 z^13 / (13 (1 - z^2)) for 0 <= z < 1. -/
theorem logRatio_le_logSeriesSix_add_tail {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Real.log ((1 + z) / (1 - z)) ≤ logSeriesSix z + 2 * z ^ 13 / (13 * (1 - z ^ 2)) := by
  let h : ℝ → ℝ := fun t =>
    logSeriesSix t + 2 * t ^ 13 / (13 * (1 - z ^ 2)) - Real.log ((1 + t) / (1 - t))
  have hdenz : 0 < 1 - z ^ 2 := by nlinarith
  have hd_h : ∀ t : ℝ, |t| < 1 →
      HasDerivAt h (2 * t ^ 12 / (1 - z ^ 2) - 2 * t ^ 12 / (1 - t ^ 2)) t := by
    intro t hlt
    have hd1 := hasDerivAt_logRatio_sub_series t hlt
    have hd2 : HasDerivAt (fun s : ℝ => 2 * s ^ 13 / (13 * (1 - z ^ 2)))
        (2 * t ^ 12 / (1 - z ^ 2)) t := by
      have hd := ((hasDerivAt_pow 13 t).const_mul (2 : ℝ)).div_const (13 * (1 - z ^ 2))
      exact hd.congr_deriv (by push_cast; field_simp [hdenz.ne'])
    have hfun : h = fun s => 2 * s ^ 13 / (13 * (1 - z ^ 2)) - (Real.log ((1 + s) / (1 - s)) - logSeriesSix s) := by
      ext s
      simp only [h]
      ring
    rw [hfun]
    exact hd2.sub hd1
  have hmono : MonotoneOn h (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · intro t ht
      have hlt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hd_h t hlt).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hd_h t hlt).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [(hd_h t hlt).deriv]
      have hle_den : 1 - z ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hnum : 0 ≤ 2 * t ^ 12 := by positivity
      have hdiv : 2 * t ^ 12 / (1 - t ^ 2) ≤ 2 * t ^ 12 / (1 - z ^ 2) :=
        div_le_div_of_nonneg_left hnum hdenz hle_den
      linarith
  have hh0 : h 0 = 0 := by
    simp [h, logSeriesSix]
  have hle := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  rw [hh0] at hle
  linarith

/-- Explicit upper bound for log(9/5) using z = 2/7. -/
theorem log_nine_fifths_le :
    Real.log (9 / 5 : ℝ) ≤ logSeriesSix (2 / 7) + 2 * (2 / 7 : ℝ) ^ 13 / (13 * (1 - (2 / 7 : ℝ) ^ 2)) := by
  have hrat : (9 / 5 : ℝ) = (1 + (2 / 7 : ℝ)) / (1 - (2 / 7 : ℝ)) := by norm_num
  rw [hrat]
  exact logRatio_le_logSeriesSix_add_tail (by norm_num) (by norm_num)

/-- Explicit lower bound for log(5/3) using z = 1/4. -/
theorem logSeriesSix_quarter_le_log_five_thirds :
    logSeriesSix (1 / 4) ≤ Real.log (5 / 3 : ℝ) := by
  have hrat : (5 / 3 : ℝ) = (1 + (1 / 4 : ℝ)) / (1 - (1 / 4 : ℝ)) := by norm_num
  rw [hrat]
  exact logSeriesSix_le_logRatio (by norm_num) (by norm_num)

/-- Explicit upper bound log 2 < 7/10 using z = 1/3. -/
theorem log_two_lt_seven_tenths : Real.log (2 : ℝ) < 7 / 10 := by
  have hrat : (2 : ℝ) = (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) := by norm_num
  have hup := logRatio_le_logSeriesSix_add_tail (z := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  rw [← hrat] at hup
  have hnum : logSeriesSix (1 / 3) + 2 * (1 / 3 : ℝ) ^ 13 / (13 * (1 - (1 / 3 : ℝ) ^ 2)) < 7 / 10 := by
    unfold logSeriesSix
    norm_num
  linarith

/-- R4 Eq. (47): Semiprime model integral E_2 < 11126/100000. -/
theorem E2_exact_lt_rational :
    (9 / 20 : ℝ) * Real.log (9 / 5 : ℝ) + (3 / 10 : ℝ) * Real.log (3 / 5 : ℝ) < 11126 / 100000 := by
  have hneg : Real.log (3 / 5 : ℝ) = -Real.log (5 / 3 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  rw [hneg]
  have h1 := log_nine_fifths_le
  have h2 := logSeriesSix_quarter_le_log_five_thirds
  have h3 : (9 / 20 : ℝ) * (logSeriesSix (2 / 7) + 2 * (2 / 7 : ℝ) ^ 13 / (13 * (1 - (2 / 7 : ℝ) ^ 2)))
      - (3 / 10 : ℝ) * logSeriesSix (1 / 4) < 11126 / 100000 := by
    unfold logSeriesSix
    norm_num
  linarith

/-- R4 Eq. (48): Density bound (1+a)/(3 a (1/2 - a)^2) <= 23 on [1/8, 1/5]. -/
theorem E3_integrand_le_23 {a : ℝ} (ha1 : 1 / 8 ≤ a) (ha2 : a ≤ 1 / 5) :
    (1 + a) / (3 * a * (1 / 2 - a) ^ 2) ≤ 23 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < 1 / 2 - a := by linarith
  have hden : 0 < 3 * a * (1 / 2 - a) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have hpoly : 0 ≤ 69 * a * (1 / 2 - a) ^ 2 - (1 + a) := by
    have hfac : 69 * a * (1 / 2 - a) ^ 2 - (1 + a)
        = (a - 1 / 8) * (1 / 5 - a) * (69 * (27 / 40 - a))
          + (1 / 5 - a) * (45 / 512) / (3 / 40)
          + (a - 1 / 8) * (21 / 500) / (3 / 40) := by
      ring
    rw [hfac]
    have h1 : 0 ≤ a - 1 / 8 := by linarith
    have h2 : 0 ≤ 1 / 5 - a := by linarith
    have h3 : 0 ≤ 69 * (27 / 40 - a) := by linarith
    positivity
  linarith

/-- R4 Eq. (48) integral value: (23/12) * integral_{1/8}^{1/5} (4a - 1/2)^2 da = 69/16000. -/
theorem E3_integral_bound_value :
    (23 / 12 : ℝ) * (∫ a in (1 / 8 : ℝ)..(1 / 5 : ℝ), (4 * a - 1 / 2) ^ 2) = 69 / 16000 := by
  have hderiv : ∀ a ∈ Set.uIcc (1 / 8 : ℝ) (1 / 5 : ℝ),
      HasDerivAt (fun t : ℝ => (4 * t - 1 / 2) ^ 3 / 12) ((4 * a - 1 / 2) ^ 2) a := by
    intro a _
    have hlin : HasDerivAt (fun t : ℝ => 4 * t - 1 / 2) 4 a := by
      have h1 : HasDerivAt (fun t : ℝ => 4 * t) (4 * 1) a := (hasDerivAt_id a).const_mul 4
      have h2 := h1.sub_const (1 / 2 : ℝ)
      simpa using h2
    have hpow : HasDerivAt (fun t : ℝ => (4 * t - 1 / 2) ^ 3 / 12)
        (((3 : ℕ) : ℝ) * (4 * a - 1 / 2) ^ (3 - 1) * 4 / 12) a := (hlin.pow 3).div_const (12 : ℝ)
    exact hpow.congr_deriv (by push_cast; ring)
  have hint : IntervalIntegrable (fun a : ℝ => (4 * a - 1 / 2) ^ 2) MeasureTheory.volume (1 / 8) (1 / 5) :=
    ((continuous_const.mul continuous_id).sub continuous_const |>.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- R4 Sec. 6.4 convexity bound: s(a) = log(a / (1/2 - 2a)) <= (7/10) * 30 * (a - 1/6) on [1/6, 1/5]. -/
theorem medium_log_ratio_le_linear {a : ℝ} (ha1 : 1 / 6 ≤ a) (ha2 : a ≤ 1 / 5) :
    Real.log (a / (1 / 2 - 2 * a)) ≤ (7 / 10 : ℝ) * (30 * (a - 1 / 6)) := by
  have hconv : ConvexOn ℝ (Set.Icc (1 / 6 : ℝ) (1 / 5 : ℝ))
      (fun t : ℝ => Real.log (t / (1 / 2 - 2 * t))) := by
    have hd1 : ∀ t ∈ Set.Icc (1 / 6 : ℝ) (1 / 5 : ℝ),
        HasDerivAt (fun u : ℝ => Real.log (u / (1 / 2 - 2 * u)))
          (1 / t + 2 / (1 / 2 - 2 * t)) t := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hd0 : 0 < 1 / 2 - 2 * t := by linarith [ht.2]
      have hden : HasDerivAt (fun u : ℝ => 1 / 2 - 2 * u) (-2) t := by
        have h1 : HasDerivAt (fun u : ℝ => 2 * u) (2 * 1) t := (hasDerivAt_id t).const_mul 2
        have h2 := h1.const_sub (1 / 2 : ℝ)
        simpa using h2
      have hq : HasDerivAt (fun u : ℝ => u / (1 / 2 - 2 * u))
          ((1 / 2) / (1 / 2 - 2 * t) ^ 2) t := by
        have hd : HasDerivAt (fun u : ℝ => u / (1 / 2 - 2 * u))
            ((1 * (1 / 2 - 2 * t) - t * (-2)) / (1 / 2 - 2 * t) ^ 2) t :=
          (hasDerivAt_id t).div hden hd0.ne'
        exact hd.congr_deriv (by ring)
      have hlog := hq.log (div_pos ht0 hd0).ne'
      have hval : (1 / 2) / (1 / 2 - 2 * t) ^ 2 / (t / (1 / 2 - 2 * t)) = 1 / t + 2 / (1 / 2 - 2 * t) := by
        have hmul : (1 / 2) / (1 / 2 - 2 * t) ^ 2 / (t / (1 / 2 - 2 * t))
            = (1 / 2) / (t * (1 / 2 - 2 * t)) := by
          field_simp [ht0.ne', hd0.ne']
        rw [hmul, div_add_div _ _ ht0.ne' hd0.ne']
        congr 1
        ring
      exact hlog.congr_deriv hval
    have hd2_at : ∀ t ∈ Set.Ioo (1 / 6 : ℝ) (1 / 5 : ℝ),
        HasDerivAt (deriv (fun u : ℝ => Real.log (u / (1 / 2 - 2 * u))))
          (-1 / t ^ 2 + 4 / (1 / 2 - 2 * t) ^ 2) t := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hd0 : 0 < 1 / 2 - 2 * t := by linarith [ht.2]
      have heq : deriv (fun u : ℝ => Real.log (u / (1 / 2 - 2 * u))) =ᶠ[nhds t]
          fun u : ℝ => 1 / u + 2 / (1 / 2 - 2 * u) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
        exact (hd1 u ⟨hu.1.le, hu.2.le⟩).deriv
      have hA : HasDerivAt (fun u : ℝ => 1 / u) (-1 / t ^ 2) t := by
        have hinv := hasDerivAt_inv ht0.ne'
        have hfun : (fun u : ℝ => 1 / u) = fun u => u⁻¹ := by ext u; simp [one_div]
        rw [hfun]
        have hval : -(t ^ 2)⁻¹ = -1 / t ^ 2 := by ring
        rwa [hval] at hinv
      have hB : HasDerivAt (fun u : ℝ => 2 / (1 / 2 - 2 * u)) (4 / (1 / 2 - 2 * t) ^ 2) t := by
        have hden : HasDerivAt (fun u : ℝ => 1 / 2 - 2 * u) (-2) t := by
          have h1 : HasDerivAt (fun u : ℝ => 2 * u) (2 * 1) t := (hasDerivAt_id t).const_mul 2
          have h2 := h1.const_sub (1 / 2 : ℝ)
          simpa using h2
        have hinv := (hden.inv hd0.ne').const_mul (2 : ℝ)
        have hfun : (fun u : ℝ => 2 / (1 / 2 - 2 * u)) = fun u => 2 * (1 / 2 - 2 * u)⁻¹ := by
          ext u
          simp [div_eq_mul_inv]
        rw [hfun]
        have hval : 2 * (- -2 / (1 / 2 - 2 * t) ^ 2) = 4 / (1 / 2 - 2 * t) ^ 2 := by ring
        rwa [hval] at hinv
      exact (hA.add hB).congr_of_eventuallyEq heq
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · intro t ht
      exact (hd1 t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd1 t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd2_at t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      change 0 ≤ deriv (deriv (fun u : ℝ => Real.log (u / (1 / 2 - 2 * u)))) t
      rw [(hd2_at t ht).deriv]
      have ht0 : 0 < t := by linarith [ht.1]
      have hd0 : 0 < 1 / 2 - 2 * t := by linarith [ht.2]
      have hcmp : 1 / 2 - 2 * t ≤ 2 * t := by linarith [ht.1]
      have hsq : (1 / 2 - 2 * t) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
      have hpos1 : 0 < t ^ 2 := by positivity
      have hpos2 : 0 < (1 / 2 - 2 * t) ^ 2 := by positivity
      have hdiv : 1 / t ^ 2 ≤ 4 / (1 / 2 - 2 * t) ^ 2 := by
        rw [div_le_div_iff₀ hpos1 hpos2]
        nlinarith
      rw [neg_div]
      linarith
  let z : ℝ := 30 * (a - 1 / 6)
  have hz0 : 0 ≤ z := by simp only [z]; linarith
  have hz1 : z ≤ 1 := by simp only [z]; linarith
  have ha_comb : (1 - z) * (1 / 6 : ℝ) + z * (1 / 5 : ℝ) = a := by
    simp only [z]
    ring
  have hsec := hconv.2 (show (1 / 6 : ℝ) ∈ Set.Icc (1 / 6) (1 / 5) by norm_num)
    (show (1 / 5 : ℝ) ∈ Set.Icc (1 / 6) (1 / 5) by norm_num)
    (show (0 : ℝ) ≤ 1 - z by linarith) hz0 (show (1 - z) + z = 1 by ring)
  simp only [smul_eq_mul] at hsec
  rw [ha_comb] at hsec
  have hleft : Real.log ((1 / 6 : ℝ) / (1 / 2 - 2 * (1 / 6 : ℝ))) = 0 := by
    have : (1 / 6 : ℝ) / (1 / 2 - 2 * (1 / 6 : ℝ)) = 1 := by norm_num
    rw [this, Real.log_one]
  have hright : Real.log ((1 / 5 : ℝ) / (1 / 2 - 2 * (1 / 5 : ℝ))) = Real.log 2 := by
    congr 1
    norm_num
  rw [hleft, hright, mul_zero, zero_add] at hsec
  have hlog2 := log_two_lt_seven_tenths.le
  have hmul : z * Real.log 2 ≤ z * (7 / 10 : ℝ) := mul_le_mul_of_nonneg_left hlog2 hz0
  linarith

/-- R4 Eq. (51) rational constant Em = 11259661 / 3715200000. -/
def EmRational : ℝ := 11259661 / 3715200000

theorem EmRational_eq :
    (1 / 30 : ℝ) * (4 * ((7 / 10 : ℝ) ^ 3 / 24 + (7 / 10 : ℝ) ^ 4 / (40 * (1 - 7 / 25)))
      + 15 * (7 / 10 : ℝ) ^ 6 / (720 * 7 * (1 - 7 / 50))) = EmRational := by
  unfold EmRational
  norm_num

/-- R4 Eq. (52) combined upper bound with Minor #5 fixed eta = 10^-9 margin. -/
def fixedEtaValue : ℝ := 1 / 1000000000

theorem fixedEta_model_cost_lt :
    (3520 : ℝ) * (Real.exp 1) ^ 3 * fixedEtaValue < 1 / 10000 := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hcube : (Real.exp 1) ^ 3 < 27 := by
    calc (Real.exp 1) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ he he0 (by norm_num)
      _ = 27 := by norm_num
  unfold fixedEtaValue
  nlinarith

theorem pathB_total_budget_lt_three_twentyfifths :
    (11126 / 100000 : ℝ) + (69 / 16000 : ℝ) + EmRational + (1 / 10000 : ℝ) < 3 / 25 := by
  unfold EmRational
  norm_num

theorem pathB_total_with_margin_gap :
    (11126 / 100000 : ℝ) + (69 / 16000 : ℝ) + EmRational + (1 / 10000 : ℝ) + (1 / 1000 : ℝ) < 3 / 25 := by
  unfold EmRational
  norm_num

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes
