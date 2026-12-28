import Mathlib
theorem betaKernelLocalData {L g : ℂ → ℂ} {n : ℕ} {η : ℝ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0) (hη : 0 < η)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z : ℂ, dist z 1 < δ →
      L z = (z - 1) ^ n • g z ∧ ‖g z‖ ≤ 2 * ‖g 1‖ ∧
      ‖g z - g 1‖ ≤ η ∧ ContinuousAt g z := by
  have hgpos : (0 : ℝ) < ‖g 1‖ := norm_pos_iff.mpr hg1
  have hnorm_ev : ∀ᶠ z : ℂ in nhds 1, ‖g z‖ ≤ 2 * ‖g 1‖ :=
    hgana.continuousAt.norm.eventually
      (eventually_le_nhds (by linarith))
  have hdiff_ev : ∀ᶠ z : ℂ in nhds 1, ‖g z - g 1‖ ≤ η := by
    have hcont : ContinuousAt (fun z : ℂ => ‖g z - g 1‖) 1 :=
      (hgana.continuousAt.sub (continuousAt_const (y := g 1))).norm
    have hlim : Filter.Tendsto (fun z : ℂ => ‖g z - g 1‖)
        (nhds 1) (nhds 0) := by
      simpa [ContinuousAt] using hcont
    exact hlim.eventually (eventually_le_nhds hη)
  have hev : ∀ᶠ z : ℂ in nhds 1, L z = (z - 1) ^ n • g z ∧
      ‖g z‖ ≤ 2 * ‖g 1‖ ∧ ‖g z - g 1‖ ≤ η ∧ ContinuousAt g z := by
    filter_upwards [hLg, hnorm_ev, hdiff_ev,
      hgana.eventually_analyticAt] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, hz2, hz3, hz4.continuousAt⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨min δ 1, lt_min hδpos one_pos, min_le_right δ 1,
    fun z hz => hδ (lt_of_lt_of_le hz (min_le_left δ 1))⟩
theorem betaKernelIntegralLower {n k : ℕ} :
    (1 / 4 : ℝ) ^ (k + 1) * (1 / 2) ^ n ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ k * t ^ n := by
  have hcont : Continuous fun t : ℝ => (1 - t) ^ k * t ^ n := by
    fun_prop
  have hmid : ∫ t in (1 / 2 : ℝ)..(3 / 4), ((1 / 4 : ℝ) ^ k * (1 / 2) ^ n) ≤
      ∫ t in (1 / 2 : ℝ)..(3 / 4), (1 - t) ^ k * t ^ n := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      intervalIntegrable_const (hcont.intervalIntegrable _ _)
    intro t ht
    exact mul_le_mul
      (pow_le_pow_left₀ (by norm_num) (by linarith [ht.2]) k)
      (pow_le_pow_left₀ (by norm_num) (by linarith [ht.1]) n)
      (pow_nonneg (by norm_num) n)
      (pow_nonneg (by linarith [ht.2]) k)
  have hconst : ∫ t in (1 / 2 : ℝ)..(3 / 4),
      ((1 / 4 : ℝ) ^ k * (1 / 2) ^ n) =
      (1 / 4 : ℝ) ^ (k + 1) * (1 / 2) ^ n := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
    ring
  have hmono : ∫ t in (1 / 2 : ℝ)..(3 / 4), (1 - t) ^ k * t ^ n ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ k * t ^ n := by
    apply intervalIntegral.integral_mono_interval (by norm_num)
      (by norm_num) (by norm_num) _ (hcont.intervalIntegrable _ _)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc]
      with t ht
    exact mul_nonneg (pow_nonneg (by linarith [ht.2]) k)
      (pow_nonneg ht.1.le n)
  rw [hconst] at hmid
  exact le_trans hmid hmono
theorem betaKernelTendstoZero {L g : ℂ → ℂ} {n k : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (hkn : k < n) :
    Filter.Tendsto (fun r : ℝ => ((r ^ k)⁻¹ : ℝ) •
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨δ, hδpos, hδle, hδ⟩ :=
    betaKernelLocalData hgana hg1 (show (0 : ℝ) < 1 by norm_num) hLg
  refine squeeze_zero_norm' (a := fun r : ℝ => 2 * ‖g 1‖ * r) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds hδpos)] with r hrpos hrδ
    have hr0 : (0 : ℝ) < r := hrpos
    have hr1 : r ≤ 1 := le_of_lt (lt_of_lt_of_le hrδ hδle)
    have hdist : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
        dist (1 + ((r * t : ℝ) : ℂ)) 1 < δ := by
      intro t ht
      rw [dist_eq_norm]
      have h1 : (1 + ((r * t : ℝ) : ℂ)) - 1 = ((r * t : ℝ) : ℂ) := by
        simp
      rw [h1]
      have hnorm : ‖((r * t : ℝ) : ℂ)‖ = r * t := by
        simp [abs_of_nonneg hr0.le, abs_of_nonneg ht.1]
      rw [hnorm]
      calc r * t ≤ r * 1 := mul_le_mul_of_nonneg_left ht.2 hr0.le
        _ = r := mul_one r
        _ < δ := hrδ
    have hInt : ‖∫ t in (0 : ℝ)..1,
        ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ))‖ ≤
        2 * ‖g 1‖ * r ^ n := by
      refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * ‖g 1‖ * r ^ n) ?_) ?_
      · intro t ht
        rw [Set.uIoc_of_le (by norm_num)] at ht
        obtain ⟨hLz, hgz, -, -⟩ := hδ _ (hdist t ⟨ht.1.le, ht.2⟩)
        have hz1 : (1 + ((r * t : ℝ) : ℂ)) - 1 = ((r * t : ℝ) : ℂ) := by
          simp
        have hLnorm : ‖L (1 + ((r * t : ℝ) : ℂ))‖ ≤
            r ^ n * (2 * ‖g 1‖) := by
          rw [hLz, hz1, norm_smul, norm_pow]
          have hnorm : ‖((r * t : ℝ) : ℂ)‖ = r * t := by
            simp [abs_of_nonneg hr0.le, abs_of_nonneg ht.1.le]
          rw [hnorm]
          exact mul_le_mul
            (pow_le_pow_left₀ (mul_nonneg hr0.le ht.1.le)
              (by calc r * t ≤ r * 1 :=
                    mul_le_mul_of_nonneg_left ht.2 hr0.le
                _ = r := mul_one r) n)
            hgz (norm_nonneg _) (pow_nonneg hr0.le n)
        calc ‖((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ))‖
            = (1 - t) ^ k * ‖L (1 + ((r * t : ℝ) : ℂ))‖ := by
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (pow_nonneg (by linarith [ht.2]) k)]
          _ ≤ 1 * (r ^ n * (2 * ‖g 1‖)) :=
              mul_le_mul (pow_le_one₀ (by linarith [ht.2])
                (by linarith [ht.1.le])) hLnorm (norm_nonneg _)
                (by norm_num)
          _ = 2 * ‖g 1‖ * r ^ n := by ring
      · simp
    calc ‖((r ^ k)⁻¹ : ℝ) • ∫ t in (0 : ℝ)..1,
          ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ))‖
        = (r ^ k)⁻¹ * ‖∫ t in (0 : ℝ)..1,
          ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ))‖ := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
      _ ≤ (r ^ k)⁻¹ * (2 * ‖g 1‖ * r ^ n) :=
          mul_le_mul_of_nonneg_left hInt (by positivity)
      _ ≤ 2 * ‖g 1‖ * r := by
          have hsplit : r ^ n = r ^ k * r ^ (n - k) := by
            rw [← pow_add]
            congr 1
            omega
          have hle : r ^ (n - k) ≤ r := by
            calc r ^ (n - k) = r * r ^ (n - k - 1) := by
                  rw [← pow_succ']
                  congr 1
                  omega
              _ ≤ r * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr1)
                    hr0.le
              _ = r := mul_one r
          calc (r ^ k)⁻¹ * (2 * ‖g 1‖ * r ^ n)
              = 2 * ‖g 1‖ * r ^ (n - k) := by
                rw [hsplit]
                field_simp
            _ ≤ 2 * ‖g 1‖ * r :=
                mul_le_mul_of_nonneg_left hle
                  (mul_nonneg (by norm_num) (norm_nonneg _))
  · have hlim : Filter.Tendsto (fun r : ℝ => 2 * ‖g 1‖ * r)
        (nhds 0) (nhds 0) := by
      have hmul : Filter.Tendsto (fun r : ℝ => 2 * ‖g 1‖ * r)
          (nhds 0) (nhds (2 * ‖g 1‖ * 0)) :=
        Filter.Tendsto.const_mul _ continuousAt_id
      simpa using hmul
    exact hlim.mono_left nhdsWithin_le_nhds
theorem betaKernelNotTendstoZero {L g : ℂ → ℂ} {n k : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (hnk : n ≤ k) :
    ¬ Filter.Tendsto (fun r : ℝ => ((r ^ k)⁻¹ : ℝ) •
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro htend
  set b : ℝ := (1 / 4) ^ (k + 1) * (1 / 2) ^ n with hbdef
  have hbpos : (0 : ℝ) < b := by positivity
  have hgpos : (0 : ℝ) < ‖g 1‖ := norm_pos_iff.mpr hg1
  obtain ⟨δ, hδpos, hδle, hδ⟩ := betaKernelLocalData hgana hg1
    (show (0 : ℝ) < ‖g 1‖ * b / 2 by positivity) hLg
  have hbig : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖g 1‖ * b / 2 ≤ ‖((r ^ k)⁻¹ : ℝ) •
        ∫ t in (0 : ℝ)..1, ((1 - t) ^ k : ℝ) •
          L (1 + ((r * t : ℝ) : ℂ))‖ := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds hδpos)] with r hrpos hrδ
    have hr0 : (0 : ℝ) < r := hrpos
    have hr1 : r ≤ 1 := le_of_lt (lt_of_lt_of_le hrδ hδle)
    have hdist : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
        dist (1 + ((r * t : ℝ) : ℂ)) 1 < δ := by
      intro t ht
      rw [dist_eq_norm]
      have h1 : (1 + ((r * t : ℝ) : ℂ)) - 1 = ((r * t : ℝ) : ℂ) := by
        simp
      rw [h1]
      have hnorm : ‖((r * t : ℝ) : ℂ)‖ = r * t := by
        simp [abs_of_nonneg hr0.le, abs_of_nonneg ht.1]
      rw [hnorm]
      calc r * t ≤ r * 1 := mul_le_mul_of_nonneg_left ht.2 hr0.le
        _ = r := mul_one r
        _ < δ := hrδ
    have hpoint : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
        ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ)) =
          ((1 - t) ^ k * (r * t) ^ n : ℝ) • g (1 + ((r * t : ℝ) : ℂ)) := by
      intro t ht
      obtain ⟨hLz, -, -, -⟩ := hδ _ (hdist t ht)
      have hz1 : (1 + ((r * t : ℝ) : ℂ)) - 1 = ((r * t : ℝ) : ℂ) := by
        simp
      rw [hLz, hz1]
      simp only [Complex.real_smul, smul_eq_mul]
      push_cast
      ring
    have hgcont : ContinuousOn
        (fun t : ℝ => g (1 + ((r * t : ℝ) : ℂ))) (Set.Icc 0 1) := by
      intro t ht
      have hinner : ContinuousAt
          (fun t : ℝ => 1 + ((r * t : ℝ) : ℂ)) t := by fun_prop
      have hg_at : ContinuousAt g (1 + ((r * t : ℝ) : ℂ)) :=
        (hδ _ (hdist t ht)).2.2.2
      have hcomp : ContinuousAt
          (fun t : ℝ => g (1 + ((r * t : ℝ) : ℂ))) t :=
        hg_at.comp (f := fun t : ℝ => 1 + ((r * t : ℝ) : ℂ)) hinner
      exact hcomp.continuousWithinAt
    have hacont : Continuous fun t : ℝ => (1 - t) ^ k * (r * t) ^ n := by
      fun_prop
    have hint_g : IntervalIntegrable
        (fun t : ℝ => ((1 - t) ^ k * (r * t) ^ n : ℝ) •
          g (1 + ((r * t : ℝ) : ℂ)))
        MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num)]
      exact hacont.continuousOn.smul hgcont
    have hint_main : IntervalIntegrable
        (fun t : ℝ => ((1 - t) ^ k * (r * t) ^ n : ℝ) • g 1)
        MeasureTheory.volume 0 1 :=
      (hacont.smul continuous_const).intervalIntegrable 0 1
    have hIeq : (∫ t in (0 : ℝ)..1,
        ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ))) =
        ∫ t in (0 : ℝ)..1, ((1 - t) ^ k * (r * t) ^ n : ℝ) •
          g (1 + ((r * t : ℝ) : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact hpoint t ht
    have hmain_eq : (∫ t in (0 : ℝ)..1,
        ((1 - t) ^ k * (r * t) ^ n : ℝ) • g 1) =
        (r ^ n * ∫ t in (0 : ℝ)..1, (1 - t) ^ k * t ^ n) • g 1 := by
      rw [intervalIntegral.integral_smul_const]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      ring
    have hB : b ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ k * t ^ n :=
      betaKernelIntegralLower
    have hmain_norm : r ^ n * b * ‖g 1‖ ≤
        ‖∫ t in (0 : ℝ)..1,
          ((1 - t) ^ k * (r * t) ^ n : ℝ) • g 1‖ := by
      rw [hmain_eq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (pow_nonneg hr0.le n)
          (le_trans hbpos.le hB))]
      calc r ^ n * b * ‖g 1‖ = (r ^ n * b) * ‖g 1‖ := by ring
        _ ≤ (r ^ n * ∫ t in (0 : ℝ)..1, (1 - t) ^ k * t ^ n) *
            ‖g 1‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hB (pow_nonneg hr0.le n))
              (norm_nonneg _)
    have herr_eq : (∫ t in (0 : ℝ)..1,
        ((1 - t) ^ k * (r * t) ^ n : ℝ) •
          g (1 + ((r * t : ℝ) : ℂ))) -
        (∫ t in (0 : ℝ)..1,
          ((1 - t) ^ k * (r * t) ^ n : ℝ) • g 1) =
        ∫ t in (0 : ℝ)..1, ((1 - t) ^ k * (r * t) ^ n : ℝ) •
          (g (1 + ((r * t : ℝ) : ℂ)) - g 1) := by
      rw [← intervalIntegral.integral_sub hint_g hint_main]
      apply intervalIntegral.integral_congr
      intro t ht
      show ((1 - t) ^ k * (r * t) ^ n : ℝ) •
            g (1 + ((r * t : ℝ) : ℂ)) -
          ((1 - t) ^ k * (r * t) ^ n : ℝ) • g 1 =
        ((1 - t) ^ k * (r * t) ^ n : ℝ) •
          (g (1 + ((r * t : ℝ) : ℂ)) - g 1)
      rw [smul_sub]
    have herr_norm : ‖∫ t in (0 : ℝ)..1,
        ((1 - t) ^ k * (r * t) ^ n : ℝ) •
          (g (1 + ((r * t : ℝ) : ℂ)) - g 1)‖ ≤
        r ^ n * (‖g 1‖ * b / 2) := by
      refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := r ^ n * (‖g 1‖ * b / 2)) ?_) ?_
      · intro t ht
        rw [Set.uIoc_of_le (by norm_num)] at ht
        obtain ⟨-, -, hdiff, -⟩ := hδ _ (hdist t ⟨ht.1.le, ht.2⟩)
        have ha_le : (1 - t) ^ k * (r * t) ^ n ≤ r ^ n := by
          calc (1 - t) ^ k * (r * t) ^ n
              ≤ 1 * r ^ n :=
                mul_le_mul (pow_le_one₀ (by linarith [ht.2])
                  (by linarith [ht.1.le]))
                  (pow_le_pow_left₀ (mul_nonneg hr0.le ht.1.le)
                    (by calc r * t ≤ r * 1 :=
                          mul_le_mul_of_nonneg_left ht.2 hr0.le
                      _ = r := mul_one r) n)
                  (pow_nonneg (mul_nonneg hr0.le ht.1.le) n)
                  (by norm_num)
            _ = r ^ n := one_mul _
        calc ‖((1 - t) ^ k * (r * t) ^ n : ℝ) •
              (g (1 + ((r * t : ℝ) : ℂ)) - g 1)‖
            = ((1 - t) ^ k * (r * t) ^ n) *
              ‖g (1 + ((r * t : ℝ) : ℂ)) - g 1‖ := by
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg
                  (pow_nonneg (by linarith [ht.2]) k)
                  (pow_nonneg (mul_nonneg hr0.le ht.1.le) n))]
          _ ≤ r ^ n * (‖g 1‖ * b / 2) :=
              mul_le_mul ha_le hdiff (norm_nonneg _)
                (pow_nonneg hr0.le n)
      · simp
    have hI_norm : r ^ n * (‖g 1‖ * b / 2) ≤
        ‖∫ t in (0 : ℝ)..1,
          ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ))‖ := by
      have htri : ‖∫ t in (0 : ℝ)..1,
            ((1 - t) ^ k * (r * t) ^ n : ℝ) • g 1‖ ≤
          ‖∫ t in (0 : ℝ)..1,
            ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ))‖ +
          ‖∫ t in (0 : ℝ)..1,
            ((1 - t) ^ k * (r * t) ^ n : ℝ) •
              (g (1 + ((r * t : ℝ) : ℂ)) - g 1)‖ := by
        have heq : (∫ t in (0 : ℝ)..1,
              ((1 - t) ^ k * (r * t) ^ n : ℝ) • g 1) =
            (∫ t in (0 : ℝ)..1,
              ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ))) -
            (∫ t in (0 : ℝ)..1,
              ((1 - t) ^ k * (r * t) ^ n : ℝ) •
                (g (1 + ((r * t : ℝ) : ℂ)) - g 1)) := by
          rw [hIeq, ← herr_eq]
          abel
        rw [heq]
        exact norm_sub_le _ _
      have hC : (0 : ℝ) ≤ ‖g 1‖ * b / 2 := by positivity
      linarith [hmain_norm, herr_norm, htri,
        mul_nonneg (pow_nonneg hr0.le n) hC]
    calc ‖g 1‖ * b / 2
        ≤ (r ^ k)⁻¹ * (r ^ n * (‖g 1‖ * b / 2)) := by
          have hpow : r ^ k ≤ r ^ n :=
            pow_le_pow_of_le_one hr0.le hr1 hnk
          have hC : (0 : ℝ) ≤ ‖g 1‖ * b / 2 := by positivity
          have h1 : (1 : ℝ) ≤ (r ^ k)⁻¹ * r ^ n := by
            rw [← div_eq_inv_mul]
            exact one_le_div (pow_pos hr0 k) |>.mpr hpow
          calc ‖g 1‖ * b / 2 = 1 * (‖g 1‖ * b / 2) := by ring
            _ ≤ ((r ^ k)⁻¹ * r ^ n) * (‖g 1‖ * b / 2) :=
                mul_le_mul_of_nonneg_right h1 hC
            _ = (r ^ k)⁻¹ * (r ^ n * (‖g 1‖ * b / 2)) := by ring
      _ ≤ (r ^ k)⁻¹ * ‖∫ t in (0 : ℝ)..1,
            ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ))‖ :=
          mul_le_mul_of_nonneg_left hI_norm (by positivity)
      _ = ‖((r ^ k)⁻¹ : ℝ) • ∫ t in (0 : ℝ)..1,
            ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ))‖ := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
  have hsmall : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖((r ^ k)⁻¹ : ℝ) • ∫ t in (0 : ℝ)..1,
        ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ))‖ <
        ‖g 1‖ * b / 2 := by
    have hpos : (0 : ℝ) < ‖g 1‖ * b / 2 := by positivity
    exact htend.norm.eventually
      (by simpa using eventually_lt_nhds hpos)
  obtain ⟨r, hr1, hr2⟩ := (hbig.and hsmall).exists
  linarith
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedBetaKernelIntegral : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℕ, (k < Module.finrank ℤ E.toAffine.Point → Filter.Tendsto (fun r : ℝ => ((r ^ k)⁻¹ : ℝ) • ∫ t in (0 : ℝ)..1, ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧ (Module.finrank ℤ E.toAffine.Point ≤ k → ¬ Filter.Tendsto (fun r : ℝ => ((r ^ k)⁻¹ : ℝ) • ∫ t in (0 : ℝ)..1, ((1 - t) ^ k : ℝ) • L (1 + ((r * t : ℝ) : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  haveI := hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmero, hLagree, hLne, hLana,
    hcorr, L', hL'mero, hL'agree⟩ := h E
  have htop : analyticOrderAt L 1 ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hzero
    obtain ⟨w, hw1, hw2⟩ :=
      (hLne.and (hzero.filter_mono nhdsWithin_le_nhds)).exists
    exact hw1 hw2
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨g, hgana, hg1, hLg⟩ := hLana.analyticOrderAt_eq_natCast.mp hn.symm
  have hnr : n = Module.finrank ℤ E.toAffine.Point := by
    rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point)
      with hlt | heq | hgt
    · exfalso
      exact betaKernelNotTendstoZero hgana hg1 hLg le_rfl
        ((hcorr n).1 hlt)
    · exact heq
    · exfalso
      exact (hcorr (Module.finrank ℤ E.toAffine.Point)).2 le_rfl
        (betaKernelTendstoZero hgana hg1 hLg hgt)
  have hdiff_mero : MeromorphicOn (L - L') U :=
    hLmero.sub hL'mero.meromorphicOn
  have htop_s0 : meromorphicOrderAt (L - L') s0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hre_event : ∀ᶠ z : ℂ in nhds s0, 3 / 2 < z.re :=
      (Complex.continuous_re.tendsto s0).eventually (eventually_gt_nhds hs0re)
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (hUopen.mem_nhds hs0U),
      hre_event.filter_mono nhdsWithin_le_nhds] with z hzU hzre
    simp [Pi.sub_apply, hLagree z hzU hzre, hL'agree z hzre]
  have htop_1 : meromorphicOrderAt (L - L') 1 = ⊤ :=
    hdiff_mero.meromorphicOrderAt_eq_top_of_isPreconnected
      hUconn.isPreconnected hs0U h1U htop_s0
  have heq_punct : L =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] L' := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp htop_1] with z hz
    have hz' : L z - L' z = 0 := by simpa [Pi.sub_apply] using hz
    exact sub_eq_zero.mp hz'
  refine ⟨L', ⟨hL'mero, hL'agree⟩, ?_⟩
  rw [← meromorphicOrderAt_congr heq_punct, hLana.meromorphicOrderAt_eq, ← hn]
  simp [hnr]
