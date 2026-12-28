import Mathlib

theorem auxCvM {f φ : ℝ → ℝ} {n : ℕ} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hφ : ContinuousOn φ (Set.Icc 0 δ)) (hφ0 : φ 0 = c)
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ δ → f u = u ^ n * φ u) :
    Filter.Tendsto (fun r : ℝ =>
      ∫ t in (0 : ℝ)..(1 : ℝ),
        ((∫ u in (0 : ℝ)..(r * t), f u) / (∫ u in (0 : ℝ)..r, f u) - t) ^ 2)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (1 / 3 - 2 / ((n : ℝ) + 3) + 1 / (2 * (n : ℝ) + 3))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := min (1 / 4) (ε / 64) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hηε : η ≤ ε / 64 := min_le_right _ _
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousWithinAt_iff.mp
    (hφ 0 ⟨le_rfl, hδ.le⟩) (η * c) (mul_pos hη hc)
  refine ⟨min δ δ₁, lt_min hδ hδ₁, ?_⟩
  intro r hr hdist
  have hrpos : 0 < r := hr
  have hrlt : r < min δ δ₁ := by
    have h : dist r 0 = r := by simp [abs_of_pos hrpos]
    rw [h] at hdist
    exact hdist
  have hrδ : r < δ := lt_of_lt_of_le hrlt (min_le_left δ δ₁)
  have hrδ₁ : r < δ₁ := lt_of_lt_of_le hrlt (min_le_right δ δ₁)
  have hφbound : ∀ u ∈ Set.Icc (0 : ℝ) r,
      (1 - η) * c ≤ φ u ∧ φ u ≤ (1 + η) * c := by
    intro u hu
    have huδ : u ∈ Set.Icc (0 : ℝ) δ :=
      ⟨hu.1, le_of_lt (lt_of_le_of_lt hu.2 hrδ)⟩
    have hdistu : dist u 0 < δ₁ := by
      have h : dist u 0 = u := by simp [abs_of_nonneg hu.1]
      rw [h]
      exact lt_of_le_of_lt hu.2 hrδ₁
    have h := hδ₁' huδ hdistu
    rw [hφ0, dist_eq_norm, Real.norm_eq_abs] at h
    have h' := abs_le.mp h.le
    constructor <;> linarith [h'.1, h'.2]
  have hfcont : ContinuousOn f (Set.Icc 0 r) := by
    refine ContinuousOn.congr (f := fun u : ℝ => u ^ n * φ u) ?_ ?_
    · exact (continuous_pow n).continuousOn.mul
        (hφ.mono (Set.Icc_subset_Icc le_rfl hrδ.le))
    · intro u hu
      exact hf u hu.1 (le_of_lt (lt_of_le_of_lt hu.2 hrδ))
  have hInt : ∀ x : ℝ, 0 ≤ x → x ≤ r →
      ((1 - η) * c) * (x ^ (n + 1) / ((n : ℝ) + 1)) ≤
        ∫ u in (0 : ℝ)..x, f u ∧
      (∫ u in (0 : ℝ)..x, f u) ≤
        ((1 + η) * c) * (x ^ (n + 1) / ((n : ℝ) + 1)) := by
    intro x hx0 hxr
    have hfInt : IntervalIntegrable f MeasureTheory.volume 0 x := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hx0]
      exact hfcont.mono (Set.Icc_subset_Icc le_rfl hxr)
    have hpowInt : ∀ k : ℝ, IntervalIntegrable (fun u : ℝ => k * u ^ n)
        MeasureTheory.volume 0 x := fun k =>
      (continuousOn_const.mul (continuous_pow n).continuousOn).intervalIntegrable
    have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) x,
        ((1 - η) * c) * u ^ n ≤ f u ∧ f u ≤ ((1 + η) * c) * u ^ n := by
      intro u hu
      have hur : u ∈ Set.Icc (0 : ℝ) r := ⟨hu.1, le_trans hu.2 hxr⟩
      rw [hf u hu.1 (le_of_lt (lt_of_le_of_lt hur.2 hrδ))]
      constructor
      · have h := mul_le_mul_of_nonneg_left (hφbound u hur).1
          (pow_nonneg hu.1 n)
        have e : ((1 - η) * c) * u ^ n = u ^ n * ((1 - η) * c) := by ring
        rw [e]
        exact h
      · have h := mul_le_mul_of_nonneg_left (hφbound u hur).2
          (pow_nonneg hu.1 n)
        have e : ((1 + η) * c) * u ^ n = u ^ n * ((1 + η) * c) := by ring
        rw [e]
        exact h
    constructor
    · calc ((1 - η) * c) * (x ^ (n + 1) / ((n : ℝ) + 1))
          = ∫ u in (0 : ℝ)..x, ((1 - η) * c) * u ^ n := by
            rw [intervalIntegral.integral_const_mul, integral_pow]
            simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
        _ ≤ ∫ u in (0 : ℝ)..x, f u := by
            apply intervalIntegral.integral_mono_on hx0 (hpowInt _) hfInt
            intro u hu
            exact (hpoint u hu).1
    · calc (∫ u in (0 : ℝ)..x, f u)
          ≤ ∫ u in (0 : ℝ)..x, ((1 + η) * c) * u ^ n := by
            apply intervalIntegral.integral_mono_on hx0 hfInt (hpowInt _)
            intro u hu
            exact (hpoint u hu).2
        _ = ((1 + η) * c) * (x ^ (n + 1) / ((n : ℝ) + 1)) := by
            rw [intervalIntegral.integral_const_mul, integral_pow]
            simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
  obtain ⟨hMlo, hMhi⟩ := hInt r hrpos.le le_rfl
  have hMpos : 0 < ∫ u in (0 : ℝ)..r, f u := by
    apply lt_of_lt_of_le _ hMlo
    apply mul_pos
    · apply mul_pos _ hc
      linarith [hη4]
    · apply div_pos (pow_pos hrpos _) (by positivity)
  have hFbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - 3 * η) * t ^ (n + 1) ≤
        (∫ u in (0 : ℝ)..(r * t), f u) / (∫ u in (0 : ℝ)..r, f u) ∧
      (∫ u in (0 : ℝ)..(r * t), f u) / (∫ u in (0 : ℝ)..r, f u) ≤
        (1 + 3 * η) * t ^ (n + 1) := by
    intro t ht
    have hrt0 : 0 ≤ r * t := mul_nonneg hrpos.le ht.1
    have hrtr : r * t ≤ r := by
      have h := mul_le_mul_of_nonneg_left ht.2 hrpos.le
      rwa [mul_one] at h
    obtain ⟨hAlo, hAhi⟩ := hInt (r * t) hrt0 hrtr
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hcne : c ≠ 0 := ne_of_gt hc
    have hrpow : r ^ (n + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hrpos)
    have h1η : (1 : ℝ) - η ≠ 0 := by linarith [hη4]
    have h1η' : (1 : ℝ) + η ≠ 0 := by linarith [hη]
    have hMlo_pos : 0 < ((1 - η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1)) := by
      apply mul_pos
      · apply mul_pos _ hc
        linarith [hη4]
      · apply div_pos (pow_pos hrpos _) (by positivity)
    have hMhi_pos : 0 < ((1 + η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1)) := by
      apply mul_pos
      · apply mul_pos _ hc
        linarith [hη]
      · apply div_pos (pow_pos hrpos _) (by positivity)
    have hAlo_nonneg :
        0 ≤ ((1 - η) * c) * ((r * t) ^ (n + 1) / ((n : ℝ) + 1)) := by
      apply mul_nonneg
      · apply mul_nonneg _ hc.le
        linarith [hη4]
      · apply div_nonneg (pow_nonneg hrt0 _) (by positivity)
    have hAhi_nonneg :
        0 ≤ ((1 + η) * c) * ((r * t) ^ (n + 1) / ((n : ℝ) + 1)) := by
      apply mul_nonneg
      · apply mul_nonneg _ hc.le
        linarith [hη]
      · apply div_nonneg (pow_nonneg hrt0 _) (by positivity)
    have hlow1 : (((1 - η) * c) * ((r * t) ^ (n + 1) / ((n : ℝ) + 1))) /
        (((1 + η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1))) ≤
        (∫ u in (0 : ℝ)..(r * t), f u) / (∫ u in (0 : ℝ)..r, f u) := by
      rw [le_div_iff₀ hMpos, div_mul_eq_mul_div, div_le_iff₀ hMhi_pos]
      calc (((1 - η) * c) * ((r * t) ^ (n + 1) / ((n : ℝ) + 1))) *
            (∫ u in (0 : ℝ)..r, f u)
          ≤ (((1 - η) * c) * ((r * t) ^ (n + 1) / ((n : ℝ) + 1))) *
            (((1 + η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hMhi hAlo_nonneg
        _ ≤ (∫ u in (0 : ℝ)..(r * t), f u) *
            (((1 + η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hAlo hMhi_pos.le
    have hhigh1 : (∫ u in (0 : ℝ)..(r * t), f u) /
        (∫ u in (0 : ℝ)..r, f u) ≤
        (((1 + η) * c) * ((r * t) ^ (n + 1) / ((n : ℝ) + 1))) /
        (((1 - η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1))) := by
      rw [div_le_iff₀ hMpos, div_mul_eq_mul_div, le_div_iff₀ hMlo_pos]
      calc (∫ u in (0 : ℝ)..(r * t), f u) *
            (((1 - η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1)))
          ≤ (((1 + η) * c) * ((r * t) ^ (n + 1) / ((n : ℝ) + 1))) *
            (((1 - η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hAhi hMlo_pos.le
        _ ≤ (((1 + η) * c) * ((r * t) ^ (n + 1) / ((n : ℝ) + 1))) *
            (∫ u in (0 : ℝ)..r, f u) :=
            mul_le_mul_of_nonneg_left hMlo hAhi_nonneg
    have hlow2 : (((1 - η) * c) * ((r * t) ^ (n + 1) / ((n : ℝ) + 1))) /
        (((1 + η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1))) =
        ((1 - η) / (1 + η)) * t ^ (n + 1) := by
      rw [mul_pow]
      field_simp
    have hhigh2 : (((1 + η) * c) * ((r * t) ^ (n + 1) / ((n : ℝ) + 1))) /
        (((1 - η) * c) * (r ^ (n + 1) / ((n : ℝ) + 1))) =
        ((1 + η) / (1 - η)) * t ^ (n + 1) := by
      rw [mul_pow]
      field_simp
    have htpow_nonneg : 0 ≤ t ^ (n + 1) := pow_nonneg ht.1 _
    have hratio_lo : 1 - 3 * η ≤ (1 - η) / (1 + η) := by
      rw [le_div_iff₀ (by linarith [hη] : (0 : ℝ) < 1 + η)]
      nlinarith [hη, sq_nonneg η]
    have hratio_hi : (1 + η) / (1 - η) ≤ 1 + 3 * η := by
      rw [div_le_iff₀ (by linarith [hη4] : (0 : ℝ) < 1 - η)]
      nlinarith [hη, hη4, sq_nonneg η]
    constructor
    · calc (1 - 3 * η) * t ^ (n + 1)
          ≤ ((1 - η) / (1 + η)) * t ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hratio_lo htpow_nonneg
        _ ≤ (∫ u in (0 : ℝ)..(r * t), f u) / (∫ u in (0 : ℝ)..r, f u) := by
            rw [← hlow2]
            exact hlow1
    · calc (∫ u in (0 : ℝ)..(r * t), f u) / (∫ u in (0 : ℝ)..r, f u)
          ≤ ((1 + η) / (1 - η)) * t ^ (n + 1) := by
            rw [← hhigh2]
            exact hhigh1
        _ ≤ (1 + 3 * η) * t ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hratio_hi htpow_nonneg
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(((∫ u in (0 : ℝ)..(r * t), f u) / (∫ u in (0 : ℝ)..r, f u) - t) ^ 2) -
        ((t ^ (n + 1) - t) ^ 2)‖ ≤ 9 * η := by
    intro t ht
    obtain ⟨hFlo, hFhi⟩ := hFbound t ht
    have htpow_nonneg : 0 ≤ t ^ (n + 1) := pow_nonneg ht.1 _
    have htpow_le : t ^ (n + 1) ≤ 1 := by
      have h := pow_le_pow_left₀ ht.1 ht.2 (n + 1)
      rwa [one_pow] at h
    set F : ℝ := (∫ u in (0 : ℝ)..(r * t), f u) / (∫ u in (0 : ℝ)..r, f u)
      with hFdef
    have hFdiff : |F - t ^ (n + 1)| ≤ 3 * η := by
      rw [abs_le]
      constructor <;> nlinarith [hFlo, hFhi, htpow_nonneg, htpow_le, hη]
    have hFsum : |F + t ^ (n + 1) - 2 * t| ≤ 3 := by
      rw [abs_le]
      constructor <;>
        nlinarith [hFlo, hFhi, htpow_nonneg, htpow_le, ht.1, ht.2, hη4]
    have heq : (F - t) ^ 2 - (t ^ (n + 1) - t) ^ 2 =
        (F - t ^ (n + 1)) * (F + t ^ (n + 1) - 2 * t) := by ring
    rw [Real.norm_eq_abs, heq, abs_mul]
    calc |F - t ^ (n + 1)| * |F + t ^ (n + 1) - 2 * t|
        ≤ (3 * η) * 3 :=
          mul_le_mul hFdiff hFsum (abs_nonneg _) (by linarith [hη])
      _ = 9 * η := by ring
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hfcont
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 ⟨le_rfl, hrpos.le⟩)
  have hAcont : ContinuousOn
      (fun t : ℝ => ∫ u in (0 : ℝ)..(r * t), f u) (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro t0 ht0 ε' hε'
    refine ⟨ε' / (C * r + 1), div_pos hε' (by positivity), ?_⟩
    intro t ht hdistt
    have hInt_t : IntervalIntegrable f MeasureTheory.volume 0 (r * t) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (mul_nonneg hrpos.le ht.1)]
      apply hfcont.mono
      apply Set.Icc_subset_Icc le_rfl
      have h := mul_le_mul_of_nonneg_left ht.2 hrpos.le
      rwa [mul_one] at h
    have hInt_t0 : IntervalIntegrable f MeasureTheory.volume 0 (r * t0) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (mul_nonneg hrpos.le ht0.1)]
      apply hfcont.mono
      apply Set.Icc_subset_Icc le_rfl
      have h := mul_le_mul_of_nonneg_left ht0.2 hrpos.le
      rwa [mul_one] at h
    have hbound : dist (∫ u in (0 : ℝ)..(r * t), f u)
        (∫ u in (0 : ℝ)..(r * t0), f u) ≤ C * r * dist t t0 := by
      rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left
        hInt_t hInt_t0]
      calc ‖∫ u in (r * t0)..(r * t), f u‖
          ≤ C * |r * t - r * t0| := by
            apply intervalIntegral.norm_integral_le_of_norm_le_const
            intro u hu
            apply hC
            have hu := Set.uIoc_subset_uIcc hu
            rw [Set.mem_uIcc] at hu
            have hrt : r * t ≤ r := by
              have h := mul_le_mul_of_nonneg_left ht.2 hrpos.le
              rwa [mul_one] at h
            have hrt0 : r * t0 ≤ r := by
              have h := mul_le_mul_of_nonneg_left ht0.2 hrpos.le
              rwa [mul_one] at h
            rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨le_trans (mul_nonneg hrpos.le ht0.1) h1,
                le_trans h2 hrt⟩
            · exact ⟨le_trans (mul_nonneg hrpos.le ht.1) h1,
                le_trans h2 hrt0⟩
        _ = C * r * dist t t0 := by
            rw [dist_eq_norm, Real.norm_eq_abs]
            have e : r * t - r * t0 = r * (t - t0) := by ring
            rw [e, abs_mul, abs_of_pos hrpos]
            ring
    have hlt : C * r * (ε' / (C * r + 1)) < ε' := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < C * r + 1)]
      nlinarith [hε', mul_nonneg hC0 hrpos.le]
    exact lt_of_le_of_lt hbound
      (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left hdistt.le (mul_nonneg hC0 hrpos.le)) hlt)
  have hGcont : ContinuousOn
      (fun t : ℝ => ((∫ u in (0 : ℝ)..(r * t), f u) /
        (∫ u in (0 : ℝ)..r, f u) - t) ^ 2) (Set.Icc 0 1) :=
    ((hAcont.div_const _).sub continuousOn_id).pow 2
  have hmodelcont : ContinuousOn
      (fun t : ℝ => (t ^ (n + 1) - t) ^ 2) (Set.Icc 0 1) :=
    (((continuous_pow (n + 1)).continuousOn).sub continuousOn_id).pow 2
  have hGInt : IntervalIntegrable
      (fun t : ℝ => ((∫ u in (0 : ℝ)..(r * t), f u) /
        (∫ u in (0 : ℝ)..r, f u) - t) ^ 2) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hGcont
  have hmodelInt : IntervalIntegrable
      (fun t : ℝ => (t ^ (n + 1) - t) ^ 2) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hmodelcont
  have hmodel : (∫ t in (0 : ℝ)..(1 : ℝ), (t ^ (n + 1) - t) ^ 2) =
      1 / 3 - 2 / ((n : ℝ) + 3) + 1 / (2 * (n : ℝ) + 3) := by
    have hexpand : (∫ t in (0 : ℝ)..(1 : ℝ), (t ^ (n + 1) - t) ^ 2) =
        ∫ t in (0 : ℝ)..(1 : ℝ),
          (t ^ (2 * n + 2) - 2 * t ^ (n + 2) + t ^ 2) := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    have hi1 : IntervalIntegrable (fun t : ℝ => t ^ (2 * n + 2))
        MeasureTheory.volume 0 1 :=
      (continuous_pow _).continuousOn.intervalIntegrable
    have hi2 : IntervalIntegrable (fun t : ℝ => 2 * t ^ (n + 2))
        MeasureTheory.volume 0 1 :=
      (continuousOn_const.mul (continuous_pow _).continuousOn).intervalIntegrable
    have hi3 : IntervalIntegrable (fun t : ℝ => t ^ 2)
        MeasureTheory.volume 0 1 :=
      (continuous_pow _).continuousOn.intervalIntegrable
    rw [hexpand, intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow,
      integral_pow]
    simp only [one_pow, zero_pow (by omega : 2 * n + 2 + 1 ≠ 0),
      zero_pow (by omega : n + 2 + 1 ≠ 0), zero_pow (by norm_num : 2 + 1 ≠ 0),
      sub_zero]
    push_cast
    field_simp
    ring
  have hdiffbound : ‖(∫ t in (0 : ℝ)..(1 : ℝ),
        ((∫ u in (0 : ℝ)..(r * t), f u) / (∫ u in (0 : ℝ)..r, f u) - t) ^ 2) -
      ∫ t in (0 : ℝ)..(1 : ℝ), (t ^ (n + 1) - t) ^ 2‖ ≤ 9 * η := by
    rw [← intervalIntegral.integral_sub hGInt hmodelInt]
    calc ‖∫ t in (0 : ℝ)..(1 : ℝ),
          (((∫ u in (0 : ℝ)..(r * t), f u) / (∫ u in (0 : ℝ)..r, f u) - t) ^ 2 -
            (t ^ (n + 1) - t) ^ 2)‖
        ≤ (9 * η) * |(1 : ℝ) - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro t ht
          have ht := Set.uIoc_subset_uIcc ht
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
          exact hpoint t ht
      _ = 9 * η := by norm_num
  rw [dist_eq_norm, ← hmodel]
  calc ‖(∫ t in (0 : ℝ)..(1 : ℝ),
        ((∫ u in (0 : ℝ)..(r * t), f u) / (∫ u in (0 : ℝ)..r, f u) - t) ^ 2) -
      ∫ t in (0 : ℝ)..(1 : ℝ), (t ^ (n + 1) - t) ^ 2‖
      ≤ 9 * η := hdiffbound
    _ < ε := by linarith [hηε, hε]

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedCramerVonMisesLimit : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => ∫ t in (0 : ℝ)..(1 : ℝ), ((∫ u in (0 : ℝ)..(r * t), ‖L (1 + ((u : ℝ) : ℂ))‖) / (∫ u in (0 : ℝ)..r, ‖L (1 + ((u : ℝ) : ℂ))‖) - t) ^ 2) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 / 3 - 2 / ((Module.finrank ℤ E.toAffine.Point : ℝ) + 3) + 1 / (2 * (Module.finrank ℤ E.toAffine.Point : ℝ) + 3))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hne,
    hLanalytic, hCvM, L', hL'mer, hL'agree⟩ := h E
  refine ⟨L', ⟨hL'mer, hL'agree⟩, ?_⟩
  have hsubmer : MeromorphicOn (L - L') U :=
    hLmer.sub (fun x _ => hL'mer x)
  have htop_s0 : meromorphicOrderAt (L - L') s0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hre_open : IsOpen {b : ℂ | (3 / 2 : ℝ) < b.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [nhdsWithin_le_nhds (hUopen.mem_nhds hs0U),
      nhdsWithin_le_nhds (hre_open.mem_nhds hs0re)]
      with w hwU hwre
    simp [hLagree w hwU hwre, hL'agree w hwre]
  have htop_1 : meromorphicOrderAt (L - L') 1 = ⊤ := by
    by_contra hne'
    exact (hsubmer.meromorphicOrderAt_ne_top_of_isPreconnected
      hUconn.isPreconnected h1U hs0U hne') htop_s0
  have heq : L =ᶠ[nhdsWithin (1 : ℂ) {1}ᶜ] L' := by
    have h0 := meromorphicOrderAt_eq_top_iff.mp htop_1
    filter_upwards [h0] with w hw
    simpa [sub_eq_zero] using hw
  have horder : meromorphicOrderAt L' 1 = meromorphicOrderAt L 1 :=
    meromorphicOrderAt_congr heq.symm
  set n : ℕ := analyticOrderNatAt L 1 with hn
  have horder_ne_top : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have h1 : ∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w = 0 :=
      htop.filter_mono nhdsWithin_le_nhds
    obtain ⟨w, hw1, hw2⟩ := (h1.and hne).exists
    exact hw2 hw1
  obtain ⟨g, hg_analytic, hg_ne, hfact⟩ :=
    hLanalytic.analyticOrderAt_eq_natCast.mp
      (Nat.cast_analyticOrderNatAt horder_ne_top).symm
  have hc : 0 < ‖g 1‖ := norm_pos_iff.mpr hg_ne
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, dist w 1 < δ →
      L w = (w - 1) ^ n • g w ∧ AnalyticAt ℂ g w := by
    have h1 : ∀ᶠ w : ℂ in nhds (1 : ℂ), L w = (w - 1) ^ n • g w := hfact
    have h2 : ∀ᶠ w : ℂ in nhds (1 : ℂ), AnalyticAt ℂ g w :=
      hg_analytic.eventually_analyticAt
    have hall := h1.and h2
    rw [Metric.eventually_nhds_iff] at hall
    obtain ⟨δ, hδpos, hδ⟩ := hall
    exact ⟨δ, hδpos, hδ⟩
  have hdist_of_mem : ∀ u : ℝ, 0 ≤ u → u ≤ δ / 2 →
      dist (1 + ((u : ℝ) : ℂ)) 1 < δ := by
    intro u hu0 huδ
    have hdist : dist (1 + ((u : ℝ) : ℂ)) 1 = u := by
      rw [dist_eq_norm]
      simp [abs_of_nonneg hu0]
    rw [hdist]
    linarith [hδpos]
  have hφcont : ContinuousOn (fun u : ℝ => ‖g (1 + ((u : ℝ) : ℂ))‖)
      (Set.Icc 0 (δ / 2)) := by
    intro u hu
    have hgana : AnalyticAt ℂ g (1 + ((u : ℝ) : ℂ)) :=
      (hδ _ (hdist_of_mem u hu.1 hu.2)).2
    have hpath : ContinuousAt (fun u : ℝ => (1 : ℂ) + ((u : ℝ) : ℂ)) u := by
      fun_prop
    have hcontu : ContinuousAt (fun u : ℝ => g (1 + ((u : ℝ) : ℂ))) u :=
      hgana.continuousAt.comp (f := fun u : ℝ => (1 : ℂ) + ((u : ℝ) : ℂ))
        hpath
    exact hcontu.norm.continuousWithinAt
  have hf_eq : ∀ u : ℝ, 0 ≤ u → u ≤ δ / 2 →
      ‖L (1 + ((u : ℝ) : ℂ))‖ = u ^ n * ‖g (1 + ((u : ℝ) : ℂ))‖ := by
    intro u hu0 huδ
    have hfactu : L (1 + ((u : ℝ) : ℂ)) =
        ((1 + ((u : ℝ) : ℂ)) - 1) ^ n • g (1 + ((u : ℝ) : ℂ)) :=
      (hδ _ (hdist_of_mem u hu0 huδ)).1
    rw [hfactu, norm_smul]
    congr 1
    simp [norm_pow, abs_of_nonneg hu0]
  have hlim := auxCvM (f := fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖)
    (φ := fun u : ℝ => ‖g (1 + ((u : ℝ) : ℂ))‖) (n := n) (c := ‖g 1‖)
    (δ := δ / 2) hc (by linarith [hδpos]) hφcont (by simp) hf_eq
  set R : ℕ := Module.finrank ℤ E.toAffine.Point with hR
  have heqR : 1 / 3 - 2 / ((n : ℝ) + 3) + 1 / (2 * (n : ℝ) + 3) =
      1 / 3 - 2 / ((R : ℝ) + 3) + 1 / (2 * (R : ℝ) + 3) :=
    tendsto_nhds_unique hlim hCvM
  have hnR : n = R := by
    have hmono : StrictMono
        (fun k : ℕ => 1 / 3 - 2 / ((k : ℝ) + 3) + 1 / (2 * (k : ℝ) + 3)) := by
      apply strictMono_nat_of_lt_succ
      intro k
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hdiff : (1 / 3 - 2 / (((k + 1 : ℕ) : ℝ) + 3) +
            1 / (2 * ((k + 1 : ℕ) : ℝ) + 3)) -
          (1 / 3 - 2 / ((k : ℝ) + 3) + 1 / (2 * (k : ℝ) + 3)) =
          2 / (((k : ℝ) + 3) * ((k : ℝ) + 4)) -
            2 / ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 5)) := by
        push_cast
        field_simp
        ring
      have hlt : 2 / ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 5)) <
          2 / (((k : ℝ) + 3) * ((k : ℝ) + 4)) := by
        apply div_lt_div_of_pos_left (by norm_num)
        · positivity
        · nlinarith [hk, sq_nonneg (k : ℝ)]
      show 1 / 3 - 2 / ((k : ℝ) + 3) + 1 / (2 * (k : ℝ) + 3) <
        1 / 3 - 2 / (((k + 1 : ℕ) : ℝ) + 3) + 1 / (2 * ((k + 1 : ℕ) : ℝ) + 3)
      linarith [hdiff, hlt]
    exact hmono.injective heqR
  rw [horder, ← hnR]
  have hcast : analyticOrderAt L 1 = (n : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt horder_ne_top).symm
  rw [hLanalytic.meromorphicOrderAt_eq, hcast]
  simp
