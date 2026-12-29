import Mathlib

theorem auxPowIntegral {r d : ℝ} {n : ℕ} (hrpos : 0 < r)
    (hddef : d = 2 * (n : ℝ) + 3) (C : ℝ) :
    (∫ u in 0..r, (1 - C * (u / r) ^ (2 * n + 2))) = r - C * r / d := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpowint : (∫ u in 0..r, (u / r) ^ (2 * n + 2)) = r / d := by
    have h1 : (∫ u in 0..r, (u / r) ^ (2 * n + 2)) =
        (∫ u in 0..r, u ^ (2 * n + 2) / r ^ (2 * n + 2)) := by
      apply intervalIntegral.integral_congr
      intro u _
      show (u / r) ^ (2 * n + 2) = u ^ (2 * n + 2) / r ^ (2 * n + 2)
      exact div_pow u r _
    rw [h1, intervalIntegral.integral_div, integral_pow]
    have h0 : (0 : ℝ) ^ (2 * n + 2 + 1) = 0 := zero_pow (by omega)
    rw [h0]
    have hpow : r ^ (2 * n + 2 + 1) = r ^ (2 * n + 2) * r := by
      rw [pow_succ]
    rw [hpow, hddef]
    push_cast
    field_simp [pow_ne_zero _ hrpos.ne',
      show (2 * (n : ℝ) + 2 + 1) ≠ 0 by linarith [hn],
      show (2 * (n : ℝ) + 3) ≠ 0 by linarith [hn]]
    ring
  have hsub : (∫ u in 0..r, (1 - C * (u / r) ^ (2 * n + 2))) =
      (∫ u in 0..r, (1 : ℝ)) -
        ∫ u in 0..r, C * (u / r) ^ (2 * n + 2) :=
    intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable 0 r)
      ((continuous_const.mul
        ((continuous_id.div_const r).pow (2 * n + 2))).intervalIntegrable
        0 r)
  rw [hsub, intervalIntegral.integral_const_mul, hpowint]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one]
  ring

theorem auxDistBound {D H α β d η : ℝ} (hd : 3 ≤ d) (hη : 0 < η)
    (hH : H = 1 - 1 / d) (hαsq : 1 - 6 * η ≤ α ^ 2)
    (hβsq : β ^ 2 ≤ 1 + 33 * η / 4) (hlo : 1 - β ^ 2 / d ≤ D)
    (hhi : D ≤ 1 - α ^ 2 / d) : dist D H ≤ 3 * η := by
  have hdpos : 0 < d := by linarith only [hd]
  rw [dist_eq_norm, Real.norm_eq_abs, abs_le]
  constructor
  · have e : H - (1 - β ^ 2 / d) = (β ^ 2 - 1) / d := by
      rw [hH]
      field_simp
      ring
    have h1 : (β ^ 2 - 1) / d ≤ 3 * η := by
      rw [div_le_iff₀ hdpos]
      have h2 : η * 3 ≤ η * d :=
        mul_le_mul_of_nonneg_left hd hη.le
      linarith only [hβsq, h2, hη]
    have h1' : H - (1 - β ^ 2 / d) ≤ 3 * η := by
      rw [e]
      exact h1
    linarith only [hlo, h1']
  · have e : (1 - α ^ 2 / d) - H = (1 - α ^ 2) / d := by
      rw [hH]
      field_simp
      ring
    have h1 : (1 - α ^ 2) / d ≤ 3 * η := by
      rw [div_le_iff₀ hdpos]
      have h2 : η * 3 ≤ η * d :=
        mul_le_mul_of_nonneg_left hd hη.le
      linarith only [hαsq, h2, hη]
    have h1' : (1 - α ^ 2 / d) - H ≤ 3 * η := by
      rw [e]
      exact h1
    linarith only [hhi, h1']


theorem auxOrderMax {f φ : ℝ → ℝ} {n : ℕ} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hφ : ContinuousOn φ (Set.Icc 0 δ)) (hφ0 : φ 0 = c)
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ δ → f u = u ^ n * φ u) :
    Filter.Tendsto
      (fun r : ℝ => (∫ u in 0..r,
        (1 - ((∫ v in 0..u, f v) / (∫ v in 0..r, f v)) ^ 2)) / r)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 3))) := by
  set H : ℝ := (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 3) with hHdef
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set d : ℝ := 2 * (n : ℝ) + 3 with hddef
  have hd : 3 ≤ d := by rw [hddef]; linarith only [hn]
  have hdpos : 0 < d := by linarith only [hd]
  have hdne : d ≠ 0 := ne_of_gt hdpos
  have hHform : H = 1 - 1 / d := by
    rw [hHdef, hddef]
    field_simp [show (2 * (n : ℝ) + 3) ≠ 0 by linarith only [hn]]
    ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := min (1 / 4) (ε / 8) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by linarith only [hε])
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hηε : η ≤ ε / 8 := min_le_right _ _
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
    constructor <;> linarith only [h'.1, h'.2]
  have hfcont : ContinuousOn f (Set.Icc 0 r) := by
    refine ContinuousOn.congr (f := fun u : ℝ => u ^ n * φ u) ?_ ?_
    · exact (continuous_pow n).continuousOn.mul
        (hφ.mono (Set.Icc_subset_Icc le_rfl hrδ.le))
    · intro u hu
      exact hf u hu.1 (le_of_lt (lt_of_le_of_lt hu.2 hrδ))
  have hfInt : ∀ a b : ℝ, 0 ≤ a → b ≤ r → a ≤ b →
      IntervalIntegrable f MeasureTheory.volume a b := by
    intro a b ha hb hab
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hfcont.mono (Set.Icc_subset_Icc ha hb)
  have hpowInt : ∀ (k : ℝ) (a b : ℝ),
      IntervalIntegrable (fun u : ℝ => k * u ^ n)
        MeasureTheory.volume a b := fun k a b =>
    (continuousOn_const.mul (continuous_pow n).continuousOn).intervalIntegrable
  have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) r,
      ((1 - η) * c) * u ^ n ≤ f u ∧ f u ≤ ((1 + η) * c) * u ^ n := by
    intro u hu
    rw [hf u hu.1 (le_of_lt (lt_of_le_of_lt hu.2 hrδ))]
    constructor
    · have h := mul_le_mul_of_nonneg_left (hφbound u hu).1
        (pow_nonneg hu.1 n)
      have e : ((1 - η) * c) * u ^ n = u ^ n * ((1 - η) * c) := by ring
      rw [e]
      exact h
    · have h := mul_le_mul_of_nonneg_left (hφbound u hu).2
        (pow_nonneg hu.1 n)
      have e : ((1 + η) * c) * u ^ n = u ^ n * ((1 + η) * c) := by ring
      rw [e]
      exact h
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith only [hn]
  have hintpow : ∀ (k u : ℝ), (∫ v in 0..u, k * v ^ n) =
      k * u ^ (n + 1) / ((n : ℝ) + 1) := by
    intro k u
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (by omega)
    rw [h0]
    push_cast
    rw [sub_zero, mul_div_assoc]
  have hAbound : ∀ u ∈ Set.Icc (0 : ℝ) r,
      (1 - η) * c * u ^ (n + 1) / ((n : ℝ) + 1) ≤ ∫ v in 0..u, f v ∧
      (∫ v in 0..u, f v) ≤ (1 + η) * c * u ^ (n + 1) / ((n : ℝ) + 1) := by
    intro u hu
    constructor
    · calc (1 - η) * c * u ^ (n + 1) / ((n : ℝ) + 1)
          = ∫ v in 0..u, ((1 - η) * c) * v ^ n := by
            rw [hintpow]
        _ ≤ ∫ v in 0..u, f v := by
            apply intervalIntegral.integral_mono_on hu.1 (hpowInt _ _ _)
              (hfInt 0 u le_rfl hu.2 hu.1)
            intro v hv
            exact (hpoint v ⟨hv.1, le_trans hv.2 hu.2⟩).1
    · calc (∫ v in 0..u, f v)
          ≤ ∫ v in 0..u, ((1 + η) * c) * v ^ n := by
            apply intervalIntegral.integral_mono_on hu.1
              (hfInt 0 u le_rfl hu.2 hu.1) (hpowInt _ _ _)
            intro v hv
            exact (hpoint v ⟨hv.1, le_trans hv.2 hu.2⟩).2
        _ = (1 + η) * c * u ^ (n + 1) / ((n : ℝ) + 1) := by
            rw [hintpow]
  set T : ℝ := ∫ v in 0..r, f v with hTdef
  have hrIcc : r ∈ Set.Icc (0 : ℝ) r := ⟨hrpos.le, le_rfl⟩
  have hTlower : (1 - η) * c * r ^ (n + 1) / ((n : ℝ) + 1) ≤ T :=
    (hAbound r hrIcc).1
  have hTupper : T ≤ (1 + η) * c * r ^ (n + 1) / ((n : ℝ) + 1) :=
    (hAbound r hrIcc).2
  have hTpos : 0 < T := by
    apply lt_of_lt_of_le _ hTlower
    apply div_pos _ hn1
    apply mul_pos _ (pow_pos hrpos _)
    apply mul_pos _ hc
    linarith only [hη4]
  set α : ℝ := (1 - η) / (1 + η) with hαdef
  set β : ℝ := (1 + η) / (1 - η) with hβdef
  have h1mη : (0 : ℝ) < 1 - η := by linarith only [hη4]
  have h1pη : (0 : ℝ) < 1 + η := by linarith only [hη]
  have hαpos : 0 < α := div_pos h1mη h1pη
  have hβpos : 0 < β := div_pos h1pη h1mη
  have hαge : 1 - 3 * η ≤ α := by
    rw [hαdef, le_div_iff₀ h1pη]
    nlinarith only [hη, sq_nonneg η]
  have hβle : β ≤ 1 + 3 * η := by
    rw [hβdef, div_le_iff₀ h1mη]
    nlinarith only [mul_nonneg hη.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith only [hη4])]
  have hβge : 1 ≤ β := by
    rw [hβdef, le_div_iff₀ h1mη]
    linarith only [hη]
  have hαsq : 1 - 6 * η ≤ α ^ 2 := by
    have h := pow_le_pow_left₀ (by linarith only [hη4] : (0 : ℝ) ≤ 1 - 3 * η)
      hαge 2
    nlinarith only [h, sq_nonneg η]
  have hβsq : β ^ 2 ≤ 1 + 33 * η / 4 := by
    have h := pow_le_pow_left₀ hβpos.le hβle 2
    have hηη : η * η ≤ η / 4 := by
      have := mul_le_mul_of_nonneg_left hη4 hη.le
      linarith only [this]
    nlinarith only [h, hηη]
  have hqbounds : ∀ u ∈ Set.Icc (0 : ℝ) r,
      α * (u / r) ^ (n + 1) ≤ (∫ v in 0..u, f v) / T ∧
      (∫ v in 0..u, f v) / T ≤ β * (u / r) ^ (n + 1) ∧
      0 ≤ (∫ v in 0..u, f v) / T := by
    intro u hu
    obtain ⟨hlo, hhi⟩ := hAbound u hu
    have hAnonneg : 0 ≤ ∫ v in 0..u, f v := by
      apply le_trans _ hlo
      apply div_nonneg _ hn1.le
      apply mul_nonneg _ (pow_nonneg hu.1 _)
      apply mul_nonneg _ hc.le
      linarith only [hη4]
    have hpow_nonneg : 0 ≤ (u / r) ^ (n + 1) :=
      pow_nonneg (div_nonneg hu.1 hrpos.le) _
    refine ⟨?_, ?_, div_nonneg hAnonneg hTpos.le⟩
    · rw [le_div_iff₀ hTpos]
      calc α * (u / r) ^ (n + 1) * T
          ≤ α * (u / r) ^ (n + 1) *
              ((1 + η) * c * r ^ (n + 1) / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hTupper
              (mul_nonneg hαpos.le hpow_nonneg)
        _ = (1 - η) * c * u ^ (n + 1) / ((n : ℝ) + 1) := by
            rw [hαdef, div_pow]
            field_simp [h1pη.ne', pow_ne_zero _ hrpos.ne',
              show ((n : ℝ) + 1) ≠ 0 by linarith only [hn]]
        _ ≤ ∫ v in 0..u, f v := hlo
    · rw [div_le_iff₀ hTpos]
      calc (∫ v in 0..u, f v)
          ≤ (1 + η) * c * u ^ (n + 1) / ((n : ℝ) + 1) := hhi
        _ = β * (u / r) ^ (n + 1) *
              ((1 - η) * c * r ^ (n + 1) / ((n : ℝ) + 1)) := by
            rw [hβdef, div_pow]
            field_simp [h1mη.ne', pow_ne_zero _ hrpos.ne',
              show ((n : ℝ) + 1) ≠ 0 by linarith only [hn]]
        _ ≤ β * (u / r) ^ (n + 1) * T :=
            mul_le_mul_of_nonneg_left hTlower
              (mul_nonneg hβpos.le hpow_nonneg)
  have hAcont : ContinuousOn (fun u : ℝ => ∫ v in 0..u, f v)
      (Set.Icc 0 r) := by
    have hIntOn : MeasureTheory.IntegrableOn f (Set.Icc 0 r)
        MeasureTheory.volume := hfcont.integrableOn_Icc
    have h := intervalIntegral.continuousOn_primitive hIntOn
    refine h.congr ?_
    intro u hu
    show (∫ v in 0..u, f v) = ∫ t in Set.Ioc 0 u, f t
    exact intervalIntegral.integral_of_le hu.1
  have hmainInt : IntervalIntegrable
      (fun u : ℝ => 1 - ((∫ v in 0..u, f v) / T) ^ 2)
      MeasureTheory.volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hrpos.le]
    exact continuousOn_const.sub ((hAcont.div_const T).pow 2)
  have hboundInt : ∀ C : ℝ, IntervalIntegrable
      (fun u : ℝ => 1 - C * (u / r) ^ (2 * n + 2))
      MeasureTheory.volume 0 r := by
    intro C
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hrpos.le]
    exact continuousOn_const.sub
      (continuousOn_const.mul
        ((continuousOn_id.div_const r).pow (2 * n + 2)))
  have hintbound : ∀ C : ℝ,
      (∫ u in 0..r, (1 - C * (u / r) ^ (2 * n + 2))) =
        r - C * r / d := fun C => auxPowIntegral hrpos hddef C
  have hIntbounds :
      r - β ^ 2 * r / d ≤
        ∫ u in 0..r, (1 - ((∫ v in 0..u, f v) / T) ^ 2) ∧
      (∫ u in 0..r, (1 - ((∫ v in 0..u, f v) / T) ^ 2)) ≤
        r - α ^ 2 * r / d := by
    constructor
    · calc r - β ^ 2 * r / d
          = ∫ u in 0..r, (1 - β ^ 2 * (u / r) ^ (2 * n + 2)) := by
            rw [hintbound]
        _ ≤ ∫ u in 0..r, (1 - ((∫ v in 0..u, f v) / T) ^ 2) := by
            apply intervalIntegral.integral_mono_on hrpos.le
              (hboundInt _) hmainInt
            intro u hu
            obtain ⟨-, hqle, hqnn⟩ := hqbounds u hu
            have hsq : ((∫ v in 0..u, f v) / T) ^ 2 ≤
                β ^ 2 * (u / r) ^ (2 * n + 2) := by
              have h := pow_le_pow_left₀ hqnn hqle 2
              have e : (β * (u / r) ^ (n + 1)) ^ 2 =
                  β ^ 2 * (u / r) ^ (2 * n + 2) := by
                rw [mul_pow, ← pow_mul,
                  show (n + 1) * 2 = 2 * n + 2 by ring]
              rw [e] at h
              exact h
            linarith only [hsq]
    · calc (∫ u in 0..r, (1 - ((∫ v in 0..u, f v) / T) ^ 2))
          ≤ ∫ u in 0..r, (1 - α ^ 2 * (u / r) ^ (2 * n + 2)) := by
            apply intervalIntegral.integral_mono_on hrpos.le
              hmainInt (hboundInt _)
            intro u hu
            obtain ⟨hqge, -, -⟩ := hqbounds u hu
            have hαnn : 0 ≤ α * (u / r) ^ (n + 1) :=
              mul_nonneg hαpos.le
                (pow_nonneg (div_nonneg hu.1 hrpos.le) _)
            have hsq : α ^ 2 * (u / r) ^ (2 * n + 2) ≤
                ((∫ v in 0..u, f v) / T) ^ 2 := by
              have h := pow_le_pow_left₀ hαnn hqge 2
              have e : (α * (u / r) ^ (n + 1)) ^ 2 =
                  α ^ 2 * (u / r) ^ (2 * n + 2) := by
                rw [mul_pow, ← pow_mul,
                  show (n + 1) * 2 = 2 * n + 2 by ring]
              rw [e] at h
              exact h
            linarith only [hsq]
        _ = r - α ^ 2 * r / d := by rw [hintbound]
  have hDbounds :
      1 - β ^ 2 / d ≤
        (∫ u in 0..r, (1 - ((∫ v in 0..u, f v) / (∫ v in 0..r, f v)) ^ 2)) / r ∧
      (∫ u in 0..r, (1 - ((∫ v in 0..u, f v) / (∫ v in 0..r, f v)) ^ 2)) / r ≤
        1 - α ^ 2 / d := by
    constructor
    · rw [le_div_iff₀ hrpos]
      calc (1 - β ^ 2 / d) * r = r - β ^ 2 * r / d := by
            rw [sub_mul, one_mul, div_mul_eq_mul_div]
        _ ≤ ∫ u in 0..r, (1 - ((∫ v in 0..u, f v) / T) ^ 2) :=
            hIntbounds.1
    · rw [div_le_iff₀ hrpos]
      calc (∫ u in 0..r, (1 - ((∫ v in 0..u, f v) / T) ^ 2))
          ≤ r - α ^ 2 * r / d := hIntbounds.2
        _ = (1 - α ^ 2 / d) * r := by
            rw [sub_mul, one_mul, div_mul_eq_mul_div]
  have hdistH : dist
      ((∫ u in 0..r, (1 - ((∫ v in 0..u, f v) / (∫ v in 0..r, f v)) ^ 2)) / r)
      H ≤ 3 * η :=
    auxDistBound hd hη hHform hαsq hβsq hDbounds.1 hDbounds.2

  apply lt_of_le_of_lt hdistH
  linarith only [hηε, hε]


theorem Conjectures.CenterManuscripts.RankWeakFromConnectedOrderStatisticMaxLimit : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => (∫ u in 0..r, (1 - ((∫ v in 0..u, ‖L (1 + ((v : ℝ) : ℂ))‖) / (∫ v in 0..r, ‖L (1 + ((v : ℝ) : ℂ))‖)) ^ 2)) / r) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((2 * (Module.finrank ℤ E.toAffine.Point : ℝ) + 2) / (2 * (Module.finrank ℤ E.toAffine.Point : ℝ) + 3))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmer, hLagree, hne,
    hLanalytic, hOrd, L', hL'mer, hL'agree⟩ := h E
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
  have hlim := auxOrderMax (f := fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖)
    (φ := fun u : ℝ => ‖g (1 + ((u : ℝ) : ℂ))‖) (n := n) (c := ‖g 1‖)
    (δ := δ / 2) hc (by linarith [hδpos]) hφcont (by simp) hf_eq
  set R : ℕ := Module.finrank ℤ E.toAffine.Point with hR
  have heqR : (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 3) =
      (2 * (R : ℝ) + 2) / (2 * (R : ℝ) + 3) :=
    tendsto_nhds_unique hlim hOrd
  have hnR : n = R := by
    have hmono : StrictMono
        (fun k : ℕ => (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) := by
      apply strictMono_nat_of_lt_succ
      intro k
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      show (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3) <
        (2 * (((k + 1 : ℕ) : ℝ)) + 2) / (2 * (((k + 1 : ℕ) : ℝ)) + 3)
      rw [div_lt_div_iff₀ (by push_cast; linarith [hk])
        (by push_cast; linarith [hk])]
      push_cast
      nlinarith [hk]
    exact hmono.injective heqR
  rw [horder, ← hnR]
  have hcast : analyticOrderAt L 1 = (n : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt horder_ne_top).symm
  rw [hLanalytic.meromorphicOrderAt_eq, hcast]
  simp
