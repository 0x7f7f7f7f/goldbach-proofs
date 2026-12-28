import Mathlib
theorem maLocalData {L g : ℂ → ℂ} {n : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z : ℂ, dist z 1 < δ →
      L z = (z - 1) ^ n • g z ∧ ‖g 1‖ / 2 ≤ ‖g z‖ ∧
      ‖g z‖ ≤ 2 * ‖g 1‖ ∧ ContinuousAt g z := by
  have hgpos : (0 : ℝ) < ‖g 1‖ := norm_pos_iff.mpr hg1
  have hmem0 : Set.Ioo (‖g 1‖ / 2) (2 * ‖g 1‖) ∈ nhds ‖g 1‖ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hmem : ∀ᶠ y : ℝ in nhds ‖g 1‖,
      ‖g 1‖ / 2 ≤ y ∧ y ≤ 2 * ‖g 1‖ :=
    Filter.Eventually.mono hmem0
      fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  have hnorm_ev : ∀ᶠ z : ℂ in nhds 1,
      ‖g 1‖ / 2 ≤ ‖g z‖ ∧ ‖g z‖ ≤ 2 * ‖g 1‖ :=
    hgana.continuousAt.norm.eventually hmem
  have hev : ∀ᶠ z : ℂ in nhds 1, L z = (z - 1) ^ n • g z ∧
      ‖g 1‖ / 2 ≤ ‖g z‖ ∧ ‖g z‖ ≤ 2 * ‖g 1‖ ∧
      ContinuousAt g z := by
    filter_upwards [hLg, hnorm_ev, hgana.eventually_analyticAt]
      with z hz1 hz2 hz3
    exact ⟨hz1, hz2.1, hz2.2, hz3.continuousAt⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨min δ 1, lt_min hδpos one_pos, min_le_right δ 1,
    fun z hz => hδ (lt_of_lt_of_le hz (min_le_left δ 1))⟩
theorem maDist {u : ℝ} (hu0 : 0 ≤ u) :
    dist (1 + ((u : ℝ) : ℂ)) 1 = u := by
  rw [dist_eq_norm]
  have h1 : (1 : ℂ) + ((u : ℝ) : ℂ) - 1 = ((u : ℝ) : ℂ) := by ring
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
theorem maNormEq {L g : ℂ → ℂ} {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u)
    (hLz : L (1 + ((u : ℝ) : ℂ)) =
      ((1 + ((u : ℝ) : ℂ)) - 1) ^ n • g (1 + ((u : ℝ) : ℂ))) :
    ‖L (1 + ((u : ℝ) : ℂ))‖ = u ^ n * ‖g (1 + ((u : ℝ) : ℂ))‖ := by
  have h1 : (1 : ℂ) + ((u : ℝ) : ℂ) - 1 = ((u : ℝ) : ℂ) := by ring
  rw [hLz, h1, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hu0]
theorem maIntegrable {L g : ℂ → ℂ} {n : ℕ} {δ t : ℝ}
    (ht : 0 < t) (htδ : t < δ)
    (hdata : ∀ z : ℂ, dist z 1 < δ →
      L z = (z - 1) ^ n • g z ∧ ‖g 1‖ / 2 ≤ ‖g z‖ ∧
      ‖g z‖ ≤ 2 * ‖g 1‖ ∧ ContinuousAt g z) :
    IntervalIntegrable (fun u : ℝ => ‖L (1 + ((u : ℝ) : ℂ))‖)
      MeasureTheory.volume 0 t := by
  have hgcont : ContinuousOn g (Metric.ball (1 : ℂ) δ) :=
    fun z hz => (hdata z hz).2.2.2.continuousWithinAt
  have hmapcont : Continuous fun u : ℝ => (1 : ℂ) + ((u : ℝ) : ℂ) := by
    continuity
  have hmaps : Set.MapsTo (fun u : ℝ => (1 : ℂ) + ((u : ℝ) : ℂ))
      (Set.Icc 0 t) (Metric.ball (1 : ℂ) δ) := by
    intro u hu
    rw [Metric.mem_ball, maDist hu.1]
    exact lt_of_le_of_lt hu.2 htδ
  have hgcomp : ContinuousOn
      (fun u : ℝ => g (1 + ((u : ℝ) : ℂ))) (Set.Icc 0 t) :=
    hgcont.comp hmapcont.continuousOn hmaps
  have hpowcont : ContinuousOn
      (fun u : ℝ => (((u : ℝ) : ℂ)) ^ n) (Set.Icc 0 t) :=
    (Complex.continuous_ofReal.pow n).continuousOn
  have hLcont : ContinuousOn
      (fun u : ℝ => L (1 + ((u : ℝ) : ℂ))) (Set.Icc 0 t) := by
    apply ContinuousOn.congr (hpowcont.smul hgcomp)
    intro u hu
    have hz : dist (1 + ((u : ℝ) : ℂ)) 1 < δ := by
      rw [maDist hu.1]
      exact lt_of_le_of_lt hu.2 htδ
    have h1 : (1 : ℂ) + ((u : ℝ) : ℂ) - 1 = ((u : ℝ) : ℂ) := by ring
    show L (1 + ((u : ℝ) : ℂ)) =
      (((u : ℝ) : ℂ)) ^ n • g (1 + ((u : ℝ) : ℂ))
    rw [(hdata _ hz).1, h1]
  exact hLcont.norm.intervalIntegrable_of_Icc (le_of_lt ht)
theorem maAverageBounds {L g : ℂ → ℂ} {n : ℕ} {δ t : ℝ}
    (ht : 0 < t) (htδ : t < δ)
    (hdata : ∀ z : ℂ, dist z 1 < δ →
      L z = (z - 1) ^ n • g z ∧ ‖g 1‖ / 2 ≤ ‖g z‖ ∧
      ‖g z‖ ≤ 2 * ‖g 1‖ ∧ ContinuousAt g z) :
    (‖g 1‖ / 2) * t ^ n / (n + 1) ≤
      (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t ∧
    (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t ≤
      (2 * ‖g 1‖) * t ^ n := by
  have hint := maIntegrable ht htδ hdata
  have hpoint : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) t →
      (‖g 1‖ / 2) * u ^ n ≤ ‖L (1 + ((u : ℝ) : ℂ))‖ ∧
      ‖L (1 + ((u : ℝ) : ℂ))‖ ≤ (2 * ‖g 1‖) * t ^ n := by
    intro u hu
    have hz : dist (1 + ((u : ℝ) : ℂ)) 1 < δ := by
      rw [maDist hu.1]
      exact lt_of_le_of_lt hu.2 htδ
    have hnorm := maNormEq hu.1 (hdata _ hz).1
    constructor
    · rw [hnorm]
      have h1 : (‖g 1‖ / 2) * u ^ n = u ^ n * (‖g 1‖ / 2) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hdata _ hz).2.1
        (pow_nonneg hu.1 n)
    · rw [hnorm]
      calc u ^ n * ‖g (1 + ((u : ℝ) : ℂ))‖
          ≤ t ^ n * (2 * ‖g 1‖) :=
            mul_le_mul (pow_le_pow_left₀ hu.1 hu.2 n) (hdata _ hz).2.2.1
              (norm_nonneg _) (pow_nonneg (le_of_lt ht) n)
        _ = (2 * ‖g 1‖) * t ^ n := by ring
  constructor
  · rw [le_div_iff₀ ht]
    have hintlow : IntervalIntegrable
        (fun u : ℝ => (‖g 1‖ / 2) * u ^ n) MeasureTheory.volume 0 t :=
      (continuous_const.mul (continuous_pow n)).intervalIntegrable 0 t
    have hmono := intervalIntegral.integral_mono_on (le_of_lt ht)
      hintlow hint (fun u hu => (hpoint u hu).1)
    have hcalc : (∫ u in (0 : ℝ)..t, (‖g 1‖ / 2) * u ^ n) =
        (‖g 1‖ / 2) * t ^ n / (n + 1) * t := by
      rw [intervalIntegral.integral_const_mul,
        integral_pow]
      field_simp
      ring
    rw [hcalc] at hmono
    exact hmono
  · rw [div_le_iff₀ ht]
    have hmono := intervalIntegral.integral_mono_on (le_of_lt ht)
      hint (intervalIntegrable_const (c := (2 * ‖g 1‖) * t ^ n))
      (fun u hu => (hpoint u hu).2)
    have hcalc : (∫ x in (0 : ℝ)..t, (2 * ‖g 1‖) * t ^ n) =
        (2 * ‖g 1‖) * t ^ n * t := by
      simp [intervalIntegral.integral_const]
      ring
    rw [hcalc] at hmono
    exact hmono
theorem maMaxBounds {L g : ℂ → ℂ} {n : ℕ} {δ r : ℝ}
    (hr : 0 < r) (hrδ : r < δ)
    (hdata : ∀ z : ℂ, dist z 1 < δ →
      L z = (z - 1) ^ n • g z ∧ ‖g 1‖ / 2 ≤ ‖g z‖ ∧
      ‖g z‖ ≤ 2 * ‖g 1‖ ∧ ContinuousAt g z) :
    (‖g 1‖ / 2) * (r / 2) ^ n / (n + 1) ≤
      sSup ((fun t : ℝ =>
        (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
        Set.Ioo 0 r) ∧
    sSup ((fun t : ℝ =>
        (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
        Set.Ioo 0 r) ≤ (2 * ‖g 1‖) * r ^ n := by
  have hupper : ∀ y : ℝ, y ∈ (fun t : ℝ =>
        (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
        Set.Ioo 0 r → y ≤ (2 * ‖g 1‖) * r ^ n := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := hy
    have hb := (maAverageBounds ht.1 (lt_trans ht.2 hrδ) hdata).2
    refine le_trans hb ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (le_of_lt ht.1) (le_of_lt ht.2) n
  constructor
  · have hbdd : BddAbove ((fun t : ℝ =>
          (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
          Set.Ioo 0 r) :=
      ⟨(2 * ‖g 1‖) * r ^ n, hupper⟩
    have hmem : (∫ u in (0 : ℝ)..(r / 2), ‖L (1 + ((u : ℝ) : ℂ))‖) /
          (r / 2) ∈ (fun t : ℝ =>
          (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
          Set.Ioo 0 r :=
      ⟨r / 2, ⟨by linarith, by linarith⟩, rfl⟩
    have hle := le_csSup hbdd hmem
    have hb := (maAverageBounds (by linarith : (0 : ℝ) < r / 2)
      (lt_trans (by linarith) hrδ) hdata).1
    exact le_trans hb hle
  · apply csSup_le _ hupper
    exact ⟨(∫ u in (0 : ℝ)..(r / 2), ‖L (1 + ((u : ℝ) : ℂ))‖) / (r / 2),
      r / 2, ⟨by linarith, by linarith⟩, rfl⟩
theorem maTendstoZero {L g : ℂ → ℂ} {n k : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (hkn : k < n) :
    Filter.Tendsto (fun r : ℝ => sSup ((fun t : ℝ =>
        (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
        Set.Ioo 0 r) / r ^ k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨δ, hδpos, hδ1, hdata⟩ := maLocalData hgana hg1 hLg
  have hgpos : (0 : ℝ) < ‖g 1‖ := norm_pos_iff.mpr hg1
  have hlim : Filter.Tendsto
      (fun r : ℝ => (2 * ‖g 1‖) * r ^ (n - k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hpowlim : Filter.Tendsto (fun r : ℝ => r ^ (n - k))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Filter.Tendsto (fun r : ℝ => r ^ (n - k))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ (n - k))) :=
        ((continuous_pow (n - k)).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds
      rwa [zero_pow (by omega : n - k ≠ 0)] at h1
    simpa using tendsto_const_nhds.mul hpowlim
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 ≤ sSup ((fun t : ℝ =>
          (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
          Set.Ioo 0 r) / r ^ k ∧
      sSup ((fun t : ℝ =>
          (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
          Set.Ioo 0 r) / r ^ k ≤ (2 * ‖g 1‖) * r ^ (n - k) := by
    have hlt : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < δ :=
      (eventually_lt_nhds hδpos).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlt, self_mem_nhdsWithin] with r hrδ hrpos
    have hr : 0 < r := hrpos
    obtain ⟨hlow, hup⟩ := maMaxBounds hr hrδ hdata
    have hnonneg : (0 : ℝ) ≤ sSup ((fun t : ℝ =>
          (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
          Set.Ioo 0 r) :=
      le_trans (by positivity) hlow
    constructor
    · exact div_nonneg hnonneg (pow_nonneg (le_of_lt hr) k)
    · rw [div_le_iff₀ (pow_pos hr k)]
      calc sSup ((fun t : ℝ =>
              (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
              Set.Ioo 0 r)
          ≤ (2 * ‖g 1‖) * r ^ n := hup
        _ = (2 * ‖g 1‖) * r ^ (n - k) * r ^ k := by
            have hpow : r ^ n = r ^ (n - k) * r ^ k := by
              rw [← pow_add]
              congr 1
              omega
            rw [hpow]
            ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hlim (hev.mono fun r hr => hr.1) (hev.mono fun r hr => hr.2)
theorem maNotTendstoZero {L g : ℂ → ℂ} {n : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ¬ Filter.Tendsto (fun r : ℝ => sSup ((fun t : ℝ =>
        (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
        Set.Ioo 0 r) / r ^ n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨δ, hδpos, hδ1, hdata⟩ := maLocalData hgana hg1 hLg
  have hgpos : (0 : ℝ) < ‖g 1‖ := norm_pos_iff.mpr hg1
  set c0 : ℝ := (‖g 1‖ / 2) * (1 / 2) ^ n / (n + 1) with hc0
  have hc0pos : 0 < c0 := by
    rw [hc0]
    positivity
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      c0 ≤ sSup ((fun t : ℝ =>
          (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
          Set.Ioo 0 r) / r ^ n := by
    have hlt : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < δ :=
      (eventually_lt_nhds hδpos).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlt, self_mem_nhdsWithin] with r hrδ hrpos
    have hr : 0 < r := hrpos
    obtain ⟨hlow, hup⟩ := maMaxBounds hr hrδ hdata
    rw [le_div_iff₀ (pow_pos hr n)]
    calc c0 * r ^ n = (‖g 1‖ / 2) * ((1 / 2) ^ n * r ^ n) / (n + 1) := by
          rw [hc0]
          ring
      _ = (‖g 1‖ / 2) * (r / 2) ^ n / (n + 1) := by
          rw [← mul_pow, show (1 / 2 : ℝ) * r = r / 2 from by ring]
      _ ≤ sSup ((fun t : ℝ =>
              (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
              Set.Ioo 0 r) := hlow
  intro hlim
  have hlt : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      sSup ((fun t : ℝ =>
          (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) ''
          Set.Ioo 0 r) / r ^ n < c0 :=
    hlim.eventually (eventually_lt_nhds hc0pos)
  obtain ⟨r, hr1, hr2⟩ := (hev.and hlt).exists
  linarith

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedMaximalAverage : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℕ, (k < Module.finrank ℤ E.toAffine.Point → Filter.Tendsto (fun r : ℝ => sSup ((fun t : ℝ => (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) '' Set.Ioo 0 r) / r ^ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧ (Module.finrank ℤ E.toAffine.Point = k → ¬ Filter.Tendsto (fun r : ℝ => sSup ((fun t : ℝ => (∫ u in (0 : ℝ)..t, ‖L (1 + ((u : ℝ) : ℂ))‖) / t) '' Set.Ioo 0 r) / r ^ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
  intro h E hE
  haveI := hE
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmero,
    hLagree, hLne, hLana, hcorr, L', hL'mero, hL'agree⟩ := h E
  have htop : analyticOrderAt L 1 ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hzero
    obtain ⟨w, hw1, hw2⟩ :=
      (hLne.and (hzero.filter_mono nhdsWithin_le_nhds)).exists
    exact hw1 hw2
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨g, hgana, hg1, hLg⟩ :=
    hLana.analyticOrderAt_eq_natCast.mp hn.symm
  have hnr : n = Module.finrank ℤ E.toAffine.Point := by
    rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point)
      with hlt | heq | hgt
    · exfalso
      exact maNotTendstoZero hgana hg1 hLg ((hcorr n).1 hlt)
    · exact heq
    · exfalso
      exact (hcorr (Module.finrank ℤ E.toAffine.Point)).2 rfl
        (maTendstoZero hgana hg1 hLg hgt)
  have hdiff_mero : MeromorphicOn (L - L') U :=
    hLmero.sub hL'mero.meromorphicOn
  have htop_s0 : meromorphicOrderAt (L - L') s0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hre_event : ∀ᶠ z : ℂ in nhds s0, 3 / 2 < z.re :=
      (Complex.continuous_re.tendsto s0).eventually
        (eventually_gt_nhds hs0re)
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
  rw [← meromorphicOrderAt_congr heq_punct,
    hLana.meromorphicOrderAt_eq, ← hn]
  simp [hnr]
