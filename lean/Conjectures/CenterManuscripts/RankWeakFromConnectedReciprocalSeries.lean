import Mathlib
theorem reciprocalSeriesNormBounds {L g : ℂ → ℂ} {n : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ∀ᶠ m : ℕ in Filter.atTop,
      (‖g 1‖ / 2) * ((1 / 2 : ℝ) ^ m) ^ n ≤
        ‖L (1 + (1 / 2 : ℂ) ^ m)‖ ∧
      ‖L (1 + (1 / 2 : ℂ) ^ m)‖ ≤
        (2 * ‖g 1‖) * ((1 / 2 : ℝ) ^ m) ^ n := by
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div]
    norm_num
  have hpow : Filter.Tendsto (fun m : ℕ => (1 / 2 : ℂ) ^ m)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [hhalf]; norm_num)
  have htend : Filter.Tendsto (fun m : ℕ => (1 : ℂ) + (1 / 2 : ℂ) ^ m)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hpow
  have hgtend : Filter.Tendsto (fun m : ℕ => g (1 + (1 / 2 : ℂ) ^ m))
      Filter.atTop (nhds (g 1)) :=
    hgana.continuousAt.tendsto.comp htend
  have hgpos : (0 : ℝ) < ‖g 1‖ := norm_pos_iff.mpr hg1
  have hgbounds : ∀ᶠ m : ℕ in Filter.atTop,
      ‖g 1‖ / 2 < ‖g (1 + (1 / 2 : ℂ) ^ m)‖ ∧
      ‖g (1 + (1 / 2 : ℂ) ^ m)‖ < 2 * ‖g 1‖ :=
    hgtend.norm.eventually
      (Ioo_mem_nhds (by linarith) (by linarith))
  have hLeq : ∀ᶠ m : ℕ in Filter.atTop,
      L (1 + (1 / 2 : ℂ) ^ m) =
        ((1 / 2 : ℂ) ^ m) ^ n • g (1 + (1 / 2 : ℂ) ^ m) := by
    have h := htend.eventually hLg
    filter_upwards [h] with m hm
    simpa using hm
  filter_upwards [hgbounds, hLeq] with m hm hLm
  have hnorm : ‖L (1 + (1 / 2 : ℂ) ^ m)‖ =
      ((1 / 2 : ℝ) ^ m) ^ n * ‖g (1 + (1 / 2 : ℂ) ^ m)‖ := by
    rw [hLm, norm_smul, norm_pow, norm_pow, hhalf]
  rw [hnorm]
  have hxnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ m) ^ n := by positivity
  constructor
  · rw [mul_comm (‖g 1‖ / 2) (((1 / 2 : ℝ) ^ m) ^ n)]
    exact mul_le_mul_of_nonneg_left hm.1.le hxnn
  · rw [mul_comm (2 * ‖g 1‖) (((1 / 2 : ℝ) ^ m) ^ n)]
    exact mul_le_mul_of_nonneg_left hm.2.le hxnn
theorem reciprocalSeriesSummable {L g : ℂ → ℂ} {n k : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (hnk : n ≤ k) :
    Summable fun m : ℕ =>
      ((1 / 2 : ℝ) ^ m) ^ (2 * k + 1) /
        ‖L (1 + (1 / 2 : ℂ) ^ m)‖ ^ 2 := by
  have hgpos : (0 : ℝ) < ‖g 1‖ := norm_pos_iff.mpr hg1
  have hgeo : Summable fun m : ℕ =>
      (4 / ‖g 1‖ ^ 2) * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  apply Summable.of_norm_bounded_eventually hgeo
  rw [Nat.cofinite_eq_atTop]
  have hb := reciprocalSeriesNormBounds hgana hg1 hLg
  filter_upwards [hb] with m hm
  set x : ℝ := (1 / 2 : ℝ) ^ m with hxdef
  have hxpos : (0 : ℝ) < x := by positivity
  have hxle : x ≤ 1 := by
    rw [hxdef]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  clear_value x
  have htermnn : (0 : ℝ) ≤ x ^ (2 * k + 1) /
      ‖L (1 + (1 / 2 : ℂ) ^ m)‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg htermnn]
  have hstep : x ^ (2 * k + 1) / ‖L (1 + (1 / 2 : ℂ) ^ m)‖ ^ 2 ≤
      x ^ (2 * k + 1) / ((‖g 1‖ / 2) * x ^ n) ^ 2 := by
    have hLpos : (0 : ℝ) < ‖L (1 + (1 / 2 : ℂ) ^ m)‖ :=
      lt_of_lt_of_le (mul_pos (half_pos hgpos) (pow_pos hxpos n)) hm.1
    conv_lhs => rw [div_eq_mul_one_div]
    conv_rhs => rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le
        (pow_pos (mul_pos (half_pos hgpos) (pow_pos hxpos n)) 2)
        (pow_le_pow_left₀
          (mul_nonneg (half_pos hgpos).le (pow_nonneg hxpos.le n)) hm.1 2))
      (pow_nonneg hxpos.le _)
  have hsplit : x ^ (2 * k + 1) = (x ^ n) ^ 2 * x ^ (2 * k + 1 - 2 * n) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have heq : x ^ (2 * k + 1) / ((‖g 1‖ / 2) * x ^ n) ^ 2 =
      (4 / ‖g 1‖ ^ 2) * x ^ (2 * k + 1 - 2 * n) := by
    rw [hsplit, mul_pow]
    field_simp
    ring
  have hxd : x ^ (2 * k + 1 - 2 * n) ≤ x := by
    calc x ^ (2 * k + 1 - 2 * n) = x * x ^ (2 * k + 1 - 2 * n - 1) := by
          rw [← pow_succ']
          congr 1
          omega
      _ ≤ x * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hxpos.le hxle) hxpos.le
      _ = x := mul_one x
  calc x ^ (2 * k + 1) / ‖L (1 + (1 / 2 : ℂ) ^ m)‖ ^ 2
      ≤ (4 / ‖g 1‖ ^ 2) * x ^ (2 * k + 1 - 2 * n) := by
        rw [← heq]
        exact hstep
    _ ≤ (4 / ‖g 1‖ ^ 2) * x :=
        mul_le_mul_of_nonneg_left hxd (by positivity)
theorem reciprocalSeriesNotSummable {L g : ℂ → ℂ} {n k : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (hkn : k < n) :
    ¬ Summable fun m : ℕ =>
      ((1 / 2 : ℝ) ^ m) ^ (2 * k + 1) /
        ‖L (1 + (1 / 2 : ℂ) ^ m)‖ ^ 2 := by
  have hgpos : (0 : ℝ) < ‖g 1‖ := norm_pos_iff.mpr hg1
  intro hsum
  have hlim := hsum.tendsto_atTop_zero
  have hsmall : ∀ᶠ m : ℕ in Filter.atTop,
      ((1 / 2 : ℝ) ^ m) ^ (2 * k + 1) /
        ‖L (1 + (1 / 2 : ℂ) ^ m)‖ ^ 2 < 1 / (4 * ‖g 1‖ ^ 2) :=
    hlim.eventually (eventually_lt_nhds (by positivity))
  have hb := reciprocalSeriesNormBounds hgana hg1 hLg
  have hbig : ∀ᶠ m : ℕ in Filter.atTop,
      1 / (4 * ‖g 1‖ ^ 2) ≤
        ((1 / 2 : ℝ) ^ m) ^ (2 * k + 1) /
          ‖L (1 + (1 / 2 : ℂ) ^ m)‖ ^ 2 := by
    filter_upwards [hb] with m hm
    set x : ℝ := (1 / 2 : ℝ) ^ m with hxdef
    have hxpos : (0 : ℝ) < x := by positivity
    have hxle : x ≤ 1 := by
      rw [hxdef]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    clear_value x
    have hstep : x ^ (2 * k + 1) / ((2 * ‖g 1‖) * x ^ n) ^ 2 ≤
        x ^ (2 * k + 1) / ‖L (1 + (1 / 2 : ℂ) ^ m)‖ ^ 2 := by
      have hLpos : (0 : ℝ) < ‖L (1 + (1 / 2 : ℂ) ^ m)‖ :=
        lt_of_lt_of_le (mul_pos (half_pos hgpos) (pow_pos hxpos n)) hm.1
      conv_lhs => rw [div_eq_mul_one_div]
      conv_rhs => rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (pow_pos hLpos 2)
          (pow_le_pow_left₀ (norm_nonneg _) hm.2 2))
        (pow_nonneg hxpos.le _)
    have hsplit : (x ^ n) ^ 2 = x ^ (2 * k + 1) * x ^ (2 * n - (2 * k + 1)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have heq : x ^ (2 * k + 1) / ((2 * ‖g 1‖) * x ^ n) ^ 2 =
        (1 / (4 * ‖g 1‖ ^ 2)) * (1 / x ^ (2 * n - (2 * k + 1))) := by
      rw [mul_pow, hsplit]
      field_simp
      ring
    have hxd : x ^ (2 * n - (2 * k + 1)) ≤ 1 :=
      pow_le_one₀ hxpos.le hxle
    have hinv : (1 : ℝ) ≤ 1 / x ^ (2 * n - (2 * k + 1)) :=
      one_le_one_div (pow_pos hxpos _) hxd
    calc (1 : ℝ) / (4 * ‖g 1‖ ^ 2)
        = (1 / (4 * ‖g 1‖ ^ 2)) * 1 := by ring
      _ ≤ (1 / (4 * ‖g 1‖ ^ 2)) * (1 / x ^ (2 * n - (2 * k + 1))) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ x ^ (2 * k + 1) / ‖L (1 + (1 / 2 : ℂ) ^ m)‖ ^ 2 := by
          rw [← heq]
          exact hstep
  obtain ⟨m, hm1, hm2⟩ := (hsmall.and hbig).exists
  linarith
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedReciprocalSeries : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℕ, (k < Module.finrank ℤ E.toAffine.Point → ¬ Summable fun m : ℕ => ((1 / 2 : ℝ) ^ m) ^ (2 * k + 1) / ‖L (1 + (1 / 2 : ℂ) ^ m)‖ ^ 2) ∧ (Module.finrank ℤ E.toAffine.Point ≤ k → Summable fun m : ℕ => ((1 / 2 : ℝ) ^ m) ^ (2 * k + 1) / ‖L (1 + (1 / 2 : ℂ) ^ m)‖ ^ 2)) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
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
      exact (hcorr n).1 hlt
        (reciprocalSeriesSummable hgana hg1 hLg le_rfl)
    · exact heq
    · exfalso
      exact reciprocalSeriesNotSummable hgana hg1 hLg hgt
        ((hcorr (Module.finrank ℤ E.toAffine.Point)).2 le_rfl)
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
