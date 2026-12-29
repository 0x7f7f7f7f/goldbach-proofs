import Mathlib

open Filter Topology

theorem auxChaoRichnessEstimatorStrictMono :
    StrictMono (fun k : ℕ => 1 + (1 / 2) * ((4 : ℝ) / 3) ^ k) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h4 : (0 : ℝ) < ((4 : ℝ) / 3) ^ k := by positivity
  rw [pow_succ]
  linarith

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedChaoRichnessEstimatorLimit : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ s : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L s ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ Filter.Tendsto (fun r : ℝ => 1 + (‖L (1 + ((2 * r : ℝ) : ℂ))‖ ^ 2) / (2 * ‖L (1 + ((3 * r : ℝ) : ℂ))‖ * ‖L (1 + ((r : ℝ) : ℂ))‖)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 + (1 / 2) * ((4 : ℝ) / 3) ^ (Module.finrank ℤ E.toAffine.Point))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
  intro h E _
  obtain ⟨L, U, hUopen, hUconn, h1U, ⟨s0, hs0U, hs0re⟩, hLmero, hLagree, hLne,
    hLanalytic, hLim, L', hL'mero, hL'agree⟩ := h E
  refine ⟨L', ⟨hL'mero, hL'agree⟩, ?_⟩
  have hnotzero : ¬ ∀ᶠ z : ℂ in nhds (1 : ℂ), L z = 0 := by
    intro hz
    have hz' : ∀ᶠ z : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L z = 0 :=
      hz.filter_mono nhdsWithin_le_nhds
    obtain ⟨z, hz1, hz2⟩ := (hz'.and hLne).exists
    exact hz2 hz1
  obtain ⟨n, g, hganalytic, hg1, hdecomp⟩ :=
    hLanalytic.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnotzero
  have horderL : meromorphicOrderAt L 1 = n := by
    have hana : analyticOrderAt L 1 = n :=
      (hLanalytic.analyticOrderAt_eq_natCast).mpr ⟨g, hganalytic, hg1, hdecomp⟩
    rw [hLanalytic.meromorphicOrderAt_eq, hana]
    simp
  have hsubmero : MeromorphicOn (L - L') U :=
    hLmero.sub hL'mero.meromorphicOn
  have hev0 : ∀ᶠ s : ℂ in nhdsWithin s0 {s0}ᶜ, (L - L') s = 0 := by
    have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : ∀ᶠ s : ℂ in nhds s0, s ∈ U ∧ 3 / 2 < s.re :=
      (hUopen.eventually_mem hs0U).and (hopen.eventually_mem hs0re)
    have hmem' : ∀ᶠ s : ℂ in nhdsWithin s0 {s0}ᶜ, s ∈ U ∧ 3 / 2 < s.re :=
      hmem.filter_mono nhdsWithin_le_nhds
    filter_upwards [hmem'] with s hs
    simp [Pi.sub_apply, hLagree s hs.1 hs.2, hL'agree s hs.2]
  have htop0 : meromorphicOrderAt (L - L') s0 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr hev0
  have htop1 : meromorphicOrderAt (L - L') 1 = ⊤ :=
    hsubmero.meromorphicOrderAt_eq_top_of_isPreconnected hUconn hs0U h1U htop0
  have hev1 : ∀ᶠ s : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L s = L' s := by
    have hzero : ∀ᶠ s : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, (L - L') s = 0 :=
      meromorphicOrderAt_eq_top_iff.mp htop1
    filter_upwards [hzero] with s hs
    simpa [Pi.sub_apply, sub_eq_zero] using hs
  have horderEq : meromorphicOrderAt L' 1 = meromorphicOrderAt L 1 :=
    (meromorphicOrderAt_congr hev1).symm
  have htend : ∀ c : ℝ, Filter.Tendsto (fun r : ℝ => (1 : ℂ) + ((c * r : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 : ℂ)) := by
    intro c
    have hcont : Continuous (fun r : ℝ => (1 : ℂ) + ((c * r : ℝ) : ℂ)) := by fun_prop
    have h0 : Filter.Tendsto (fun r : ℝ => (1 : ℂ) + ((c * r : ℝ) : ℂ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((1 : ℂ) + ((c * (0 : ℝ) : ℝ) : ℂ))) :=
      (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using h0
  have hgcont : ContinuousAt g 1 := hganalytic.continuousAt
  have hg1norm : ‖g 1‖ ≠ 0 := norm_ne_zero_iff.mpr hg1
  have hgnorm : ∀ c : ℝ, Filter.Tendsto
      (fun r : ℝ => ‖g (1 + ((c * r : ℝ) : ℂ))‖)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ‖g 1‖) := by
    intro c
    exact (continuous_norm.tendsto (g 1)).comp (hgcont.tendsto.comp (htend c))
  have hratio1 : Filter.Tendsto
      (fun r : ℝ => (2 : ℝ) ^ n * (‖g (1 + ((2 * r : ℝ) : ℂ))‖ / ‖g (1 + ((r : ℝ) : ℂ))‖))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((2 : ℝ) ^ n)) := by
    have hdiv := (hgnorm 2).div (hgnorm 1) hg1norm
    have hmul : Filter.Tendsto
        (fun r : ℝ => (2 : ℝ) ^ n * (‖g (1 + ((2 * r : ℝ) : ℂ))‖ / ‖g (1 + ((1 * r : ℝ) : ℂ))‖))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((2 : ℝ) ^ n * (‖g 1‖ / ‖g 1‖))) :=
      tendsto_const_nhds.mul hdiv
    simpa [div_self hg1norm] using hmul
  have hratio2 : Filter.Tendsto
      (fun r : ℝ => (3 : ℝ) ^ n
        * (‖g (1 + ((3 * r : ℝ) : ℂ))‖ / ‖g (1 + ((r : ℝ) : ℂ))‖))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((3 : ℝ) ^ n)) := by
    have hdiv := (hgnorm 3).div (hgnorm 1) hg1norm
    have hmul : Filter.Tendsto
        (fun r : ℝ => (3 : ℝ) ^ n
          * (‖g (1 + ((3 * r : ℝ) : ℂ))‖ / ‖g (1 + ((1 * r : ℝ) : ℂ))‖))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds ((3 : ℝ) ^ n * (‖g 1‖ / ‖g 1‖))) :=
      tendsto_const_nhds.mul hdiv
    simpa [div_self hg1norm] using hmul
  have hLimN : Filter.Tendsto (fun r : ℝ => 1 + (‖L (1 + ((2 * r : ℝ) : ℂ))‖ ^ 2)
        / (2 * ‖L (1 + ((3 * r : ℝ) : ℂ))‖ * ‖L (1 + ((r : ℝ) : ℂ))‖))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (1 + (1 / 2) * ((4 : ℝ) / 3) ^ n)) := by
    have hmodel : Filter.Tendsto (fun r : ℝ => 1 + (1 / 2)
          * (((2 : ℝ) ^ n * (‖g (1 + ((2 * r : ℝ) : ℂ))‖ / ‖g (1 + ((r : ℝ) : ℂ))‖)) ^ 2
            / ((3 : ℝ) ^ n * (‖g (1 + ((3 * r : ℝ) : ℂ))‖ / ‖g (1 + ((r : ℝ) : ℂ))‖))))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (1 + (1 / 2) * ((4 : ℝ) / 3) ^ n)) := by
      have hdiv := (hratio1.pow 2).div hratio2 (by positivity)
      have hmul : Filter.Tendsto (fun r : ℝ => (1 / 2)
            * (((2 : ℝ) ^ n * (‖g (1 + ((2 * r : ℝ) : ℂ))‖ / ‖g (1 + ((r : ℝ) : ℂ))‖)) ^ 2
              / ((3 : ℝ) ^ n * (‖g (1 + ((3 * r : ℝ) : ℂ))‖ / ‖g (1 + ((r : ℝ) : ℂ))‖))))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds ((1 / 2) * (((2 : ℝ) ^ n) ^ 2 / (3 : ℝ) ^ n))) :=
        tendsto_const_nhds.mul hdiv
      have hadd : Filter.Tendsto (fun r : ℝ => 1 + (1 / 2)
            * (((2 : ℝ) ^ n * (‖g (1 + ((2 * r : ℝ) : ℂ))‖ / ‖g (1 + ((r : ℝ) : ℂ))‖)) ^ 2
              / ((3 : ℝ) ^ n * (‖g (1 + ((3 * r : ℝ) : ℂ))‖ / ‖g (1 + ((r : ℝ) : ℂ))‖))))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (1 + (1 / 2) * (((2 : ℝ) ^ n) ^ 2 / (3 : ℝ) ^ n))) :=
        tendsto_const_nhds.add hmul
      convert hadd using 2
      rw [div_pow]
      have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h4]
    apply hmodel.congr'
    have hgne : ∀ᶠ z : ℂ in nhds (1 : ℂ), g z ≠ 0 := hgcont.eventually_ne hg1
    have hd1 := (htend 1).eventually hdecomp
    have hd2 := (htend 2).eventually hdecomp
    have hd3 := (htend 3).eventually hdecomp
    have hg1' := (htend 1).eventually hgne
    have hg2' := (htend 2).eventually hgne
    have hg3' := (htend 3).eventually hgne
    have hrpos : ∀ᶠ r : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < r :=
      eventually_nhdsWithin_of_forall (fun r hr => hr)
    filter_upwards [hd1, hd2, hd3, hg1', hg2', hg3', hrpos] with r hd1r hd2r hd3r hg1r hg2r hg3r hr
    have hnorm : ∀ c : ℝ, 0 < c →
        L (1 + ((c * r : ℝ) : ℂ)) = ((c * r : ℝ) : ℂ) ^ n • g (1 + ((c * r : ℝ) : ℂ)) →
        ‖L (1 + ((c * r : ℝ) : ℂ))‖ = (c * r) ^ n * ‖g (1 + ((c * r : ℝ) : ℂ))‖ := by
      intro c hc hLc
      rw [hLc, norm_smul, norm_pow]
      have hcast : ‖((c * r : ℝ) : ℂ)‖ = c * r := by
        have h1 : ‖((c * r : ℝ) : ℂ)‖ = |c * r| := by simp
        rw [h1, abs_of_pos (mul_pos hc hr)]
      rw [hcast]
    have hn1 : ‖L (1 + ((1 * r : ℝ) : ℂ))‖ = (1 * r) ^ n * ‖g (1 + ((1 * r : ℝ) : ℂ))‖ :=
      hnorm 1 one_pos (by simpa using hd1r)
    have hn2 : ‖L (1 + ((2 * r : ℝ) : ℂ))‖ = (2 * r) ^ n * ‖g (1 + ((2 * r : ℝ) : ℂ))‖ :=
      hnorm 2 (by norm_num) (by simpa using hd2r)
    have hn3 : ‖L (1 + ((3 * r : ℝ) : ℂ))‖ = (3 * r) ^ n * ‖g (1 + ((3 * r : ℝ) : ℂ))‖ :=
      hnorm 3 (by norm_num) (by simpa using hd3r)
    have hrne : r ≠ 0 := ne_of_gt hr
    have hg1n : ‖g (1 + ((r : ℝ) : ℂ))‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hg1r)
    have hg2n : ‖g (1 + ((2 * r : ℝ) : ℂ))‖ ≠ 0 := norm_ne_zero_iff.mpr hg2r
    have hrat1 : ‖L (1 + ((2 * r : ℝ) : ℂ))‖ / ‖L (1 + ((r : ℝ) : ℂ))‖
        = (2 : ℝ) ^ n * (‖g (1 + ((2 * r : ℝ) : ℂ))‖ / ‖g (1 + ((r : ℝ) : ℂ))‖) := by
      rw [hn2]
      have hn1' : ‖L (1 + ((r : ℝ) : ℂ))‖ = r ^ n * ‖g (1 + ((r : ℝ) : ℂ))‖ := by
        simpa using hn1
      rw [hn1', mul_pow]
      field_simp
    have hrat2 : ‖L (1 + ((3 * r : ℝ) : ℂ))‖ / ‖L (1 + ((r : ℝ) : ℂ))‖
        = (3 : ℝ) ^ n
          * (‖g (1 + ((3 * r : ℝ) : ℂ))‖ / ‖g (1 + ((r : ℝ) : ℂ))‖) := by
      rw [hn3]
      have hn1' : ‖L (1 + ((r : ℝ) : ℂ))‖ = r ^ n * ‖g (1 + ((r : ℝ) : ℂ))‖ := by
        simpa using hn1
      rw [hn1', mul_pow]
      field_simp
    have hxne : ‖L (1 + ((r : ℝ) : ℂ))‖ ≠ 0 := by
      have hn1' : ‖L (1 + ((r : ℝ) : ℂ))‖ = r ^ n * ‖g (1 + ((r : ℝ) : ℂ))‖ := by
        simpa using hn1
      rw [hn1']
      exact mul_ne_zero (pow_ne_zero n hrne) hg1n
    have hzne : ‖L (1 + ((3 * r : ℝ) : ℂ))‖ ≠ 0 := by
      rw [hn3]
      exact mul_ne_zero (pow_ne_zero n (by positivity)) (norm_ne_zero_iff.mpr hg3r)
    have hid : 1 + (‖L (1 + ((2 * r : ℝ) : ℂ))‖ ^ 2)
          / (2 * ‖L (1 + ((3 * r : ℝ) : ℂ))‖ * ‖L (1 + ((r : ℝ) : ℂ))‖)
        = 1 + (1 / 2) * ((‖L (1 + ((2 * r : ℝ) : ℂ))‖ / ‖L (1 + ((r : ℝ) : ℂ))‖) ^ 2
            / (‖L (1 + ((3 * r : ℝ) : ℂ))‖ / ‖L (1 + ((r : ℝ) : ℂ))‖)) := by
      field_simp
    rw [hid, hrat1, hrat2]
  have hψeq : 1 + (1 / 2) * ((4 : ℝ) / 3) ^ n
      = 1 + (1 / 2) * ((4 : ℝ) / 3) ^ (Module.finrank ℤ E.toAffine.Point) :=
    tendsto_nhds_unique hLimN hLim
  have hnrank : n = Module.finrank ℤ E.toAffine.Point :=
    auxChaoRichnessEstimatorStrictMono.injective hψeq
  rw [horderEq, horderL, hnrank]
