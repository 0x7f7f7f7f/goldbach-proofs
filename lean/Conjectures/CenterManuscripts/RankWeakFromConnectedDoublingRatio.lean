import Mathlib
theorem doublingRatioBound {L g : ℂ → ℂ} {n : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (1 / 2) * (4 : ℝ) ^ n <
        ‖L (1 + 2 * (ε : ℂ)) / L (1 + (ε : ℂ))‖ ^ 2 ∧
      ‖L (1 + 2 * (ε : ℂ)) / L (1 + (ε : ℂ))‖ ^ 2 <
        2 * (4 : ℝ) ^ n := by
  have htend2 : Filter.Tendsto (fun ε : ℝ => (1 : ℂ) + 2 * (ε : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun ε : ℝ => (1 : ℂ) + 2 * (ε : ℂ)) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  have htend1 : Filter.Tendsto (fun ε : ℝ => (1 : ℂ) + (ε : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun ε : ℝ => (1 : ℂ) + (ε : ℂ)) :=
      continuous_const.add Complex.continuous_ofReal
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  have hg2 : Filter.Tendsto (fun ε : ℝ => g (1 + 2 * (ε : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 1)) :=
    hgana.continuousAt.tendsto.comp htend2
  have hg1' : Filter.Tendsto (fun ε : ℝ => g (1 + (ε : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 1)) :=
    hgana.continuousAt.tendsto.comp htend1
  have hgratio : Filter.Tendsto
      (fun ε : ℝ => g (1 + 2 * (ε : ℂ)) / g (1 + (ε : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := hg2.div hg1' hg1
    simpa [Pi.div_def, div_self hg1] using h
  have hratio : Filter.Tendsto
      (fun ε : ℝ => (2 : ℂ) ^ n * (g (1 + 2 * (ε : ℂ)) / g (1 + (ε : ℂ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 : ℂ) ^ n)) := by
    have h : Filter.Tendsto
        (fun ε : ℝ => (2 : ℂ) ^ n * (g (1 + 2 * (ε : ℂ)) / g (1 + (ε : ℂ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 : ℂ) ^ n * 1)) :=
      tendsto_const_nhds.mul hgratio
    simpa using h
  have heq : (fun ε : ℝ => L (1 + 2 * (ε : ℂ)) / L (1 + (ε : ℂ)))
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ => (2 : ℂ) ^ n * (g (1 + 2 * (ε : ℂ)) / g (1 + (ε : ℂ)))) := by
    have hL2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        L (1 + 2 * (ε : ℂ)) = (2 * (ε : ℂ)) ^ n * g (1 + 2 * (ε : ℂ)) := by
      have h := htend2.eventually hLg
      filter_upwards [h] with ε hε
      simpa [smul_eq_mul] using hε
    have hL1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        L (1 + (ε : ℂ)) = (ε : ℂ) ^ n * g (1 + (ε : ℂ)) := by
      have h := htend1.eventually hLg
      filter_upwards [h] with ε hε
      simpa [smul_eq_mul] using hε
    have hgne : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        g (1 + (ε : ℂ)) ≠ 0 :=
      hg1'.eventually_ne hg1
    filter_upwards [hL2, hL1, hgne, self_mem_nhdsWithin]
      with ε h2 h1 hgε hεpos
    have hε0 : (ε : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < ε := hεpos
      exact_mod_cast ne_of_gt hpos
    rw [h2, h1, mul_pow]
    field_simp
  have hlim : Filter.Tendsto
      (fun ε : ℝ => ‖L (1 + 2 * (ε : ℂ)) / L (1 + (ε : ℂ))‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((4 : ℝ) ^ n)) := by
    have hnorm : Filter.Tendsto
        (fun ε : ℝ => ‖(2 : ℂ) ^ n *
          (g (1 + 2 * (ε : ℂ)) / g (1 + (ε : ℂ)))‖ ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((4 : ℝ) ^ n)) := by
      have h := (hratio.norm).pow 2
      have hval : ‖(2 : ℂ) ^ n‖ ^ 2 = (4 : ℝ) ^ n := by
        rw [norm_pow]
        simp only [Complex.norm_two]
        rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
        norm_num
      rwa [hval] at h
    exact Filter.Tendsto.congr'
      (heq.mono (fun ε hε => by
        show ‖(2 : ℂ) ^ n * (g (1 + 2 * (ε : ℂ)) / g (1 + (ε : ℂ)))‖ ^ 2 =
          ‖L (1 + 2 * (ε : ℂ)) / L (1 + (ε : ℂ))‖ ^ 2
        have hε' : L (1 + 2 * (ε : ℂ)) / L (1 + (ε : ℂ)) =
            (2 : ℂ) ^ n * (g (1 + 2 * (ε : ℂ)) / g (1 + (ε : ℂ))) := hε
        rw [← hε'])) hnorm
  have hpos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hmem := hlim.eventually
    (Ioo_mem_nhds (show (1 / 2) * (4 : ℝ) ^ n < (4 : ℝ) ^ n by linarith)
      (show (4 : ℝ) ^ n < 2 * (4 : ℝ) ^ n by linarith))
  filter_upwards [hmem] with ε hε
  exact ⟨hε.1, hε.2⟩
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedDoublingRatio : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℕ, (k < Module.finrank ℤ E.toAffine.Point → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), (2 : ℝ) ^ (2 * k + 1) ≤ ‖L (1 + 2 * (ε : ℂ)) / L (1 + (ε : ℂ))‖ ^ 2) ∧ (Module.finrank ℤ E.toAffine.Point < k → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 2 * ‖L (1 + 2 * (ε : ℂ)) / L (1 + (ε : ℂ))‖ ^ 2 ≤ (2 : ℝ) ^ (2 * k))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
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
  have hV := doublingRatioBound hgana hg1 hLg
  have hpow : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
    rw [pow_mul]
    norm_num
  have hnr : n = Module.finrank ℤ E.toAffine.Point := by
    rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point)
      with hlt | heq | hgt
    · exfalso
      have hfalse : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
        filter_upwards [(hcorr n).1 hlt, hV] with ε hε1 hε2
        have h1 : (2 : ℝ) ^ (2 * n + 1) = 2 * (4 : ℝ) ^ n := by
          rw [pow_succ, hpow]
          ring
        rw [h1] at hε1
        linarith [hε1, hε2.2]
      obtain ⟨ε, hε⟩ := hfalse.exists
      exact hε.elim
    · exact heq
    · exfalso
      have hfalse : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
        filter_upwards [(hcorr n).2 hgt, hV] with ε hε1 hε2
        rw [hpow] at hε1
        linarith [hε1, hε2.1]
      obtain ⟨ε, hε⟩ := hfalse.exists
      exact hε.elim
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
