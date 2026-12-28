import Mathlib

theorem Conjectures.CenterManuscripts.RankWeakFromConnectedExponentialMoment : (((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℕ, (k < Module.finrank ℤ E.toAffine.Point → Filter.Tendsto (fun r : ℝ => ∫ u in (0 : ℝ)..1, Real.exp (- (‖L (1 + ((r * u : ℝ) : ℂ))‖ ^ 2 / r ^ (2 * k)))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) ∧ (Module.finrank ℤ E.toAffine.Point = k → ¬ Filter.Tendsto (fun r : ℝ => ∫ u in (0 : ℝ)..1, Real.exp (- (‖L (1 + ((r * u : ℝ) : ℂ))‖ ^ 2 / r ^ (2 * k)))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point)) := by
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
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp (hgana.eventually_analyticAt.and hLg)
  let cut := fun x : ℝ => min (max x 0) (ε/2)
  let G := fun x : ℝ => g (1 + (cut x : ℂ))
  have hb (x : ℝ) : dist (1 + (cut x : ℂ)) 1 < ε := by
    have h0 : 0 ≤ cut x := le_min (le_max_right _ _) (by positivity)
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  have hG : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (hball (hb x)).1.continuousAt.comp (f := fun y : ℝ => 1 + (cut y : ℂ)) (by unfold cut; fun_prop)
  let P := fun (k : ℕ) (x t : ℝ) => Real.exp (-((x^(n-k) * t^n * ‖G (x*t)‖)^2))
  let J := fun k x => ∫ t in (0 : ℝ)..1, P k x t
  have ht (k : ℕ) (hk : k ≤ n) :
      Filter.Tendsto (fun x : ℝ => ∫ t in (0 : ℝ)..1, Real.exp (- (‖L (1 + ((x*t : ℝ) : ℂ))‖ ^ 2 / x ^ (2*k))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (J k 0)) := by
    have hc : Continuous (J k) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := P k) (μ := MeasureTheory.volume)
        (by unfold Function.uncurry P; fun_prop) 0 1
    apply ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hε))] with x hx hx'
    change 0 < x at hx
    change x < ε/2 at hx'
    change J k x = _
    unfold J
    apply intervalIntegral.integral_congr
    intro t hti
    rw [Set.uIcc_of_le zero_le_one] at hti
    have hx0 : cut (x*t) = x*t := by
      unfold cut
      rw [max_eq_left (mul_nonneg hx.le hti.1)]
      exact min_eq_left ((mul_le_of_le_one_right hx.le hti.2).trans hx'.le)
    have he : L (1 + ((x*t : ℝ) : ℂ)) = ((x*t : ℝ) : ℂ)^n • G (x*t) := by
      have hh := (hball (hb (x*t))).2
      change L (1 + (cut (x*t) : ℂ)) = (1 + (cut (x*t) : ℂ) - 1)^n • G (x*t) at hh
      rw [add_sub_cancel_left] at hh
      rwa [hx0] at hh
    change P k x t = Real.exp (- (‖L (1 + ((x*t : ℝ) : ℂ))‖ ^ 2 / x ^ (2*k)))
    unfold P
    rw [he, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hx.le hti.1), mul_pow, pow_sub₀ _ hx.ne' hk,
      Nat.mul_comm 2 k, pow_mul]
    congr 2
    ring
  have hnr : n = Module.finrank ℤ E.toAffine.Point := by
    rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point) with hlt | heq | hgt
    · have he := tendsto_nhds_unique (ht n le_rfl) ((hcorr n).1 hlt)
      have hltJ : J n 0 < ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
          (f := P n 0) (g := fun _ => 1) zero_lt_one
          (Continuous.continuousOn (by unfold P; fun_prop)) continuousOn_const ?_ ?_
        · intro x _
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
          have hG0 : G 0 ≠ 0 := by simpa [G, cut, min_eq_left (half_pos hε).le] using hg1
          simp only [P, Nat.sub_self, pow_zero, one_pow, one_mul, zero_mul]
          exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pow_pos (norm_pos_iff.mpr hG0) _))
      rw [he] at hltJ
      simp at hltJ
    · exact heq
    · exfalso
      apply (hcorr (Module.finrank ℤ E.toAffine.Point)).2 rfl
      have he : J (Module.finrank ℤ E.toAffine.Point) 0 = 1 := by
        simp [J, P, zero_pow (Nat.sub_pos_of_lt hgt).ne']
      simpa only [he] using ht _ hgt.le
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

