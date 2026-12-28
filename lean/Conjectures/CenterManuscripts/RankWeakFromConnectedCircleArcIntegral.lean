import Mathlib
theorem circleArcLocalData {L g : ℂ → ℂ} {n : ℕ} {η : ℝ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0) (hη : 0 < η)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ∃ M δ1 : ℝ, 0 < M ∧ 0 < δ1 ∧ ∀ w : ℂ, dist w 1 < δ1 →
      AnalyticAt ℂ g w ∧ ‖g w‖ ≤ M ∧ ‖g w - g 1‖ ≤ η ∧
        L w = (w - 1) ^ n * g w := by
  set M : ℝ := ‖g 1‖ + 1 with hMdef
  have hMpos : 0 < M := by positivity
  have hg_event : ∀ᶠ w : ℂ in nhds (1 : ℂ), AnalyticAt ℂ g w :=
    hgana.eventually_analyticAt
  have hg_bound_event : ∀ᶠ w : ℂ in nhds (1 : ℂ), ‖g w‖ ≤ M := by
    have hmem := hgana.continuousAt.norm (Metric.ball_mem_nhds ‖g 1‖
      (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hmem] with w hw
    have hw' : |‖g w‖ - ‖g 1‖| < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using hw
    have hle : ‖g w‖ - ‖g 1‖ ≤ |‖g w‖ - ‖g 1‖| := le_abs_self _
    rw [hMdef]
    linarith
  have hdiff_event : ∀ᶠ w : ℂ in nhds (1 : ℂ), ‖g w - g 1‖ ≤ η := by
    have hcont : ContinuousAt (fun w : ℂ => g w - g 1) 1 :=
      hgana.continuousAt.sub continuousAt_const
    have hmem := hcont.norm (Metric.ball_mem_nhds ‖g 1 - g 1‖ hη)
    filter_upwards [hmem] with w hw
    have hw' : ‖g w - g 1‖ < η := by
      simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)] using hw
    exact le_of_lt hw'
  have hLeq_event : ∀ᶠ w : ℂ in nhds (1 : ℂ),
      L =ᶠ[nhds w] fun z : ℂ => (z - 1) ^ n • g z :=
    Filter.EventuallyEq.eventuallyEq_nhds hLg
  obtain ⟨δ1, hδ1pos, hδ1⟩ := Metric.eventually_nhds_iff.mp
    (((hg_event.and hg_bound_event).and hdiff_event).and hLeq_event)
  refine ⟨M, δ1, hMpos, hδ1pos, fun w hw => ?_⟩
  obtain ⟨⟨⟨hana, hbound⟩, hdiff⟩, hLeq⟩ := hδ1 (y := w) hw
  have hLw : L w = (w - 1) ^ n * g w := by
    have h := hLeq.eq_of_nhds
    simpa [smul_eq_mul] using h
  exact ⟨hana, hbound, hdiff, hLw⟩
theorem circleArcPhaseIntegralNe (n : ℕ) :
    (∫ θ in (0 : ℝ)..1,
      Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hfun : (fun θ : ℝ =>
        Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) =
        fun θ : ℝ => Complex.exp (((n : ℂ) * Complex.I) * (θ : ℂ)) := by
      funext θ
      congr 1
      ring
    have hc : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast ne_of_gt hn) Complex.I_ne_zero
    rw [hfun, integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      Complex.exp_zero]
    refine div_ne_zero ?_ hc
    intro hsub
    have hexp : Complex.exp ((n : ℂ) * Complex.I) = 1 := by
      have h := sub_eq_zero.mp hsub
      exact h
    have hsin : Real.sin (n : ℝ) = 0 := by
      have him := congrArg Complex.im hexp
      have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.exp_ofReal_mul_I_im] at him
      simpa using him
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    have hmne : m ≠ 0 := by
      intro hm0
      rw [hm0] at hm
      simp at hm
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmneR : (m : ℝ) ≠ 0 := by exact_mod_cast hmne
    have hpi : Real.pi = (n : ℝ) / (m : ℝ) := by
      rw [← hm]
      field_simp
    have hrat : Real.pi = ((n : ℚ) / (m : ℚ) : ℚ) := by
      rw [hpi]
      simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast]
    exact irrational_pi.ne_rat _ hrat
theorem circleArcIntegralBound {L g : ℂ → ℂ} {n : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ∃ c0 M : ℝ, 0 < c0 ∧ 0 < M ∧
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        c0 * ε ^ n ≤ ‖∫ θ in (0 : ℝ)..1,
          L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ∧
        ‖∫ θ in (0 : ℝ)..1,
          L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
          M * ε ^ n := by
  set I : ℂ := ∫ θ in (0 : ℝ)..1,
    Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) with hIdef
  have hI : I ≠ 0 := circleArcPhaseIntegralNe n
  set c0 : ℝ := ‖g 1‖ * ‖I‖ / 2 with hc0def
  have hc0 : 0 < c0 := by
    rw [hc0def]
    exact div_pos (mul_pos (norm_pos_iff.mpr hg1) (norm_pos_iff.mpr hI))
      (by norm_num)
  obtain ⟨M, δ1, hMpos, hδ1pos, hprop⟩ :=
    circleArcLocalData hgana hg1 hc0 hLg
  refine ⟨c0, M, hc0, hMpos, Metric.mem_nhdsWithin_iff.mpr
    ⟨min δ1 1, lt_min hδ1pos one_pos, fun ε hεmem => ?_⟩⟩
  obtain ⟨hεδ, hεpos⟩ := hεmem
  have hε0 : 0 < ε := hεpos
  have hεδ' : ε < min δ1 1 := by
    have hεδist : dist ε 0 < min δ1 1 := hεδ
    rw [dist_zero_right, Real.norm_of_nonneg (le_of_lt hε0)] at hεδist
    exact hεδist
  have hεδ1 : ε < δ1 := lt_of_lt_of_le hεδ' (min_le_left δ1 1)
  have hexp_norm : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
    intro θ
    rw [Complex.norm_exp]
    simp
  have hphase_norm : ∀ θ : ℝ,
      ‖Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
    intro θ
    rw [Complex.norm_exp]
    simp
  have hw_dist : ∀ θ : ℝ,
      dist (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) 1 = ε := by
    intro θ
    rw [dist_eq_norm]
    have hsub : (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1 =
        (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
    rw [hsub, norm_mul, hexp_norm θ, mul_one]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
  have hexp_cont : Continuous
      (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hw_cont : Continuous
      (fun θ : ℝ => (1 : ℂ) + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    continuous_const.add (continuous_const.mul hexp_cont)
  have hg_contOn : ContinuousOn g (Metric.ball (1 : ℂ) δ1) := by
    intro x hx
    rw [Metric.mem_ball] at hx
    exact (hprop x hx).1.continuousAt.continuousWithinAt
  have hgw_cont : Continuous
      (fun θ : ℝ => g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    have hcomp := hg_contOn.comp_continuous hw_cont (fun θ => by
      rw [Metric.mem_ball, hw_dist θ]
      exact hεδ1)
    simpa only [Function.comp_def] using hcomp
  have hphase_cont : Continuous
      (fun θ : ℝ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hB_cont : Continuous (fun θ : ℝ =>
      Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
        g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    hphase_cont.mul hgw_cont
  have hC_cont : Continuous (fun θ : ℝ =>
      Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) * g 1) :=
    hphase_cont.mul continuous_const
  set B : ℂ := ∫ θ in (0 : ℝ)..1,
    Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
      g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) with hBdef
  set C : ℂ := ∫ θ in (0 : ℝ)..1,
    Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) * g 1 with hCdef
  have hCeq : C = I * g 1 := by
    rw [hCdef, intervalIntegral.integral_mul_const]
  have hAeq : (∫ θ in (0 : ℝ)..1,
        L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      (ε : ℂ) ^ n * B := by
    have hfun : (fun θ : ℝ =>
          L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        fun θ : ℝ => (ε : ℂ) ^ n *
          (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
            g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      funext θ
      set w : ℂ := 1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hwdef
      have hwδ : dist w 1 < δ1 := by rw [hw_dist θ]; exact hεδ1
      have hLw := (hprop w hwδ).2.2.2
      have hw1 : w - 1 = (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [hwdef]; ring
      rw [hLw, hw1, mul_pow]
      have hpow : (Complex.exp ((θ : ℂ) * Complex.I)) ^ n =
          Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        ring
      rw [hpow]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hAnorm : ‖∫ θ in (0 : ℝ)..1,
        L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
      ε ^ n * ‖B‖ := by
    rw [hAeq, norm_mul, norm_pow]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
  have hBupper : ‖B‖ ≤ M := by
    have h1 : ‖B‖ ≤ ∫ θ in (0 : ℝ)..1,
        ‖Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
          g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    have h2 : (∫ θ in (0 : ℝ)..1,
          ‖Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
            g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ≤
        ∫ _θ in (0 : ℝ)..1, M := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hB_cont.norm.intervalIntegrable 0 1)
        intervalIntegrable_const (fun θ _ => ?_)
      rw [norm_mul, hphase_norm θ, one_mul]
      exact (hprop _ (by rw [hw_dist θ]; exact hεδ1)).2.1
    rw [intervalIntegral.integral_const] at h2
    simp only [smul_eq_mul] at h2
    have heq : (1 - (0 : ℝ)) * M = M := by ring
    rw [heq] at h2
    exact le_trans h1 h2
  have hBlower : c0 ≤ ‖B‖ := by
    have hdiff_eq : B - C = ∫ θ in (0 : ℝ)..1,
        Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
          (g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - g 1) := by
      rw [hBdef, hCdef,
        ← intervalIntegral.integral_sub (hB_cont.intervalIntegrable 0 1)
          (hC_cont.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      ring
    have hdiff_cont : Continuous (fun θ : ℝ =>
        Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
          (g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - g 1)) :=
      hphase_cont.mul (hgw_cont.sub continuous_const)
    have hdiff_le : ‖B - C‖ ≤ c0 := by
      have h1 : ‖B - C‖ ≤ ∫ θ in (0 : ℝ)..1,
          ‖Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
            (g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - g 1)‖ := by
        rw [hdiff_eq]
        exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      have h2 : (∫ θ in (0 : ℝ)..1,
            ‖Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
              (g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - g 1)‖) ≤
          ∫ _θ in (0 : ℝ)..1, c0 := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (hdiff_cont.norm.intervalIntegrable 0 1)
          intervalIntegrable_const (fun θ _ => ?_)
        rw [norm_mul, hphase_norm θ, one_mul]
        exact (hprop _ (by rw [hw_dist θ]; exact hεδ1)).2.2.1
      rw [intervalIntegral.integral_const] at h2
      simp only [smul_eq_mul] at h2
      have heq : (1 - (0 : ℝ)) * c0 = c0 := by ring
      rw [heq] at h2
      exact le_trans h1 h2
    have hCnorm : ‖C‖ = 2 * c0 := by
      rw [hCeq, norm_mul, hc0def]
      ring
    have htri : ‖C‖ ≤ ‖B‖ + ‖B - C‖ := by
      have h := norm_sub_le B (B - C)
      have heq : B - (B - C) = C := by ring
      rw [heq] at h
      exact h
    linarith
  constructor
  · rw [hAnorm]
    have h := mul_le_mul_of_nonneg_left hBlower (pow_nonneg (le_of_lt hε0) n)
    have heq : ε ^ n * c0 = c0 * ε ^ n := by ring
    rwa [heq] at h
  · rw [hAnorm]
    have h := mul_le_mul_of_nonneg_left hBupper (pow_nonneg (le_of_lt hε0) n)
    have heq : ε ^ n * M = M * ε ^ n := by ring
    rwa [heq] at h
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedCircleArcIntegral : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℕ, (k < Module.finrank ℤ E.toAffine.Point → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖∫ θ in (0 : ℝ)..1, L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ≤ ε ^ (2 * k + 1)) ∧ (Module.finrank ℤ E.toAffine.Point < k → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ^ (2 * k) ≤ ε * ‖∫ θ in (0 : ℝ)..1, L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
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
  obtain ⟨c0, M, hc0, hM, hV⟩ := circleArcIntegralBound hgana hg1 hLg
  have hsmall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ε < min (c0 ^ 2) (1 / M ^ 2) := by
    refine Metric.mem_nhdsWithin_iff.mpr
      ⟨min (c0 ^ 2) (1 / M ^ 2), lt_min (by positivity) (by positivity),
        fun ε hεmem => ?_⟩
    obtain ⟨hεδ, hεpos⟩ := hεmem
    have hε0 : 0 < ε := hεpos
    have hεδist : dist ε 0 < min (c0 ^ 2) (1 / M ^ 2) := hεδ
    rw [dist_zero_right, Real.norm_of_nonneg (le_of_lt hε0)] at hεδist
    exact hεδist
  have hnr : n = Module.finrank ℤ E.toAffine.Point := by
    rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point) with hlt | heq | hgt
    · exfalso
      have hfalse : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
        filter_upwards [self_mem_nhdsWithin, (hcorr n).1 hlt, hV,
          hsmall] with ε hεpos hε1 hε2 hε3
        have hε0 : 0 < ε := hεpos
        have hεc : ε < c0 ^ 2 := lt_of_lt_of_le hε3 (min_le_left _ _)
        have hsq : (c0 * ε ^ n) ^ 2 ≤
            ‖∫ θ in (0 : ℝ)..1,
              L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (le_of_lt hc0)
            (pow_nonneg (le_of_lt hε0) n)) hε2.1 2
        have hpowpos : (0 : ℝ) < ε ^ (2 * n) := by positivity
        have heq1 : (c0 * ε ^ n) ^ 2 = c0 ^ 2 * ε ^ (2 * n) := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm n 2]
        have heq2 : ε ^ (2 * n + 1) = ε ^ (2 * n) * ε := pow_succ ε (2 * n)
        rw [heq1] at hsq
        rw [heq2] at hε1
        nlinarith [mul_pos hpowpos (sub_pos.mpr hεc), hsq, hε1]
      obtain ⟨ε, hε⟩ := hfalse.exists
      exact hε.elim
    · exact heq
    · exfalso
      have hfalse : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
        filter_upwards [self_mem_nhdsWithin, (hcorr n).2 hgt, hV,
          hsmall] with ε hεpos hε1 hε2 hε3
        have hε0 : 0 < ε := hεpos
        have hεM : ε < 1 / M ^ 2 := lt_of_lt_of_le hε3 (min_le_right _ _)
        have hMε : M ^ 2 * ε < 1 := by
          have hmul := mul_lt_mul_of_pos_left hεM
            (show (0 : ℝ) < M ^ 2 by positivity)
          rw [mul_one_div, div_self (by positivity : (M ^ 2) ≠ 0)] at hmul
          linarith
        have hsq : ‖∫ θ in (0 : ℝ)..1,
              L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ≤
            (M * ε ^ n) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hε2.2 2
        have hpowpos : (0 : ℝ) < ε ^ (2 * n) := by positivity
        have heq1 : (M * ε ^ n) ^ 2 = M ^ 2 * ε ^ (2 * n) := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm n 2]
        rw [heq1] at hsq
        nlinarith [mul_pos hpowpos (sub_pos.mpr hMε), hsq, hε1,
          mul_le_mul_of_nonneg_left hsq (le_of_lt hε0)]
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
