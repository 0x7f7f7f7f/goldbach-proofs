import Mathlib
theorem circleLogDerivativeLocalData {L g : ℂ → ℂ} {n : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ∃ M δ1 : ℝ, 0 < M ∧ 0 < δ1 ∧ ∀ w : ℂ, dist w 1 < δ1 →
      AnalyticAt ℂ g w ∧ g w ≠ 0 ∧ ‖deriv g w / g w‖ ≤ M ∧
        L w = (w - 1) ^ n * g w ∧
        L =ᶠ[nhds w] fun z : ℂ => (z - 1) ^ n * g z := by
  set M : ℝ := ‖deriv g 1 / g 1‖ + 1 with hMdef
  have hMpos : 0 < M := by positivity
  have hg_event : ∀ᶠ w : ℂ in nhds (1 : ℂ), AnalyticAt ℂ g w :=
    hgana.eventually_analyticAt
  have hg_ne_event : ∀ᶠ w : ℂ in nhds (1 : ℂ), g w ≠ 0 :=
    hgana.continuousAt.eventually_ne hg1
  have hh_cont : ContinuousAt (fun w : ℂ => deriv g w / g w) 1 :=
    hgana.deriv.continuousAt.div hgana.continuousAt hg1
  have hh_bound_event : ∀ᶠ w : ℂ in nhds (1 : ℂ), ‖deriv g w / g w‖ ≤ M := by
    have hmem := hh_cont.norm (Metric.ball_mem_nhds ‖deriv g 1 / g 1‖
      (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hmem] with w hw
    have hw' : |‖deriv g w / g w‖ - ‖deriv g 1 / g 1‖| < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using hw
    have hle : ‖deriv g w / g w‖ - ‖deriv g 1 / g 1‖ ≤
        |‖deriv g w / g w‖ - ‖deriv g 1 / g 1‖| := le_abs_self _
    rw [hMdef]
    linarith
  have hLeq_event : ∀ᶠ w : ℂ in nhds (1 : ℂ),
      L =ᶠ[nhds w] fun z : ℂ => (z - 1) ^ n • g z :=
    Filter.EventuallyEq.eventuallyEq_nhds hLg
  obtain ⟨δ1, hδ1pos, hδ1⟩ := Metric.eventually_nhds_iff.mp
    (((hg_event.and hg_ne_event).and hh_bound_event).and hLeq_event)
  refine ⟨M, δ1, hMpos, hδ1pos, fun w hw => ?_⟩
  obtain ⟨⟨⟨hana, hne⟩, hbound⟩, hLeq⟩ := hδ1 (y := w) hw
  have hLeq' : L =ᶠ[nhds w] fun z : ℂ => (z - 1) ^ n * g z := by
    filter_upwards [hLeq] with z hz
    simpa [smul_eq_mul] using hz
  exact ⟨hana, hne, hbound, hLeq'.eq_of_nhds, hLeq'⟩
theorem circleLogDerivativeRatio {L g : ℂ → ℂ} {n : ℕ} {w : ℂ}
    (hana : AnalyticAt ℂ g w) (hgne : g w ≠ 0) (hw1 : w - 1 ≠ 0)
    (hLw : L w = (w - 1) ^ n * g w)
    (hLeq : L =ᶠ[nhds w] fun z : ℂ => (z - 1) ^ n * g z) :
    deriv L w / L w = (n : ℂ) / (w - 1) + deriv g w / g w := by
  have hpow : HasDerivAt (fun z : ℂ => (z - 1) ^ n)
      ((n : ℂ) * (w - 1) ^ (n - 1)) w := by
    have h := ((hasDerivAt_id w).sub_const (1 : ℂ)).pow n
    convert h using 1
    · funext z
      simp [Pi.pow_apply]
    · simp
  have hmul : HasDerivAt (fun z : ℂ => (z - 1) ^ n * g z)
      ((n : ℂ) * (w - 1) ^ (n - 1) * g w + (w - 1) ^ n * deriv g w) w := by
    have h := hpow.mul hana.differentiableAt.hasDerivAt
    convert h using 1
  have hderiv : deriv L w =
      (n : ℂ) * (w - 1) ^ (n - 1) * g w + (w - 1) ^ n * deriv g w := by
    rw [hLeq.deriv_eq, hmul.deriv]
  rw [hderiv, hLw]
  by_cases hn : n = 0
  · subst hn
    simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hpow_ne : (w - 1) ^ (m + 1) ≠ 0 := pow_ne_zero _ hw1
    simp only [Nat.succ_sub_one]
    field_simp
    simp only [pow_succ]
    ring
theorem circleLogDerivativeFirstContinuous {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) :
    Continuous (fun θ : ℝ =>
      (n : ℂ) / ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
  have hexp_cont : Continuous
      (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hden_cont : Continuous
      (fun θ : ℝ => (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    continuous_const.mul hexp_cont
  have hinv_cont : Continuous
      (fun θ : ℝ => ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) :=
    hden_cont.inv₀ (fun θ => mul_ne_zero (by exact_mod_cast ne_of_gt hε0)
      (Complex.exp_ne_zero _))
  have hmul_cont : Continuous
      (fun θ : ℝ => (n : ℂ) *
        ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) :=
    continuous_const.mul hinv_cont
  exact hmul_cont.congr (fun θ => (div_eq_mul_inv _ _).symm)
theorem circleLogDerivativeSecondContinuous {g : ℂ → ℂ} {δ1 ε : ℝ}
    (hdata : ∀ w : ℂ, dist w 1 < δ1 → AnalyticAt ℂ g w ∧ g w ≠ 0)
    (hε0 : 0 < ε) (hεδ1 : ε < δ1) :
    Continuous (fun θ : ℝ =>
      deriv g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
        g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
  have hexp_norm : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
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
  have hh_contOn : ContinuousOn (fun w : ℂ => deriv g w / g w)
      (Metric.ball (1 : ℂ) δ1) := by
    intro x hx
    rw [Metric.mem_ball] at hx
    obtain ⟨hana, hgne⟩ := hdata x hx
    exact (hana.deriv.continuousAt.div hana.continuousAt hgne).continuousWithinAt
  have hcomp := hh_contOn.comp_continuous hw_cont (fun θ => by
    rw [Metric.mem_ball, hw_dist θ]
    exact hεδ1)
  simpa only [Function.comp_def] using hcomp
theorem circleLogDerivativeContinuous {g : ℂ → ℂ} {n : ℕ} {δ1 ε : ℝ}
    (hdata : ∀ w : ℂ, dist w 1 < δ1 → AnalyticAt ℂ g w ∧ g w ≠ 0)
    (hε0 : 0 < ε) (hεδ1 : ε < δ1) :
    Continuous (fun θ : ℝ =>
      ‖(n : ℂ) / ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
        deriv g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by
  have hfirst := circleLogDerivativeFirstContinuous (n := n) hε0
  have hsecond := circleLogDerivativeSecondContinuous hdata hε0 hεδ1
  have hsum : Continuous (fun θ : ℝ =>
      (n : ℂ) / ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
        deriv g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    hfirst.add hsecond
  have hnorm_cont : Continuous (fun θ : ℝ =>
      ‖(n : ℂ) / ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
        deriv g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) :=
    hsum.norm
  exact hnorm_cont.pow 2
theorem circleLogDerivativeEnergyBound {L g : ℂ → ℂ} {n : ℕ} (hgana : AnalyticAt ℂ g 1)
    (hg1 : g 1 ≠ 0) (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      2 * Real.pi * (max ((n : ℝ) / ε - M) 0) ^ 2 ≤
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
            L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
            L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) ≤
        2 * Real.pi * ((n : ℝ) / ε + M) ^ 2 := by
  obtain ⟨M, δ1, hMpos, hδ1pos, hprop⟩ :=
    circleLogDerivativeLocalData hgana hg1 hLg
  refine ⟨M, hMpos, Metric.mem_nhdsWithin_iff.mpr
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
  have hw_dist : ∀ θ : ℝ,
      dist (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) 1 = ε := by
    intro θ
    rw [dist_eq_norm]
    have hsub : (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1 =
        (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
    rw [hsub, norm_mul, hexp_norm θ, mul_one]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
  have hratio : ∀ θ : ℝ,
      deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (n : ℂ) / ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          deriv g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
            g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro θ
    set w : ℂ := 1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hwdef
    have hdist : dist w 1 = ε := hw_dist θ
    have hwδ : dist w 1 < δ1 := by rw [hdist]; exact hεδ1
    obtain ⟨hana, hgne, hbound, hLw, hLeq'⟩ := hprop w hwδ
    have hw1 : w - 1 ≠ 0 := by
      intro h
      have hw_eq : w = 1 := sub_eq_zero.mp h
      rw [hw_eq] at hdist
      simp at hdist
      linarith
    have hden : (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = w - 1 := by
      rw [hwdef]
      ring
    rw [hden]
    exact circleLogDerivativeRatio hana hgne hw1 hLw hLeq'
  have hmain_norm : ∀ θ : ℝ,
      ‖(n : ℂ) / ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
        (n : ℝ) / ε := by
    intro θ
    rw [norm_div, norm_mul, hexp_norm θ, mul_one]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
  have hpoint : ∀ θ : ℝ,
      (max ((n : ℝ) / ε - M) 0) ^ 2 ≤
        ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ∧
      ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ≤
        ((n : ℝ) / ε + M) ^ 2 := by
    intro θ
    set w : ℂ := 1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hwdef
    have hdist : dist w 1 = ε := hw_dist θ
    have hwδ : dist w 1 < δ1 := by rw [hdist]; exact hεδ1
    have hbound := (hprop w hwδ).2.2.1
    have hupper : ‖deriv L w / L w‖ ≤ (n : ℝ) / ε + M := by
      rw [hratio θ]
      have htri : ‖(n : ℂ) / ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            deriv g w / g w‖ ≤
          ‖(n : ℂ) / ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
            ‖deriv g w / g w‖ := by
        have h := dist_triangle
          ((n : ℂ) / ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) 0
          (-(deriv g w / g w))
        simpa [dist_eq_norm] using h
      rw [hmain_norm θ] at htri
      linarith
    have hlower : max ((n : ℝ) / ε - M) 0 ≤ ‖deriv L w / L w‖ := by
      refine max_le_iff.mpr ⟨?_, norm_nonneg _⟩
      have htri : (n : ℝ) / ε ≤ ‖deriv L w / L w‖ + M := by
        have heq : (n : ℂ) / ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
            deriv L w / L w - deriv g w / g w := by
          rw [hratio θ]
          ring
        have hnorm_le : ‖(n : ℂ) /
            ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
            ‖deriv L w / L w‖ + ‖deriv g w / g w‖ := by
          rw [heq]
          exact norm_sub_le _ _
        rw [hmain_norm θ] at hnorm_le
        linarith
      linarith
    constructor
    · exact pow_le_pow_left₀ (le_max_right _ _) hlower 2
    · exact pow_le_pow_left₀ (norm_nonneg _) hupper 2
  have hcont_integrand : Continuous
      (fun θ : ℝ =>
        ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by
    have heq : (fun θ : ℝ =>
        ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) =
        fun θ : ℝ =>
          ‖(n : ℂ) / ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            deriv g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
              g (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
      funext θ
      rw [hratio θ]
    rw [heq]
    exact circleLogDerivativeContinuous
      (fun w hw => ⟨(hprop w hw).1, (hprop w hw).2.1⟩) hε0 hεδ1
  have hInt : IntervalIntegrable
      (fun θ : ℝ =>
        ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    hcont_integrand.intervalIntegrable 0 (2 * Real.pi)
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  constructor
  · have hmono := intervalIntegral.integral_mono_on h2pi
      intervalIntegrable_const hInt (fun θ _ => (hpoint θ).1)
    rw [intervalIntegral.integral_const] at hmono
    simp only [smul_eq_mul] at hmono
    have heq : (2 * Real.pi - 0) * (max ((n : ℝ) / ε - M) 0) ^ 2 =
        2 * Real.pi * (max ((n : ℝ) / ε - M) 0) ^ 2 := by ring
    rw [heq] at hmono
    exact hmono
  · have hmono := intervalIntegral.integral_mono_on h2pi
      hInt intervalIntegrable_const (fun θ _ => (hpoint θ).2)
    rw [intervalIntegral.integral_const] at hmono
    simp only [smul_eq_mul] at hmono
    have heq : (2 * Real.pi - 0) * ((n : ℝ) / ε + M) ^ 2 =
        2 * Real.pi * ((n : ℝ) / ε + M) ^ 2 := by ring
    rw [heq] at hmono
    exact hmono
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedCircleLogDerivativeEnergy : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℤ, 0 ≤ k → (k < (Module.finrank ℤ E.toAffine.Point : ℤ) → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 2 * Real.pi * ((k : ℝ) + 1 / 2) ^ 2 / ε ^ 2 ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)) ∧ ((Module.finrank ℤ E.toAffine.Point : ℤ) < k → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) ≤ 2 * Real.pi * ((k : ℝ) - 1 / 2) ^ 2 / ε ^ 2)) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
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
  obtain ⟨M, hM, hV⟩ := circleLogDerivativeEnergyBound hgana hg1 hLg
  have hsmall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < 1 / (2 * M) := by
    refine Metric.mem_nhdsWithin_iff.mpr
      ⟨1 / (2 * M), by positivity, fun ε hεmem => ?_⟩
    obtain ⟨hεδ, hεpos⟩ := hεmem
    have hε0 : 0 < ε := hεpos
    have hεδist : dist ε 0 < 1 / (2 * M) := hεδ
    rw [dist_zero_right, Real.norm_of_nonneg (le_of_lt hε0)] at hεδist
    exact hεδist
  have hnr : n = Module.finrank ℤ E.toAffine.Point := by
    rcases lt_trichotomy n (Module.finrank ℤ E.toAffine.Point) with hlt | heq | hgt
    · exfalso
      have hk : (n : ℤ) < (Module.finrank ℤ E.toAffine.Point : ℤ) := by
        exact_mod_cast hlt
      have hk0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
      have hfalse : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
        filter_upwards [self_mem_nhdsWithin, (hcorr (n : ℤ) hk0).1 hk, hV,
          hsmall] with ε hεpos hε1 hε2 hε3
        have hε0 : 0 < ε := hεpos
        push_cast at hε1
        have h2Mε : 2 * M * ε < 1 := by
          have hmul := mul_lt_mul_of_pos_left hε3 (show (0 : ℝ) < 2 * M by positivity)
          rw [mul_one_div, div_self (by positivity : (2 * M) ≠ 0)] at hmul
          linarith
        have hkey : ((n : ℝ) + M * ε) ^ 2 < ((n : ℝ) + 1 / 2) ^ 2 := by
          nlinarith [mul_pos (show (0 : ℝ) < 1 / 2 - M * ε by linarith)
            (show (0 : ℝ) < 2 * (n : ℝ) + 1 / 2 + M * ε by positivity)]
        have hscaled1 : 2 * Real.pi * ((n : ℝ) + 1 / 2) ^ 2 ≤
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
                L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) *
              ε ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hε1 (by positivity : (0 : ℝ) ≤ ε ^ 2)
          have heq : (2 * Real.pi * ((n : ℝ) + 1 / 2) ^ 2 / ε ^ 2) * ε ^ 2 =
              2 * Real.pi * ((n : ℝ) + 1 / 2) ^ 2 := by
            field_simp
          rw [heq] at hmul
          exact hmul
        have hscaled2 :
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
                L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) *
              ε ^ 2 ≤ 2 * Real.pi * ((n : ℝ) + M * ε) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hε2.2
            (by positivity : (0 : ℝ) ≤ ε ^ 2)
          have heq : (2 * Real.pi * ((n : ℝ) / ε + M) ^ 2) * ε ^ 2 =
              2 * Real.pi * ((n : ℝ) + M * ε) ^ 2 := by
            field_simp
          rw [heq] at hmul
          exact hmul
        have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
        nlinarith [hscaled1, hscaled2, mul_lt_mul_of_pos_left hkey hpi]
      obtain ⟨ε, hε⟩ := hfalse.exists
      exact hε.elim
    · exact heq
    · exfalso
      have hk : (Module.finrank ℤ E.toAffine.Point : ℤ) < (n : ℤ) := by
        exact_mod_cast hgt
      have hk0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hgt
        exact_mod_cast hpos
      have hfalse : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
        filter_upwards [self_mem_nhdsWithin, (hcorr (n : ℤ) hk0).2 hk, hV,
          hsmall] with ε hεpos hε1 hε2 hε3
        have hε0 : 0 < ε := hεpos
        push_cast at hε1
        have h2Mε : 2 * M * ε < 1 := by
          have hmul := mul_lt_mul_of_pos_left hε3 (show (0 : ℝ) < 2 * M by positivity)
          rw [mul_one_div, div_self (by positivity : (2 * M) ≠ 0)] at hmul
          linarith
        have hkey : ((n : ℝ) - 1 / 2) ^ 2 < ((n : ℝ) - M * ε) ^ 2 := by
          nlinarith [mul_pos (show (0 : ℝ) < 1 / 2 - M * ε by linarith)
            (show (0 : ℝ) < 2 * (n : ℝ) - 1 / 2 - M * ε by linarith)]
        have hscaled1 : 2 * Real.pi * ((n : ℝ) - M * ε) ^ 2 ≤
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
                L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) *
              ε ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hε2.1
            (by positivity : (0 : ℝ) ≤ ε ^ 2)
          have hle : 2 * Real.pi * ((n : ℝ) - M * ε) ^ 2 ≤
              (2 * Real.pi * (max ((n : ℝ) / ε - M) 0) ^ 2) * ε ^ 2 := by
            have heq : (2 * Real.pi * (max ((n : ℝ) / ε - M) 0) ^ 2) * ε ^ 2 =
                2 * Real.pi * ((max ((n : ℝ) / ε - M) 0) * ε) ^ 2 := by ring
            rw [heq]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have heq2 : ((n : ℝ) - M * ε) ^ 2 =
                (((n : ℝ) - M * ε) / ε * ε) ^ 2 := by
              field_simp
            rw [heq2]
            have hnm : (0 : ℝ) ≤ (n : ℝ) - M * ε := by linarith
            refine pow_le_pow_left₀
              (mul_nonneg (div_nonneg hnm (le_of_lt hε0)) (le_of_lt hε0)) ?_ 2
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hε0)
            have heq3 : ((n : ℝ) - M * ε) / ε = (n : ℝ) / ε - M := by
              field_simp
            rw [heq3]
            exact le_max_left _ _
          linarith
        have hscaled2 :
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖deriv L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
                L (1 + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) *
              ε ^ 2 ≤ 2 * Real.pi * ((n : ℝ) - 1 / 2) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hε1
            (by positivity : (0 : ℝ) ≤ ε ^ 2)
          have heq : (2 * Real.pi * ((n : ℝ) - 1 / 2) ^ 2 / ε ^ 2) * ε ^ 2 =
              2 * Real.pi * ((n : ℝ) - 1 / 2) ^ 2 := by
            field_simp
          rw [heq] at hmul
          exact hmul
        have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
        nlinarith [hscaled1, hscaled2, mul_lt_mul_of_pos_left hkey hpi]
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
