import Mathlib
theorem squareLocalData {L g : ℂ → ℂ} {n : ℕ} {η : ℝ}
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
theorem squareInnerContinuous {F : ℝ → ℝ → ℂ} {C : ℝ}
    (hbound : ∀ u : ℝ, u ∈ Set.Ioo (-1) 2 → ∀ v : ℝ, v ∈ Set.Icc 0 1 →
      ‖F u v‖ ≤ C)
    (hvcont : ∀ u : ℝ, u ∈ Set.Ioo (-1) 2 →
      ContinuousOn (F u) (Set.Icc 0 1))
    (hucont : ∀ u : ℝ, u ∈ Set.Icc 0 1 → ∀ v : ℝ, v ∈ Set.Icc 0 1 →
      ContinuousAt (fun u' : ℝ => F u' v) u) :
    ContinuousOn (fun u : ℝ => ∫ v in (0 : ℝ)..1, F u v)
      (Set.Icc 0 1) := by
  intro u0 hu0
  have hu0Ioo : u0 ∈ Set.Ioo (-1) 2 :=
    ⟨by linarith [hu0.1], by linarith [hu0.2]⟩
  have hev : ∀ᶠ u : ℝ in nhds u0, u ∈ Set.Ioo (-1) 2 :=
    Ioo_mem_nhds hu0Ioo.1 hu0Ioo.2
  have hcontAt : ContinuousAt
      (fun u : ℝ => ∫ v in (0 : ℝ)..1, F u v) u0 := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ : ℝ => C) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev] with u hu
      have h := (hvcont u hu).mono Set.Ioc_subset_Icc_self
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact h.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hev] with u hu
      refine Filter.Eventually.of_forall (fun v hv => ?_)
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
      exact hbound u hu v ⟨le_of_lt hv.1, hv.2⟩
    · refine Filter.Eventually.of_forall (fun v hv => ?_)
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
      exact hucont u0 hu0 v ⟨le_of_lt hv.1, hv.2⟩
  exact hcontAt.continuousWithinAt
theorem squareCoeffNe (n : ℕ) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      ((u : ℂ) + (v : ℂ) * Complex.I) ^ n) ≠ 0 := by
  have hanti : ∀ c : ℂ, ∀ m : ℕ,
      (∫ t in (0 : ℝ)..1, ((t : ℂ) + c) ^ m) =
        ((1 + c) ^ (m + 1) - c ^ (m + 1)) / ((m : ℂ) + 1) := by
    intro c m
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun t : ℝ => ((t : ℂ) + c) ^ (m + 1) / ((m : ℂ) + 1))
        (((t : ℂ) + c) ^ m) t := by
      intro t _
      have hbase : HasDerivAt (fun t : ℝ => (t : ℂ) + c) 1 t := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
          simpa using (hasDerivAt_id t).ofReal_comp
        simpa using h1.add_const c
      have hpow := (hbase.pow (m + 1)).div_const ((m : ℂ) + 1)
      refine hpow.congr_deriv ?_
      rw [Nat.add_sub_cancel]
      have hm1 : ((m : ℂ) + 1) ≠ 0 := by
        have h : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        intro hzero
        have hre := congrArg Complex.re hzero
        simp at hre
        have hmR : (0 : ℝ) ≤ (m : ℝ) := by positivity
        linarith
      field_simp
      push_cast
      ring
    have hint : IntervalIntegrable (fun t : ℝ => ((t : ℂ) + c) ^ m)
        MeasureTheory.volume 0 1 :=
      ((Complex.continuous_ofReal.add continuous_const).pow m).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Complex.ofReal_one, Complex.ofReal_zero]
    rw [sub_div]
    simp
  have hinner : ∀ u : ℝ,
      (∫ v in (0 : ℝ)..1, ((u : ℂ) + (v : ℂ) * Complex.I) ^ n) =
        (((u : ℂ) + Complex.I) ^ (n + 1) - (u : ℂ) ^ (n + 1)) /
          (Complex.I * ((n : ℂ) + 1)) := by
    intro u
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun v : ℝ => ((u : ℂ) + (v : ℂ) * Complex.I) ^ (n + 1) /
          (Complex.I * ((n : ℂ) + 1)))
        (((u : ℂ) + (v : ℂ) * Complex.I) ^ n) v := by
      intro v _
      have hbase : HasDerivAt
          (fun v : ℝ => (u : ℂ) + (v : ℂ) * Complex.I) Complex.I v := by
        have h1 : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v := by
          simpa using (hasDerivAt_id v).ofReal_comp
        simpa using (h1.mul_const Complex.I).const_add (u : ℂ)
      have hpow := (hbase.pow (n + 1)).div_const
        (Complex.I * ((n : ℂ) + 1))
      refine hpow.congr_deriv ?_
      rw [Nat.add_sub_cancel]
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by
        intro hzero
        have hre := congrArg Complex.re hzero
        simp at hre
        have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
        linarith
      field_simp
      push_cast
      ring
    have hint : IntervalIntegrable
        (fun v : ℝ => ((u : ℂ) + (v : ℂ) * Complex.I) ^ n)
        MeasureTheory.volume 0 1 :=
      ((continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).pow n).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [sub_div]
  have hAform : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        ((u : ℂ) + (v : ℂ) * Complex.I) ^ n) =
      ((1 + Complex.I) ^ (n + 2) - Complex.I ^ (n + 2) - 1) /
        (Complex.I * ((n : ℂ) + 1) * ((n : ℂ) + 2)) := by
    rw [intervalIntegral.integral_congr (fun u _ => hinner u),
      intervalIntegral.integral_div]
    have hsub : (∫ u in (0 : ℝ)..1,
          (((u : ℂ) + Complex.I) ^ (n + 1) - (u : ℂ) ^ (n + 1))) =
        ((1 + Complex.I) ^ (n + 2) - Complex.I ^ (n + 2)) /
          ((n : ℂ) + 2) - 1 / ((n : ℂ) + 2) := by
      have hint1 : IntervalIntegrable
          (fun u : ℝ => ((u : ℂ) + Complex.I) ^ (n + 1))
          MeasureTheory.volume 0 1 :=
        ((Complex.continuous_ofReal.add continuous_const).pow
          (n + 1)).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable
          (fun u : ℝ => (u : ℂ) ^ (n + 1)) MeasureTheory.volume 0 1 :=
        (Complex.continuous_ofReal.pow (n + 1)).intervalIntegrable 0 1
      have hI1 : (∫ u in (0 : ℝ)..1,
            ((u : ℂ) + Complex.I) ^ (n + 1)) =
          ((1 + Complex.I) ^ (n + 2) - Complex.I ^ (n + 2)) /
            ((n : ℂ) + 2) := by
        have h := hanti Complex.I (n + 1)
        have hcast : ((n + 1 : ℕ) : ℂ) + 1 = (n : ℂ) + 2 := by
          push_cast
          ring
        rw [hcast] at h
        exact h
      have h01 : (∫ u in (0 : ℝ)..1, (u : ℂ) ^ (n + 1)) =
          1 / ((n : ℂ) + 2) := by
        have h := hanti 0 (n + 1)
        have hcast : ((n + 1 : ℕ) : ℂ) + 1 = (n : ℂ) + 2 := by
          push_cast
          ring
        rw [hcast] at h
        simpa using h
      rw [intervalIntegral.integral_sub hint1 hint2, hI1, h01]
    rw [hsub]
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by
      intro hzero
      have hre := congrArg Complex.re hzero
      simp at hre
      have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by
      intro hzero
      have hre := congrArg Complex.re hzero
      simp at hre
      have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith
    field_simp
  rw [hAform]
  refine div_ne_zero ?_ ?_
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      intro hzero
      have him := congrArg Complex.im hzero
      simp [pow_two] at him
    · intro hzero
      have heq : (1 + Complex.I) ^ (n + 2) = 1 + Complex.I ^ (n + 2) := by
        linear_combination hzero
      have hnorm := congrArg norm heq
      have hsq : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        norm_num [Complex.normSq_apply]
      have hleft : ‖(1 + Complex.I) ^ (n + 2)‖ ^ 2 = (2 : ℝ) ^ (n + 2) := by
        rw [norm_pow, ← pow_mul, Nat.mul_comm (n + 2) 2, pow_mul, hsq]
      have hright : ‖(1 : ℂ) + Complex.I ^ (n + 2)‖ ≤ 2 := by
        refine le_trans (norm_add_le _ _) ?_
        simp only [norm_one, norm_pow, Complex.norm_I, one_pow]
        norm_num
      have hle : (2 : ℝ) ^ (n + 2) ≤ 4 := by
        have hnn : (0 : ℝ) ≤ ‖(1 : ℂ) + Complex.I ^ (n + 2)‖ :=
          norm_nonneg _
        nlinarith [hnorm, hleft, hright, hnn]
      have hge : (8 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
        have h : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (n + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h
        exact h
      linarith
  · have hn1 : ((n : ℂ) + 1) ≠ 0 := by
      intro hzero
      have hre := congrArg Complex.re hzero
      simp at hre
      have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by
      intro hzero
      have hre := congrArg Complex.re hzero
      simp at hre
      have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero hn1) hn2
theorem squareAreaIntegralBound {L g : ℂ → ℂ} {n : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ∃ c0 M : ℝ, 0 < c0 ∧ 0 < M ∧
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        c0 * ε ^ n ≤ ‖∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          L (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))‖ ∧
        ‖∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          L (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))‖ ≤
          M * ε ^ n := by
  set A : ℂ := ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    ((u : ℂ) + (v : ℂ) * Complex.I) ^ n with hAdef
  have hA : A ≠ 0 := squareCoeffNe n
  set c0 : ℝ := ‖g 1‖ * ‖A‖ / 2 with hc0def
  have hc0 : 0 < c0 := by
    rw [hc0def]
    exact div_pos (mul_pos (norm_pos_iff.mpr hg1) (norm_pos_iff.mpr hA))
      (by norm_num)
  set η : ℝ := c0 / (2 : ℝ) ^ n with hηdef
  have hη : 0 < η := div_pos hc0 (pow_pos (by norm_num) n)
  obtain ⟨M0, δ1, hM0, hδ1pos, hprop⟩ :=
    squareLocalData hgana hg1 hη hLg
  refine ⟨c0, M0 * (2 : ℝ) ^ n, hc0,
    mul_pos hM0 (pow_pos (by norm_num) n),
    Metric.mem_nhdsWithin_iff.mpr
      ⟨min (δ1 / 3) 1, lt_min (by positivity) one_pos,
        fun ε hεmem => ?_⟩⟩
  obtain ⟨hεδ, hεpos⟩ := hεmem
  have hε0 : 0 < ε := hεpos
  have hεδ' : ε < min (δ1 / 3) 1 := by
    have hεδist : dist ε 0 < min (δ1 / 3) 1 := hεδ
    rw [dist_zero_right, Real.norm_of_nonneg (le_of_lt hε0)] at hεδist
    exact hεδist
  have hε3 : ε < δ1 / 3 := lt_of_lt_of_le hεδ' (min_le_left _ _)
  have hnormz : ∀ u v : ℝ,
      ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ≤ |u| + |v| := by
    intro u v
    refine le_trans (norm_add_le _ _) ?_
    simp [Complex.norm_real, norm_mul, Real.norm_eq_abs]
  have hdistIcc : ∀ u v : ℝ, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 →
      dist (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)) 1 < δ1 := by
    intro u v hu hv
    rw [dist_eq_norm]
    have hsub : (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)) - 1 =
        (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) := by ring
    rw [hsub, norm_mul]
    have hεnorm : ‖(ε : ℂ)‖ = ε := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    rw [hεnorm]
    have hz : ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ≤ 2 := by
      refine le_trans (hnormz u v) ?_
      rw [abs_of_nonneg hu.1, abs_of_nonneg hv.1]
      linarith [hu.2, hv.2]
    have hle : ε * ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ≤ ε * 2 :=
      mul_le_mul_of_nonneg_left hz (le_of_lt hε0)
    linarith
  have hdistIoo : ∀ u : ℝ, u ∈ Set.Ioo (-1) 2 → ∀ v : ℝ,
      v ∈ Set.Icc 0 1 →
      dist (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)) 1 < δ1 := by
    intro u hu v hv
    rw [dist_eq_norm]
    have hsub : (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)) - 1 =
        (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) := by ring
    rw [hsub, norm_mul]
    have hεnorm : ‖(ε : ℂ)‖ = ε := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    rw [hεnorm]
    have huabs : |u| < 2 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
    have hz : ‖(u : ℂ) + (v : ℂ) * Complex.I‖ < 3 := by
      refine lt_of_le_of_lt (hnormz u v) ?_
      rw [abs_of_nonneg hv.1]
      linarith [huabs, hv.2]
    have hlt : ε * ‖(u : ℂ) + (v : ℂ) * Complex.I‖ < ε * 3 :=
      mul_lt_mul_of_pos_left hz hε0
    linarith
  set Fb : ℝ → ℝ → ℂ := fun u v =>
    ((u : ℂ) + (v : ℂ) * Complex.I) ^ n *
      g (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)) with hFbdef
  set Fc : ℝ → ℝ → ℂ := fun u v =>
    ((u : ℂ) + (v : ℂ) * Complex.I) ^ n * g 1 with hFcdef
  have hg_contOn : ContinuousOn g (Metric.ball (1 : ℂ) δ1) := by
    intro x hx
    rw [Metric.mem_ball] at hx
    exact (hprop x hx).1.continuousAt.continuousWithinAt
  have hFb_v : ∀ u : ℝ, u ∈ Set.Ioo (-1) 2 →
      ContinuousOn (Fb u) (Set.Icc 0 1) := by
    intro u hu
    have hfactor : ContinuousOn
        (fun v : ℝ => ((u : ℂ) + (v : ℂ) * Complex.I) ^ n)
        (Set.Icc 0 1) :=
      ((continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).pow n).continuousOn
    have hpoint : Continuous
        (fun v : ℝ => (1 : ℂ) + (ε : ℂ) *
          ((u : ℂ) + (v : ℂ) * Complex.I)) :=
      continuous_const.add (continuous_const.mul
        (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const)))
    have hgpart : ContinuousOn
        (fun v : ℝ => g (1 + (ε : ℂ) *
          ((u : ℂ) + (v : ℂ) * Complex.I))) (Set.Icc 0 1) :=
      ContinuousOn.comp hg_contOn hpoint.continuousOn
        (fun v hv => by
          rw [Metric.mem_ball]
          exact hdistIoo u hu v hv)
    exact hfactor.mul hgpart
  have hFb_u : ∀ u : ℝ, u ∈ Set.Icc 0 1 → ∀ v : ℝ,
      v ∈ Set.Icc 0 1 → ContinuousAt (fun u' : ℝ => Fb u' v) u := by
    intro u hu v hv
    have hfactor : ContinuousAt
        (fun u' : ℝ => ((u' : ℂ) + (v : ℂ) * Complex.I) ^ n) u :=
      ((Complex.continuous_ofReal.add continuous_const).pow n).continuousAt
    have hpoint : ContinuousAt
        (fun u' : ℝ => (1 : ℂ) + (ε : ℂ) *
          ((u' : ℂ) + (v : ℂ) * Complex.I)) u :=
      (continuous_const.add (continuous_const.mul
        (Complex.continuous_ofReal.add continuous_const))).continuousAt
    have hgpart : ContinuousAt
        (fun u' : ℝ => g (1 + (ε : ℂ) *
          ((u' : ℂ) + (v : ℂ) * Complex.I))) u :=
      ContinuousAt.comp (g := g)
        (f := fun u' : ℝ => (1 : ℂ) + (ε : ℂ) *
          ((u' : ℂ) + (v : ℂ) * Complex.I))
        ((hprop _ (hdistIcc u v hu hv)).1.continuousAt) hpoint
    exact hfactor.mul hgpart
  have hFb_bound : ∀ u : ℝ, u ∈ Set.Ioo (-1) 2 → ∀ v : ℝ,
      v ∈ Set.Icc 0 1 → ‖Fb u v‖ ≤ (3 : ℝ) ^ n * M0 := by
    intro u hu v hv
    have huabs : |u| < 2 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
    have hz : ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ≤ 3 := by
      refine le_trans (hnormz u v) ?_
      rw [abs_of_nonneg hv.1]
      linarith [le_of_lt huabs, hv.2]
    have h1 : ‖((u : ℂ) + (v : ℂ) * Complex.I) ^ n‖ ≤ (3 : ℝ) ^ n := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hz n
    have h2 : ‖g (1 + (ε : ℂ) *
        ((u : ℂ) + (v : ℂ) * Complex.I))‖ ≤ M0 :=
      (hprop _ (hdistIoo u hu v hv)).2.1
    calc ‖Fb u v‖ = ‖((u : ℂ) + (v : ℂ) * Complex.I) ^ n‖ *
          ‖g (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))‖ := by
          rw [hFbdef]
          simp only []
          rw [norm_mul]
      _ ≤ (3 : ℝ) ^ n * M0 :=
          mul_le_mul h1 h2 (norm_nonneg _)
            (pow_nonneg (by norm_num) n)
  have hFc_v : ∀ u : ℝ, u ∈ Set.Ioo (-1) 2 →
      ContinuousOn (Fc u) (Set.Icc 0 1) := by
    intro u _
    exact (((continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).pow n).mul
      continuous_const).continuousOn
  have hFc_u : ∀ u : ℝ, u ∈ Set.Icc 0 1 → ∀ v : ℝ,
      v ∈ Set.Icc 0 1 → ContinuousAt (fun u' : ℝ => Fc u' v) u := by
    intro u _ v _
    exact (((Complex.continuous_ofReal.add continuous_const).pow n).mul
      continuous_const).continuousAt
  have hFc_bound : ∀ u : ℝ, u ∈ Set.Ioo (-1) 2 → ∀ v : ℝ,
      v ∈ Set.Icc 0 1 → ‖Fc u v‖ ≤ (3 : ℝ) ^ n * ‖g 1‖ := by
    intro u hu v hv
    have huabs : |u| < 2 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
    have hz : ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ≤ 3 := by
      refine le_trans (hnormz u v) ?_
      rw [abs_of_nonneg hv.1]
      linarith [le_of_lt huabs, hv.2]
    have h1 : ‖((u : ℂ) + (v : ℂ) * Complex.I) ^ n‖ ≤ (3 : ℝ) ^ n := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hz n
    calc ‖Fc u v‖ = ‖((u : ℂ) + (v : ℂ) * Complex.I) ^ n‖ * ‖g 1‖ := by
          rw [hFcdef]
          simp only []
          rw [norm_mul]
      _ ≤ (3 : ℝ) ^ n * ‖g 1‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hFb_contOn : ContinuousOn
      (fun u : ℝ => ∫ v in (0 : ℝ)..1, Fb u v) (Set.Icc 0 1) :=
    squareInnerContinuous hFb_bound hFb_v hFb_u
  have hFc_contOn : ContinuousOn
      (fun u : ℝ => ∫ v in (0 : ℝ)..1, Fc u v) (Set.Icc 0 1) :=
    squareInnerContinuous hFc_bound hFc_v hFc_u
  have hFb_int : IntervalIntegrable
      (fun u : ℝ => ∫ v in (0 : ℝ)..1, Fb u v)
      MeasureTheory.volume 0 1 :=
    hFb_contOn.intervalIntegrable_of_Icc (by norm_num)
  have hFc_int : IntervalIntegrable
      (fun u : ℝ => ∫ v in (0 : ℝ)..1, Fc u v)
      MeasureTheory.volume 0 1 :=
    hFc_contOn.intervalIntegrable_of_Icc (by norm_num)
  set B : ℂ := ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, Fb u v with hBdef
  set C : ℂ := ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, Fc u v with hCdef
  have hpoint_bound : ∀ u v : ℝ, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 →
      ‖Fb u v‖ ≤ (2 : ℝ) ^ n * M0 := by
    intro u v hu hv
    have hz : ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ≤ 2 := by
      refine le_trans (hnormz u v) ?_
      rw [abs_of_nonneg hu.1, abs_of_nonneg hv.1]
      linarith [hu.2, hv.2]
    have h1 : ‖((u : ℂ) + (v : ℂ) * Complex.I) ^ n‖ ≤ (2 : ℝ) ^ n := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hz n
    have h2 : ‖g (1 + (ε : ℂ) *
        ((u : ℂ) + (v : ℂ) * Complex.I))‖ ≤ M0 :=
      (hprop _ (hdistIcc u v hu hv)).2.1
    calc ‖Fb u v‖ = ‖((u : ℂ) + (v : ℂ) * Complex.I) ^ n‖ *
          ‖g (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))‖ := by
          rw [hFbdef]
          simp only []
          rw [norm_mul]
      _ ≤ (2 : ℝ) ^ n * M0 :=
          mul_le_mul h1 h2 (norm_nonneg _)
            (pow_nonneg (by norm_num) n)
  have hBupper : ‖B‖ ≤ M0 * (2 : ℝ) ^ n := by
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1)
      (f := fun u : ℝ => ∫ v in (0 : ℝ)..1, Fb u v)
      (C := (2 : ℝ) ^ n * M0) (fun u hu => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have huIcc : u ∈ Set.Icc 0 1 := ⟨le_of_lt hu.1, hu.2⟩
        have hinner := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := 1) (f := fun v : ℝ => Fb u v)
          (C := (2 : ℝ) ^ n * M0) (fun v hv => by
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
            exact hpoint_bound u v huIcc ⟨le_of_lt hv.1, hv.2⟩)
        simpa using hinner)
    rw [hBdef]
    have h := houter
    simp only [sub_zero, abs_one, mul_one] at h
    have heq : (2 : ℝ) ^ n * M0 = M0 * (2 : ℝ) ^ n := by ring
    rwa [heq] at h
  have hCeq : C = A * g 1 := by
    have h1 : C = ∫ u in (0 : ℝ)..1,
        (∫ v in (0 : ℝ)..1,
          ((u : ℂ) + (v : ℂ) * Complex.I) ^ n) * g 1 := by
      rw [hCdef]
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      show (∫ v in (0 : ℝ)..1,
          ((u : ℂ) + (v : ℂ) * Complex.I) ^ n * g 1) = _
      rw [intervalIntegral.integral_mul_const]
    rw [h1, hAdef, intervalIntegral.integral_mul_const]
  have hdiff_eq : B - C = ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      ((u : ℂ) + (v : ℂ) * Complex.I) ^ n *
        (g (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)) - g 1) := by
    rw [hBdef, hCdef,
      ← intervalIntegral.integral_sub hFb_int hFc_int]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have huIoo : u ∈ Set.Ioo (-1) 2 :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hFb_v_int : IntervalIntegrable (Fb u)
        MeasureTheory.volume 0 1 :=
      (hFb_v u huIoo).intervalIntegrable_of_Icc (by norm_num)
    have hFc_v_int : IntervalIntegrable (Fc u)
        MeasureTheory.volume 0 1 :=
      (hFc_v u huIoo).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_sub hFb_v_int hFc_v_int]
    refine intervalIntegral.integral_congr (fun v _ => ?_)
    rw [hFbdef, hFcdef]
    simp only []
    ring
  have hdiff_le : ‖B - C‖ ≤ c0 := by
    rw [hdiff_eq]
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1)
      (f := fun u : ℝ => ∫ v in (0 : ℝ)..1,
        ((u : ℂ) + (v : ℂ) * Complex.I) ^ n *
          (g (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)) - g 1))
      (C := c0) (fun u hu => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have huIcc : u ∈ Set.Icc 0 1 := ⟨le_of_lt hu.1, hu.2⟩
        have hinner := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := 1)
          (f := fun v : ℝ => ((u : ℂ) + (v : ℂ) * Complex.I) ^ n *
            (g (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)) - g 1))
          (C := c0) (fun v hv => by
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
            have hvIcc : v ∈ Set.Icc 0 1 := ⟨le_of_lt hv.1, hv.2⟩
            have hz : ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ≤ 2 := by
              refine le_trans (hnormz u v) ?_
              rw [abs_of_nonneg huIcc.1, abs_of_nonneg hvIcc.1]
              linarith [huIcc.2, hvIcc.2]
            have h1 : ‖((u : ℂ) + (v : ℂ) * Complex.I) ^ n‖ ≤
                (2 : ℝ) ^ n := by
              rw [norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) hz n
            have h2 : ‖g (1 + (ε : ℂ) *
                ((u : ℂ) + (v : ℂ) * Complex.I)) - g 1‖ ≤ η :=
              (hprop _ (hdistIcc u v huIcc hvIcc)).2.2.1
            calc ‖((u : ℂ) + (v : ℂ) * Complex.I) ^ n *
                  (g (1 + (ε : ℂ) *
                    ((u : ℂ) + (v : ℂ) * Complex.I)) - g 1)‖ =
                  ‖((u : ℂ) + (v : ℂ) * Complex.I) ^ n‖ *
                    ‖g (1 + (ε : ℂ) *
                      ((u : ℂ) + (v : ℂ) * Complex.I)) - g 1‖ :=
                  norm_mul _ _
              _ ≤ (2 : ℝ) ^ n * η :=
                  mul_le_mul h1 h2 (norm_nonneg _)
                    (pow_nonneg (by norm_num) n)
              _ = c0 := by
                  rw [hηdef]
                  exact mul_div_cancel₀ c0
                    (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)))
        simpa using hinner)
    simpa using houter
  have hBlower : c0 ≤ ‖B‖ := by
    have hCnorm : ‖C‖ = 2 * c0 := by
      rw [hCeq, norm_mul, hc0def]
      ring
    have htri : ‖C‖ ≤ ‖B‖ + ‖B - C‖ := by
      have h := norm_sub_le B (B - C)
      have heq : B - (B - C) = C := by ring
      rw [heq] at h
      exact h
    linarith
  have hFeq : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        L (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))) =
      (ε : ℂ) ^ n * B := by
    have h1 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          L (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))) =
        ∫ u in (0 : ℝ)..1, (ε : ℂ) ^ n *
          (∫ v in (0 : ℝ)..1, Fb u v) := by
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun v hv => ?_)
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
      set w : ℂ := 1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) with hwdef
      have hLw := (hprop w (hdistIcc u v hu hv)).2.2.2
      have hw1 : w - 1 = (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) := by
        rw [hwdef]
        ring
      rw [hLw, hw1, mul_pow, hFbdef]
      simp only []
      ring
    rw [h1, hBdef, intervalIntegral.integral_const_mul]
  have hFnorm : ‖∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        L (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))‖ =
      ε ^ n * ‖B‖ := by
    rw [hFeq, norm_mul, norm_pow]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
  constructor
  · rw [hFnorm]
    have h := mul_le_mul_of_nonneg_left hBlower
      (pow_nonneg (le_of_lt hε0) n)
    have heq : ε ^ n * c0 = c0 * ε ^ n := by ring
    rwa [heq] at h
  · rw [hFnorm]
    have h := mul_le_mul_of_nonneg_left hBupper
      (pow_nonneg (le_of_lt hε0) n)
    have heq : ε ^ n * (M0 * (2 : ℝ) ^ n) =
        (M0 * (2 : ℝ) ^ n) * ε ^ n := by ring
    rwa [heq] at h
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedSquareAreaIntegral : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℕ, (k < Module.finrank ℤ E.toAffine.Point → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, L (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))‖ ^ 2 ≤ ε ^ (2 * k + 1)) ∧ (Module.finrank ℤ E.toAffine.Point < k → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ^ (2 * k) ≤ ε * ‖∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, L (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))‖ ^ 2)) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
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
  obtain ⟨c0, M, hc0, hM, hV⟩ := squareAreaIntegralBound hgana hg1 hLg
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
            ‖∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
              L (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))‖ ^ 2 :=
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
        have hsq : ‖∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
              L (1 + (ε : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))‖ ^ 2 ≤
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
