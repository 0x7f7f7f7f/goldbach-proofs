import Mathlib
theorem laplaceLocalData {L g : ℂ → ℂ} {n : ℕ} {η : ℝ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0) (hη : 0 < η)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z : ℂ, dist z 1 < δ →
      L z = (z - 1) ^ n • g z ∧ ‖g z‖ ≤ 2 * ‖g 1‖ ∧
      ‖g z - g 1‖ ≤ η ∧ ContinuousAt g z := by
  have hgpos : (0 : ℝ) < ‖g 1‖ := norm_pos_iff.mpr hg1
  have hnorm_ev : ∀ᶠ z : ℂ in nhds 1, ‖g z‖ ≤ 2 * ‖g 1‖ :=
    hgana.continuousAt.norm.eventually
      (eventually_le_nhds (by linarith))
  have hdiff_ev : ∀ᶠ z : ℂ in nhds 1, ‖g z - g 1‖ ≤ η := by
    have hcont : ContinuousAt (fun z : ℂ => ‖g z - g 1‖) 1 :=
      (hgana.continuousAt.sub (continuousAt_const (y := g 1))).norm
    have hlim : Filter.Tendsto (fun z : ℂ => ‖g z - g 1‖)
        (nhds 1) (nhds 0) := by
      simpa [ContinuousAt] using hcont
    exact hlim.eventually (eventually_le_nhds hη)
  have hev : ∀ᶠ z : ℂ in nhds 1, L z = (z - 1) ^ n • g z ∧
      ‖g z‖ ≤ 2 * ‖g 1‖ ∧ ‖g z - g 1‖ ≤ η ∧ ContinuousAt g z := by
    filter_upwards [hLg, hnorm_ev, hdiff_ev,
      hgana.eventually_analyticAt] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, hz2, hz3, hz4.continuousAt⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨min δ 1, lt_min hδpos one_pos, min_le_right δ 1,
    fun z hz => hδ (lt_of_lt_of_le hz (min_le_left δ 1))⟩
theorem laplaceKernelUpper {n : ℕ} {r : ℝ} (hr0 : 0 < r) :
    ∫ t in (0 : ℝ)..Real.sqrt r, Real.exp (-(t / r)) * t ^ n ≤
      (2 ^ (n + 1) * (Nat.factorial n : ℝ)) * r ^ (n + 1) := by
  have hsqrt : (0 : ℝ) ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hpoint : ∀ t : ℝ, t ∈ Set.Icc 0 (Real.sqrt r) →
      Real.exp (-(t / r)) * t ^ n ≤
        (2 ^ n * (Nat.factorial n : ℝ) * r ^ n) *
          Real.exp (-(t / (2 * r))) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht.1
    have hfact : (t / (2 * r)) ^ n / (Nat.factorial n : ℝ) ≤
        Real.exp (t / (2 * r)) :=
      Real.pow_div_factorial_le_exp (t / (2 * r)) (by positivity) n
    have hfactpos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have htn : t ^ n ≤ 2 ^ n * (Nat.factorial n : ℝ) * r ^ n *
        Real.exp (t / (2 * r)) := by
      have h1 : t ^ n / (2 ^ n * r ^ n * (Nat.factorial n : ℝ)) ≤
          Real.exp (t / (2 * r)) := by
        have heq : t ^ n / (2 ^ n * r ^ n * (Nat.factorial n : ℝ)) =
            (t / (2 * r)) ^ n / (Nat.factorial n : ℝ) := by
          rw [div_pow, mul_pow, div_div]
        rw [heq]
        exact hfact
      have hden : (0 : ℝ) < 2 ^ n * r ^ n * (Nat.factorial n : ℝ) := by
        positivity
      have h2 := (div_le_iff₀ hden).mp h1
      calc t ^ n ≤ Real.exp (t / (2 * r)) *
              (2 ^ n * r ^ n * (Nat.factorial n : ℝ)) := h2
        _ = 2 ^ n * (Nat.factorial n : ℝ) * r ^ n *
              Real.exp (t / (2 * r)) := by ring
    have hexp : Real.exp (-(t / r)) * Real.exp (t / (2 * r)) =
        Real.exp (-(t / (2 * r))) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    calc Real.exp (-(t / r)) * t ^ n
        ≤ Real.exp (-(t / r)) *
            (2 ^ n * (Nat.factorial n : ℝ) * r ^ n *
              Real.exp (t / (2 * r))) :=
          mul_le_mul_of_nonneg_left htn (Real.exp_nonneg _)
      _ = (2 ^ n * (Nat.factorial n : ℝ) * r ^ n) *
            (Real.exp (-(t / r)) * Real.exp (t / (2 * r))) := by ring
      _ = (2 ^ n * (Nat.factorial n : ℝ) * r ^ n) *
            Real.exp (-(t / (2 * r))) := by rw [hexp]
  have hcont1 : Continuous fun t : ℝ => Real.exp (-(t / r)) * t ^ n := by
    fun_prop
  have hcont2 : Continuous fun t : ℝ =>
      (2 ^ n * (Nat.factorial n : ℝ) * r ^ n) *
        Real.exp (-(t / (2 * r))) := by
    fun_prop
  have hmono : ∫ t in (0 : ℝ)..Real.sqrt r,
        Real.exp (-(t / r)) * t ^ n ≤
      ∫ t in (0 : ℝ)..Real.sqrt r,
        (2 ^ n * (Nat.factorial n : ℝ) * r ^ n) *
          Real.exp (-(t / (2 * r))) :=
    intervalIntegral.integral_mono_on hsqrt
      (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)
      hpoint
  have hexp_int : ∫ t in (0 : ℝ)..Real.sqrt r,
        Real.exp (-(t / (2 * r))) ≤ 2 * r := by
    have hrewrite : (∫ t in (0 : ℝ)..Real.sqrt r,
          Real.exp (-(t / (2 * r)))) =
        ∫ t in (0 : ℝ)..Real.sqrt r,
          Real.exp ((-(2 * r)⁻¹) * t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      show Real.exp (-(t / (2 * r))) =
        Real.exp ((-(2 * r)⁻¹) * t)
      rw [show (-(t / (2 * r))) = (-(2 * r)⁻¹) * t by
        rw [div_eq_mul_inv]
        ring]
    rw [hrewrite]
    have hderiv : ∀ t : ℝ, t ∈ Set.uIcc 0 (Real.sqrt r) →
        HasDerivAt (fun t : ℝ =>
          (-(2 * r)) * Real.exp ((-(2 * r)⁻¹) * t))
          (Real.exp ((-(2 * r)⁻¹) * t)) t := by
      intro t ht
      have hlin : HasDerivAt (fun t : ℝ => (-(2 * r)⁻¹) * t)
          (-(2 * r)⁻¹) t := by
        simpa using (hasDerivAt_id t).const_mul (-(2 * r)⁻¹)
      have hexp := ((Real.hasDerivAt_exp _).comp t hlin).const_mul
        (-(2 * r))
      have hcoef : (-(2 * r)) * (-(2 * r)⁻¹) = 1 := by
        rw [neg_mul_neg, mul_inv_cancel₀
          (mul_ne_zero (by norm_num) hr0.ne')]
      simp only [Function.comp_apply] at hexp
      have hder : (-(2 * r)) * (Real.exp ((-(2 * r)⁻¹) * t) *
            (-(2 * r)⁻¹)) = Real.exp ((-(2 * r)⁻¹) * t) := by
        calc (-(2 * r)) * (Real.exp ((-(2 * r)⁻¹) * t) *
              (-(2 * r)⁻¹))
            = ((-(2 * r)) * (-(2 * r)⁻¹)) *
              Real.exp ((-(2 * r)⁻¹) * t) := by ring
          _ = Real.exp ((-(2 * r)⁻¹) * t) := by rw [hcoef, one_mul]
      rwa [hder] at hexp
    have hcont_exp : Continuous fun t : ℝ =>
        Real.exp ((-(2 * r)⁻¹) * t) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_exp.intervalIntegrable _ _)]
    have hbound : Real.exp ((-(2 * r)⁻¹) * Real.sqrt r) ≤ 1 := by
      have hnn : (0 : ℝ) ≤ (2 * r)⁻¹ * Real.sqrt r := by positivity
      have hnonpos : (-(2 * r)⁻¹) * Real.sqrt r ≤ 0 := by
        have heq2 : (-(2 * r)⁻¹) * Real.sqrt r =
            -((2 * r)⁻¹ * Real.sqrt r) := by ring
        rw [heq2]
        linarith
      have hle := Real.exp_le_exp.mpr hnonpos
      simpa using hle
    have hpos : (0 : ℝ) ≤ Real.exp ((-(2 * r)⁻¹) * Real.sqrt r) :=
      Real.exp_nonneg _
    have heq : (-(2 * r)) * Real.exp ((-(2 * r)⁻¹) * Real.sqrt r) -
          (-(2 * r)) * Real.exp ((-(2 * r)⁻¹) * 0) =
        2 * r * (1 - Real.exp ((-(2 * r)⁻¹) * Real.sqrt r)) := by
      simp
      ring
    rw [heq]
    have hle2 : 2 * r * (1 - Real.exp ((-(2 * r)⁻¹) * Real.sqrt r)) ≤
        2 * r * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hmain : ∫ t in (0 : ℝ)..Real.sqrt r,
        (2 ^ n * (Nat.factorial n : ℝ) * r ^ n) *
          Real.exp (-(t / (2 * r))) ≤
      (2 ^ (n + 1) * (Nat.factorial n : ℝ)) * r ^ (n + 1) := by
    rw [intervalIntegral.integral_const_mul]
    calc (2 ^ n * (Nat.factorial n : ℝ) * r ^ n) *
          ∫ t in (0 : ℝ)..Real.sqrt r, Real.exp (-(t / (2 * r)))
        ≤ (2 ^ n * (Nat.factorial n : ℝ) * r ^ n) * (2 * r) :=
          mul_le_mul_of_nonneg_left hexp_int (by positivity)
      _ = (2 ^ (n + 1) * (Nat.factorial n : ℝ)) * r ^ (n + 1) := by
          rw [pow_succ, pow_succ]
          ring
  exact le_trans hmono hmain
theorem laplaceKernelLower {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Real.exp (-1) / (n + 1 : ℝ) * r ^ (n + 1) ≤
      ∫ t in (0 : ℝ)..Real.sqrt r, Real.exp (-(t / r)) * t ^ n := by
  have hsqrt : (0 : ℝ) ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hr_sqrt : r ≤ Real.sqrt r :=
    Real.le_sqrt_of_sq_le (by nlinarith [hr1, hr0])
  have hcont : Continuous fun t : ℝ => Real.exp (-(t / r)) * t ^ n := by
    fun_prop
  have hmono : ∫ t in (0 : ℝ)..r, Real.exp (-(t / r)) * t ^ n ≤
      ∫ t in (0 : ℝ)..Real.sqrt r, Real.exp (-(t / r)) * t ^ n := by
    have hsub := intervalIntegral.integral_interval_sub_left
      (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 (Real.sqrt r))
      (hcont.intervalIntegrable 0 r)
    have hnonneg : (0 : ℝ) ≤ ∫ t in r..Real.sqrt r,
        Real.exp (-(t / r)) * t ^ n :=
      intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
        (f := fun t : ℝ => Real.exp (-(t / r)) * t ^ n) hr_sqrt
        (fun t ht => mul_nonneg (Real.exp_nonneg _)
          (pow_nonneg (le_trans hr0.le ht.1) n))
    rw [← hsub] at hnonneg
    linarith
  have hlower : Real.exp (-1) / (n + 1 : ℝ) * r ^ (n + 1) ≤
      ∫ t in (0 : ℝ)..r, Real.exp (-(t / r)) * t ^ n := by
    have hpoint : ∀ t : ℝ, t ∈ Set.Icc 0 r →
        Real.exp (-1) * t ^ n ≤ Real.exp (-(t / r)) * t ^ n := by
      intro t ht
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht.1 n)
      apply Real.exp_le_exp.mpr
      have htr : t / r ≤ 1 := (div_le_one hr0).mpr ht.2
      linarith
    have hcont2 : Continuous fun t : ℝ => Real.exp (-1) * t ^ n := by
      fun_prop
    have hmono2 : ∫ t in (0 : ℝ)..r, Real.exp (-1) * t ^ n ≤
        ∫ t in (0 : ℝ)..r, Real.exp (-(t / r)) * t ^ n :=
      intervalIntegral.integral_mono_on hr0.le
        (hcont2.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
        hpoint
    have heq : ∫ t in (0 : ℝ)..r, Real.exp (-1) * t ^ n =
        Real.exp (-1) / (n + 1 : ℝ) * r ^ (n + 1) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      field_simp
      ring
    rw [heq] at hmono2
    exact hmono2
  exact le_trans hlower hmono
theorem laplaceTendstoZero {L g : ℂ → ℂ} {n k : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (hkn : k < n) :
    Filter.Tendsto (fun r : ℝ => ((r ^ (k + 1))⁻¹ : ℝ) •
      ∫ t in (0 : ℝ)..Real.sqrt r,
        Real.exp (-(t / r)) • L (1 + (t : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨δ, hδpos, hδle, hδ⟩ :=
    laplaceLocalData hgana hg1 (show (0 : ℝ) < 1 by norm_num) hLg
  set C : ℝ := 2 ^ (n + 1) * (Nat.factorial n : ℝ) with hCdef
  have hCpos : (0 : ℝ) < C := by
    rw [hCdef]
    positivity
  have hsqrt_ev : ∀ᶠ r : ℝ in nhds 0, Real.sqrt r < δ := by
    have hcont : ContinuousAt Real.sqrt 0 :=
      Real.continuous_sqrt.continuousAt
    have hlim : Filter.Tendsto Real.sqrt (nhds 0) (nhds 0) := by
      simpa [ContinuousAt] using hcont
    exact hlim.eventually (eventually_lt_nhds hδpos)
  refine squeeze_zero_norm'
    (a := fun r : ℝ => (2 * ‖g 1‖ * C) * r) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hsqrt_ev,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))]
      with r hrpos hrδ hr1
    have hr0 : (0 : ℝ) < r := hrpos
    have hdist : ∀ t : ℝ, t ∈ Set.Icc 0 (Real.sqrt r) →
        dist (1 + (t : ℂ)) 1 < δ := by
      intro t ht
      rw [dist_eq_norm]
      have h1 : (1 + (t : ℂ)) - 1 = (t : ℂ) := by simp
      rw [h1]
      have hnorm : ‖(t : ℂ)‖ = t := by
        simp [abs_of_nonneg ht.1]
      rw [hnorm]
      linarith [ht.2, hrδ]
    have hInt : ‖∫ t in (0 : ℝ)..Real.sqrt r,
        Real.exp (-(t / r)) • L (1 + (t : ℂ))‖ ≤
        2 * ‖g 1‖ * C * r ^ (n + 1) := by
      have hbound_int : IntervalIntegrable
          (fun t : ℝ => (2 * ‖g 1‖) * (Real.exp (-(t / r)) * t ^ n))
          MeasureTheory.volume 0 (Real.sqrt r) := by
        apply Continuous.intervalIntegrable
        fun_prop
      refine le_trans (intervalIntegral.norm_integral_le_of_norm_le
        (Real.sqrt_nonneg r) ?_ hbound_int) ?_
      · refine MeasureTheory.ae_of_all _ ?_
        intro t ht
        obtain ⟨hLz, hgz, -, -⟩ := hδ _ (hdist t ⟨ht.1.le, ht.2⟩)
        have hz1 : (1 + (t : ℂ)) - 1 = (t : ℂ) := by simp
        have hLnorm : ‖L (1 + (t : ℂ))‖ ≤ t ^ n * (2 * ‖g 1‖) := by
          rw [hLz, hz1, norm_smul, norm_pow]
          have hnorm : ‖(t : ℂ)‖ = t := by
            simp [abs_of_nonneg ht.1.le]
          rw [hnorm]
          exact mul_le_mul le_rfl hgz (norm_nonneg _)
            (pow_nonneg ht.1.le n)
        calc ‖Real.exp (-(t / r)) • L (1 + (t : ℂ))‖
            = Real.exp (-(t / r)) * ‖L (1 + (t : ℂ))‖ := by
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (Real.exp_nonneg _)]
          _ ≤ Real.exp (-(t / r)) * (t ^ n * (2 * ‖g 1‖)) :=
              mul_le_mul_of_nonneg_left hLnorm (Real.exp_nonneg _)
          _ = (2 * ‖g 1‖) * (Real.exp (-(t / r)) * t ^ n) := by ring
      · rw [intervalIntegral.integral_const_mul]
        calc (2 * ‖g 1‖) *
              ∫ t in (0 : ℝ)..Real.sqrt r, Real.exp (-(t / r)) * t ^ n
            ≤ (2 * ‖g 1‖) * (C * r ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left (laplaceKernelUpper hr0)
                (by positivity)
          _ = 2 * ‖g 1‖ * C * r ^ (n + 1) := by ring
    calc ‖((r ^ (k + 1))⁻¹ : ℝ) • ∫ t in (0 : ℝ)..Real.sqrt r,
          Real.exp (-(t / r)) • L (1 + (t : ℂ))‖
        = (r ^ (k + 1))⁻¹ * ‖∫ t in (0 : ℝ)..Real.sqrt r,
            Real.exp (-(t / r)) • L (1 + (t : ℂ))‖ := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
      _ ≤ (r ^ (k + 1))⁻¹ * (2 * ‖g 1‖ * C * r ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hInt (by positivity)
      _ ≤ (2 * ‖g 1‖ * C) * r := by
          have hsplit : r ^ (n + 1) = r ^ (k + 1) * r ^ (n - k) := by
            rw [← pow_add]
            congr 1
            omega
          have hle : r ^ (n - k) ≤ r := by
            calc r ^ (n - k) = r * r ^ (n - k - 1) := by
                  rw [← pow_succ']
                  congr 1
                  omega
              _ ≤ r * 1 :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_one₀ hr0.le hr1.le) hr0.le
              _ = r := mul_one r
          calc (r ^ (k + 1))⁻¹ * (2 * ‖g 1‖ * C * r ^ (n + 1))
              = (2 * ‖g 1‖ * C) * r ^ (n - k) := by
                rw [hsplit]
                field_simp
            _ ≤ (2 * ‖g 1‖ * C) * r :=
                mul_le_mul_of_nonneg_left hle (by positivity)
  · have hlim : Filter.Tendsto (fun r : ℝ => (2 * ‖g 1‖ * C) * r)
        (nhds 0) (nhds 0) := by
      have hmul : Filter.Tendsto (fun r : ℝ => (2 * ‖g 1‖ * C) * r)
          (nhds 0) (nhds ((2 * ‖g 1‖ * C) * 0)) :=
        Filter.Tendsto.const_mul _ continuousAt_id
      simpa using hmul
    exact hlim.mono_left nhdsWithin_le_nhds
theorem laplaceNotTendstoZero {L g : ℂ → ℂ} {n k : ℕ}
    (hgana : AnalyticAt ℂ g 1) (hg1 : g 1 ≠ 0)
    (hLg : L =ᶠ[nhds 1] fun z : ℂ => (z - 1) ^ n • g z)
    (hnk : n ≤ k) :
    ¬ Filter.Tendsto (fun r : ℝ => ((r ^ (k + 1))⁻¹ : ℝ) •
      ∫ t in (0 : ℝ)..Real.sqrt r,
        Real.exp (-(t / r)) • L (1 + (t : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro htend
  set C : ℝ := 2 ^ (n + 1) * (Nat.factorial n : ℝ) with hCdef
  have hCpos : (0 : ℝ) < C := by
    rw [hCdef]
    positivity
  have hgpos : (0 : ℝ) < ‖g 1‖ := norm_pos_iff.mpr hg1
  set η : ℝ := ‖g 1‖ * Real.exp (-1) / (2 * (n + 1 : ℝ) * C) with hηdef
  have hηpos : (0 : ℝ) < η := by
    rw [hηdef]
    positivity
  obtain ⟨δ, hδpos, hδle, hδ⟩ :=
    laplaceLocalData hgana hg1 hηpos hLg
  have hsqrt_ev : ∀ᶠ r : ℝ in nhds 0, Real.sqrt r < δ := by
    have hcont : ContinuousAt Real.sqrt 0 :=
      Real.continuous_sqrt.continuousAt
    have hlim : Filter.Tendsto Real.sqrt (nhds 0) (nhds 0) := by
      simpa [ContinuousAt] using hcont
    exact hlim.eventually (eventually_lt_nhds hδpos)
  have hbig : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      η * C ≤ ‖((r ^ (k + 1))⁻¹ : ℝ) • ∫ t in (0 : ℝ)..Real.sqrt r,
        Real.exp (-(t / r)) • L (1 + (t : ℂ))‖ := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hsqrt_ev,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))]
      with r hrpos hrδ hr1
    have hr0 : (0 : ℝ) < r := hrpos
    have hdist : ∀ t : ℝ, t ∈ Set.Icc 0 (Real.sqrt r) →
        dist (1 + (t : ℂ)) 1 < δ := by
      intro t ht
      rw [dist_eq_norm]
      have h1 : (1 + (t : ℂ)) - 1 = (t : ℂ) := by simp
      rw [h1]
      have hnorm : ‖(t : ℂ)‖ = t := by
        simp [abs_of_nonneg ht.1]
      rw [hnorm]
      linarith [ht.2, hrδ]
    have hpoint : ∀ t : ℝ, t ∈ Set.Icc 0 (Real.sqrt r) →
        Real.exp (-(t / r)) • L (1 + (t : ℂ)) =
          (Real.exp (-(t / r)) * t ^ n : ℝ) • g (1 + (t : ℂ)) := by
      intro t ht
      obtain ⟨hLz, -, -, -⟩ := hδ _ (hdist t ht)
      have hz1 : (1 + (t : ℂ)) - 1 = (t : ℂ) := by simp
      rw [hLz, hz1]
      simp only [Complex.real_smul, smul_eq_mul]
      push_cast
      ring
    have hgcont : ContinuousOn
        (fun t : ℝ => g (1 + (t : ℂ))) (Set.Icc 0 (Real.sqrt r)) := by
      intro t ht
      have hinner : ContinuousAt (fun t : ℝ => 1 + (t : ℂ)) t := by
        fun_prop
      have hg_at : ContinuousAt g (1 + (t : ℂ)) :=
        (hδ _ (hdist t ht)).2.2.2
      have hcomp : ContinuousAt (fun t : ℝ => g (1 + (t : ℂ))) t :=
        hg_at.comp (f := fun t : ℝ => 1 + (t : ℂ)) hinner
      exact hcomp.continuousWithinAt
    have hacont : Continuous fun t : ℝ =>
        Real.exp (-(t / r)) * t ^ n := by
      fun_prop
    have hint_g : IntervalIntegrable
        (fun t : ℝ => (Real.exp (-(t / r)) * t ^ n : ℝ) •
          g (1 + (t : ℂ)))
        MeasureTheory.volume 0 (Real.sqrt r) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (Real.sqrt_nonneg r)]
      exact hacont.continuousOn.smul hgcont
    have hint_main : IntervalIntegrable
        (fun t : ℝ => (Real.exp (-(t / r)) * t ^ n : ℝ) • g 1)
        MeasureTheory.volume 0 (Real.sqrt r) :=
      (hacont.smul continuous_const).intervalIntegrable _ _
    have hIeq : (∫ t in (0 : ℝ)..Real.sqrt r,
        Real.exp (-(t / r)) • L (1 + (t : ℂ))) =
        ∫ t in (0 : ℝ)..Real.sqrt r,
          (Real.exp (-(t / r)) * t ^ n : ℝ) • g (1 + (t : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (Real.sqrt_nonneg r)] at ht
      exact hpoint t ht
    have hmain_eq : (∫ t in (0 : ℝ)..Real.sqrt r,
        (Real.exp (-(t / r)) * t ^ n : ℝ) • g 1) =
        (∫ t in (0 : ℝ)..Real.sqrt r,
          Real.exp (-(t / r)) * t ^ n) • g 1 :=
      intervalIntegral.integral_smul_const _ _
    have hmain_norm : Real.exp (-1) / (n + 1 : ℝ) * r ^ (n + 1) *
          ‖g 1‖ ≤
        ‖∫ t in (0 : ℝ)..Real.sqrt r,
          (Real.exp (-(t / r)) * t ^ n : ℝ) • g 1‖ := by
      rw [hmain_eq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (le_trans (by positivity)
          (laplaceKernelLower hr0 hr1.le))]
      exact mul_le_mul_of_nonneg_right
        (laplaceKernelLower hr0 hr1.le) (norm_nonneg _)
    have herr_norm : ‖∫ t in (0 : ℝ)..Real.sqrt r,
          (Real.exp (-(t / r)) * t ^ n : ℝ) •
            (g (1 + (t : ℂ)) - g 1)‖ ≤
        η * C * r ^ (n + 1) := by
      have hbound_int : IntervalIntegrable
          (fun t : ℝ => η * (Real.exp (-(t / r)) * t ^ n))
          MeasureTheory.volume 0 (Real.sqrt r) := by
        apply Continuous.intervalIntegrable
        fun_prop
      refine le_trans (intervalIntegral.norm_integral_le_of_norm_le
        (Real.sqrt_nonneg r) ?_ hbound_int) ?_
      · refine MeasureTheory.ae_of_all _ ?_
        intro t ht
        obtain ⟨-, -, hdiff, -⟩ :=
          hδ _ (hdist t ⟨ht.1.le, ht.2⟩)
        calc ‖(Real.exp (-(t / r)) * t ^ n : ℝ) •
              (g (1 + (t : ℂ)) - g 1)‖
            = (Real.exp (-(t / r)) * t ^ n) *
              ‖g (1 + (t : ℂ)) - g 1‖ := by
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (Real.exp_nonneg _)
                  (pow_nonneg ht.1.le n))]
          _ ≤ (Real.exp (-(t / r)) * t ^ n) * η :=
              mul_le_mul_of_nonneg_left hdiff
                (mul_nonneg (Real.exp_nonneg _)
                  (pow_nonneg ht.1.le n))
          _ = η * (Real.exp (-(t / r)) * t ^ n) := by ring
      · rw [intervalIntegral.integral_const_mul]
        calc η * ∫ t in (0 : ℝ)..Real.sqrt r,
              Real.exp (-(t / r)) * t ^ n
            ≤ η * (C * r ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left (laplaceKernelUpper hr0)
                hηpos.le
          _ = η * C * r ^ (n + 1) := by ring
    have hI_norm : η * C * r ^ (n + 1) ≤
        ‖∫ t in (0 : ℝ)..Real.sqrt r,
          Real.exp (-(t / r)) • L (1 + (t : ℂ))‖ := by
      have herr_eq : (∫ t in (0 : ℝ)..Real.sqrt r,
            (Real.exp (-(t / r)) * t ^ n : ℝ) • g (1 + (t : ℂ))) -
          (∫ t in (0 : ℝ)..Real.sqrt r,
            (Real.exp (-(t / r)) * t ^ n : ℝ) • g 1) =
          ∫ t in (0 : ℝ)..Real.sqrt r,
            (Real.exp (-(t / r)) * t ^ n : ℝ) •
              (g (1 + (t : ℂ)) - g 1) := by
        rw [← intervalIntegral.integral_sub hint_g hint_main]
        apply intervalIntegral.integral_congr
        intro t ht
        show (Real.exp (-(t / r)) * t ^ n : ℝ) • g (1 + (t : ℂ)) -
            (Real.exp (-(t / r)) * t ^ n : ℝ) • g 1 =
          (Real.exp (-(t / r)) * t ^ n : ℝ) •
            (g (1 + (t : ℂ)) - g 1)
        rw [smul_sub]
      have htri : ‖∫ t in (0 : ℝ)..Real.sqrt r,
            (Real.exp (-(t / r)) * t ^ n : ℝ) • g 1‖ ≤
          ‖∫ t in (0 : ℝ)..Real.sqrt r,
            Real.exp (-(t / r)) • L (1 + (t : ℂ))‖ +
          ‖∫ t in (0 : ℝ)..Real.sqrt r,
            (Real.exp (-(t / r)) * t ^ n : ℝ) •
              (g (1 + (t : ℂ)) - g 1)‖ := by
        have heq : (∫ t in (0 : ℝ)..Real.sqrt r,
              (Real.exp (-(t / r)) * t ^ n : ℝ) • g 1) =
            (∫ t in (0 : ℝ)..Real.sqrt r,
              Real.exp (-(t / r)) • L (1 + (t : ℂ))) -
            (∫ t in (0 : ℝ)..Real.sqrt r,
              (Real.exp (-(t / r)) * t ^ n : ℝ) •
                (g (1 + (t : ℂ)) - g 1)) := by
          rw [hIeq, ← herr_eq]
          abel
        rw [heq]
        exact norm_sub_le _ _
      have hmain2 : 2 * (η * C * r ^ (n + 1)) ≤
          Real.exp (-1) / (n + 1 : ℝ) * r ^ (n + 1) * ‖g 1‖ := by
        rw [hηdef]
        have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        field_simp
        ring_nf
        have hexp_pos : (0 : ℝ) < Real.exp (-1) :=
          Real.exp_pos _
        have hrpow : (0 : ℝ) ≤ r ^ (n + 1) := by positivity
        nlinarith [mul_nonneg hgpos.le
          (mul_nonneg hexp_pos.le hrpow)]
      linarith [hmain_norm, herr_norm, htri, hmain2]
    calc η * C
        ≤ (r ^ (k + 1))⁻¹ * (η * C * r ^ (n + 1)) := by
          have hpow : r ^ (k + 1) ≤ r ^ (n + 1) :=
            pow_le_pow_of_le_one hr0.le hr1.le (by omega)
          have hC : (0 : ℝ) ≤ η * C := by positivity
          have h1 : (1 : ℝ) ≤ (r ^ (k + 1))⁻¹ * r ^ (n + 1) := by
            rw [← div_eq_inv_mul]
            exact one_le_div (pow_pos hr0 _) |>.mpr hpow
          calc η * C = 1 * (η * C) := by ring
            _ ≤ ((r ^ (k + 1))⁻¹ * r ^ (n + 1)) * (η * C) :=
                mul_le_mul_of_nonneg_right h1 hC
            _ = (r ^ (k + 1))⁻¹ * (η * C * r ^ (n + 1)) := by ring
      _ ≤ (r ^ (k + 1))⁻¹ * ‖∫ t in (0 : ℝ)..Real.sqrt r,
            Real.exp (-(t / r)) • L (1 + (t : ℂ))‖ :=
          mul_le_mul_of_nonneg_left hI_norm (by positivity)
      _ = ‖((r ^ (k + 1))⁻¹ : ℝ) • ∫ t in (0 : ℝ)..Real.sqrt r,
            Real.exp (-(t / r)) • L (1 + (t : ℂ))‖ := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
  have hsmall : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖((r ^ (k + 1))⁻¹ : ℝ) • ∫ t in (0 : ℝ)..Real.sqrt r,
        Real.exp (-(t / r)) • L (1 + (t : ℂ))‖ < η * C := by
    have hpos : (0 : ℝ) < η * C := by positivity
    exact htend.norm.eventually
      (by simpa using eventually_lt_nhds hpos)
  obtain ⟨r, hr1, hr2⟩ := (hbig.and hsmall).exists
  linarith
theorem Conjectures.CenterManuscripts.RankWeakFromConnectedLaplaceBoundaryLayer : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ (1 : ℂ) ∈ U ∧ (∃ s : ℂ, s ∈ U ∧ 3 / 2 < s.re) ∧ MeromorphicOn L U ∧ (∀ s : ℂ, s ∈ U → 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ᶠ w : ℂ in nhdsWithin (1 : ℂ) {1}ᶜ, L w ≠ 0) ∧ AnalyticAt ℂ L 1 ∧ (∀ k : ℕ, (k < Module.finrank ℤ E.toAffine.Point → Filter.Tendsto (fun r : ℝ => ((r ^ (k + 1))⁻¹ : ℝ) • ∫ t in (0 : ℝ)..Real.sqrt r, Real.exp (-(t / r)) • L (1 + (t : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧ (Module.finrank ℤ E.toAffine.Point ≤ k → ¬ Filter.Tendsto (fun r : ℝ => ((r ^ (k + 1))⁻¹ : ℝ) • ∫ t in (0 : ℝ)..Real.sqrt r, Real.exp (-(t / r)) • L (1 + (t : ℂ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))) ∧ ∃ L' : ℂ → ℂ, Meromorphic L' ∧ ∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.toAffine.Point) := by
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
      exact laplaceNotTendstoZero hgana hg1 hLg le_rfl
        ((hcorr n).1 hlt)
    · exact heq
    · exfalso
      exact (hcorr (Module.finrank ℤ E.toAffine.Point)).2 le_rfl
        (laplaceTendstoZero hgana hg1 hLg hgt)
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
