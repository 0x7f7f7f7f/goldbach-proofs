import Mathlib

theorem Conjectures.Bsd.OmegaCompactIntegrableApi : (∀ (E : WeierstrassCurve.Affine ℝ), E.Δ ≠ 0 → ∀ a b : ℝ, a ≤ b → MeasureTheory.IntegrableOn (fun x : ℝ => (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹) (Set.Icc a b)) := by
  intro E hΔ a b _hab
  have hexp : ∀ x : ℝ, E.Ψ₂Sq.eval x =
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ := by
    intro x
    simp [WeierstrassCurve.Ψ₂Sq]
  have hderiv_exp : ∀ x : ℝ, (Polynomial.derivative E.Ψ₂Sq).eval x =
      12 * x ^ 2 + 2 * E.b₂ * x + 2 * E.b₄ := by
    intro x
    simp [WeierstrassCurve.Ψ₂Sq]
    ring
  have hsimple : ∀ r : ℝ, E.Ψ₂Sq.eval r = 0 →
      (Polynomial.derivative E.Ψ₂Sq).eval r ≠ 0 := by
    intro r hr hderiv
    rw [hexp] at hr
    rw [hderiv_exp] at hderiv
    have hb4 : E.b₄ = -6 * r ^ 2 - E.b₂ * r := by linarith
    have hb6 : E.b₆ = 8 * r ^ 3 + E.b₂ * r ^ 2 := by
      linear_combination hr - r * hderiv
    have hΔeq : 4 * E.Δ = -E.b₂ ^ 3 * E.b₆ + E.b₂ ^ 2 * E.b₄ ^ 2
        - 32 * E.b₄ ^ 3 - 108 * E.b₆ ^ 2 + 36 * E.b₂ * E.b₄ * E.b₆ := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hb4, hb6] at hΔeq
    have h0 : (4 : ℝ) * E.Δ = 0 := by
      rw [hΔeq]
      ring
    exact hΔ (by linarith)
  have hloc : ∀ x : ℝ, ∃ δ : ℝ, 0 < δ ∧ MeasureTheory.IntegrableOn
      (fun y : ℝ => (Real.sqrt (E.Ψ₂Sq.eval y))⁻¹) (Set.Icc (x - δ) (x + δ)) := by
    intro x
    by_cases hx : E.Ψ₂Sq.eval x = 0
    · have hderiv := hsimple x hx
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hx
      have heval : ∀ y : ℝ, E.Ψ₂Sq.eval y = (y - x) * q.eval y := by
        intro y
        rw [hq]
        simp
      have hqx : q.eval x ≠ 0 := by
        have h : (Polynomial.derivative E.Ψ₂Sq).eval x = q.eval x := by
          rw [hq]
          simp [Polynomial.derivative_mul]
        rwa [h] at hderiv
      have hm : (0 : ℝ) < |q.eval x| / 2 := by
        have hpos := abs_pos.mpr hqx
        linarith
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp
        q.continuous.continuousAt (|q.eval x| / 2) hm
      set η : ℝ := δ / 2 with hηdef
      have hη : (0 : ℝ) < η := by linarith
      set C : ℝ := (|q.eval x| / 2) ^ (-(1 / 2) : ℝ) with hCdef
      have hC : (0 : ℝ) < C := Real.rpow_pos_of_pos hm _
      have hqbound : ∀ y : ℝ, |y - x| ≤ η → |q.eval x| / 2 ≤ |q.eval y| := by
        intro y hy
        have hdist : dist y x < δ := by
          rw [Real.dist_eq]
          linarith
        have hclose := hδ' hdist
        rw [Real.dist_eq] at hclose
        have h1 : |q.eval x| - |q.eval y| ≤ |q.eval y - q.eval x| := by
          have h := abs_sub_abs_le_abs_sub (q.eval x) (q.eval y)
          rwa [abs_sub_comm (q.eval x) (q.eval y)] at h
        linarith
      have hbound : ∀ y ∈ Set.Icc (x - η) (x + η),
          (Real.sqrt (E.Ψ₂Sq.eval y))⁻¹ ≤ C * |y - x| ^ (-(1 / 2) : ℝ) := by
        intro y hy
        have hyabs : |y - x| ≤ η := by
          rw [abs_le]
          constructor <;> linarith [hy.1, hy.2]
        by_cases hcase : E.Ψ₂Sq.eval y ≤ 0
        · rw [Real.sqrt_eq_zero'.mpr hcase, inv_zero]
          exact mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg _) _)
        · push_neg at hcase
          have hyx : y ≠ x := by
            intro h
            rw [h, hx] at hcase
            exact lt_irrefl 0 hcase
          have hypos : (0 : ℝ) < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
          have hge : |y - x| * (|q.eval x| / 2) ≤ E.Ψ₂Sq.eval y := by
            have h1 : E.Ψ₂Sq.eval y = |y - x| * |q.eval y| := by
              rw [← abs_of_pos hcase, heval, abs_mul]
            rw [h1]
            exact mul_le_mul_of_nonneg_left (hqbound y hyabs) (abs_nonneg _)
          have hprod : (0 : ℝ) < |y - x| * (|q.eval x| / 2) := mul_pos hypos hm
          calc (Real.sqrt (E.Ψ₂Sq.eval y))⁻¹
              ≤ (Real.sqrt (|y - x| * (|q.eval x| / 2)))⁻¹ :=
                inv_anti₀ (Real.sqrt_pos.mpr hprod) (Real.sqrt_le_sqrt hge)
            _ = C * |y - x| ^ (-(1 / 2) : ℝ) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hprod.le, Real.mul_rpow
                  (abs_nonneg _) hm.le, hCdef]
                ring
      have hright : MeasureTheory.IntegrableOn
          (fun y : ℝ => C * |y - x| ^ (-(1 / 2) : ℝ)) (Set.Icc x (x + η)) := by
        have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ))
            MeasureTheory.volume 0 η :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have h2 := (h1.const_mul C).comp_sub_right x
        rw [zero_add, add_comm η x] at h2
        have h3 : MeasureTheory.IntegrableOn
            (fun y : ℝ => C * (y - x) ^ (-(1 / 2) : ℝ)) (Set.Icc x (x + η)) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp h2
        refine h3.congr_fun (fun y hy => ?_) measurableSet_Icc
        rw [abs_of_nonneg (by linarith [hy.1] : (0 : ℝ) ≤ y - x)]
      have hleft : MeasureTheory.IntegrableOn
          (fun y : ℝ => C * |y - x| ^ (-(1 / 2) : ℝ)) (Set.Icc (x - η) x) := by
        have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ))
            MeasureTheory.volume 0 η :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have h2 := ((h1.const_mul C).comp_sub_left x).symm
        rw [sub_zero] at h2
        have h3 : MeasureTheory.IntegrableOn
            (fun y : ℝ => C * (x - y) ^ (-(1 / 2) : ℝ)) (Set.Icc (x - η) x) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp h2
        refine h3.congr_fun (fun y hy => ?_) measurableSet_Icc
        rw [abs_of_nonpos (by linarith [hy.2] : y - x ≤ 0),
          show -(y - x) = x - y by ring]
      have hgintegrable : MeasureTheory.IntegrableOn
          (fun y : ℝ => C * |y - x| ^ (-(1 / 2) : ℝ))
          (Set.Icc (x - η) (x + η)) := by
        have h := hleft.union hright
        rwa [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h
      refine ⟨η, hη, ?_⟩
      refine MeasureTheory.Integrable.mono' hgintegrable ?_ ?_
      · exact (measurable_inv.comp
          (Real.continuous_sqrt.comp E.Ψ₂Sq.continuous).measurable).aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact hbound y hy
    · obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp
        E.Ψ₂Sq.continuous.continuousAt |E.Ψ₂Sq.eval x| (abs_pos.mpr hx)
      refine ⟨δ / 2, by linarith, ?_⟩
      have hne : ∀ y ∈ Set.Icc (x - δ / 2) (x + δ / 2),
          E.Ψ₂Sq.eval y ≠ 0 := by
        intro y hy hyeq
        have hdist : dist y x < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hy.1, hy.2, hδ]
        have hclose := hδ' hdist
        rw [hyeq, Real.dist_eq] at hclose
        simp at hclose
      have hcont : ContinuousOn (fun y : ℝ => (Real.sqrt (E.Ψ₂Sq.eval y))⁻¹)
          (Set.Icc (x - δ / 2) (x + δ / 2)) := by
        intro y hy
        apply ContinuousAt.continuousWithinAt
        have hyne : E.Ψ₂Sq.eval y ≠ 0 := hne y hy
        rcases lt_or_gt_of_ne hyne with hneg | hpos
        · have hevlt : ∀ᶠ z in nhds y, E.Ψ₂Sq.eval z < 0 :=
            E.Ψ₂Sq.continuous.continuousAt.eventually_lt_const hneg
          have hev : (fun z : ℝ => (Real.sqrt (E.Ψ₂Sq.eval z))⁻¹)
              =ᶠ[nhds y] fun _ : ℝ => 0 := by
            filter_upwards [hevlt] with z hz
            rw [Real.sqrt_eq_zero'.mpr hz.le, inv_zero]
          exact continuousAt_const.congr hev.symm
        · have hsqrt : ContinuousAt (fun z : ℝ => Real.sqrt (E.Ψ₂Sq.eval z)) y :=
            Real.continuous_sqrt.continuousAt.comp E.Ψ₂Sq.continuous.continuousAt
          exact hsqrt.inv₀ (Real.sqrt_pos.mpr hpos).ne'
      exact hcont.integrableOn_Icc
  choose δ hδpos hδint using hloc
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : ℝ => Set.Ioo (x - δ x) (x + δ x)) (fun _ => isOpen_Ioo) (by
      intro y _
      simp only [Set.mem_iUnion]
      exact ⟨y, by constructor <;> linarith [hδpos y]⟩)
  have hunion : ∀ t : Finset ℝ, MeasureTheory.IntegrableOn
      (fun y : ℝ => (Real.sqrt (E.Ψ₂Sq.eval y))⁻¹)
      (⋃ x ∈ t, Set.Ioo (x - δ x) (x + δ x)) := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert c t _ ih =>
        rw [Finset.set_biUnion_insert]
        exact ((hδint c).mono_set Set.Ioo_subset_Icc_self).union ih
  exact (hunion t).mono_set ht
