import Mathlib

theorem Conjectures.Bsd.OmegaSimpleRootIntegrableApi : (∀ (E : WeierstrassCurve.Affine ℝ) (r : ℝ), E.Ψ₂Sq.eval r = 0 → (Polynomial.derivative E.Ψ₂Sq).eval r ≠ 0 → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ MeasureTheory.IntegrableOn (fun x : ℝ => (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹) (Set.Icc (r - δ) (r + δ)) ∧ ∀ x ∈ Set.Icc (r - δ) (r + δ), (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹ ≤ C * |x - r| ^ (-(1 / 2) : ℝ)) := by
  intro E r hr hderiv
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have heval : ∀ x : ℝ, E.Ψ₂Sq.eval x = (x - r) * q.eval x := by
    intro x
    rw [hq]
    simp
  have hqr : q.eval r ≠ 0 := by
    have h : (Polynomial.derivative E.Ψ₂Sq).eval r = q.eval r := by
      rw [hq]
      simp [Polynomial.derivative_mul]
    rwa [h] at hderiv
  have hm : (0 : ℝ) < |q.eval r| / 2 := by
    have := abs_pos.mpr hqr
    linarith
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp q.continuous.continuousAt
    (|q.eval r| / 2) hm
  set η : ℝ := δ / 2 with hηdef
  have hη : (0 : ℝ) < η := by linarith
  set C : ℝ := (|q.eval r| / 2) ^ (-(1 / 2) : ℝ) with hCdef
  have hC : (0 : ℝ) < C := Real.rpow_pos_of_pos hm _
  have hqbound : ∀ x : ℝ, |x - r| ≤ η → |q.eval r| / 2 ≤ |q.eval x| := by
    intro x hx
    have hdist : dist x r < δ := by
      rw [Real.dist_eq]
      linarith
    have hclose := hδ' hdist
    rw [Real.dist_eq] at hclose
    have h1 : |q.eval r| - |q.eval x| ≤ |q.eval x - q.eval r| := by
      have h := abs_sub_abs_le_abs_sub (q.eval r) (q.eval x)
      rwa [abs_sub_comm (q.eval r) (q.eval x)] at h
    linarith
  have hbound : ∀ x ∈ Set.Icc (r - η) (r + η),
      (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹ ≤ C * |x - r| ^ (-(1 / 2) : ℝ) := by
    intro x hx
    have hxabs : |x - r| ≤ η := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    by_cases hcase : E.Ψ₂Sq.eval x ≤ 0
    · rw [Real.sqrt_eq_zero'.mpr hcase, inv_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg _) _)
    · push_neg at hcase
      have hxr : x ≠ r := by
        intro h
        rw [h, hr] at hcase
        exact lt_irrefl 0 hcase
      have hxpos : (0 : ℝ) < |x - r| := abs_pos.mpr (sub_ne_zero.mpr hxr)
      have hge : |x - r| * (|q.eval r| / 2) ≤ E.Ψ₂Sq.eval x := by
        have h1 : E.Ψ₂Sq.eval x = |x - r| * |q.eval x| := by
          rw [← abs_of_pos hcase, heval, abs_mul]
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hqbound x hxabs) (abs_nonneg _)
      have hprod : (0 : ℝ) < |x - r| * (|q.eval r| / 2) := mul_pos hxpos hm
      calc (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹
          ≤ (Real.sqrt (|x - r| * (|q.eval r| / 2)))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hprod) (Real.sqrt_le_sqrt hge)
        _ = C * |x - r| ^ (-(1 / 2) : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hprod.le, Real.mul_rpow
              (abs_nonneg _) hm.le, hCdef]
            ring
  have hright : MeasureTheory.IntegrableOn
      (fun x : ℝ => C * |x - r| ^ (-(1 / 2) : ℝ)) (Set.Icc r (r + η)) := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ))
        MeasureTheory.volume 0 η :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 := (h1.const_mul C).comp_sub_right r
    rw [zero_add, add_comm η r] at h2
    have h3 : MeasureTheory.IntegrableOn
        (fun x : ℝ => C * (x - r) ^ (-(1 / 2) : ℝ)) (Set.Icc r (r + η)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp h2
    refine h3.congr_fun (fun x hx => ?_) measurableSet_Icc
    rw [abs_of_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x - r)]
  have hleft : MeasureTheory.IntegrableOn
      (fun x : ℝ => C * |x - r| ^ (-(1 / 2) : ℝ)) (Set.Icc (r - η) r) := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ))
        MeasureTheory.volume 0 η :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 := ((h1.const_mul C).comp_sub_left r).symm
    rw [sub_zero] at h2
    have h3 : MeasureTheory.IntegrableOn
        (fun x : ℝ => C * (r - x) ^ (-(1 / 2) : ℝ)) (Set.Icc (r - η) r) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp h2
    refine h3.congr_fun (fun x hx => ?_) measurableSet_Icc
    rw [abs_of_nonpos (by linarith [hx.2] : x - r ≤ 0),
      show -(x - r) = r - x by ring]
  have hgintegrable : MeasureTheory.IntegrableOn
      (fun x : ℝ => C * |x - r| ^ (-(1 / 2) : ℝ)) (Set.Icc (r - η) (r + η)) := by
    have h := hleft.union hright
    rwa [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h
  refine ⟨η, C, hη, hC, ?_, hbound⟩
  refine MeasureTheory.Integrable.mono' hgintegrable ?_ ?_
  · exact (measurable_inv.comp
      (Real.continuous_sqrt.comp E.Ψ₂Sq.continuous).measurable).aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact hbound x hx
