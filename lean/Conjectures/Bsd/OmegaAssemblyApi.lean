import Mathlib

theorem Conjectures.Bsd.OmegaAssemblyApi : (∀ (E : WeierstrassCurve.Affine ℝ), (E.Δ ≠ 0 → ∀ r : ℝ, E.Ψ₂Sq.eval r = 0 → (Polynomial.derivative E.Ψ₂Sq).eval r ≠ 0) ∧ Set.Finite {x : ℝ | E.Ψ₂Sq.eval x = 0} ∧ ∀ a b : ℝ, a ≤ b → (∀ x ∈ Set.Icc a b, E.Ψ₂Sq.eval x ≠ 0) → ContinuousOn (fun x : ℝ => (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹) (Set.Icc a b) ∧ MeasureTheory.IntegrableOn (fun x : ℝ => (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹) (Set.Icc a b)) := by
  intro E
  have hexp : ∀ x : ℝ, E.Ψ₂Sq.eval x =
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ := by
    intro x
    simp [WeierstrassCurve.Ψ₂Sq]
  have hderiv_exp : ∀ x : ℝ, (Polynomial.derivative E.Ψ₂Sq).eval x =
      12 * x ^ 2 + 2 * E.b₂ * x + 2 * E.b₄ := by
    intro x
    simp [WeierstrassCurve.Ψ₂Sq]
    ring
  have hne : E.Ψ₂Sq ≠ 0 := by
    intro h
    have h3 : E.Ψ₂Sq.coeff 3 = 4 := by simp [WeierstrassCurve.Ψ₂Sq]
    rw [h] at h3
    simp at h3
  refine ⟨?_, ?_, ?_⟩
  · intro hΔ r hr hderiv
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
  · simpa [Polynomial.IsRoot] using Polynomial.finite_setOfPred_isRoot hne
  · intro a b _hab hroot
    have hcont : ContinuousOn (fun x : ℝ => (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹)
        (Set.Icc a b) := by
      intro x hx
      apply ContinuousAt.continuousWithinAt
      have hxne : E.Ψ₂Sq.eval x ≠ 0 := hroot x hx
      rcases lt_or_gt_of_ne hxne with hneg | hpos
      · have hevlt : ∀ᶠ y in nhds x, E.Ψ₂Sq.eval y < 0 :=
          E.Ψ₂Sq.continuous.continuousAt.eventually_lt_const hneg
        have hev : (fun y : ℝ => (Real.sqrt (E.Ψ₂Sq.eval y))⁻¹)
            =ᶠ[nhds x] fun _ : ℝ => 0 := by
          filter_upwards [hevlt] with y hy
          rw [Real.sqrt_eq_zero'.mpr hy.le, inv_zero]
        exact continuousAt_const.congr hev.symm
      · have hsqrt : ContinuousAt (fun y : ℝ => Real.sqrt (E.Ψ₂Sq.eval y)) x :=
          Real.continuous_sqrt.continuousAt.comp E.Ψ₂Sq.continuous.continuousAt
        exact hsqrt.inv₀ (Real.sqrt_pos.mpr hpos).ne'
    exact ⟨hcont, hcont.integrableOn_Icc⟩
