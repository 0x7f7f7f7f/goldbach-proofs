import Mathlib

theorem Conjectures.Bsd.OmegaTailIntegrableApi : (∀ (E : WeierstrassCurve.Affine ℝ), ∃ A : ℝ, 1 ≤ A ∧ MeasureTheory.IntegrableOn (fun x : ℝ => (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹) (Set.Ioi A) ∧ (∀ x ∈ Set.Ici A, 0 < (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹ ∧ (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹ ≤ x ^ (-(3 / 2) : ℝ)) ∧ (∀ x ≤ -A, (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹ = 0)) := by
  intro E
  have hexp : ∀ x : ℝ, E.Ψ₂Sq.eval x =
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ := by
    intro x
    simp [WeierstrassCurve.Ψ₂Sq]
  set S : ℝ := |E.b₂| + |2 * E.b₄| + |E.b₆| with hS
  set A : ℝ := max 1 S with hA
  have hA1 : (1 : ℝ) ≤ A := le_max_left 1 S
  have hAS : S ≤ A := le_max_right 1 S
  have htail : ∀ x : ℝ, A ≤ |x| →
      |E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆| ≤ |x| ^ 3 := by
    intro x hx
    have hy1 : (1 : ℝ) ≤ |x| := le_trans hA1 hx
    have hyS : S ≤ |x| := le_trans hAS hx
    have hy0 : (0 : ℝ) < |x| := by linarith
    have hy2 : |x| ≤ |x| ^ 2 := by nlinarith
    have h2 : |2 * E.b₄| * |x| ≤ |2 * E.b₄| * |x| ^ 2 :=
      mul_le_mul_of_nonneg_left hy2 (abs_nonneg _)
    have h3 : |E.b₆| ≤ |E.b₆| * |x| ^ 2 := by
      have h : |E.b₆| * 1 ≤ |E.b₆| * |x| ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
      simpa using h
    calc |E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆|
        ≤ |E.b₂| * |x| ^ 2 + |2 * E.b₄| * |x| + |E.b₆| := by
          calc |E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆|
              ≤ |E.b₂ * x ^ 2| + |2 * E.b₄ * x| + |E.b₆| := by
                refine le_trans (abs_add_le _ _) ?_
                gcongr
                exact abs_add_le _ _
            _ = |E.b₂| * |x| ^ 2 + |2 * E.b₄| * |x| + |E.b₆| := by
                simp [abs_mul, abs_pow]
      _ ≤ |E.b₂| * |x| ^ 2 + |2 * E.b₄| * |x| ^ 2 + |E.b₆| * |x| ^ 2 := by
          linarith
      _ = S * |x| ^ 2 := by rw [hS]; ring
      _ ≤ |x| * |x| ^ 2 :=
          mul_le_mul_of_nonneg_right hyS (pow_nonneg hy0.le 2)
      _ = |x| ^ 3 := by ring
  have hbound : ∀ x : ℝ, A ≤ x →
      0 < (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹ ∧
        (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹ ≤ x ^ (-(3 / 2) : ℝ) := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := le_trans hA1 hx
    have hx0 : (0 : ℝ) < x := by linarith
    have ht := htail x (by rwa [abs_of_pos hx0])
    have hp : x ^ 3 ≤ E.Ψ₂Sq.eval x := by
      rw [hexp]
      have h := (abs_le.mp ht).1
      rw [abs_of_pos hx0] at h
      have hx3 : (0 : ℝ) ≤ x ^ 3 := pow_nonneg hx0.le 3
      linarith
    have hp0 : (0 : ℝ) < E.Ψ₂Sq.eval x :=
      lt_of_lt_of_le (pow_pos hx0 3) hp
    refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr hp0), ?_⟩
    calc (Real.sqrt (E.Ψ₂Sq.eval x))⁻¹ ≤ (Real.sqrt (x ^ 3))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (pow_pos hx0 3)) (Real.sqrt_le_sqrt hp)
      _ = x ^ (-(3 / 2) : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 3,
            ← Real.rpow_mul hx0.le, ← Real.rpow_neg hx0.le]
          congr 1
          norm_num
  refine ⟨A, hA1, ?_, fun x hx => hbound x hx, ?_⟩
  · have hg : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ))
        (Set.Ioi A) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
    refine MeasureTheory.Integrable.mono' hg ?_ ?_
    · exact (measurable_inv.comp
        (Real.continuous_sqrt.comp E.Ψ₂Sq.continuous).measurable).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hb := hbound x hx.le
      rw [Real.norm_eq_abs, abs_of_pos hb.1]
      exact hb.2
  · intro x hx
    have hx0 : x < 0 := by linarith
    have hax : A ≤ |x| := by
      rw [abs_of_neg hx0]
      linarith
    have ht := htail x hax
    have hp : E.Ψ₂Sq.eval x ≤ 0 := by
      rw [hexp]
      have h := (abs_le.mp ht).2
      have hx3 : x ^ 3 = -|x| ^ 3 := by
        rw [abs_of_neg hx0]
        ring
      have hpos : (0 : ℝ) ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
      linarith
    rw [Real.sqrt_eq_zero'.mpr hp, inv_zero]
