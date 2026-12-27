import Mathlib

theorem Conjectures.Goldbach.LiLiuFilteredPlaneObstructionCertificate : (∀ (u η σ U : ℝ), |(8 * (u - 1 / 2))| < 1 → 0 < η → 1 ≤ σ → 0 < U → 3 / 8 < u ∧ u < 5 / 8 ∧ (8 * (u - 1 / 2)) ^ 2 < 1 ∧ 0 < 1 - (8 * (u - 1 / 2)) ^ 2 ∧ 0 < Real.exp (-1 / (1 - (8 * (u - 1 / 2)) ^ 2)) ∧ Real.exp (-1 / (1 - (8 * (u - 1 / 2)) ^ 2)) ≤ 1 ∧ 0 < σ / (4 * U) ∧ σ / 4 < (1 / 4 + η) * σ ∧ 0 < (1 / 4 + η) * σ) := by
  intro u η σ U hy hη hσ hU
  obtain ⟨h1, h2⟩ := abs_lt.mp hy
  have hsq : (8 * (u - 1 / 2)) ^ 2 < 1 := by nlinarith
  have hexp : Real.exp (-1 / (1 - (8 * (u - 1 / 2)) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
  exact ⟨by linarith, by linarith, hsq, by linarith, Real.exp_pos _,
    hexp, by positivity, by nlinarith, by nlinarith⟩
