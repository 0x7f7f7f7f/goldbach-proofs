import Mathlib

theorem Conjectures.Bsd.RationalOmegaSpecializationApi : by classical exact ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point], let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)).valuation (v.adicCompletion ℚ) ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).Δ)).toNat; let Ω : ℝ := (|(Algebra.norm ℚ E.Δ : ℝ)| / Δmin.absNorm) ^ (1 / 12 : ℝ) * ∏ v : NumberField.InfinitePlace ℚ, if hv : v.IsReal then 2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹ else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹; Ω = (|(Algebra.norm ℚ E.Δ : ℝ)| / Δmin.absNorm) ^ (1 / 12 : ℝ) * (2 * ∫ x : ℝ, (Real.sqrt ((E.map (Rat.castHom ℝ)).Ψ₂Sq.eval x))⁻¹) ∧ Real.sqrt |(NumberField.discr ℚ : ℝ)| = 1 := by
  classical
  intro E _ _ Δmin Ω
  constructor
  · show (|(Algebra.norm ℚ E.Δ : ℝ)| / Δmin.absNorm) ^ (1 / 12 : ℝ) *
        (∏ v : NumberField.InfinitePlace ℚ, if hv : v.IsReal then
          2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹
        else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹) = _
    rw [Fintype.prod_unique]
    have hv : (default : NumberField.InfinitePlace ℚ).IsReal :=
      NumberField.IsTotallyReal.isReal default
    rw [dif_pos hv]
    have hemb : NumberField.InfinitePlace.embedding_of_isReal hv = Rat.castHom ℝ := by
      ext q
      simp
    rw [hemb]
  · rw [Rat.numberField_discr]
    norm_num
