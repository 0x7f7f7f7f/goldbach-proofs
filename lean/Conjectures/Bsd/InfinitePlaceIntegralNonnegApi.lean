import Mathlib

theorem Conjectures.Bsd.InfinitePlaceIntegralNonnegApi : (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic], letI : ∀ v : NumberField.InfinitePlace K, Decidable v.IsReal := fun v => Classical.propDecidable _; (∀ v : NumberField.InfinitePlace K, 0 ≤ (if hv : v.IsReal then 2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹ else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹)) ∧ 0 ≤ ∏ v : NumberField.InfinitePlace K, (if hv : v.IsReal then 2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹ else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹)) := by
  intro K _ _ _ E _
  constructor
  · intro v
    split <;> apply mul_nonneg (by norm_num) <;> apply MeasureTheory.integral_nonneg <;> intro x <;> positivity
  · apply Finset.prod_nonneg
    intro v _
    split <;> apply mul_nonneg (by norm_num) <;> apply MeasureTheory.integral_nonneg <;> intro x <;> positivity
