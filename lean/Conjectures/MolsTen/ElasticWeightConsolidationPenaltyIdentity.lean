import Mathlib

theorem Conjectures.MolsTen.ElasticWeightConsolidationPenaltyIdentity : ∀ (n : ℕ) (F t s d : Fin n → ℝ) (h : ℝ), (∀ i, 0 ≤ F i) → ∑ i, F i * (t i - s i + d i) ^ 2 = ∑ i, F i * (t i - s i) ^ 2 + 2 * ∑ i, F i * (t i - s i) * d i + ∑ i, F i * d i ^ 2 ∧ 0 ≤ ∑ i, F i * (t i - s i) ^ 2 ∧ ∑ i, F i * ((t i + h - s i) ^ 2 - (t i - s i) ^ 2) = 2 * h * ∑ i, F i * (t i - s i) + h ^ 2 * ∑ i, F i := by
  intro n F t s d h hF
  have hexpand : ∑ i, F i * (t i - s i + d i) ^ 2
      = ∑ i, F i * (t i - s i) ^ 2
        + 2 * ∑ i, F i * (t i - s i) * d i
        + ∑ i, F i * d i ^ 2 := by
    have hpoint : ∀ i : Fin n, F i * (t i - s i + d i) ^ 2
        = F i * (t i - s i) ^ 2 + 2 * (F i * (t i - s i) * d i)
          + F i * d i ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hpoint i),
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hshift : ∑ i, F i * ((t i + h - s i) ^ 2 - (t i - s i) ^ 2)
      = 2 * h * ∑ i, F i * (t i - s i) + h ^ 2 * ∑ i, F i := by
    have hpoint : ∀ i : Fin n,
        F i * ((t i + h - s i) ^ 2 - (t i - s i) ^ 2)
        = 2 * h * (F i * (t i - s i)) + h ^ 2 * F i :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hpoint i),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact ⟨hexpand, Finset.sum_nonneg fun i _ =>
    mul_nonneg (hF i) (sq_nonneg _), hshift⟩
