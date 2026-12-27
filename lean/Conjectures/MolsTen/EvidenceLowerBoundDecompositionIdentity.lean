import Mathlib

theorem Conjectures.MolsTen.EvidenceLowerBoundDecompositionIdentity : ∀ (n : ℕ) (q p : Fin n → ℝ), (∀ i, 0 < q i) → (∀ i, 0 < p i) → ∑ i, q i = 1 → ∑ i, p i = 1 → ∑ i, q i * Real.log (p i / q i) = ∑ i, q i * Real.log (p i) - ∑ i, q i * Real.log (q i) ∧ ∑ i, q i * (p i / q i) = 1 ∧ ((∀ i, p i = q i) → ∑ i, q i * Real.log (p i / q i) = 0 ∧ ∑ i, q i * (p i / q i) = ∑ i, q i) := by
  intro n q p hq hp hq1 hp1
  have hdecomp : ∑ i, q i * Real.log (p i / q i)
      = ∑ i, q i * Real.log (p i) - ∑ i, q i * Real.log (q i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hq i))]
      ring
  have hratio : ∑ i, q i * (p i / q i) = 1 := by
    have h : ∑ i, q i * (p i / q i) = ∑ i, p i :=
      Finset.sum_congr rfl fun i _ => by field_simp [ne_of_gt (hq i)]
    rw [h, hp1]
  refine ⟨hdecomp, hratio, fun hpq => ?_⟩
  constructor
  · exact Finset.sum_eq_zero fun i _ => by rw [hpq i]; simp
  · rw [hratio, hq1]
