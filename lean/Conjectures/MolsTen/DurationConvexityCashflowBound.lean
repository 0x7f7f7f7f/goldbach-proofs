import Mathlib

theorem Conjectures.MolsTen.DurationConvexityCashflowBound : ∀ (n : ℕ) (w t : Fin n → ℝ) (T : ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, 0 ≤ t i) → (∀ i, t i ≤ T) → ∑ i, w i * t i ≤ T ∧ (∑ i, w i * t i) ^ 2 + ∑ i, w i * t i ≤ ∑ i, w i * (t i * (t i + 1)) ∧ ∑ i, w i * (t i * (t i + 1)) ≤ T * (T + 1) := by
  intro n w t T hw hw1 ht htT
  have hT : 0 ≤ T := by
    by_cases hn : n = 0
    · subst hn
      simp at hw1
    · obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      exact le_trans (ht i) (htT i)
  set D := ∑ i, w i * t i with hD
  have hDle : D ≤ T := by
    calc D ≤ ∑ i, w i * T :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (htT i) (hw i)
      _ = T := by rw [← Finset.sum_mul, hw1, one_mul]
  have hvar : 0 ≤ ∑ i, w i * (t i - D) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hexpand : ∑ i, w i * (t i - D) ^ 2
      = ∑ i, w i * t i ^ 2 - D ^ 2 := by
    have hpoint : ∀ i : Fin n, w i * (t i - D) ^ 2
        = w i * t i ^ 2 - 2 * D * (w i * t i) + D ^ 2 * w i :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hpoint i),
      Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hw1]
    simp [hD]
    ring
  have hconv : ∑ i, w i * (t i * (t i + 1))
      = ∑ i, w i * t i ^ 2 + D := by
    have hpoint : ∀ i : Fin n, w i * (t i * (t i + 1))
        = w i * t i ^ 2 + w i * t i := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => hpoint i),
      Finset.sum_add_distrib]
  have hupper : ∑ i, w i * (t i * (t i + 1)) ≤ T * (T + 1) := by
    calc ∑ i, w i * (t i * (t i + 1))
        ≤ ∑ i, w i * (T * (T + 1)) := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hw i)
          have h1 : t i * (t i + 1) ≤ T * (t i + 1) :=
            mul_le_mul_of_nonneg_right (htT i) (by linarith [ht i])
          have h2 : T * (t i + 1) ≤ T * (T + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [htT i]) hT
          linarith
      _ = T * (T + 1) := by rw [← Finset.sum_mul, hw1, one_mul]
  refine ⟨hDle, by rw [hconv]; linarith [hvar, hexpand], hupper⟩
