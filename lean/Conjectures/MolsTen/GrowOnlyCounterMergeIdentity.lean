import Mathlib

theorem Conjectures.MolsTen.GrowOnlyCounterMergeIdentity : ∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → ∑ i, max (a i) (b i) + ∑ i, min (a i) (b i) = ∑ i, a i + ∑ i, b i ∧ (∀ i, a i ≤ max (a i) (b i)) ∧ (∀ i, b i ≤ max (a i) (b i)) ∧ ∑ i, max (a i) (b i) ≤ ∑ i, a i + ∑ i, b i := by
  intro n a b ha hb
  refine ⟨?_, fun i => le_max_left _ _, fun i => le_max_right _ _, ?_⟩
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => max_add_min (a i) (b i)
  · calc ∑ i, max (a i) (b i) ≤ ∑ i, (a i + b i) :=
          Finset.sum_le_sum fun i _ =>
            max_le (by linarith [hb i]) (by linarith [ha i])
      _ = ∑ i, a i + ∑ i, b i := Finset.sum_add_distrib
