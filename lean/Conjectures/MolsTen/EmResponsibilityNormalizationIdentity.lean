import Mathlib

theorem Conjectures.MolsTen.EmResponsibilityNormalizationIdentity : ∀ (n k : ℕ) (r : Fin n → Fin k → ℝ), (∀ i t, 0 ≤ r i t) → (∀ i, ∑ t, r i t = 1) → ∑ i, ∑ t, r i t = n ∧ ∑ t, ∑ i, r i t = n ∧ (∀ t, ∑ i, r i t ≤ n) ∧ (∀ i t, r i t ≤ 1) := by
  intro n k r hr0 hrow
  have hle1 : ∀ i t, r i t ≤ 1 := by
    intro i t
    have hle : r i t ≤ ∑ t, r i t :=
      Finset.single_le_sum (fun t _ => hr0 i t) (Finset.mem_univ t)
    rw [hrow i] at hle
    exact hle
  have htotal : ∑ i, ∑ t, r i t = n := by
    calc ∑ i, ∑ t, r i t = ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_congr rfl (fun i _ => hrow i)
      _ = n := by simp
  refine ⟨htotal, ?_, ?_, hle1⟩
  · calc ∑ t, ∑ i, r i t = ∑ i, ∑ t, r i t := Finset.sum_comm
      _ = n := htotal
  · intro t
    calc ∑ i, r i t ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => hle1 i t)
      _ = n := by simp
