import Mathlib

theorem Conjectures.Goldbach.AnfwMicrowindowCentralTwentyfourthSharpConjectureDahlia : (∀ (i j : ℕ), i ∈ (Set.univ : Set ℕ) → i < j → 49 * i + 65 * j = 3295478 → j % 193 = 11 → Nat.Prime i → i + j = 57798 → i + j = 57798 ∧ 49 * i + 65 * j = 3295478 ∧ Nat.Prime i ∧ i < j ∧ j % 193 = 11 ∧ i ∈ (Set.univ : Set ℕ)) := by
  intros
  simp_all only [and_self]
