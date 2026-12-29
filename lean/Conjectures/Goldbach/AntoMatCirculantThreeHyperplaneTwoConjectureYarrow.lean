import Mathlib

theorem Conjectures.Goldbach.AntoMatCirculantThreeHyperplaneTwoConjectureYarrow : (∀ (y z : ℕ), (Nat.Prime y ∧ 135 * y - 113 * z = 791414 ∧ (57 * y + 50 * z) % 251 = 62 ∧ Nat.succ y = y + 1 ∧ y % 457 = 153 ∧ z - y = 144 ∧ Nat.Prime z) → (Nat.Prime y ∧ Nat.Prime z ∧ z - y = 144 ∧ Nat.succ y = y + 1) ∧ (135 * y - 113 * z = 791414 ∧ y % 457 = 153 ∧ (57 * y + 50 * z) % 251 = 62)) := by
  intro gv0 gv1 gh2
  exact ⟨⟨gh2.1, ⟨gh2.2.2.2.2.2.2, ⟨gh2.2.2.2.2.2.1, gh2.2.2.2.1⟩⟩⟩, ⟨gh2.2.1, ⟨gh2.2.2.2.2.1, gh2.2.2.1⟩⟩⟩
