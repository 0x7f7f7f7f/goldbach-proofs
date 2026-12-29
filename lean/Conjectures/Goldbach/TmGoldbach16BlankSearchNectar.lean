import Mathlib.Data.Nat.Prime.Defs


theorem Conjectures.Goldbach.TmGoldbach16BlankSearchNectar : (∀ (s t : ℕ), (s ≤ s ∧ t - s = 112 ∧ s % 149 = 130 ∧ Nat.Prime s ∧ (26 * s + 19 * t) % 101 = 66 ∧ 73 * s - 51 * t = 597022 ∧ Nat.Prime t) → (Nat.Prime t ∧ s ≤ s) ∧ (73 * s - 51 * t = 597022 ∧ (26 * s + 19 * t) % 101 = 66) ∧ (Nat.Prime s ∧ t - s = 112 ∧ s % 149 = 130)) := by
  intro s t arg1
  exact ⟨⟨arg1.2.2.2.2.2.2,le_rfl⟩,⟨⟨arg1.2.2.2.2.2.1,arg1.2.2.2.2.1⟩,⟨arg1.2.2.2.1,⟨arg1.2.1,arg1.2.2.1⟩⟩⟩⟩
