import Mathlib

theorem Conjectures.Goldbach.FiniteCircleMangoldtSignedComplementSignedPack : (∀ (h k : ℕ), (k < 16586 ∧ 2 * h + 7 * k = 148475 ∧ Nat.Prime k ∧ (3 * h + 7 * k) % 41 = 35 ∧ k - h = 98 ∧ Nat.Prime h ∧ h % 53 = 44) → Nat.Prime k ∧ h % 53 = 44 ∧ k < 16586 ∧ Nat.Prime h ∧ 2 * h + 7 * k = 148475 ∧ (3 * h + 7 * k) % 41 = 35 ∧ k - h = 98) := by
  intro var0 var1 hyp0
  exact ⟨hyp0.2.2.1, ⟨hyp0.2.2.2.2.2.2, ⟨hyp0.1, ⟨hyp0.2.2.2.2.2.1, ⟨hyp0.2.1, ⟨hyp0.2.2.2.1, hyp0.2.2.2.2.1⟩⟩⟩⟩⟩⟩
