import Mathlib

theorem Conjectures.Goldbach.AntoMatCirculantThreeHyperplaneTwoConjectureJasper : (∀ (e f : ℕ), 41 * e + 52 * f = 2511063 → e - e = 0 → e < f → Nat.Prime e → e % 139 = 120 → e + f = 53990 → (e % 139 = 120 ∧ e < f ∧ e - e = 0) ∧ (e + f = 53990 ∧ Nat.Prime e ∧ 41 * e + 52 * f = 2511063)) := by
  intro e f h1 h2 h3 h4 h5 h6
  exact ⟨⟨h5, h3, h2⟩, ⟨h6, h4, h1⟩⟩
