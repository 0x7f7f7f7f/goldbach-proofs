import Mathlib

theorem Conjectures.Goldbach.AnfwConstellationRootThreeBeattySharpConjectureWalnut : (∀ (i j : ℕ), Nat.Prime i → 47 * i + 61 * j = 3036622 → i ∈ ({i} : Set ℕ) → i + j = 56220 → j % 167 = 107 → i < j → 47 * i + 61 * j = 3036622 ∧ Nat.Prime i ∧ j % 167 = 107 ∧ i ∈ ({i} : Set ℕ) ∧ i < j ∧ i + j = 56220) := by
  classical
  intro i j h0 h1 h2 h3 h4 h5
  exact ⟨h1, h0, h4, h2, h5, h3⟩
