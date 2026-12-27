import Mathlib

theorem Conjectures.MolsTen.LamportClockOrderingBound : ∀ (a b c : ℕ), c = max a b + 1 → a < c ∧ b < c ∧ c ≤ a + b + 1 ∧ (a ≤ b → c = b + 1) ∧ (b ≤ a → c = a + 1) := by
  intro a b c hc
  have h1 : a ≤ max a b := le_max_left a b
  have h2 : b ≤ max a b := le_max_right a b
  refine ⟨by omega, by omega, by omega,
    fun h => by rw [hc, max_eq_right h],
    fun h => by rw [hc, max_eq_left h]⟩
