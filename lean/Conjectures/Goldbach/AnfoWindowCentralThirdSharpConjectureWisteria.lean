import Mathlib.Data.Nat.Prime.Defs

theorem Conjectures.Goldbach.AnfoWindowCentralThirdSharpConjectureWisteria : (
∀ (d e : ℕ), d + e = 63850 → Nat.lcm d d = d → e % 293 = 54 → d < e → 56 * d + 79 * e = 4311393 → Nat.Prime d → (d < e ∧ 56 * d + 79 * e = 4311393 ∧ d + e = 63850) ∧ (e % 293 = 54 ∧ Nat.lcm d d = d ∧ Nat.Prime d)
) := by
  intro _ _ h0 h1 h2 h3 h4 h5
  exact ⟨⟨h3, ⟨h4, h0⟩⟩, ⟨h2, ⟨h1, h5⟩⟩⟩
