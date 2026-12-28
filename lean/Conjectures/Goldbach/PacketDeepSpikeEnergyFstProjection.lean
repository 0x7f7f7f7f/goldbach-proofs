import Mathlib

theorem Conjectures.Goldbach.PacketDeepSpikeEnergyFstProjection : ∀ (c d : ℕ), Nat.Prime c → d - c = 88 → Nat.Prime d → 15 * c + 26 * d = 956317 → (13 * c + 11 * d) % 163 = 8 → c > 23219 → c % 191 = 158 → ((c, d).1 = c) ∧ 15 * c + 26 * d = 956317 ∧ Nat.Prime d ∧ c > 23219 ∧ (13 * c + 11 * d) % 163 = 8 ∧ d - c = 88 ∧ c % 191 = 158 := by
  intro c d h1 h2 h3 h4 h5 h6 h7
  exact ⟨rfl, h4, h3, h6, h5, h2, h7⟩
