import Mathlib

theorem Conjectures.Goldbach.AlgfRealQrealThirteenTpBinaryConjectureLilac : (∀ (u v : ℕ), 65 * u + 91 * v = 5401812 → v - u = 144 → Nat.Prime u → Nat.Prime v → u - u = 0 → v % 383 = 217 → (Nat.Prime u ∧ u - u = 0 ∧ Nat.Prime v) ∧ (65 * u + 91 * v = 5401812 ∧ v % 383 = 217 ∧ v - u = 144)) := by
  intro u v hsum hdiff hu hv hzero hmod
  exact ⟨⟨hu, hzero, hv⟩, ⟨hsum, hmod, hdiff⟩⟩
