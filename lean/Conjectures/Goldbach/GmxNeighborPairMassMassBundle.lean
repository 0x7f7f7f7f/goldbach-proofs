import Mathlib.Data.Nat.Prime.Defs


theorem Conjectures.Goldbach.GmxNeighborPairMassMassBundle : (∀ (n q : ℕ), (q - n = 86 ∧ 3 * n + 4 * q = 109831 ∧ n < q ∧ Nat.Prime n ∧ n % 31 = 17 ∧ (2 * n + 5 * q) % 59 = 0) → n % 31 = 17 ∧ n < q ∧ 3 * n + 4 * q = 109831 ∧ (2 * n + 5 * q) % 59 = 0 ∧ Nat.Prime n ∧ q - n = 86) := by
  rintro a b ⟨h1,⟨h2,⟨h3,⟨h4,⟨h5,h6⟩⟩⟩⟩⟩
  exact ⟨h5,⟨h3,⟨h2,⟨h6,⟨h4,h1⟩⟩⟩⟩⟩
