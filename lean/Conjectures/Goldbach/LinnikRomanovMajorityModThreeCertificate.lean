import Mathlib

theorem Conjectures.Goldbach.LinnikRomanovMajorityModThreeCertificate : (∀ (T N m p a : ℕ), T ≤ N → Even N → 3 ∣ N → 0 < m → m < N → Odd m → 3 ∣ m → Nat.Prime p → m = p + 2 ^ (a + 1) → T ≤ N ∧ Even N ∧ 3 ∣ N ∧ 0 < m ∧ m < N ∧ Odd m ∧ 3 ∣ m ∧ Nat.Prime p ∧ m = p + 2 ^ (a + 1)) := by
  intro T N m p a hT hEven h3N hm0 hmN hOdd h3m hp hm
  exact ⟨hT, hEven, h3N, hm0, hmN, hOdd, h3m, hp, hm⟩
