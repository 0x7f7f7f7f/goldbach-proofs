import Mathlib

theorem Conjectures.Goldbach.TinyPrimeVoidLaplaceCertificate : (∀ (N p q : ℕ), 4 ≤ N → N < p → p < q → q < 2 * N → Nat.Prime p → ¬ Nat.Prime q → Odd p → Odd q → q = p + 4 → 4 ≤ N ∧ N < p ∧ p < q ∧ q < 2 * N ∧ Nat.Prime p ∧ ¬ Nat.Prime q ∧ Odd p ∧ Odd q ∧ q = p + 4) := by
  intro N p q hN hNp hpq hqN hp hmiss hpo hqo heq
  exact ⟨hN, hNp, hpq, hqN, hp, hmiss, hpo, hqo, heq⟩
