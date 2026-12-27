import Mathlib

theorem Conjectures.OddPerfect.SigmaPrimeFactorProduct : (∀ n : ℕ, n ≠ 0 → (∑ d ∈ n.divisors, d) = ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) := by
  intro n hn
  exact Nat.sum_divisors hn
