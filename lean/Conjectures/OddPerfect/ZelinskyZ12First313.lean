import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12First313.Solved313

theorem Conjectures.OddPerfect.ZelinskyZ12First313 : (open scoped Classical in
let σ := fun n : ℕ => ∑ d ∈ n.divisors, d
let prim := fun n : ℕ => 2*n ≤ σ n ∧ ∀ d ∈ n.properDivisors, σ d < 2*d
let rad := fun n : ℕ => ∏ p ∈ n.primeFactors, p
let P := fun n p : ℕ => p^(n.factorization p+1)
let first := fun (I U : Finset ℕ) (j : ℕ) =>
  U ⊆ I ∧ U.card = j ∧ ∀ p ∈ U, ∀ q ∈ I \ U, p < q
∀ n : ℕ, 2 ≤ n → Odd n → 3 ∣ n → n.primeFactors.card = 8 → prim n →
 first n.primeFactors {3,5,17,313} 4 →
 ∃ p ∈ n.primeFactors, P n p < 2*rad n) := by
  exact Conjectures.OddPerfect.ZelinskyZ12First313.Z12Branch.solved313
