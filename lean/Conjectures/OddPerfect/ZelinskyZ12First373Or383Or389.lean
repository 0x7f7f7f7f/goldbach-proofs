import Mathlib
import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D373
import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D383
import Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.R17D389

theorem Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389 : (open scoped Classical in
let σ := fun n : ℕ => ∑ d ∈ n.divisors, d
let prim := fun n : ℕ => 2*n ≤ σ n ∧ ∀ d ∈ n.properDivisors, σ d < 2*d
let rad := fun n : ℕ => ∏ p ∈ n.primeFactors, p
let P := fun n p : ℕ => p^(n.factorization p+1)
let first := fun (I U : Finset ℕ) (j : ℕ) =>
  U ⊆ I ∧ U.card = j ∧ ∀ p ∈ U, ∀ q ∈ I \ U, p < q
∀ d : ℕ, d ∈ [373, 383, 389] → ∀ n : ℕ, 2 ≤ n → Odd n → 3 ∣ n → n.primeFactors.card = 8 → prim n →
 first n.primeFactors {3,5,17,d} 4 →
 ∃ p ∈ n.primeFactors, P n p < 2*rad n) := by
  intro σ prim rad P first d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.solved373
  · exact Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.solved383
  · exact Conjectures.OddPerfect.ZelinskyZ12First373Or383Or389.solved389
