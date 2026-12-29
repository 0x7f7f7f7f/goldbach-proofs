import Mathlib
import Conjectures.QuadraticPrimes.ResidueInvariance
import Conjectures.QuadraticPrimes.LeventRootPhaseReality
import Conjectures.QuadraticPrimes.LeventLowModeEnergy
import Conjectures.QuadraticPrimes.LeventIncompletePhaseBound
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.EntryEquiv
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.SieveTransferBridge
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.TypeIIClosure

theorem Conjectures.QuadraticPrimes.LeventLowInnerPrimes : (let block := fun x : ℕ => Finset.Ioc x (2*x); let budget := fun x : ℕ => (x : ℝ) * Real.log (x : ℝ); let roots := fun a q : ℕ => (Finset.range q).filter (fun r => q ∣ r^2+a); let primes := fun x : ℕ => (Finset.Ioc x ((2*x)^2+1)).filter (fun p => Nat.Prime p ∧ p^100000 ≤ (2*x)^132301); let window := fun x p : ℕ => (block x).filter (fun n => p^100000 ≤ n^132301); let angle := fun p k : ℕ => fun t : ℝ => 2 * Real.pi * k * t / p; let coef := fun a x p k : ℕ => (∑ r ∈ roots a p, ∑ n ∈ window x p, Real.cos (angle p k ((n : ℝ) - r))) / p; let freqs := fun (p : ℕ) (low : Bool) => (Finset.Ico 1 p).filter (fun k => if low then min k (p-k) ≤ Nat.sqrt p else Nat.sqrt p < min k (p-k)); let part := fun (a x p : ℕ) (low : Bool) => (∑ k ∈ freqs p low, coef a x p k) * Real.log (p : ℝ); ∃ X : ℕ, ∀ x ≥ X, (∑ p ∈ (primes x).filter (fun p => p^5 ≤ x^6), part 1 x p true) ≤ (3/25 : ℝ)*budget x) := by
  exact Conjectures.QuadraticPrimes.LeventLowInnerPrimes.frozen_statement_of_innerLowSum_bound
    (Conjectures.QuadraticPrimes.LeventLowInnerPrimes.innerLowSum_le_three_twentyfifths_of_typeII
      Conjectures.QuadraticPrimes.LeventLowInnerPrimes.extended_squarefree_typeII_holds)
