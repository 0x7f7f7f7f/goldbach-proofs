import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Amplification
import Conjectures.CenterManuscripts.HqqDenominatorGuard.ContactEstimate
import Conjectures.CenterManuscripts.HqqDenominatorGuard.DenseDifferences
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Descent
import Conjectures.CenterManuscripts.HqqDenominatorGuard.GaloisAction
import Conjectures.CenterManuscripts.HqqDenominatorGuard.ModularTransport
import Conjectures.CenterManuscripts.HqqDenominatorGuard.ValuationBounds

/-!
The rational denominator condition concerns the prime factors of the
reduced denominator, as in Taoyu Zhu, 2612.08144v1, section 10. The
quartic tests and their auxiliary variables below are all over the
rationals. The rank-one curve and contact argument build on Bhargava
and Burungale, 2611.16130v2.

For primes p congruent to 173 modulo 312 the auxiliary primes q have
residue 3 modulo 8 and are nonsquares modulo p. A trace on the curve
y² = x³ + 4x produces a nontrivial solution of 1 - u⁴ = pqv². Descent
gives the two square classes needed for the slope test. A finite sieve
controls the fourth moment of the rows of such slopes. Their differences
and the local corrections yield the positive test at p. At every large
prime of odd valuation the same equations give the opposite bound.
This is the input for the common-place argument and the finite repair.
-/

section
namespace HqqTwin

/-- Prime rows and the two local corrections supply the positive direction of
the denominator test. The negative direction holds for arbitrary rationals. -/
theorem integer_of_traces (ht : ∀ {p q : ℕ}, Pair p q → Trace p q) :
    HqqWitness.IntegerTest := by
  apply HqqSyntax.integer_of_test_on (c := 173) (.inr rfl) described safe
  intro p hp hl hm w hw hv
  have h8 : p % 8 = 5 := by omega
  have hj : ∀ q : ℕ, Pair p q → Joint p q :=
    fun _ h => joint_of_quartic h (quartic_of_trace h (ht h))
  exact test_of_rows hp hl h8 (rows_of_joint hp hl h8 hj) hw hv

end HqqTwin
end

section
namespace HqqTwin

theorem integer : HqqWitness.IntegerTest :=
  integer_of_traces (fun h => trace_of_pair h)

end HqqTwin
end
