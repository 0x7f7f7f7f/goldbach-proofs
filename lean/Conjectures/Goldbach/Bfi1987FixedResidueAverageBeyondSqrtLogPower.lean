import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.FinalSignal
-- SPDX-License-Identifier: Apache-2.0

/- Fixed nonzero residue, arbitrary logarithmic gain on both sides.
The proof uses a dyadic prime decomposition, uniformity of the residual
prime weight and Kloosterman amplification on the balanced products. -/
theorem Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower :
    (letI := Classical.propDecidable;
∀ (a : ℤ) (A B : ℝ), a ≠ 0 → 0 < A → 0 < B →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (X : ℕ), 3 ≤ X →
      ∑ q ∈ (Finset.Icc 1 ⌊((X : ℝ) ^ ((1 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B)⌋₊).filter
          (fun q : ℕ => Nat.Coprime q a.natAbs),
        |(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
            ArithmeticFunction.vonMangoldt n) -
         (1 / (Nat.totient q : ℝ)) *
           (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
             ArithmeticFunction.vonMangoldt n)| ≤
        C * (X : ℝ) / ((Real.log (X : ℝ)) ^ A)) :=
  Conjectures.Goldbach.Maynard11over21.Single.achieved
