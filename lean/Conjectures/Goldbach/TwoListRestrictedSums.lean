import Mathlib
import Conjectures.Goldbach.TwoListRestrictedSums.TwoRestricted

theorem Conjectures.Goldbach.TwoListRestrictedSums : (by
  classical
  exact ∀ (p : ℕ) [Fact p.Prime] (l : ℕ) (A B R : Finset (ZMod p)),
    p ≠ 2 → l ≤ A.card → l ≤ B.card → R.card < p →
    min p (2*l - 1 - 2*((R.card+1)/2)) ≤
      (((A ×ˢ B).filter fun z => z.1 - z.2 ∉ R).image fun z => z.1 + z.2).card) := by
  classical
  intro p _ l A B R hp ha hb hr
  exact TwoListRestrictedSumsTwoRestricted.prime (A := A) (B := B) (R := R) hp ha hb hr
