import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.DirectGuard
import Conjectures.CenterManuscripts.HqqDenominatorGuard.IntegerDefinition

theorem Conjectures.CenterManuscripts.HqqDenominatorGuard : (by
  classical
  exact ∀ S : ℕ → Prop, ComputablePred S → ∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, ∀ q : ℚ, ((∀ p ∈ q.den.primeFactors, S p) ↔ ∃ x : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q x : Fin (m+1) → ℚ) P = 0)) := by
  exact HqqDirectGuard.direct HqqTwin.integer
