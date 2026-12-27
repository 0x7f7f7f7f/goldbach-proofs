import Mathlib
import Conjectures.CenterManuscripts.HqqIntegerDefinitionFromDenominatorGuard
import Conjectures.CenterManuscripts.HqqDenominatorGuard

theorem Conjectures.CenterManuscripts.HqqIntegerDefinition : (by
  classical
  exact (∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, ∀ q : ℚ, ((∃ w : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q w : Fin (m+1) → ℚ) P = 0) ↔ ∃ z : ℤ, (z:ℚ) = q))) :=
  Conjectures.CenterManuscripts.HqqIntegerDefinitionFromDenominatorGuard Conjectures.CenterManuscripts.HqqDenominatorGuard
