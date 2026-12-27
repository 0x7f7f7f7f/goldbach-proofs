import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard
import Conjectures.CenterManuscripts.HqqIntegerDefinitionFromDenominatorGuard
import Conjectures.CenterManuscripts.HqqQuarticDefinitionFromIntegerDefinition

theorem Conjectures.CenterManuscripts.HqqQuarticDefinition : (by
  classical
  exact ∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, P.totalDegree ≤ 4 ∧ ∀ q : ℚ, ((∃ w : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q w : Fin (m+1) → ℚ) P = 0) ↔ ∃ z : ℤ, (z:ℚ) = q)) :=
  Conjectures.CenterManuscripts.HqqQuarticDefinitionFromIntegerDefinition (Conjectures.CenterManuscripts.HqqIntegerDefinitionFromDenominatorGuard Conjectures.CenterManuscripts.HqqDenominatorGuard)
