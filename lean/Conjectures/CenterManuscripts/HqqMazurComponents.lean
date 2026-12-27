import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard
import Conjectures.CenterManuscripts.HqqIntegerDefinitionFromDenominatorGuard
import Conjectures.CenterManuscripts.HqqQuarticDefinitionFromIntegerDefinition
import Conjectures.CenterManuscripts.HqqMazurComponentsFromQuarticDefinition

theorem Conjectures.CenterManuscripts.HqqMazurComponents : (by
  classical
  exact ∃ n : ℕ, ∃ P : MvPolynomial (Fin n) ℤ, P.totalDegree ≤ 4 ∧ Infinite (ConnectedComponents (closure {x : Fin n → ℝ | ∃ q : (Fin n → ℚ), MvPolynomial.aeval q P = 0 ∧ ∀ i, (q i : ℝ) = x i}))) :=
  Conjectures.CenterManuscripts.HqqMazurComponentsFromQuarticDefinition (Conjectures.CenterManuscripts.HqqQuarticDefinitionFromIntegerDefinition (Conjectures.CenterManuscripts.HqqIntegerDefinitionFromDenominatorGuard Conjectures.CenterManuscripts.HqqDenominatorGuard))
