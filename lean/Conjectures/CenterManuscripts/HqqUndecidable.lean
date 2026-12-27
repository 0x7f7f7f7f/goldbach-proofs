import Mathlib
import Conjectures.CenterManuscripts.HqqIntegerDefinitionFromDenominatorGuard
import Conjectures.CenterManuscripts.HqqUndecidableFromIntegerDefinition
import Conjectures.CenterManuscripts.HqqDenominatorGuard

theorem Conjectures.CenterManuscripts.HqqUndecidable : (by
  classical
  exact let C := List (ℤ × List ℕ); let poly := fun (n : ℕ) (p : C) => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; let Q := fun d : ℕ × C => ∃ x : Fin d.1 → ℚ, MvPolynomial.aeval x (poly d.1 d.2) = 0; ¬ ComputablePred Q) :=
  Conjectures.CenterManuscripts.HqqUndecidableFromIntegerDefinition (Conjectures.CenterManuscripts.HqqIntegerDefinitionFromDenominatorGuard Conjectures.CenterManuscripts.HqqDenominatorGuard)
