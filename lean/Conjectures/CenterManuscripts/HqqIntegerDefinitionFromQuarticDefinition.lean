import Mathlib

theorem Conjectures.CenterManuscripts.HqqIntegerDefinitionFromQuarticDefinition : (∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, P.totalDegree ≤ 4 ∧ ∀ q : ℚ, ((∃ w : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q w : Fin (m+1) → ℚ) P = 0) ↔ ∃ z : ℤ, (z:ℚ) = q)) → (∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, ∀ q : ℚ, ((∃ w : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q w : Fin (m+1) → ℚ) P = 0) ↔ ∃ z : ℤ, (z:ℚ) = q)) := by
  rintro ⟨m, P, -, hP⟩
  exact ⟨m, P, hP⟩
