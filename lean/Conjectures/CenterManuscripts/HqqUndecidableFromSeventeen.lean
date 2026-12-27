import Mathlib

theorem Conjectures.CenterManuscripts.HqqUndecidableFromSeventeen : ((¬ ComputablePred (fun p : List (ℤ × List ℕ) => ∃ x : Fin 17 → ℚ, MvPolynomial.aeval x ((p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < 17 then (MvPolynomial.X (⟨i, h⟩ : Fin 17) : MvPolynomial (Fin 17) ℤ) else 0).prod).sum) = 0)) → (¬ ComputablePred (fun d : ℕ × List (ℤ × List ℕ) => ∃ x : Fin d.1 → ℚ, MvPolynomial.aeval x ((d.2.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < d.1 then (MvPolynomial.X (⟨i, h⟩ : Fin d.1) : MvPolynomial (Fin d.1) ℤ) else 0).prod).sum) = 0))) := by
  rintro h ⟨D,d⟩
  exact h ⟨fun p => D (17,p),d.comp ((Computable.const 17).pair Computable.id)⟩
