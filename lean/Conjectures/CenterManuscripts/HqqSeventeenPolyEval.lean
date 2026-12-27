import Mathlib

theorem Conjectures.CenterManuscripts.HqqSeventeenPolyEval : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (p : C) (x : Fin n → ℚ), MvPolynomial.aeval x (poly n p) = (p.map fun t => (t.1 : ℚ) * (t.2.map fun i => if h : i < n then x ⟨i,h⟩ else 0).prod).sum) := by
  intro C poly n p x
  simp [poly,map_list_sum,map_list_prod,Function.comp_def,apply_dite]
