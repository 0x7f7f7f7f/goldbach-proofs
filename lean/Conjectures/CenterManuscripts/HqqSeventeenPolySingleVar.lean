import Mathlib

theorem Conjectures.CenterManuscripts.HqqSeventeenPolySingleVar : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n i : ℕ) (h : i < n), poly n [(1, [i])] = MvPolynomial.X (⟨i, h⟩ : Fin n)) := by
  show ∀ (n i : ℕ) (h : i < n),
    (([(1, [i])] : List (ℤ × List ℕ)).map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum =
      MvPolynomial.X (⟨i, h⟩ : Fin n)
  intro n i h
  simp [h]
