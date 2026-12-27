import Mathlib

theorem Conjectures.CenterManuscripts.HqqSeventeenPolyOutOfRange : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (c : ℤ) (i : ℕ), n ≤ i → poly n [(c, [i])] = 0) := by
  show ∀ (n : ℕ) (c : ℤ) (i : ℕ), n ≤ i →
    (([(c, [i])] : List (ℤ × List ℕ)).map fun t => MvPolynomial.C t.1 * (t.2.map fun j => if h : j < n then (MvPolynomial.X (⟨j, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum = 0
  intro n c i hi
  simp [Nat.not_lt.mpr hi]
