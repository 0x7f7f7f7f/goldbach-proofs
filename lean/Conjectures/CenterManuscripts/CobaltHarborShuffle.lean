import Mathlib

theorem Conjectures.CenterManuscripts.CobaltHarborShuffle : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (p q : C), List.Perm p q → poly n p = poly n q ∧ ∀ x : Fin n → ℚ, MvPolynomial.aeval x (poly n p) = MvPolynomial.aeval x (poly n q) ∧ (MvPolynomial.aeval x (poly n p) = 0 ↔ MvPolynomial.aeval x (poly n q) = 0)) := by
  intro C poly n p q hpq
  have key : poly n p = poly n q := by
    show (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum = (q.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum
    exact (hpq.map _).sum_eq
  refine ⟨key, fun x => ⟨by rw [key], by rw [key]⟩⟩
