import Mathlib

theorem Conjectures.CenterManuscripts.AmberTrellisTurn : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (p : C) (f : List ℕ → List ℕ), (∀ l : List ℕ, List.Perm (f l) l) → poly n (p.map fun t => (t.1, f t.2)) = poly n p ∧ ∀ x : Fin n → ℚ, MvPolynomial.aeval x (poly n (p.map fun t => (t.1, f t.2))) = MvPolynomial.aeval x (poly n p) ∧ (MvPolynomial.aeval x (poly n (p.map fun t => (t.1, f t.2))) = 0 ↔ MvPolynomial.aeval x (poly n p) = 0)) := by
  intro C poly n p f hf
  have key : ∀ r : C, poly n (r.map fun t => (t.1, f t.2)) = poly n r := by
    intro r
    induction r with
    | nil => rfl
    | cons t r ih =>
      have hprod : ((f t.2).map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod = (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod := ((hf t.2).map _).prod_eq
      show (((t :: r).map fun t => (t.1, f t.2)).map fun s => MvPolynomial.C s.1 * (s.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum = ((t :: r).map fun s => MvPolynomial.C s.1 * (s.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum
      simp only [List.map_cons, List.sum_cons, hprod]
      congr 1
  refine ⟨key p, fun x => ⟨?_, ?_⟩⟩
  · rw [key p]
  · rw [key p]
