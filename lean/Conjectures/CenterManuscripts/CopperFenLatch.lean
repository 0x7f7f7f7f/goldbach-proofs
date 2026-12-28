import Mathlib

theorem Conjectures.CenterManuscripts.CopperFenLatch : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (p : C) (l : List ℕ), poly n (p.map fun t => (t.1, t.2 ++ l)) = poly n p * (l.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod ∧ ∀ x : Fin n → ℚ, MvPolynomial.aeval x (poly n (p.map fun t => (t.1, t.2 ++ l))) = MvPolynomial.aeval x (poly n p) * MvPolynomial.aeval x (l.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod ∧ (MvPolynomial.aeval x (poly n (p.map fun t => (t.1, t.2 ++ l))) = 0 ↔ MvPolynomial.aeval x (poly n p) = 0 ∨ MvPolynomial.aeval x (l.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod = 0)) := by
  intro C poly n p l
  have key : ∀ r : C, ((r.map fun t => (t.1, t.2 ++ l)).map fun s => MvPolynomial.C s.1 * (s.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum = ((r.map fun s => MvPolynomial.C s.1 * (s.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum) * (l.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod := by
    intro r
    induction r with
    | nil => simp
    | cons t r ih =>
      have hprod : ((t.2 ++ l).map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod = (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod * (l.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod := by
        rw [List.map_append, List.prod_append]
      simp only [List.map_cons, List.sum_cons, ih, hprod]
      ring
  have hpoly : poly n (p.map fun t => (t.1, t.2 ++ l)) = poly n p * (l.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod := key p
  refine ⟨hpoly, fun x => ⟨?_, ?_⟩⟩
  · rw [hpoly, map_mul]
  · rw [hpoly, map_mul]
    exact mul_eq_zero
