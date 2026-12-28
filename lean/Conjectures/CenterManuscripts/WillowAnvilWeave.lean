import Mathlib

theorem Conjectures.CenterManuscripts.WillowAnvilWeave : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (p q : C), poly n (p.flatMap fun s => q.map fun t => (s.1 * t.1, s.2 ++ t.2)) = poly n p * poly n q ∧ ∀ x : Fin n → ℚ, MvPolynomial.aeval x (poly n (p.flatMap fun s => q.map fun t => (s.1 * t.1, s.2 ++ t.2))) = MvPolynomial.aeval x (poly n p) * MvPolynomial.aeval x (poly n q) ∧ (MvPolynomial.aeval x (poly n (p.flatMap fun s => q.map fun t => (s.1 * t.1, s.2 ++ t.2))) = 0 ↔ MvPolynomial.aeval x (poly n p) = 0 ∨ MvPolynomial.aeval x (poly n q) = 0)) := by
  intro C poly n p q
  have hmul : ∀ (a : MvPolynomial (Fin n) ℤ) (l : List (MvPolynomial (Fin n) ℤ)), a * l.sum = (l.map fun y => a * y).sum := by
    intro a l
    induction l with
    | nil => simp
    | cons y l ih => simp [left_distrib, ih]
  have hterm : ∀ s t : ℤ × List ℕ, (MvPolynomial.C s.1 * (s.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod) * (MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod) = MvPolynomial.C (s.1 * t.1) * ((s.2 ++ t.2).map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod := by
    intro s t
    rw [List.map_append, List.prod_append, map_mul]
    ring
  have key : ∀ r : C, poly n (r.flatMap fun s => q.map fun t => (s.1 * t.1, s.2 ++ t.2)) = poly n r * poly n q := by
    intro r
    induction r with
    | nil =>
      show (0 : MvPolynomial (Fin n) ℤ) = 0 * poly n q
      simp
    | cons s r ih =>
      have ihs : ((r.flatMap fun s => q.map fun t => (s.1 * t.1, s.2 ++ t.2)).map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum = (r.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum * (q.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum := ih
      have hfirst : ((q.map fun t => (s.1 * t.1, s.2 ++ t.2)).map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum = (MvPolynomial.C s.1 * (s.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod) * (q.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum := by
        rw [hmul]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro t ht
        exact (hterm s t).symm
      show (((s :: r).flatMap fun s => q.map fun t => (s.1 * t.1, s.2 ++ t.2)).map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum = ((s :: r).map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum * (q.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum
      rw [List.flatMap_cons, List.map_append, List.sum_append, hfirst, ihs]
      simp only [List.map_cons, List.sum_cons]
      ring
  refine ⟨key p, fun x => ⟨?_, ?_⟩⟩
  · rw [key p, map_mul]
  · rw [key p, map_mul, mul_eq_zero]
