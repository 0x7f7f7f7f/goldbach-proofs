import Mathlib

theorem Conjectures.CenterManuscripts.VerdantQuarryMultiple : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (k : ℤ) (p : C), poly n (p.map fun t => (k * t.1, t.2)) = (MvPolynomial.C k : MvPolynomial (Fin n) ℤ) * poly n p ∧ ∀ x : Fin n → ℚ, MvPolynomial.aeval x (poly n (p.map fun t => (k * t.1, t.2))) = (k : ℚ) * MvPolynomial.aeval x (poly n p) ∧ (k ≠ 0 → (MvPolynomial.aeval x (poly n (p.map fun t => (k * t.1, t.2))) = 0 ↔ MvPolynomial.aeval x (poly n p) = 0))) := by
  intro C poly n k p
  have hsum : ∀ l : List (MvPolynomial (Fin n) ℤ), (l.map fun y => MvPolynomial.C k * y).sum = MvPolynomial.C k * l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  have key : poly n (p.map fun t => (k * t.1, t.2)) = (MvPolynomial.C k : MvPolynomial (Fin n) ℤ) * poly n p := by
    show ((p.map fun t => (k * t.1, t.2)).map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum = (MvPolynomial.C k : MvPolynomial (Fin n) ℤ) * (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum
    rw [List.map_map]
    have h1 : p.map ((fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod) ∘ fun t => (k * t.1, t.2)) = (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).map fun y => MvPolynomial.C k * y := by
      rw [List.map_map]
      apply List.map_congr_left
      intro t _
      show MvPolynomial.C (k * t.1) * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod = MvPolynomial.C k * (MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod)
      rw [map_mul, mul_assoc]
    rw [h1, hsum]
  refine ⟨key, fun x => ⟨?_, ?_⟩⟩
  · rw [key, map_mul]
    simp
  · intro hk
    rw [key, map_mul]
    simp [hk]
