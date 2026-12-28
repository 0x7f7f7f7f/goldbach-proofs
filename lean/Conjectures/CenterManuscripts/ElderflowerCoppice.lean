import Mathlib

theorem Conjectures.CenterManuscripts.ElderflowerCoppice : (let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (c : ℤ × ℤ × ℤ × ℤ × ℤ) (x y : ℚ), (MvPolynomial.aeval ![x, y] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0 ↔ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y) ∧ ((x, y) ∈ {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0} ↔ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y) ∧ ∀ l : List (ℤ × ℕ × ℕ), poly (l ++ [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = poly l + poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] ∧ poly ([(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] ++ l) = poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)] + poly l) := by
  intro poly W c x y
  have hpoly : ∀ l : List (ℤ × ℕ × ℕ), poly l = (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum := fun l => rfl
  have heval : MvPolynomial.aeval ![x, y] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = y ^ 2 + (c.1 : ℚ) * x * y + (c.2.2.1 : ℚ) * y - x ^ 3 - (c.2.1 : ℚ) * x ^ 2 - (c.2.2.2.1 : ℚ) * x - (c.2.2.2.2 : ℚ) := by
    simp [hpoly] <;> push_cast <;> ring
  have hmain : MvPolynomial.aeval ![x, y] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0 ↔ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y := by
    rw [heval, WeierstrassCurve.Affine.equation_iff]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  refine ⟨hmain, ?_, ?_⟩
  · exact hmain
  · intro l
    constructor
    · simp only [hpoly, List.map_append, List.sum_append]
    · simp only [hpoly, List.map_append, List.sum_append]
