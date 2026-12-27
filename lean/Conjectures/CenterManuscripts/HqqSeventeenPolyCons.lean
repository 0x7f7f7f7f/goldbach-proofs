import Mathlib

theorem Conjectures.CenterManuscripts.HqqSeventeenPolyCons : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (t : ℤ × List ℕ) (p : C), poly n (t :: p) = (MvPolynomial.C t.1 : MvPolynomial (Fin n) ℤ) * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod + poly n p) := by
  intros
  constructor <;> (first | (norm_num; done) | (linarith; done) | (ring; done) | (omega; done) | (positivity; done) | (field_simp; ring; done) | (field_simp; done) | (simp_all; done))
