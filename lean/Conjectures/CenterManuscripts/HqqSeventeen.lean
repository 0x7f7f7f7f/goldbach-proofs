import Mathlib
import Conjectures.CenterManuscripts.HqqSeventeen.Twists.Final
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Radical

theorem Conjectures.CenterManuscripts.HqqSeventeen : (by
  classical
  exact let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ¬ ComputablePred (fun p : C => ∃ x : Fin 17 → ℚ, MvPolynomial.aeval x (poly 17 p) = 0)) := by
  exact Hqq17.of_triangles HqqPT.rigid_triangle
