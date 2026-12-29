import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

theorem Conjectures.Goldbach.PrimitiveSlopeRecovery : (by
  classical
  exact ∀ (N u v c d e : ℤ), N ≠ 0 → e*e = 1 → u*d-v*c = N*e →
    ((∃ i j : ℤ, i*u+j*c = 1) ↔
      ∃ g : ℤ, (∃ k l : ℤ, v = g*u+N*k ∧ d = g*c+N*l) ∧
        ∀ a b t : ℤ, v = t*u+N*a → d = t*c+N*b → N ∣ g-t)) := by
  intro N u v c d e hN he h
  constructor
  · rintro ⟨i, j, hij⟩
    refine ⟨i*v+j*d, ⟨-j*e, i*e, ?_, ?_⟩, ?_⟩
    · linear_combination (-v)*hij + (-j)*h
    · linear_combination (-d)*hij + i*h
    · intro a b t h1 h2
      exact ⟨i*a+j*b, by linear_combination i*h1 + j*h2 + t*hij⟩
  · rintro ⟨g, ⟨k, l, h1, h2⟩, -⟩
    have h3 : e = u*l - k*c := by
      apply mul_left_cancel₀ hN
      linear_combination -h + u*h2 - c*h1
    exact ⟨e*l, -(e*k), by linear_combination he - e*h3⟩
