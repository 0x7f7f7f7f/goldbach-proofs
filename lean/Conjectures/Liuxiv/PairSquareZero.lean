import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases


theorem Conjectures.Liuxiv.PairSquareZero : (by
  classical
  exact ∀ {K : Type} [Field K] (C : Matrix (Fin 2) (Fin 2) K), (C ^ 2 = 0 ↔ C.trace = 0 ∧ C.det = 0)) := by
  intro K inst C
  constructor
  · intro e
    -- A field has no nonzero elements whose square vanishes.
    have d : C.det = 0 := by
      apply sq_eq_zero_iff.mp
      rw [← Matrix.det_pow, e, Matrix.det_zero]
    refine ⟨?_, d⟩
    have a := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) e
    have b := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) e
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at a b
    rw [Matrix.trace_fin_two]
    rw [Matrix.det_fin_two] at d
    apply sq_eq_zero_iff.mp
    linear_combination a + b + 2 * d
  · rintro ⟨t,d⟩
    rw [Matrix.trace_fin_two] at t
    rw [Matrix.det_fin_two] at d
    ext i j
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    have cases2 (k : Fin 2) : k = 0 ∨ k = 1 := by omega
    rcases cases2 i with rfl | rfl <;> rcases cases2 j with rfl | rfl
    · linear_combination C 0 0 * t - d
    · linear_combination C 0 1 * t
    · linear_combination C 1 0 * t
    · linear_combination C 1 1 * t - d
