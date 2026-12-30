import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

theorem Conjectures.LanglandsBridges.DanusRibbonShearConjugation : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
      (Q : V → k) (M : Matrix (Fin 2) (Fin 2) k),
      (∀ x y, Q (x+y) = Q x + Q y) → (∀ t x, Q (t • x) = t^2 * Q x) →
      M.det = 1 →
      let A := fun x y t => (!![t,Q x;Q y,t] : Matrix (Fin 2) (Fin 2) k)
      ∀ x y t, M * A x y t * M.adjugate =
        A (M 0 0 • x + M 0 1 • y) (M 1 0 • x + M 1 1 • y)
          (t + M 0 0 * M 1 0 * Q x + M 0 1 * M 1 1 * Q y)) := by
  classical
  intro k V _ _ _ _ Q M hadd hsmul hm
  dsimp
  intro x y t
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using hm
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, hadd, hsmul]
  · linear_combination t * hd + CharTwo.neg_eq (M 0 0 * M 1 0 * Q x)
  · linear_combination CharTwo.neg_eq (M 0 1 ^ 2 * Q y)
  · linear_combination CharTwo.neg_eq (M 1 0 ^ 2 * Q x)
  · linear_combination t * hd + CharTwo.neg_eq (M 0 1 * M 1 1 * Q y)
