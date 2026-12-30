import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
open Matrix

theorem Conjectures.LanglandsBridges.DanusFrobeniusEvaluationPair : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [CharP k 2] [Fintype I] [DecidableEq I]
      (A : Matrix I I k) (w : I → k),
      let M := Matrix.of (fun i j => ∑ l, w l * A l i * (A l j)^2)
      M.det = (∏ i, w i) * A.det^3 ∧
        (M.det ≠ 0 ↔ A.det ≠ 0 ∧ ∀ i, w i ≠ 0)) := by
  classical
  intro k I _ _ _ _ A w M
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have e : M = A.transpose * diagonal w * A.map (frobenius k 2) := by
    ext i j
    change (∑ l, w l * A l i * (A l j)^2) = _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.mul_diagonal,transpose_apply,Matrix.map_apply,mul_comm (w l)]
    <;> rfl
  have eq : M.det = (∏ i, w i) * A.det^3 := by
    have f : (A.map (frobenius k 2)).det = A.det^2 := ((frobenius k 2).map_det A).symm
    rw [e,det_mul,det_mul,det_transpose,det_diagonal,f]
    ring
  refine ⟨eq,?_⟩
  rw [eq,mul_ne_zero_iff,Finset.prod_ne_zero_iff]
  simp [and_comm]
