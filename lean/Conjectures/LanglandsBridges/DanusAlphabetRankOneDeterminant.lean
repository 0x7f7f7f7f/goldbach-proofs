import Mathlib

theorem Conjectures.LanglandsBridges.DanusAlphabetRankOneDeterminant : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] [DecidableEq I]
      (N : Matrix I I k) (d : I → k) (z : k),
      let M := Matrix.of (fun i j => (1 : k) - N i j)
      let A := 1 + z • (N * Matrix.diagonal d)
      A.det ≠ 0 →
      (1 - z • (M * Matrix.diagonal d)).det =
        A.det * (1 - z * ∑ i, d i * ∑ j, A⁻¹ i j)) := by
  intro k I _ _ _ N d z M A hA
  let U : Matrix I Unit k := Matrix.of fun _ _ => 1
  let V : Matrix Unit I k := Matrix.of fun _ i => -(z * d i)
  have he : 1 - z • (M * Matrix.diagonal d) = A + U * V := by
    ext i j
    simp only [A,M,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      Matrix.mul_diagonal,Matrix.of_apply,smul_eq_mul]
    simp [U,V,Matrix.mul_apply]
    <;> ring
  rw [he, Matrix.det_add_mul U V (isUnit_iff_ne_zero.mpr hA),
    Matrix.mul_assoc V]
  apply congrArg (A.det * ·)
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply,Matrix.one_apply_eq,Matrix.mul_apply,U,V,
    Matrix.of_apply,mul_one,neg_mul,mul_assoc,Finset.sum_neg_distrib,
    sub_eq_add_neg,← Finset.mul_sum]
