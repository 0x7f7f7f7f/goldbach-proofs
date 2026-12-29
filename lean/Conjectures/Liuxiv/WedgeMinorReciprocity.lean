import Mathlib

open scoped Polynomial

theorem Conjectures.Liuxiv.WedgeMinorReciprocity : (∀ (K : Type) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K),
  A.transpose * B = 1 →
  let w := fun (M : Matrix (Fin n) (Fin n) K) (j : ℕ) =>
    ∑ s ∈ Finset.univ.powersetCard j, (M.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det
  ∀ j ≤ n, A.charpoly.coeff (n - j) = (-1 : K) ^ j * w A j ∧
    w A j = A.det * w B (n - j)) := by
  intro K _ n A B hab w j hj
  have co (M : Matrix (Fin n) (Fin n) K) (k : ℕ) (hk : k ≤ n) :
      M.charpoly.coeff (n-k) = (-1 : K)^k * w M k := by
    simpa only [Fintype.card_fin, w] using
      M.charpoly_coeff_eq_sum_minors k (by simpa using hk)
  have ca := co A j hj
  refine ⟨ca, ?_⟩
  have hb := B.isUnit_iff_isUnit_det.mpr (Matrix.isUnit_det_of_left_inverse hab)
  have he := B.charpoly_inv hb
  rw [← Matrix.det_nonsing_inv, Matrix.inv_eq_left_inv hab, Matrix.charpoly_transpose,
      Matrix.det_transpose, Fintype.card_fin, ← Matrix.reverse_charpoly] at he
  have e : (-1 : K[X]) ^ n = Polynomial.C ((-1 : K)^n) := by simp
  rw [e, ← map_mul] at he
  have hv : B.charpoly.reverse.coeff (n-j) = (-1 : K)^(n-j) * w B (n-j) := by
    rw [← co B (n-j) (by omega)]
    simp [Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim]
  rw [he, Polynomial.coeff_C_mul, hv] at ca
  apply mul_left_cancel₀ (pow_ne_zero j (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0)))
  rw [← ca]
  have sign : (-1:K)^n * (-1:K)^(n-j) = (-1:K)^j := by
    rw [← pow_add, show n+(n-j) = j+2*(n-j) by omega, pow_add, pow_mul]
    simp
  rw [← mul_assoc, mul_right_comm _ A.det, sign, mul_assoc]

