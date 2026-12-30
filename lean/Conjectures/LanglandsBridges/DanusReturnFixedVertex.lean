import Mathlib

set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.DanusReturnFixedVertex : (by
  classical
  exact
    ∀ (k I J : Type) [Field k] [Fintype I] [Fintype J] [DecidableEq I]
      (σ : Equiv.Perm I) (A : Matrix (I × J) (I × J) k),
      (∀ i j i' j', i' ≠ σ i → A (i',j') (i,j) = 0) →
      Matrix.trace A = (∑ i, if σ i = i then Matrix.trace (A.submatrix (Prod.mk i) (Prod.mk i)) else 0) ∧
      (Matrix.trace A ≠ 0 → ∃ i, σ i = i ∧ Matrix.trace (A.submatrix (Prod.mk i) (Prod.mk i)) ≠ 0)) := by
  intro k I J _ _ _ _ σ A hA
  have htr : Matrix.trace A = ∑ i, if σ i = i then Matrix.trace (A.submatrix (Prod.mk i) (Prod.mk i)) else 0 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : σ i = i
    · rw [if_pos h]
      simp [Matrix.trace, Matrix.submatrix]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro j _
      exact hA i j i j (Ne.symm h)
  refine ⟨htr, ?_⟩
  intro ht
  by_contra hcon
  push_neg at hcon
  apply ht
  rw [htr]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : σ i = i
  · rw [if_pos h]
    exact hcon i h
  · rw [if_neg h]
