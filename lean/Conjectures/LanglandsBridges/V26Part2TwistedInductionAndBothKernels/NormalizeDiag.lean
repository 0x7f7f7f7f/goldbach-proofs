import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitDiagDefs

/-! Each coordinate of the torus occurs with its reciprocal. For the
even-rank condition both entries differ from one at precisely the same
indices, in every characteristic. -/

namespace LiuSplit
noncomputable section

variable {n : ℕ} {k H : Type} [NontriviallyNormedField k] [Group H] {g : H →* Mat k n}

theorem diagonal_even (t : Fin n → k) :
    Even ((Matrix.diagonal (Sum.elim t (fun i => (t i)⁻¹)) - 1 : Mat k n).rank) := by
  classical
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.rank_diagonal,
    Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ne_eq, sub_eq_zero, inv_eq_one]
  exact ⟨_, rfl⟩

theorem hasDiag (hg : model g) : HasDiag g := by
  intro t ht
  apply (hg _).mpr
  refine ⟨?_, ?_, fun _ => diagonal_even t⟩
  · rw [Matrix.det_diagonal, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (ht i)
  · intro x
    unfold Q
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec_diagonal, e, f, Sum.elim_inl, Sum.elim_inr]
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (ht i), one_mul]

end
end LiuSplit
