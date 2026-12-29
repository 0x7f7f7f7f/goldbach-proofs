import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitFrameDefs

/-! Paired shears preserve the hyperbolic form. Their displacements
have rank two for nonzero parameters, so they lie in the required
special orthogonal group also in characteristic two. -/

namespace LiuSplit
noncomputable section

variable {k H : Type} [NontriviallyNormedField k] [Group H] {n : ℕ}
  {i j : Idx n} {g : H →* Mat k n}

namespace Elim

lemma opp_inj : Function.Injective (opp (n := n)) := by
  intro i j h
  simpa using congrArg opp h

lemma opp_swap (h : i ≠ opp j) : j ≠ opp i := by
  intro he
  exact h (by rw [he, opp_opp])

lemma Q_insert (x : Idx n → k) (i : Idx n) (t : k) :
    Q (x + Pi.single i t) = Q x + t * x (opp i) := by
  cases i <;>
    simp [Q, e, f, opp, Pi.single_apply, add_mul, mul_add, mul_ite, ite_mul,
      Finset.sum_add_distrib]
  ring

lemma shear_fact (i j : Idx n) (t : k) :
    shear i j t = Matrix.transvection i j t * Matrix.transvection (opp j) (opp i) (-t) := by
  rw [Matrix.transvection, Matrix.transvection, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ (opp_ne j).symm, ← Matrix.single_neg]
  unfold shear
  abel

lemma shear_det (hij : i ≠ j) (t : k) : (shear i j t).det = 1 := by
  rw [shear_fact, Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hij,
    Matrix.det_transvection_of_ne _ _ (opp_inj.ne hij.symm), one_mul]

lemma shear_Q (hij : i ≠ j) (t : k) (x : Idx n → k) :
    Q ((shear i j t).mulVec x) = Q x := by
  rw [shear, sub_eq_add_neg, Matrix.single_neg, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.single_mulVec, Matrix.single_mulVec]
  change Q (x + Pi.single i (t * x j) + Pi.single (opp j) (-t * x (opp i))) = Q x
  rw [Q_insert, Q_insert, opp_opp, Pi.add_apply, Pi.single_eq_of_ne hij.symm]
  ring

private lemma rank_two_cols (A : Mat k n) (p q : Idx n) (hpq : p ≠ q)
    (hz : ∀ r c, c ≠ p → c ≠ q → A r c = 0) : A.rank ≤ 2 := by
  let C := A.submatrix id ![p, q]
  let P : Matrix (Fin 2) (Idx n) k := Matrix.of fun i c => if ![p, q] i = c then 1 else 0
  have he : C * P = A := by
    ext i j
    by_cases hj : j = p
    · subst j
      simp [C, P, Matrix.mul_apply, Fin.sum_univ_two, hpq.symm]
    by_cases hj' : j = q
    · subst j
      simp [C, P, Matrix.mul_apply, Fin.sum_univ_two, hpq]
    simp [C, P, Matrix.mul_apply, Fin.sum_univ_two, Ne.symm hj, Ne.symm hj', hz i j hj hj']
  rw [← he]
  exact (Matrix.rank_mul_le_left C P).trans ((Matrix.rank_le_card_width C).trans (by simp))

lemma shear_rank (h : i ≠ opp j) (t : k) (ht : t ≠ 0) : (shear i j t - 1).rank = 2 := by
  have he : shear i j t - 1 =
      Matrix.single i j t - Matrix.single (opp j) (opp i) t := by unfold shear; abel
  rw [he]
  let A := Matrix.single i j t - Matrix.single (opp j) (opp i) t
  have h' := opp_swap h
  apply le_antisymm
  · apply rank_two_cols _ j (opp i) h'
    intro r c h₁ h₂
    simp [h₁.symm, h₂.symm]
  · let B := A.submatrix ![i, opp j] ![j, opp i]
    have hB : IsUnit B := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
      simp [B, A, Matrix.single_apply, h, h.symm, h', h'.symm, ht]
    have hh := Matrix.rank_submatrix_le A ![i, opp j] ![j, opp i]
    rw [Matrix.rank_of_isUnit _ hB, Fintype.card_fin] at hh
    exact hh

end Elim

theorem hasShear (hg : model g) : HasShear g := by
  intro i j hij h t
  apply (hg _).mpr
  refine ⟨Elim.shear_det hij t, Elim.shear_Q hij t, fun _ => ?_⟩
  by_cases ht : t = 0
  · simp [ht, shear]
  · rw [Elim.shear_rank h _ ht]
    exact ⟨1, rfl⟩

end
end LiuSplit
