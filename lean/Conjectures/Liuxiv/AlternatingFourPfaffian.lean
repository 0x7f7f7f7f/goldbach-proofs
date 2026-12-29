import Mathlib

namespace FourForm

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- The degree-two divided exterior power, valid also in characteristic two. -/
def square (B : LinearMap.BilinForm R M) (hB : B.IsAlt) :
    AlternatingMap R M R (Fin 4) where
  toFun v := B (v 0) (v 1) * B (v 2) (v 3) - B (v 0) (v 2) * B (v 1) (v 3)
    + B (v 0) (v 3) * B (v 1) (v 2)
  map_update_add' := by
    let std : DecidableEq (Fin 4) := inferInstance
    intro d v i x y
    cases Subsingleton.elim std d
    fin_cases i <;> simp [Function.update, map_add] <;> ring
  map_update_smul' := by
    let std : DecidableEq (Fin 4) := inferInstance
    intro d v i c x
    cases Subsingleton.elim std d
    fin_cases i <;> simp [Function.update, map_smul] <;> ring
  map_eq_zero_of_eq' := by
    intro v i j h ne
    fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
    all_goals
      norm_num at h
      simp only [h, hB.self_eq_zero, ← hB.neg_eq (v 0) (v 1), ← hB.neg_eq (v 0) (v 2),
        ← hB.neg_eq (v 1) (v 2), ← hB.neg_eq (v 1) (v 3),
        ← hB.neg_eq (v 2) (v 3)]
      ring

theorem matrix_alt {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι R)
    (hd : ∀ i, J i i = 0) (hs : ∀ i j, J i j = -J j i) : J.toBilin'.IsAlt := by
  classical
  intro x
  rw [Matrix.toBilin'_apply]
  suffices h : ∀ s : Finset ι, ∑ i ∈ s, ∑ j ∈ s, x i * J i j * x j = 0 from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, hd, mul_zero, zero_mul, zero_add, Finset.sum_add_distrib,
      ih, add_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [hs a i]
    ring

end FourForm

theorem Conjectures.Liuxiv.AlternatingFourPfaffian : (∀ (R : Type) [CommRing R] (J A : Matrix (Fin 4) (Fin 4) R),
  (∀ i, J i i = 0) → (∀ i j, J i j = -J j i) →
  let pf := fun B : Matrix (Fin 4) (Fin 4) R =>
    B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2
  pf (A.transpose * J * A) = A.det * pf J) := by
  intro R _ J A hd hs pf
  let V := FourForm.square J.toBilin' (FourForm.matrix_alt J hd hs)
  let e := Pi.basisFun R (Fin 4)
  have col (i j : Fin 4) :
      (A.transpose * J * A) i j = J.toBilin' (A.col i) (A.col j) := by
    rw [← Matrix.toBilin'_single (A.transpose * J * A) i j, ← Matrix.toBilin'_comp]
    simp [LinearMap.BilinForm.comp_apply, Matrix.toLin'_apply]
  have hv : pf (A.transpose * J * A) = V A.col := by
    simp only [pf, col]
    rfl
  have he : V e = pf J := by
    simp [V, FourForm.square, e, pf, Pi.basisFun_apply]
  have hb : e.toMatrix A.col = A := by
    ext i j
    simp [e, Module.Basis.toMatrix_apply]
  rw [hv, V.eq_smul_basis_det e, smul_apply, he, smul_eq_mul,
    Module.Basis.det_apply, hb, mul_comm]
