import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace OpCell

variable {F : Type} [NontriviallyNormedField F] {a : ℕ}

private def countPerm (a : ℕ) : ℝ := Fintype.card (Equiv.Perm (Fin a))

private lemma leibniz (m : Fin a → Fin a → F) :
    ‖Matrix.detRowAlternating m‖ ≤ countPerm a * ∏ i, ‖m i‖ := by
  change ‖(Matrix.of m).det‖ ≤ _
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin a), ∏ i, ‖m i‖ := by
      apply sum_le_sum
      intro σ _
      have hs : ‖((Equiv.Perm.sign σ : ℤ) : F)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [norm_mul, hs, one_mul, norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (m i) (σ i)
    _ = _ := by simp [countPerm]

private def cols (A : (Fin a → F) →L[F] (Fin a → F)) (i : Fin a) : Fin a → F :=
  A (Pi.single i 1)

private lemma cols_norm (A : (Fin a → F) →L[F] (Fin a → F)) : ‖cols A‖ ≤ ‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  simpa [cols, Pi.norm_single] using A.le_opNorm (Pi.single i 1)

private lemma cols_eq (A : (Fin a → F) →L[F] (Fin a → F)) :
    Matrix.of (cols A) = (LinearMap.toMatrix' A.toLinearMap).transpose := by
  ext i j
  exact (LinearMap.toMatrix'_apply A.toLinearMap j i).symm

private lemma cols_det (A : (Fin a → F) →L[F] (Fin a → F)) :
    Matrix.detRowAlternating (cols A) = LinearMap.det A.toLinearMap := by
  change (Matrix.of (cols A)).det = _
  rw [cols_eq, Matrix.det_transpose, LinearMap.det_toMatrix']

private lemma replace_bound (A : (Fin a → F) →L[F] (Fin a → F))
    (D : ℝ) (hA : ‖A‖ ≤ D) (x : Fin a → F) (i : Fin a) :
    ‖(LinearMap.toMatrix' A.toLinearMap).cramer x i‖ ≤
      countPerm a * D ^ (a - 1) * ‖x‖ := by
  let M := Matrix.of (cols A)
  have eq : M.transpose = LinearMap.toMatrix' A.toLinearMap := by
    rw [show M = _ from cols_eq A, Matrix.transpose_transpose]
  rw [← eq, Matrix.cramer_transpose_apply]
  let R := M.updateRow i x
  refine (leibniz (fun j => R j)).trans ?_
  rw [← prod_erase_mul _ _ (mem_univ i), ← mul_assoc]
  have hx : R i = x := Matrix.updateRow_self
  rw [hx]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (by unfold countPerm; positivity)
  calc
    _ ≤ ∏ _j ∈ univ.erase i, D := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j hj
      rw [show R j = M j from Matrix.updateRow_ne (mem_erase.mp hj).1]
      exact (norm_le_pi_norm (cols A) j).trans ((cols_norm A).trans hA)
    _ = D ^ (a - 1) := by simp [card_erase_of_mem]

private lemma bound_inv (B : (Fin a → F) ≃L[F] (Fin a → F))
    (D : ℝ) (hB : ‖B.toContinuousLinearMap‖ ≤ D) :
    ‖B.symm.toContinuousLinearMap‖ * ‖LinearMap.det B.toLinearMap‖ ≤
      countPerm a * D ^ (a - 1) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans hB
  have hc : 0 ≤ countPerm a := by unfold countPerm; positivity
  rw [mul_comm, ← norm_smul]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have eq : (LinearMap.toMatrix' B.toLinearMap).cramer x =
      LinearMap.det B.toLinearMap • B.symm x := by
    apply B.injective
    have h := Matrix.mulVec_cramer (LinearMap.toMatrix' B.toLinearMap) x
    rw [LinearMap.toMatrix'_mulVec, LinearMap.det_toMatrix'] at h
    rw [map_smul, B.apply_symm_apply]
    exact h
  change ‖LinearMap.det B.toLinearMap • B.symm x‖ ≤ _
  rw [← eq]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 (replace_bound B.toContinuousLinearMap D hB x)

private lemma bound_diff (A B : (Fin a → F) →L[F] (Fin a → F))
    (D : ℝ) (hB : ‖B‖ ≤ D) (h : ‖A - B‖ ≤ 1) :
    ‖LinearMap.det A.toLinearMap - LinearMap.det B.toLinearMap‖ ≤
      countPerm a * a * (D + 1) ^ (a - 1) * ‖A - B‖ := by
  have hc : 0 ≤ countPerm a := by unfold countPerm; positivity
  have hh := Matrix.detRowAlternating.norm_image_sub_le_of_bound hc leibniz (cols A) (cols B)
  rw [cols_det, cols_det, Fintype.card_fin] at hh
  have hm : max ‖cols A‖ ‖cols B‖ ≤ D + 1 := by
    have hA := norm_le_norm_add_norm_sub B A
    rw [norm_sub_rev] at hA
    exact max_le ((cols_norm A).trans (hA.trans (add_le_add hB h)))
      ((cols_norm B).trans (by linarith))
  refine hh.trans (mul_le_mul ?_ ?_ (norm_nonneg _) ?_)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by positivity)
  · exact cols_norm (A - B)
  · have hD := (norm_nonneg B).trans hB
    positivity

theorem uniform (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] (a : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : (Fin a → F) ≃L[F] (Fin a → F)),
      ‖B.toContinuousLinearMap‖ ≤ D →
      ‖B.symm.toContinuousLinearMap‖ * ‖LinearMap.det B.toLinearMap‖ ≤ C ∧
      ∀ (A : (Fin a → F) →L[F] (Fin a → F)), ‖A - B.toContinuousLinearMap‖ ≤ 1 →
        ‖LinearMap.det A.toLinearMap - LinearMap.det B.toLinearMap‖ ≤
          C * ‖A - B.toContinuousLinearMap‖ := by
  let I := countPerm a * D ^ (a - 1)
  let J := countPerm a * a * (D + 1) ^ (a - 1)
  refine ⟨max D (max I J), hD.trans (le_max_left _ _), ?_⟩
  intro B hB
  constructor
  · exact (bound_inv B D hB).trans ((le_max_left I J).trans (le_max_right _ _))
  · intro A h
    exact (bound_diff A B.toContinuousLinearMap D hB h).trans
      (mul_le_mul_of_nonneg_right ((le_max_right I J).trans (le_max_right _ _)) (norm_nonneg _))

end OpCell
