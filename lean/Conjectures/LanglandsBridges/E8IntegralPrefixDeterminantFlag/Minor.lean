import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Root
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Series

noncomputable section
open scoped Classical
namespace Flag8
open Matrix

section
variable {K U V : Type} [Field K] [Fintype U] [DecidableEq U]

theorem det_strict (M : Matrix U U K) (f : U → ℤ)
    (diag : ∀ i, M i i = 1)
    (off : ∀ i j, i ≠ j → M i j ≠ 0 → f j < f i) : M.det = 1 := by
  rw [det_apply']
  refine (Finset.sum_eq_single 1 ?_ ?_).trans ?_
  · intro σ _ hn
    obtain ⟨i,hi⟩ := not_forall.mp (mt Equiv.ext hn)
    change σ i ≠ i at hi
    suffices hz : ∃ j, M (σ j) j = 0 by
      obtain ⟨j,hj⟩ := hz
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact hj
    by_contra! h
    have hlt : (∑ j, f j) < ∑ j, f (σ j) := by
      refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ i,off _ _ hi (h i)⟩
      intro j _
      by_cases he : σ j = j
      · rw [he]
      exact (off _ _ he (h j)).le
    rw [Equiv.sum_comp σ] at hlt
    exact (lt_irrefl _ hlt)
  · simp
  · simp [diag]

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem minor_nonzero (M : Matrix U V K) (N : Matrix V U K) (h : M*N = 1) :
    ∃ I : U → V, (M.submatrix id I).det ≠ 0 := by
  by_contra! hz
  have he : (M*N).det = 0 := by
    simp only [det_apply',Matrix.mul_apply,Finset.prod_univ_sum,Finset.mul_sum,
      Fintype.piFinset_univ]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro f _
    simp only [Finset.prod_mul_distrib,← mul_assoc,← Finset.sum_mul]
    have h' := hz f
    simp only [det_apply',submatrix_apply,id_eq] at h'
    rw [h',zero_mul]
  rw [h,det_one] at he
  exact one_ne_zero he

def pick (w : U → V) : Matrix V U K := (1 : Matrix V V K).submatrix id w

omit [Fintype U] [DecidableEq U] in
theorem mul_pick (M : Matrix V V K) (w : U → V) :
    M * pick w = M.submatrix id w := by
  exact (Matrix.submatrix_mul M 1 id id w Function.bijective_id).symm.trans
    (by rw [mul_one])

omit [Fintype U] [DecidableEq U] [Fintype V] in
theorem pick_col (w : U → V) (i : U) : (pick w : Matrix V U K).col i = Pi.single (w i) 1 := by
  funext j
  simp [pick,Matrix.one_apply,Pi.single_apply]

omit [DecidableEq U] [Fintype V] in
theorem pick_mul (w : U → V) (M : Matrix U U K) (j : V) (i : U) :
    (pick (K:=K) w * M) j i = ∑ k, if j = w k then M k i else 0 := by
  simp only [pick,Matrix.mul_apply,submatrix_apply,id_eq,Matrix.one_apply,ite_mul,one_mul,zero_mul]

theorem prod_minor (p q : Matrix V V K) (hp : p*q = 1) {w : U → V}
    (hw : Function.Injective w) : ∃ I : U → V, (q.submatrix I w).det ≠ 0 := by
  have h : p.submatrix w id * q.submatrix id w = 1 := by
    rw [← Matrix.submatrix_mul p q w id w Function.bijective_id,hp]
    ext i j
    simp [Matrix.one_apply,hw.eq_iff]
  obtain ⟨I,hI⟩ := minor_nonzero _ _ (show (q.submatrix id w)ᵀ * (p.submatrix w id)ᵀ = 1 by
    rw [← transpose_mul,h,transpose_one])
  exact ⟨I,by rw [← det_transpose]; exact hI⟩

end
end Flag8
