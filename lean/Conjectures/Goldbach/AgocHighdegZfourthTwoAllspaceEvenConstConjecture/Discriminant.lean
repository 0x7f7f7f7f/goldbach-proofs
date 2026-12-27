import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.QuarticNorm

noncomputable section
open NumberField Module
namespace Qrt2.Field

lemma trace_first : Algebra.trace ℚ K 1 = 4 ∧ Algebra.trace ℚ K t = 0 ∧ Algebra.trace ℚ K (t^2) = 0 ∧ Algebra.trace ℚ K (t^3) = 0 := by
  simp only [Algebra.trace_eq_matrix_trace basisQ,map_one,map_pow,mul_matrix]
  norm_num [compMatrix, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four,
    Matrix.mul_apply, Matrix.one_apply, pow_succ]


def powers (i : Fin 4) : O := root^(i:ℕ)

lemma trace_power (i j : Fin 4) :
    (Algebra.trace ℤ O (powers i * powers j) : ℚ) =
      Algebra.trace ℚ K (t^((i:ℕ)+(j:ℕ))) := by
  rw [Algebra.coe_trace_int]
  change Algebra.trace ℚ K (algebraMap O K (root^_ * root^_)) = _
  rw [← pow_add,map_pow]
  rfl

lemma trace_gram : Algebra.traceMatrix ℤ powers =
    !![4,0,0,0;0,0,0,8;0,0,8,0;0,8,0,0] := by
  obtain ⟨h0,h1,h2,h3⟩ := trace_first
  have h4 : t^4 = (2:ℚ) • (1:K) := by simp [fourth,Algebra.smul_def]
  have h5 : t^5 = (2:ℚ) • t := by rw [pow_succ,h4,smul_mul_assoc,one_mul]
  have h6 : t^6 = (2:ℚ) • t^2 := by rw [pow_succ,h5,smul_mul_assoc,sq]
  have ht4 : Algebra.trace ℚ K (t^4) = 8 := by rw [h4,map_smul,h0]; norm_num
  ext i j
  rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply]
  apply Int.cast_injective (α:=ℚ)
  rw [trace_power]
  fin_cases i <;> fin_cases j <;>
    norm_num [h0,h1,h2,h3,ht4,h5,h6,map_smul]

lemma discr_power : Algebra.discr ℤ powers = -2048 := by
  rw [Algebra.discr,trace_gram,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [Fin.succAbove]

def basisZ : Basis (Fin 4) ℤ O :=
  (RingOfIntegers.basis K).reindex
    (Fintype.equivFinOfCardEq (by rw [← finrank_eq_card_basis (RingOfIntegers.basis K),
      RingOfIntegers.rank,rank]))

lemma index_formula : (-2048:ℤ) = (basisZ.toMatrix powers).det ^ 2 * NumberField.discr K := by
  rw [← NumberField.discr_eq_discr K basisZ, ← Algebra.discr_of_matrix_vecMul,
      Basis.toMatrix_map_vecMul,discr_power]

lemma disc_bounds : -2048 ≤ NumberField.discr K ∧ NumberField.discr K < 0 := by
  let d := (basisZ.toMatrix powers).det
  have h : -2048 = d^2 * NumberField.discr K := index_formula
  have hs : (1:ℤ) ≤ d^2 := by
    have : d ≠ 0 := by intro e; rw [e] at h; norm_num at h
    have := sq_pos_of_ne_zero this
    omega
  have hn : NumberField.discr K < 0 := by
    by_contra! hp
    exact (by norm_num : ¬(0:ℤ) ≤ -2048) (h.symm ▸ mul_nonneg (sq_nonneg d) hp)
  exact ⟨by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs) hn.le],hn⟩

lemma complex_places : InfinitePlace.nrComplexPlaces K = 1 := by
  have hc := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hs := NumberField.sign_discr K
  rw [rank] at hc
  rw [Int.sign_eq_neg_one_of_neg disc_bounds.2] at hs
  have hh : InfinitePlace.nrComplexPlaces K ≤ 2 := by omega
  interval_cases h : InfinitePlace.nrComplexPlaces K <;> norm_num at *

lemma real_places : InfinitePlace.nrRealPlaces K = 2 := by
  have hc := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [rank,complex_places] at hc
  omega

end Qrt2.Field
end
