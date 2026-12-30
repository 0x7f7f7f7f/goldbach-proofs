import Mathlib

theorem Conjectures.LanglandsBridges.DanusMaximalConicSmith : (by
  classical
  exact
    ∀ (K : Type) [Field K] (R : Subring K) (t u : K),
      t ∈ R → t ≠ 0 → u ∈ R → u⁻¹ ∈ R → u ≠ 0 →
      ∃ L M : Matrix (Fin 2) (Fin 2) K,
        L.det = 1 ∧ M.det = 1 ∧
        (∀ i j, L i j ∈ R ∧ M i j ∈ R) ∧
        L * !![(1 : K),0; u/t,1] * M = !![t⁻¹,0; 0,t]) := by
  intro K _ R t u ht ht0 hu hv hu0
  refine ⟨!![0,u⁻¹;-u,t], !![1,-(t*u⁻¹);0,1], ?_, ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two, hu0]
  · simp [Matrix.det_fin_two]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ht, hv, hu, R.mul_mem ht hv]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two,ht0,hu0] <;>
      field_simp <;> ring_nf
