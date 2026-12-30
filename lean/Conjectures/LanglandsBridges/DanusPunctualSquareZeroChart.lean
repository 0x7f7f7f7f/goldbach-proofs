import Mathlib

theorem Conjectures.LanglandsBridges.DanusPunctualSquareZeroChart : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k],
      let A := fun u v : k => !![u*v,u^2;v^2,u*v]
      (∀ M : Matrix (Fin 2) (Fin 2) k, M*M = 0 ↔ ∃ u v, M = A u v) ∧
        Function.Injective (fun p : k × k => A p.1 p.2)) := by
  classical
  intro k _ _ _
  dsimp only
  have hsq_inj : Function.Injective (fun x : k => x ^ 2) := by
    intro x y hxy
    change x ^ 2 = y ^ 2 at hxy
    have hsum_sq : (x + y) ^ 2 = 0 := by
      rw [pow_two, CharTwo.add_mul_self, ← pow_two, ← pow_two, hxy]
      exact CharTwo.add_self_eq_zero _
    have hsum : x + y = 0 := by
      exact mul_self_eq_zero.mp (by simpa [pow_two] using hsum_sq)
    exact CharTwo.add_eq_zero.mp hsum
  constructor
  · intro M
    constructor
    · intro hM
      let a := M 0 0
      let b := M 0 1
      let c := M 1 0
      let d := M 1 1
      have h00 : a * a + b * c = 0 := by
        have h := congr_fun (congr_fun hM 0) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] using h
      have h11 : c * b + d * d = 0 := by
        have h := congr_fun (congr_fun hM 1) 1
        simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] using h
      have hsq : a ^ 2 = d ^ 2 := by
        calc
          a ^ 2 = b * c := by
            simpa [pow_two] using (CharTwo.add_eq_zero.mp h00)
          _ = c * b := by rw [mul_comm]
          _ = d ^ 2 := by
            simpa [pow_two] using (CharTwo.add_eq_zero.mp h11)
      have had : a = d := hsq_inj hsq
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq b (by norm_num : 0 < 2)
      obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
      have hav : a = u * v := by
        apply hsq_inj
        calc
          a ^ 2 = b * c := by
            simpa [pow_two] using (CharTwo.add_eq_zero.mp h00)
          _ = u ^ 2 * v ^ 2 := by rw [hu, hv]
          _ = (u * v) ^ 2 := by rw [mul_pow]
      refine ⟨u, v, ?_⟩
      have hM00 : M 0 0 = u * v := by simpa [a] using hav
      have hM01 : M 0 1 = u ^ 2 := by simpa [b] using hu.symm
      have hM10 : M 1 0 = v ^ 2 := by simpa [c] using hv.symm
      have hM11 : M 1 1 = u * v := by
        have hdv : d = u * v := had.symm.trans hav
        simpa [d] using hdv
      rw [Matrix.eta_fin_two M]
      simp [hM00, hM01, hM10, hM11]
    · rintro ⟨u, v, rfl⟩
      have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;>
        simp [h2]
  · intro p q hpq
    have h1 : p.1 = q.1 := by
      apply hsq_inj
      have h := congr_fun (congr_fun hpq 0) 1
      simpa using h
    have h2 : p.2 = q.2 := by
      apply hsq_inj
      have h := congr_fun (congr_fun hpq 1) 0
      simpa using h
    exact Prod.ext h1 h2
