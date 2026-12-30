import Mathlib

theorem Conjectures.LanglandsBridges.DanusCentralAdjugateCharacter : (by
  classical
  exact
    let C : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
      !![2,-1,-1,0,-1,0; -1,2,0,0,0,0; -1,0,2,-1,0,0;
         0,0,-1,2,0,0; -1,0,0,0,2,-1; 0,0,0,0,-1,2]
    let u : Fin 6 → ZMod 3 := ![0,0,1,-1,-1,1]
    (∀ i j, C.adjugate i j = u i * u j) ∧
      (∀ v : Fin 6 → ZMod 3, (C.mulVec v = 0 ↔ ∃ a : ZMod 3, v = a • u))) := by
  intro C u
  have ht : (2 : ZMod 3) = -1 := by decide
  have hu : C.mulVec u = 0 := by
    funext i
    fin_cases i <;> simp [C, u, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ht]
  have solve (v : Fin 6 → ZMod 3) (hv : C.mulVec v = 0) : v = v 2 • u := by
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have h3 := congrFun hv 3
    have h5 := congrFun hv 5
    simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ht] at h0 h1 h2 h3 h5
    have e0 : v 0 = 0 := by linear_combination h3 - h2
    have e1 : v 1 = 0 := by linear_combination -h1 - e0
    have e3 : v 3 = -v 2 := by linear_combination -h3
    have e4 : v 4 = -v 2 := by linear_combination -h0 - e0 - e1
    have e5 : v 5 = v 2 := by linear_combination -h5 - e4
    funext i
    fin_cases i <;> simp [u, e0, e1, e3, e4, e5]
  refine ⟨?_, fun v => ⟨fun h => ⟨v 2, solve v h⟩, ?_⟩⟩
  · have hd : C.det = 0 := by
      have h : C.adjugate.mulVec (C.mulVec u) = C.det • u := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hu, Matrix.mulVec_zero] at h
      simpa [u] using (congrFun h 2).symm
    have cols (j : Fin 6) (i : Fin 6) : C.adjugate i j = C.adjugate 2 j * u i := by
      have hz : C.mulVec (fun k => C.adjugate k j) = 0 := by
        funext k
        change (C * C.adjugate) k j = 0
        rw [Matrix.mul_adjugate, hd, zero_smul]
        rfl
      exact congrFun (solve _ hz) i
    have sym : C.transpose = C := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have sa : C.adjugate.transpose = C.adjugate := by
      rw [Matrix.adjugate_transpose, sym]
    have diag : C.adjugate 2 2 = 1 := by
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      let B : Matrix (Fin 5) (Fin 5) (ZMod 3) :=
        !![2,-1,0,-1,0; -1,2,0,0,0; 0,0,2,0,0; -1,0,0,2,-1; 0,0,0,-1,2]
      have hb : C.submatrix (Fin.succAbove (2 : Fin 6)) (Fin.succAbove (2 : Fin 6)) = B := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [hb]
      have db : B.det = 1 := by
        simp [B, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
          Fin.succAbove, ht] <;> decide
      rw [db]
      decide
    intro i j
    have swap : C.adjugate 2 j = C.adjugate j 2 := by
      rw [← Matrix.transpose_apply C.adjugate j 2, sa]
    rw [cols j i, swap, cols 2 j, diag, one_mul, mul_comm]
  · rintro ⟨a, rfl⟩
    rw [Matrix.mulVec_smul, hu, smul_zero]
