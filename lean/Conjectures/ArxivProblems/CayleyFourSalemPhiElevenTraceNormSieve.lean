import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiElevenTraceNormSieveAuxConj : ∀ A B C D E : ℤ, (Matrix.of ![![A, -E, -D + E, -C + D - 5 * E, -B + C - 5 * D + 6 * E], ![B, A - 3 * E, -3 * D + 2 * E, -3 * C + 2 * D - 14 * E, -3 * B + 2 * C - 14 * D + 13 * E], ![C, B + 3 * E, A + 3 * D - 6 * E, 3 * C - 6 * D + 17 * E, 3 * B - 6 * C + 17 * D - 32 * E], ![D, C + 4 * E, B + 4 * D - E, A + 4 * C - D + 14 * E, 4 * B - C + 14 * D - 7 * E], ![E, D - E, C - D + 5 * E, B - C + 5 * D - 6 * E, A - B + 5 * C - 6 * D + 20 * E]]) * (Matrix.of ![![1, -2, 4, -8, 16], ![0, 1, -4, 12, -32], ![0, 0, 1, -6, 24], ![0, 0, 0, 1, -8], ![0, 0, 0, 0, 1]]) = (Matrix.of ![![1, -2, 4, -8, 16], ![0, 1, -4, 12, -32], ![0, 0, 1, -6, 24], ![0, 0, 0, 1, -8], ![0, 0, 0, 0, 1]]) * (Matrix.of ![![A + 2 * B + 4 * C + 8 * D + 16 * E, 11 * (-E), 11 * (-D + 3 * E), 11 * (-C + 5 * D - 13 * E), 11 * (-B + 7 * C - 23 * D + 56 * E)], ![B + 4 * C + 12 * D + 32 * E, (A + 2 * B + 4 * C + 8 * D + 16 * E) + 11 * (-5 * E), 11 * (-5 * D + 14 * E), 11 * (-5 * C + 24 * D - 62 * E), 11 * (-5 * B + 34 * C - 110 * D + 267 * E)], ![C + 6 * D + 24 * E, (B + 4 * C + 12 * D + 32 * E) + 11 * (-7 * E), (A + 2 * B + 4 * C + 8 * D + 16 * E) + 11 * (-7 * D + 16 * E), 11 * (-7 * C + 30 * D - 77 * E), 11 * (-7 * B + 44 * C - 137 * D + 330 * E)], ![D + 8 * E, (C + 6 * D + 24 * E) + 11 * (-4 * E), (B + 4 * C + 12 * D + 32 * E) + 11 * (-4 * D + 5 * E), (A + 2 * B + 4 * C + 8 * D + 16 * E) + 11 * (-4 * C + 13 * D - 36 * E), 11 * (-4 * B + 21 * C - 62 * D + 147 * E)], ![E, (D + 8 * E) + 11 * (-E), (C + 6 * D + 24 * E) + 11 * (-D - E), (B + 4 * C + 12 * D + 32 * E) + 11 * (-C + D - 8 * E), (A + 2 * B + 4 * C + 8 * D + 16 * E) + 11 * (-B + 3 * C - 10 * D + 20 * E)]]) := by
  intro A B C D E
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiElevenTraceNormSieveAuxPdet : (((Matrix.of ![![1, -2, 4, -8, 16], ![0, 1, -4, 12, -32], ![0, 0, 1, -6, 24], ![0, 0, 0, 1, -8], ![0, 0, 0, 0, 1]])).map (Int.castRingHom (ZMod 11))).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := ((Matrix.of ![![1, -2, 4, -8, 16], ![0, 1, -4, 12, -32], ![0, 0, 1, -6, 24], ![0, 0, 0, 1, -8], ![0, 0, 0, 0, 1]])).map (Int.castRingHom (ZMod 11))) (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Matrix.map_apply])]
  simp [Fin.prod_univ_five, Matrix.map_apply]

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiElevenTraceNormSieveAuxTdet : ∀ A B C D E : ℤ, (((Matrix.of ![![A + 2 * B + 4 * C + 8 * D + 16 * E, 11 * (-E), 11 * (-D + 3 * E), 11 * (-C + 5 * D - 13 * E), 11 * (-B + 7 * C - 23 * D + 56 * E)], ![B + 4 * C + 12 * D + 32 * E, (A + 2 * B + 4 * C + 8 * D + 16 * E) + 11 * (-5 * E), 11 * (-5 * D + 14 * E), 11 * (-5 * C + 24 * D - 62 * E), 11 * (-5 * B + 34 * C - 110 * D + 267 * E)], ![C + 6 * D + 24 * E, (B + 4 * C + 12 * D + 32 * E) + 11 * (-7 * E), (A + 2 * B + 4 * C + 8 * D + 16 * E) + 11 * (-7 * D + 16 * E), 11 * (-7 * C + 30 * D - 77 * E), 11 * (-7 * B + 44 * C - 137 * D + 330 * E)], ![D + 8 * E, (C + 6 * D + 24 * E) + 11 * (-4 * E), (B + 4 * C + 12 * D + 32 * E) + 11 * (-4 * D + 5 * E), (A + 2 * B + 4 * C + 8 * D + 16 * E) + 11 * (-4 * C + 13 * D - 36 * E), 11 * (-4 * B + 21 * C - 62 * D + 147 * E)], ![E, (D + 8 * E) + 11 * (-E), (C + 6 * D + 24 * E) + 11 * (-D - E), (B + 4 * C + 12 * D + 32 * E) + 11 * (-C + D - 8 * E), (A + 2 * B + 4 * C + 8 * D + 16 * E) + 11 * (-B + 3 * C - 10 * D + 20 * E)]])).map (Int.castRingHom (ZMod 11))).det = ((A + 2 * B + 4 * C + 8 * D + 16 * E : ℤ) : ZMod 11) ^ 5 := by
  intro A B C D E
  rw [Matrix.det_of_isLowerTriangular _ (by intro i j hij; fin_cases i <;> fin_cases j <;> first | (exact absurd hij (by decide)) | (simp [Matrix.map_apply]; push_cast; rw [show (11 : ZMod 11) = 0 by decide]; simp))]
  simp [Fin.prod_univ_five, Matrix.map_apply]
  push_cast
  rw [show (11 : ZMod 11) = 0 by decide]
  simp only [zero_mul]
  ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiElevenTraceNormSieveAuxDet : ∀ A B C D E : ℤ, ((Matrix.det (Matrix.of ![![A, -E, -D + E, -C + D - 5 * E, -B + C - 5 * D + 6 * E], ![B, A - 3 * E, -3 * D + 2 * E, -3 * C + 2 * D - 14 * E, -3 * B + 2 * C - 14 * D + 13 * E], ![C, B + 3 * E, A + 3 * D - 6 * E, 3 * C - 6 * D + 17 * E, 3 * B - 6 * C + 17 * D - 32 * E], ![D, C + 4 * E, B + 4 * D - E, A + 4 * C - D + 14 * E, 4 * B - C + 14 * D - 7 * E], ![E, D - E, C - D + 5 * E, B - C + 5 * D - 6 * E, A - B + 5 * C - 6 * D + 20 * E]]) : ℤ) : ZMod 11) = ((A + 2 * B + 4 * C + 8 * D + 16 * E : ℤ) : ZMod 11) ^ 5 := by
  intro A B C D E
  have hMP : ((Matrix.of ![![A, -E, -D + E, -C + D - 5 * E, -B + C - 5 * D + 6 * E], ![B, A - 3 * E, -3 * D + 2 * E, -3 * C + 2 * D - 14 * E, -3 * B + 2 * C - 14 * D + 13 * E], ![C, B + 3 * E, A + 3 * D - 6 * E, 3 * C - 6 * D + 17 * E, 3 * B - 6 * C + 17 * D - 32 * E], ![D, C + 4 * E, B + 4 * D - E, A + 4 * C - D + 14 * E, 4 * B - C + 14 * D - 7 * E], ![E, D - E, C - D + 5 * E, B - C + 5 * D - 6 * E, A - B + 5 * C - 6 * D + 20 * E]])).map (Int.castRingHom (ZMod 11)) * ((Matrix.of ![![1, -2, 4, -8, 16], ![0, 1, -4, 12, -32], ![0, 0, 1, -6, 24], ![0, 0, 0, 1, -8], ![0, 0, 0, 0, 1]])).map (Int.castRingHom (ZMod 11)) = ((Matrix.of ![![1, -2, 4, -8, 16], ![0, 1, -4, 12, -32], ![0, 0, 1, -6, 24], ![0, 0, 0, 1, -8], ![0, 0, 0, 0, 1]])).map (Int.castRingHom (ZMod 11)) * ((Matrix.of ![![A + 2 * B + 4 * C + 8 * D + 16 * E, 11 * (-E), 11 * (-D + 3 * E), 11 * (-C + 5 * D - 13 * E), 11 * (-B + 7 * C - 23 * D + 56 * E)], ![B + 4 * C + 12 * D + 32 * E, (A + 2 * B + 4 * C + 8 * D + 16 * E) + 11 * (-5 * E), 11 * (-5 * D + 14 * E), 11 * (-5 * C + 24 * D - 62 * E), 11 * (-5 * B + 34 * C - 110 * D + 267 * E)], ![C + 6 * D + 24 * E, (B + 4 * C + 12 * D + 32 * E) + 11 * (-7 * E), (A + 2 * B + 4 * C + 8 * D + 16 * E) + 11 * (-7 * D + 16 * E), 11 * (-7 * C + 30 * D - 77 * E), 11 * (-7 * B + 44 * C - 137 * D + 330 * E)], ![D + 8 * E, (C + 6 * D + 24 * E) + 11 * (-4 * E), (B + 4 * C + 12 * D + 32 * E) + 11 * (-4 * D + 5 * E), (A + 2 * B + 4 * C + 8 * D + 16 * E) + 11 * (-4 * C + 13 * D - 36 * E), 11 * (-4 * B + 21 * C - 62 * D + 147 * E)], ![E, (D + 8 * E) + 11 * (-E), (C + 6 * D + 24 * E) + 11 * (-D - E), (B + 4 * C + 12 * D + 32 * E) + 11 * (-C + D - 8 * E), (A + 2 * B + 4 * C + 8 * D + 16 * E) + 11 * (-B + 3 * C - 10 * D + 20 * E)]])).map (Int.castRingHom (ZMod 11)) := by
    have h := congrArg (fun X : Matrix (Fin 5) (Fin 5) ℤ => X.map (Int.castRingHom (ZMod 11))) (Conjectures.ArxivProblems.CayleyFourSalemPhiElevenTraceNormSieveAuxConj A B C D E)
    rw [Matrix.map_mul, Matrix.map_mul] at h
    exact h
  have hcast : ((Matrix.det (Matrix.of ![![A, -E, -D + E, -C + D - 5 * E, -B + C - 5 * D + 6 * E], ![B, A - 3 * E, -3 * D + 2 * E, -3 * C + 2 * D - 14 * E, -3 * B + 2 * C - 14 * D + 13 * E], ![C, B + 3 * E, A + 3 * D - 6 * E, 3 * C - 6 * D + 17 * E, 3 * B - 6 * C + 17 * D - 32 * E], ![D, C + 4 * E, B + 4 * D - E, A + 4 * C - D + 14 * E, 4 * B - C + 14 * D - 7 * E], ![E, D - E, C - D + 5 * E, B - C + 5 * D - 6 * E, A - B + 5 * C - 6 * D + 20 * E]]) : ℤ) : ZMod 11) = (((Matrix.of ![![A, -E, -D + E, -C + D - 5 * E, -B + C - 5 * D + 6 * E], ![B, A - 3 * E, -3 * D + 2 * E, -3 * C + 2 * D - 14 * E, -3 * B + 2 * C - 14 * D + 13 * E], ![C, B + 3 * E, A + 3 * D - 6 * E, 3 * C - 6 * D + 17 * E, 3 * B - 6 * C + 17 * D - 32 * E], ![D, C + 4 * E, B + 4 * D - E, A + 4 * C - D + 14 * E, 4 * B - C + 14 * D - 7 * E], ![E, D - E, C - D + 5 * E, B - C + 5 * D - 6 * E, A - B + 5 * C - 6 * D + 20 * E]])).map (Int.castRingHom (ZMod 11))).det :=
    Int.cast_det _
  have hdet := congrArg Matrix.det hMP
  rw [Matrix.det_mul, Matrix.det_mul, Conjectures.ArxivProblems.CayleyFourSalemPhiElevenTraceNormSieveAuxPdet, Conjectures.ArxivProblems.CayleyFourSalemPhiElevenTraceNormSieveAuxTdet A B C D E] at hdet
  rw [hcast]
  simpa using hdet

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiElevenTraceNormSieve : ∀ A B C D E S N : ℤ, (S = 1 ∨ S = (-1)) → N = Matrix.det (Matrix.of ![![A, -E, -D + E, -C + D - 5 * E, -B + C - 5 * D + 6 * E], ![B, A - 3 * E, -3 * D + 2 * E, -3 * C + 2 * D - 14 * E, -3 * B + 2 * C - 14 * D + 13 * E], ![C, B + 3 * E, A + 3 * D - 6 * E, 3 * C - 6 * D + 17 * E, 3 * B - 6 * C + 17 * D - 32 * E], ![D, C + 4 * E, B + 4 * D - E, A + 4 * C - D + 14 * E, 4 * B - C + 14 * D - 7 * E], ![E, D - E, C - D + 5 * E, B - C + 5 * D - 6 * E, A - B + 5 * C - 6 * D + 20 * E]]) → (N = 1 ∨ N = (-1) ∨ N = 2 ∨ N = (-2) ∨ N = 5 ∨ N = (-5)) → (∃ K : ℤ, A + 2 * B + 4 * C + 8 * D + 16 * E = S + 11 * K) → N = S := by
  intro A B C D E S N hS hN hvals hcong
  obtain ⟨K, hK⟩ := hcong
  have hmod : ((N : ℤ) : ZMod 11) = (S : ZMod 11) := by
    rw [hN, Conjectures.ArxivProblems.CayleyFourSalemPhiElevenTraceNormSieveAuxDet A B C D E]
    have hu : ((A + 2 * B + 4 * C + 8 * D + 16 * E : ℤ) : ZMod 11) = (S : ZMod 11) := by
      rw [hK]
      push_cast
      rw [show (11 : ZMod 11) = 0 by decide]
      simp
    rw [hu]
    rcases hS with rfl | rfl <;> decide
  have hdvd : (11 : ℤ) ∣ N - S := by
    have hmeq := (ZMod.intCast_eq_intCast_iff N S 11).mp hmod
    have hd := (Int.modEq_iff_dvd).mp hmeq
    exact dvd_neg.mp (by simpa using hd)
  obtain ⟨M, hM⟩ := hdvd
  rcases hS with rfl | rfl <;> rcases hvals with h | h | h | h | h | h <;> omega
