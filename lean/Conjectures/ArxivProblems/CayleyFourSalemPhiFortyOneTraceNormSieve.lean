import Mathlib

theorem D80 : ∀ A B C D E F G H I J K L M N O P Q R S T : ℤ, (Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 + Polynomial.C D * Polynomial.X ^ 3 + Polynomial.C E * Polynomial.X ^ 4 + Polynomial.C F * Polynomial.X ^ 5 + Polynomial.C G * Polynomial.X ^ 6 + Polynomial.C H * Polynomial.X ^ 7 + Polynomial.C I * Polynomial.X ^ 8 + Polynomial.C J * Polynomial.X ^ 9 + Polynomial.C K * Polynomial.X ^ 10 + Polynomial.C L * Polynomial.X ^ 11 + Polynomial.C M * Polynomial.X ^ 12 + Polynomial.C N * Polynomial.X ^ 13 + Polynomial.C O * Polynomial.X ^ 14 + Polynomial.C P * Polynomial.X ^ 15 + Polynomial.C Q * Polynomial.X ^ 16 + Polynomial.C R * Polynomial.X ^ 17 + Polynomial.C S * Polynomial.X ^ 18 + Polynomial.C T * Polynomial.X ^ 19).natDegree ≤ 19 := by
  intro A B C D E F G H I J K L M N O P Q R S T
  first
    | exact Polynomial.natDegree_le_of_degree_le (by compute_degree!)
    | compute_degree!
    | (rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
       intro n hn
       simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
       omega)

theorem M80 : Polynomial.map (Int.castRingHom (ZMod 41)) (Polynomial.X ^ 20 + Polynomial.X ^ 19 - 19 * Polynomial.X ^ 18 - 18 * Polynomial.X ^ 17 + 153 * Polynomial.X ^ 16 + 136 * Polynomial.X ^ 15 - 680 * Polynomial.X ^ 14 - 560 * Polynomial.X ^ 13 + 1820 * Polynomial.X ^ 12 + 1365 * Polynomial.X ^ 11 - 3003 * Polynomial.X ^ 10 - 2002 * Polynomial.X ^ 9 + 3003 * Polynomial.X ^ 8 + 1716 * Polynomial.X ^ 7 - 1716 * Polynomial.X ^ 6 - 792 * Polynomial.X ^ 5 + 495 * Polynomial.X ^ 4 + 165 * Polynomial.X ^ 3 - 55 * Polynomial.X ^ 2 - 10 * Polynomial.X + 1 : Polynomial ℤ) = (Polynomial.X - Polynomial.C (2 : ZMod 41) ) ^ 20 := by
  have hm : (Polynomial.X ^ 20 + Polynomial.X ^ 19 - 19 * Polynomial.X ^ 18 - 18 * Polynomial.X ^ 17 + 153 * Polynomial.X ^ 16 + 136 * Polynomial.X ^ 15 - 680 * Polynomial.X ^ 14 - 560 * Polynomial.X ^ 13 + 1820 * Polynomial.X ^ 12 + 1365 * Polynomial.X ^ 11 - 3003 * Polynomial.X ^ 10 - 2002 * Polynomial.X ^ 9 + 3003 * Polynomial.X ^ 8 + 1716 * Polynomial.X ^ 7 - 1716 * Polynomial.X ^ 6 - 792 * Polynomial.X ^ 5 + 495 * Polynomial.X ^ 4 + 165 * Polynomial.X ^ 3 - 55 * Polynomial.X ^ 2 - 10 * Polynomial.X + 1 : Polynomial ℤ) = (Polynomial.X - Polynomial.C (2 : ℤ)) ^ 20 + Polynomial.C 41 * (Polynomial.X ^ 19 - 19 * Polynomial.X ^ 18 + 222 * Polynomial.X ^ 17 - 1887 * Polynomial.X ^ 16 + 12104 * Polynomial.X ^ 15 - 60520 * Polynomial.X ^ 14 + 242000 * Polynomial.X ^ 13 - 786500 * Polynomial.X ^ 12 + 2097485 * Polynomial.X ^ 11 - 4614467 * Polynomial.X ^ 10 + 8389758 * Polynomial.X ^ 9 - 12584637 * Polynomial.X ^ 8 + 15488916 * Polynomial.X ^ 7 - 15488916 * Polynomial.X ^ 6 + 12391080 * Polynomial.X ^ 5 - 7744425 * Polynomial.X ^ 4 + 3644445 * Polynomial.X ^ 3 - 1214815 * Polynomial.X ^ 2 + 255750 * Polynomial.X - 25575 : Polynomial ℤ) := by
    rw [show Polynomial.C (2 : ℤ) = 2 by simp, show Polynomial.C (41 : ℤ) = 41 by simp]
    ring
  rw [hm]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 41) 41 = 0 by decide, show Int.castRingHom (ZMod 41) 2 = 2 by decide]
  have h41p : (41 : Polynomial (ZMod 41)) = 0 := by
    rw [← Polynomial.C_ofNat, show (41 : ZMod 41) = 0 by decide]
    exact Polynomial.C_0
  have h2p : (2 : Polynomial (ZMod 41)) = Polynomial.C 2 := by first | rfl | simp [Polynomial.C_ofNat]
  rw [h41p, h2p]
  simp

theorem G80 : ∀ (p q : Polynomial ℤ) (e : ℤ), Polynomial.map (Int.castRingHom (ZMod 41)) p = (Polynomial.X - Polynomial.C (2 : ZMod 41)) ^ 20 → Polynomial.eval 2 (Polynomial.map (Int.castRingHom (ZMod 41)) q) = ((e : ℤ) : ZMod 41) → (Polynomial.map (Int.castRingHom (ZMod 41)) q).natDegree ≤ 19 → ((Polynomial.resultant p q 20 19 : ℤ) : ZMod 41) = ((e : ℤ) : ZMod 41) ^ 20 := by
  intro p q e hm hq hd
  have h1 := Polynomial.resultant_map_map p q 20 19 (Int.castRingHom (ZMod 41))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 41) (Polynomial.resultant p q 20 19) = ((e : ℤ) : ZMod 41) ^ 20
  rw [← h1, hq]

theorem R80 : ∀ A B C D E F G H I J K L M N O P Q R S T : ℤ, ((Polynomial.resultant (Polynomial.X ^ 20 + Polynomial.X ^ 19 - 19 * Polynomial.X ^ 18 - 18 * Polynomial.X ^ 17 + 153 * Polynomial.X ^ 16 + 136 * Polynomial.X ^ 15 - 680 * Polynomial.X ^ 14 - 560 * Polynomial.X ^ 13 + 1820 * Polynomial.X ^ 12 + 1365 * Polynomial.X ^ 11 - 3003 * Polynomial.X ^ 10 - 2002 * Polynomial.X ^ 9 + 3003 * Polynomial.X ^ 8 + 1716 * Polynomial.X ^ 7 - 1716 * Polynomial.X ^ 6 - 792 * Polynomial.X ^ 5 + 495 * Polynomial.X ^ 4 + 165 * Polynomial.X ^ 3 - 55 * Polynomial.X ^ 2 - 10 * Polynomial.X + 1 : Polynomial ℤ) (Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 + Polynomial.C D * Polynomial.X ^ 3 + Polynomial.C E * Polynomial.X ^ 4 + Polynomial.C F * Polynomial.X ^ 5 + Polynomial.C G * Polynomial.X ^ 6 + Polynomial.C H * Polynomial.X ^ 7 + Polynomial.C I * Polynomial.X ^ 8 + Polynomial.C J * Polynomial.X ^ 9 + Polynomial.C K * Polynomial.X ^ 10 + Polynomial.C L * Polynomial.X ^ 11 + Polynomial.C M * Polynomial.X ^ 12 + Polynomial.C N * Polynomial.X ^ 13 + Polynomial.C O * Polynomial.X ^ 14 + Polynomial.C P * Polynomial.X ^ 15 + Polynomial.C Q * Polynomial.X ^ 16 + Polynomial.C R * Polynomial.X ^ 17 + Polynomial.C S * Polynomial.X ^ 18 + Polynomial.C T * Polynomial.X ^ 19) 20 19 : ℤ) : ZMod 41) = ((A + B * 2 + C * 2 ^ 2 + D * 2 ^ 3 + E * 2 ^ 4 + F * 2 ^ 5 + G * 2 ^ 6 + H * 2 ^ 7 + I * 2 ^ 8 + J * 2 ^ 9 + K * 2 ^ 10 + L * 2 ^ 11 + M * 2 ^ 12 + N * 2 ^ 13 + O * 2 ^ 14 + P * 2 ^ 15 + Q * 2 ^ 16 + R * 2 ^ 17 + S * 2 ^ 18 + T * 2 ^ 19 : ℤ) : ZMod 41 ) ^ 20 := by
  intro A B C D E F G H I J K L M N O P Q R S T
  refine G80 _ _ _ M80 ?_ (le_trans Polynomial.natDegree_map_le (D80 A B C D E F G H I J K L M N O P Q R S T))
  simp [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
  push_cast
  ring
theorem Conjectures.ArxivProblems.CayleyFourSalemPhiFortyOneTraceNormSieve : ∀ A B C D E F G H I J K L M N O P Q R S T U W : ℤ, (U = 1 ∨ U = (-1)) → W = Polynomial.resultant (Polynomial.X ^ 20 + Polynomial.X ^ 19 - 19 * Polynomial.X ^ 18 - 18 * Polynomial.X ^ 17 + 153 * Polynomial.X ^ 16 + 136 * Polynomial.X ^ 15 - 680 * Polynomial.X ^ 14 - 560 * Polynomial.X ^ 13 + 1820 * Polynomial.X ^ 12 + 1365 * Polynomial.X ^ 11 - 3003 * Polynomial.X ^ 10 - 2002 * Polynomial.X ^ 9 + 3003 * Polynomial.X ^ 8 + 1716 * Polynomial.X ^ 7 - 1716 * Polynomial.X ^ 6 - 792 * Polynomial.X ^ 5 + 495 * Polynomial.X ^ 4 + 165 * Polynomial.X ^ 3 - 55 * Polynomial.X ^ 2 - 10 * Polynomial.X + 1) (Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 + Polynomial.C D * Polynomial.X ^ 3 + Polynomial.C E * Polynomial.X ^ 4 + Polynomial.C F * Polynomial.X ^ 5 + Polynomial.C G * Polynomial.X ^ 6 + Polynomial.C H * Polynomial.X ^ 7 + Polynomial.C I * Polynomial.X ^ 8 + Polynomial.C J * Polynomial.X ^ 9 + Polynomial.C K * Polynomial.X ^ 10 + Polynomial.C L * Polynomial.X ^ 11 + Polynomial.C M * Polynomial.X ^ 12 + Polynomial.C N * Polynomial.X ^ 13 + Polynomial.C O * Polynomial.X ^ 14 + Polynomial.C P * Polynomial.X ^ 15 + Polynomial.C Q * Polynomial.X ^ 16 + Polynomial.C R * Polynomial.X ^ 17 + Polynomial.C S * Polynomial.X ^ 18 + Polynomial.C T * Polynomial.X ^ 19) 20 19 → (W = 1 ∨ W = (-1) ∨ W = 2 ∨ W = (-2) ∨ W = 5 ∨ W = (-5)) → (∃ Y : ℤ, A + B * 2 + C * 2 ^ 2 + D * 2 ^ 3 + E * 2 ^ 4 + F * 2 ^ 5 + G * 2 ^ 6 + H * 2 ^ 7 + I * 2 ^ 8 + J * 2 ^ 9 + K * 2 ^ 10 + L * 2 ^ 11 + M * 2 ^ 12 + N * 2 ^ 13 + O * 2 ^ 14 + P * 2 ^ 15 + Q * 2 ^ 16 + R * 2 ^ 17 + S * 2 ^ 18 + T * 2 ^ 19 = U + 41 * Y) → W = 1 := by
  intro A B C D E F G H I J K L M N O P Q R S T U W hU hW hvals hcong
  obtain ⟨Y, hY⟩ := hcong
  have hmod : ((W : ℤ) : ZMod 41) = ((1 : ℤ) : ZMod 41) := by
    rw [hW, R80 A B C D E F G H I J K L M N O P Q R S T, hY]
    push_cast
    rw [show (41 : ZMod 41) = 0 by decide]
    simp
    rcases hU with rfl | rfl <;> decide
  have hdvd : (41 : ℤ) ∣ W - 1 := by
    have hmeq := (ZMod.intCast_eq_intCast_iff W 1 41).mp (by simpa using hmod)
    have hd := (Int.modEq_iff_dvd).mp hmeq
    exact dvd_neg.mp (by simpa using hd)
  obtain ⟨Z, hZ⟩ := hdvd
  rcases hvals with h | h | h | h | h | h <;> omega
