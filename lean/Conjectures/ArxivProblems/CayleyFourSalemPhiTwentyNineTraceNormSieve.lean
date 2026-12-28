import Mathlib

theorem D77 : ∀ A B C D E F G H I J K L M N : ℤ, (Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 + Polynomial.C D * Polynomial.X ^ 3 + Polynomial.C E * Polynomial.X ^ 4 + Polynomial.C F * Polynomial.X ^ 5 + Polynomial.C G * Polynomial.X ^ 6 + Polynomial.C H * Polynomial.X ^ 7 + Polynomial.C I * Polynomial.X ^ 8 + Polynomial.C J * Polynomial.X ^ 9 + Polynomial.C K * Polynomial.X ^ 10 + Polynomial.C L * Polynomial.X ^ 11 + Polynomial.C M * Polynomial.X ^ 12 + Polynomial.C N * Polynomial.X ^ 13).natDegree ≤ 13 := by
  intro A B C D E F G H I J K L M N
  first
    | exact Polynomial.natDegree_le_of_degree_le (by compute_degree!)
    | compute_degree!
    | (rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
       intro n hn
       simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
       omega)

theorem M77 : Polynomial.map (Int.castRingHom (ZMod 29)) (Polynomial.X ^ 14 + Polynomial.X ^ 13 - 13 * Polynomial.X ^ 12 - 12 * Polynomial.X ^ 11 + 66 * Polynomial.X ^ 10 + 55 * Polynomial.X ^ 9 - 165 * Polynomial.X ^ 8 - 120 * Polynomial.X ^ 7 + 210 * Polynomial.X ^ 6 + 126 * Polynomial.X ^ 5 - 126 * Polynomial.X ^ 4 - 56 * Polynomial.X ^ 3 + 28 * Polynomial.X ^ 2 + 7 * Polynomial.X - 1 : Polynomial ℤ) = (Polynomial.X - Polynomial.C (2 : ZMod 29)) ^ 14 := by
  have hm : (Polynomial.X ^ 14 + Polynomial.X ^ 13 - 13 * Polynomial.X ^ 12 - 12 * Polynomial.X ^ 11 + 66 * Polynomial.X ^ 10 + 55 * Polynomial.X ^ 9 - 165 * Polynomial.X ^ 8 - 120 * Polynomial.X ^ 7 + 210 * Polynomial.X ^ 6 + 126 * Polynomial.X ^ 5 - 126 * Polynomial.X ^ 4 - 56 * Polynomial.X ^ 3 + 28 * Polynomial.X ^ 2 + 7 * Polynomial.X - 1 : Polynomial ℤ) = (Polynomial.X - Polynomial.C (2 : ℤ)) ^ 14 + Polynomial.C 29 * (Polynomial.X ^ 13 - 13 * Polynomial.X ^ 12 + 100 * Polynomial.X ^ 11 - 550 * Polynomial.X ^ 10 + 2211 * Polynomial.X ^ 9 - 6633 * Polynomial.X ^ 8 + 15144 * Polynomial.X ^ 7 - 26502 * Polynomial.X ^ 6 + 35350 * Polynomial.X ^ 5 - 35350 * Polynomial.X ^ 4 + 25704 * Polynomial.X ^ 3 - 12852 * Polynomial.X ^ 2 + 3955 * Polynomial.X - 565 : Polynomial ℤ) := by
    rw [show Polynomial.C (2 : ℤ) = 2 by simp, show Polynomial.C (29 : ℤ) = 29 by simp]
    ring
  rw [hm]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 29) 29 = 0 by decide, show Int.castRingHom (ZMod 29) 2 = 2 by decide]
  have h29p : (29 : Polynomial (ZMod 29)) = 0 := by
    rw [← Polynomial.C_ofNat, show (29 : ZMod 29) = 0 by decide]
    exact Polynomial.C_0
  have h2p : (2 : Polynomial (ZMod 29)) = Polynomial.C 2 := by first | rfl | simp [Polynomial.C_ofNat]
  rw [h29p, h2p]
  simp

theorem R77 : ∀ A B C D E F G H I J K L M N : ℤ, ((Polynomial.resultant (Polynomial.X ^ 14 + Polynomial.X ^ 13 - 13 * Polynomial.X ^ 12 - 12 * Polynomial.X ^ 11 + 66 * Polynomial.X ^ 10 + 55 * Polynomial.X ^ 9 - 165 * Polynomial.X ^ 8 - 120 * Polynomial.X ^ 7 + 210 * Polynomial.X ^ 6 + 126 * Polynomial.X ^ 5 - 126 * Polynomial.X ^ 4 - 56 * Polynomial.X ^ 3 + 28 * Polynomial.X ^ 2 + 7 * Polynomial.X - 1 : Polynomial ℤ) (Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 + Polynomial.C D * Polynomial.X ^ 3 + Polynomial.C E * Polynomial.X ^ 4 + Polynomial.C F * Polynomial.X ^ 5 + Polynomial.C G * Polynomial.X ^ 6 + Polynomial.C H * Polynomial.X ^ 7 + Polynomial.C I * Polynomial.X ^ 8 + Polynomial.C J * Polynomial.X ^ 9 + Polynomial.C K * Polynomial.X ^ 10 + Polynomial.C L * Polynomial.X ^ 11 + Polynomial.C M * Polynomial.X ^ 12 + Polynomial.C N * Polynomial.X ^ 13) 14 13 : ℤ) : ZMod 29) = ((A + B * 2 + C * 2 ^ 2 + D * 2 ^ 3 + E * 2 ^ 4 + F * 2 ^ 5 + G * 2 ^ 6 + H * 2 ^ 7 + I * 2 ^ 8 + J * 2 ^ 9 + K * 2 ^ 10 + L * 2 ^ 11 + M * 2 ^ 12 + N * 2 ^ 13 : ℤ) : ZMod 29) ^ 14 := by
  intro A B C D E F G H I J K L M N
  have h1 := Polynomial.resultant_map_map (Polynomial.X ^ 14 + Polynomial.X ^ 13 - 13 * Polynomial.X ^ 12 - 12 * Polynomial.X ^ 11 + 66 * Polynomial.X ^ 10 + 55 * Polynomial.X ^ 9 - 165 * Polynomial.X ^ 8 - 120 * Polynomial.X ^ 7 + 210 * Polynomial.X ^ 6 + 126 * Polynomial.X ^ 5 - 126 * Polynomial.X ^ 4 - 56 * Polynomial.X ^ 3 + 28 * Polynomial.X ^ 2 + 7 * Polynomial.X - 1 : Polynomial ℤ) (Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 + Polynomial.C D * Polynomial.X ^ 3 + Polynomial.C E * Polynomial.X ^ 4 + Polynomial.C F * Polynomial.X ^ 5 + Polynomial.C G * Polynomial.X ^ 6 + Polynomial.C H * Polynomial.X ^ 7 + Polynomial.C I * Polynomial.X ^ 8 + Polynomial.C J * Polynomial.X ^ 9 + Polynomial.C K * Polynomial.X ^ 10 + Polynomial.C L * Polynomial.X ^ 11 + Polynomial.C M * Polynomial.X ^ 12 + Polynomial.C N * Polynomial.X ^ 13) 14 13 (Int.castRingHom (ZMod 29))
  rw [M77, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ (le_trans Polynomial.natDegree_map_le (D77 A B C D E F G H I J K L M N))] at h1
  change Int.castRingHom (ZMod 29) (Polynomial.resultant (Polynomial.X ^ 14 + Polynomial.X ^ 13 - 13 * Polynomial.X ^ 12 - 12 * Polynomial.X ^ 11 + 66 * Polynomial.X ^ 10 + 55 * Polynomial.X ^ 9 - 165 * Polynomial.X ^ 8 - 120 * Polynomial.X ^ 7 + 210 * Polynomial.X ^ 6 + 126 * Polynomial.X ^ 5 - 126 * Polynomial.X ^ 4 - 56 * Polynomial.X ^ 3 + 28 * Polynomial.X ^ 2 + 7 * Polynomial.X - 1 : Polynomial ℤ) (Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 + Polynomial.C D * Polynomial.X ^ 3 + Polynomial.C E * Polynomial.X ^ 4 + Polynomial.C F * Polynomial.X ^ 5 + Polynomial.C G * Polynomial.X ^ 6 + Polynomial.C H * Polynomial.X ^ 7 + Polynomial.C I * Polynomial.X ^ 8 + Polynomial.C J * Polynomial.X ^ 9 + Polynomial.C K * Polynomial.X ^ 10 + Polynomial.C L * Polynomial.X ^ 11 + Polynomial.C M * Polynomial.X ^ 12 + Polynomial.C N * Polynomial.X ^ 13) 14 13) = ((A + B * 2 + C * 2 ^ 2 + D * 2 ^ 3 + E * 2 ^ 4 + F * 2 ^ 5 + G * 2 ^ 6 + H * 2 ^ 7 + I * 2 ^ 8 + J * 2 ^ 9 + K * 2 ^ 10 + L * 2 ^ 11 + M * 2 ^ 12 + N * 2 ^ 13 : ℤ) : ZMod 29) ^ 14
  rw [← h1]
  congr 1
  simp [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
  push_cast
  ring

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiTwentyNineTraceNormSieve : ∀ A B C D E F G H I J K L M N S W : ℤ, (S = 1 ∨ S = (-1)) → W = Polynomial.resultant (Polynomial.X ^ 14 + Polynomial.X ^ 13 - 13 * Polynomial.X ^ 12 - 12 * Polynomial.X ^ 11 + 66 * Polynomial.X ^ 10 + 55 * Polynomial.X ^ 9 - 165 * Polynomial.X ^ 8 - 120 * Polynomial.X ^ 7 + 210 * Polynomial.X ^ 6 + 126 * Polynomial.X ^ 5 - 126 * Polynomial.X ^ 4 - 56 * Polynomial.X ^ 3 + 28 * Polynomial.X ^ 2 + 7 * Polynomial.X - 1) (Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 + Polynomial.C D * Polynomial.X ^ 3 + Polynomial.C E * Polynomial.X ^ 4 + Polynomial.C F * Polynomial.X ^ 5 + Polynomial.C G * Polynomial.X ^ 6 + Polynomial.C H * Polynomial.X ^ 7 + Polynomial.C I * Polynomial.X ^ 8 + Polynomial.C J * Polynomial.X ^ 9 + Polynomial.C K * Polynomial.X ^ 10 + Polynomial.C L * Polynomial.X ^ 11 + Polynomial.C M * Polynomial.X ^ 12 + Polynomial.C N * Polynomial.X ^ 13) 14 13 → (W = 1 ∨ W = (-1) ∨ W = 2 ∨ W = (-2) ∨ W = 5 ∨ W = (-5)) → (∃ Q : ℤ, A + B * 2 + C * 2 ^ 2 + D * 2 ^ 3 + E * 2 ^ 4 + F * 2 ^ 5 + G * 2 ^ 6 + H * 2 ^ 7 + I * 2 ^ 8 + J * 2 ^ 9 + K * 2 ^ 10 + L * 2 ^ 11 + M * 2 ^ 12 + N * 2 ^ 13 = S + 29 * Q) → W = 1 := by
  intro A B C D E F G H I J K L M N S W hS hW hvals hcong
  obtain ⟨Q, hQ⟩ := hcong
  have hmod : ((W : ℤ) : ZMod 29) = 1 := by
    rw [hW, R77 A B C D E F G H I J K L M N, hQ]
    push_cast
    rw [show (29 : ZMod 29) = 0 by decide]
    simp
    rcases hS with rfl | rfl <;> decide
  have hdvd : (29 : ℤ) ∣ W - 1 := by
    have hmeq := (ZMod.intCast_eq_intCast_iff W 1 29).mp (by simpa using hmod)
    have hd := (Int.modEq_iff_dvd).mp hmeq
    exact dvd_neg.mp (by simpa using hd)
  obtain ⟨R, hR⟩ := hdvd
  rcases hvals with h | h | h | h | h | h <;> omega
