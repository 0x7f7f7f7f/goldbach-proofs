import Mathlib

open Polynomial in
set_option maxHeartbeats 1600000 in
theorem Conjectures.ArxivProblems.CayleyFourSalemPhiThirtyOneTraceNormSieve : (∀ A B C D E F G H I J K L M N O S W : ℤ, (S = 1 ∨ S = (-1)) → W = Polynomial.resultant (Polynomial.X ^ 15 + Polynomial.X ^ 14 - 14 * Polynomial.X ^ 13 - 13 * Polynomial.X ^ 12 + 78 * Polynomial.X ^ 11 + 66 * Polynomial.X ^ 10 - 220 * Polynomial.X ^ 9 - 165 * Polynomial.X ^ 8 + 330 * Polynomial.X ^ 7 + 210 * Polynomial.X ^ 6 - 252 * Polynomial.X ^ 5 - 126 * Polynomial.X ^ 4 + 84 * Polynomial.X ^ 3 + 28 * Polynomial.X ^ 2 - 8 * Polynomial.X - 1) (Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 + Polynomial.C D * Polynomial.X ^ 3 + Polynomial.C E * Polynomial.X ^ 4 + Polynomial.C F * Polynomial.X ^ 5 + Polynomial.C G * Polynomial.X ^ 6 + Polynomial.C H * Polynomial.X ^ 7 + Polynomial.C I * Polynomial.X ^ 8 + Polynomial.C J * Polynomial.X ^ 9 + Polynomial.C K * Polynomial.X ^ 10 + Polynomial.C L * Polynomial.X ^ 11 + Polynomial.C M * Polynomial.X ^ 12 + Polynomial.C N * Polynomial.X ^ 13 + Polynomial.C O * Polynomial.X ^ 14) 15 14 → (W = 1 ∨ W = (-1) ∨ W = 2 ∨ W = (-2) ∨ W = 5 ∨ W = (-5)) → (∃ Q : ℤ, A + B * 2 + C * 2 ^ 2 + D * 2 ^ 3 + E * 2 ^ 4 + F * 2 ^ 5 + G * 2 ^ 6 + H * 2 ^ 7 + I * 2 ^ 8 + J * 2 ^ 9 + K * 2 ^ 10 + L * 2 ^ 11 + M * 2 ^ 12 + N * 2 ^ 13 + O * 2 ^ 14 = S + 31 * Q) → W = S) := by
  intro A B C D E F G H I J K L M N O S W hS hw hvals hmod
  obtain ⟨Q,hq⟩ := hmod
  let φ := Int.castRingHom (ZMod 31)
  have Hpoly : Polynomial.map φ (Polynomial.X ^ 15 + Polynomial.X ^ 14 - 14 * Polynomial.X ^ 13 - 13 * Polynomial.X ^ 12 + 78 * Polynomial.X ^ 11 + 66 * Polynomial.X ^ 10 - 220 * Polynomial.X ^ 9 - 165 * Polynomial.X ^ 8 + 330 * Polynomial.X ^ 7 + 210 * Polynomial.X ^ 6 - 252 * Polynomial.X ^ 5 - 126 * Polynomial.X ^ 4 + 84 * Polynomial.X ^ 3 + 28 * Polynomial.X ^ 2 - 8 * Polynomial.X - 1 : ℤ[X]) =
      (X - Polynomial.C (2 : ZMod 31))^15 := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_one, map_ofNat]
    norm_num
    calc
      _ = (X - 2)^15 + (31 : (ZMod 31)[X]) * ((1057)*X^0 + (-7928)*X^1 + (27748)*X^2 + (-60116)*X^3 + (90174)*X^4 + (-99204)*X^5 + (82670)*X^6 + (-53130)*X^7 + (26565)*X^8 + (-10340)*X^9 + (3102)*X^10 + (-702)*X^11 + (117)*X^12 + (-14)*X^13 + (1)*X^14) := by ring
      _ = _ := by
        have hz : (31 : (ZMod 31)[X]) = 0 := by
          simpa only [map_ofNat, map_zero] using congrArg (Polynomial.C : ZMod 31 →+* (ZMod 31)[X]) (show (31 : ZMod 31) = 0 by decide)
        rw [hz,zero_mul,add_zero]
  have he : φ W = φ S := by
    rw [hw,← Polynomial.resultant_map_map,Hpoly,Polynomial.resultant_X_sub_C_pow_left]
    · simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
        Polynomial.map_pow,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_X,Polynomial.eval_pow]
      have hr := congrArg φ hq
      simp only [map_add,map_mul,map_pow,map_ofNat] at hr
      rw [hr,show (31 : ZMod 31) = 0 by decide,zero_mul,add_zero]
      rcases hS with rfl|rfl <;> norm_num [φ]
    · exact Polynomial.natDegree_map_le.trans (by compute_degree!)
  change (W : ZMod 31) = (S : ZMod 31) at he
  rcases hS with rfl|rfl <;> rcases hvals with h|h|h|h|h|h <;> rw [h] at he ⊢ <;> first | rfl | exact absurd he (by decide)

