import Mathlib

open Polynomial in
set_option maxHeartbeats 1600000 in
theorem Conjectures.ArxivProblems.CayleyFourSalemPhiFortyThreeTraceNormSieve : (∀ A B C D E F G H I J K L M N O P Q R S T U V W : ℤ, (V = 1 ∨ V = (-1)) → W = Polynomial.resultant (Polynomial.X ^ 21 + Polynomial.X ^ 20 - 20 * Polynomial.X ^ 19 - 19 * Polynomial.X ^ 18 + 171 * Polynomial.X ^ 17 + 153 * Polynomial.X ^ 16 - 816 * Polynomial.X ^ 15 - 680 * Polynomial.X ^ 14 + 2380 * Polynomial.X ^ 13 + 1820 * Polynomial.X ^ 12 - 4368 * Polynomial.X ^ 11 - 3003 * Polynomial.X ^ 10 + 5005 * Polynomial.X ^ 9 + 3003 * Polynomial.X ^ 8 - 3432 * Polynomial.X ^ 7 - 1716 * Polynomial.X ^ 6 + 1287 * Polynomial.X ^ 5 + 495 * Polynomial.X ^ 4 - 220 * Polynomial.X ^ 3 - 55 * Polynomial.X ^ 2 + 11 * Polynomial.X + 1) (Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 + Polynomial.C D * Polynomial.X ^ 3 + Polynomial.C E * Polynomial.X ^ 4 + Polynomial.C F * Polynomial.X ^ 5 + Polynomial.C G * Polynomial.X ^ 6 + Polynomial.C H * Polynomial.X ^ 7 + Polynomial.C I * Polynomial.X ^ 8 + Polynomial.C J * Polynomial.X ^ 9 + Polynomial.C K * Polynomial.X ^ 10 + Polynomial.C L * Polynomial.X ^ 11 + Polynomial.C M * Polynomial.X ^ 12 + Polynomial.C N * Polynomial.X ^ 13 + Polynomial.C O * Polynomial.X ^ 14 + Polynomial.C P * Polynomial.X ^ 15 + Polynomial.C Q * Polynomial.X ^ 16 + Polynomial.C R * Polynomial.X ^ 17 + Polynomial.C S * Polynomial.X ^ 18 + Polynomial.C T * Polynomial.X ^ 19 + Polynomial.C U * Polynomial.X ^ 20) 21 20 → (W = 1 ∨ W = (-1) ∨ W = 2 ∨ W = (-2) ∨ W = 5 ∨ W = (-5)) → (∃ Y : ℤ, A + B * 2 + C * 2 ^ 2 + D * 2 ^ 3 + E * 2 ^ 4 + F * 2 ^ 5 + G * 2 ^ 6 + H * 2 ^ 7 + I * 2 ^ 8 + J * 2 ^ 9 + K * 2 ^ 10 + L * 2 ^ 11 + M * 2 ^ 12 + N * 2 ^ 13 + O * 2 ^ 14 + P * 2 ^ 15 + Q * 2 ^ 16 + R * 2 ^ 17 + S * 2 ^ 18 + T * 2 ^ 19 + U * 2 ^ 20 = V + 43 * Y) → W = V) := by
  intro A B C D E F G H I J K L M N O P Q R S T U S W hS hw hvals hmod
  obtain ⟨Q,hq⟩ := hmod
  let φ := Int.castRingHom (ZMod 43)
  have Hpoly : Polynomial.map φ (Polynomial.X ^ 21 + Polynomial.X ^ 20 - 20 * Polynomial.X ^ 19 - 19 * Polynomial.X ^ 18 + 171 * Polynomial.X ^ 17 + 153 * Polynomial.X ^ 16 - 816 * Polynomial.X ^ 15 - 680 * Polynomial.X ^ 14 + 2380 * Polynomial.X ^ 13 + 1820 * Polynomial.X ^ 12 - 4368 * Polynomial.X ^ 11 - 3003 * Polynomial.X ^ 10 + 5005 * Polynomial.X ^ 9 + 3003 * Polynomial.X ^ 8 - 3432 * Polynomial.X ^ 7 - 1716 * Polynomial.X ^ 6 + 1287 * Polynomial.X ^ 5 + 495 * Polynomial.X ^ 4 - 220 * Polynomial.X ^ 3 - 55 * Polynomial.X ^ 2 + 11 * Polynomial.X + 1 : ℤ[X]) =
      (X - Polynomial.C (2 : ZMod 43))^21 := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_one, map_ofNat]
    norm_num
    calc
      _ = (X - 2)^21 + (43 : (ZMod 43)[X]) * ((48771)*X^0 + (-512095)*X^1 + (2560475)*X^2 + (-8108180)*X^3 + (18243405)*X^4 + (-31013739)*X^5 + (41351652)*X^6 + (-44305464)*X^7 + (38767281)*X^8 + (-27998425)*X^9 + (16799055)*X^10 + (-8399664)*X^11 + (3499860)*X^12 + (-1211420)*X^13 + (346120)*X^14 + (-80784)*X^15 + (15147)*X^16 + (-2223)*X^17 + (247)*X^18 + (-20)*X^19 + (1)*X^20) := by ring
      _ = _ := by
        have hz : (43 : (ZMod 43)[X]) = 0 := by
          simpa only [map_ofNat, map_zero] using congrArg (Polynomial.C : ZMod 43 →+* (ZMod 43)[X]) (show (43 : ZMod 43) = 0 by decide)
        rw [hz,zero_mul,add_zero]
  have he : φ W = φ S := by
    rw [hw,← Polynomial.resultant_map_map,Hpoly,Polynomial.resultant_X_sub_C_pow_left]
    · simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
        Polynomial.map_pow,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_X,Polynomial.eval_pow]
      have hr := congrArg φ hq
      simp only [map_add,map_mul,map_pow,map_ofNat] at hr
      rw [hr,show (43 : ZMod 43) = 0 by decide,zero_mul,add_zero]
      rcases hS with rfl|rfl <;> norm_num [φ]
    · exact Polynomial.natDegree_map_le.trans (by compute_degree!)
  change (W : ZMod 43) = (S : ZMod 43) at he
  rcases hS with rfl|rfl <;> rcases hvals with h|h|h|h|h|h <;> rw [h] at he ⊢ <;> first | rfl | exact absurd he (by decide)

