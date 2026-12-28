import Mathlib

open Polynomial in
set_option maxHeartbeats 1600000 in
theorem Conjectures.ArxivProblems.CayleyFourSalemPhiFortySevenTraceNormSieve : (∀ A B C D E F G H I J K L M N O P Q R S T U V W sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (Polynomial.X ^ 23 + Polynomial.X ^ 22 - 22 * Polynomial.X ^ 21 - 21 * Polynomial.X ^ 20 + 210 * Polynomial.X ^ 19 + 190 * Polynomial.X ^ 18 - 1140 * Polynomial.X ^ 17 - 969 * Polynomial.X ^ 16 + 3876 * Polynomial.X ^ 15 + 3060 * Polynomial.X ^ 14 - 8568 * Polynomial.X ^ 13 - 6188 * Polynomial.X ^ 12 + 12376 * Polynomial.X ^ 11 + 8008 * Polynomial.X ^ 10 - 11440 * Polynomial.X ^ 9 - 6435 * Polynomial.X ^ 8 + 6435 * Polynomial.X ^ 7 + 3003 * Polynomial.X ^ 6 - 2002 * Polynomial.X ^ 5 - 715 * Polynomial.X ^ 4 + 286 * Polynomial.X ^ 3 + 66 * Polynomial.X ^ 2 - 12 * Polynomial.X - 1) (Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2 + Polynomial.C D * Polynomial.X ^ 3 + Polynomial.C E * Polynomial.X ^ 4 + Polynomial.C F * Polynomial.X ^ 5 + Polynomial.C G * Polynomial.X ^ 6 + Polynomial.C H * Polynomial.X ^ 7 + Polynomial.C I * Polynomial.X ^ 8 + Polynomial.C J * Polynomial.X ^ 9 + Polynomial.C K * Polynomial.X ^ 10 + Polynomial.C L * Polynomial.X ^ 11 + Polynomial.C M * Polynomial.X ^ 12 + Polynomial.C N * Polynomial.X ^ 13 + Polynomial.C O * Polynomial.X ^ 14 + Polynomial.C P * Polynomial.X ^ 15 + Polynomial.C Q * Polynomial.X ^ 16 + Polynomial.C R * Polynomial.X ^ 17 + Polynomial.C S * Polynomial.X ^ 18 + Polynomial.C T * Polynomial.X ^ 19 + Polynomial.C U * Polynomial.X ^ 20 + Polynomial.C V * Polynomial.X ^ 21 + Polynomial.C W * Polynomial.X ^ 22) 23 22 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ Y : ℤ, A + B * 2 + C * 2 ^ 2 + D * 2 ^ 3 + E * 2 ^ 4 + F * 2 ^ 5 + G * 2 ^ 6 + H * 2 ^ 7 + I * 2 ^ 8 + J * 2 ^ 9 + K * 2 ^ 10 + L * 2 ^ 11 + M * 2 ^ 12 + N * 2 ^ 13 + O * 2 ^ 14 + P * 2 ^ 15 + Q * 2 ^ 16 + R * 2 ^ 17 + S * 2 ^ 18 + T * 2 ^ 19 + U * 2 ^ 20 + V * 2 ^ 21 + W * 2 ^ 22 = sgn + 47 * Y) → res = sgn) := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 S W hS hw hvals hmod
  obtain ⟨Q,hq⟩ := hmod
  let φ := Int.castRingHom (ZMod 47)
  have Hpoly : Polynomial.map φ (Polynomial.X ^ 23 + Polynomial.X ^ 22 - 22 * Polynomial.X ^ 21 - 21 * Polynomial.X ^ 20 + 210 * Polynomial.X ^ 19 + 190 * Polynomial.X ^ 18 - 1140 * Polynomial.X ^ 17 - 969 * Polynomial.X ^ 16 + 3876 * Polynomial.X ^ 15 + 3060 * Polynomial.X ^ 14 - 8568 * Polynomial.X ^ 13 - 6188 * Polynomial.X ^ 12 + 12376 * Polynomial.X ^ 11 + 8008 * Polynomial.X ^ 10 - 11440 * Polynomial.X ^ 9 - 6435 * Polynomial.X ^ 8 + 6435 * Polynomial.X ^ 7 + 3003 * Polynomial.X ^ 6 - 2002 * Polynomial.X ^ 5 - 715 * Polynomial.X ^ 4 + 286 * Polynomial.X ^ 3 + 66 * Polynomial.X ^ 2 - 12 * Polynomial.X - 1 : ℤ[X]) =
      (X - Polynomial.C (2 : ZMod 47))^23 := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_one, map_ofNat]
    norm_num
    calc
      _ = (X - 2)^23 + (47 : (ZMod 47)[X]) * ((178481)*X^0 + (-2052532)*X^1 + (11288926)*X^2 + (-39511230)*X^3 + (98778075)*X^4 + (-187678414)*X^5 + (281517621)*X^6 + (-341842611)*X^7 + (341842611)*X^8 + (-284869200)*X^9 + (199408440)*X^10 + (-117831896)*X^11 + (58915948)*X^12 + (-24926216)*X^13 + (8902220)*X^14 + (-2670564)*X^15 + (667641)*X^16 + (-137484)*X^17 + (22914)*X^18 + (-3010)*X^19 + (301)*X^20 + (-22)*X^21 + (1)*X^22) := by ring
      _ = _ := by
        have hz : (47 : (ZMod 47)[X]) = 0 := by
          simpa only [map_ofNat, map_zero] using congrArg (Polynomial.C : ZMod 47 →+* (ZMod 47)[X]) (show (47 : ZMod 47) = 0 by decide)
        rw [hz,zero_mul,add_zero]
  have he : φ W = φ S := by
    rw [hw,← Polynomial.resultant_map_map,Hpoly,Polynomial.resultant_X_sub_C_pow_left]
    · simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
        Polynomial.map_pow,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_X,Polynomial.eval_pow]
      have hr := congrArg φ hq
      simp only [map_add,map_mul,map_pow,map_ofNat] at hr
      rw [hr,show (47 : ZMod 47) = 0 by decide,zero_mul,add_zero]
      rcases hS with rfl|rfl <;> norm_num [φ]
    · exact Polynomial.natDegree_map_le.trans (by compute_degree!)
  change (W : ZMod 47) = (S : ZMod 47) at he
  rcases hS with rfl|rfl <;> rcases hvals with h|h|h|h|h|h <;> rw [h] at he ⊢ <;> first | rfl | exact absurd he (by decide)

