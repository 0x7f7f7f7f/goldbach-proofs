import Mathlib

theorem D106 : ∀ A B C D E F : ℤ, ((([A, B, C, D, E, F].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) : Polynomial ℤ).natDegree ≤ 5 := by
  intro A B C D E F
  have h : (([A, B, C, D, E, F].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) = (Polynomial.C A + Polynomial.X * (Polynomial.C B + Polynomial.X * (Polynomial.C C + Polynomial.X * (Polynomial.C D + Polynomial.X * (Polynomial.C E + Polynomial.X * (Polynomial.C F)))))) := by
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    ring
  rw [h]
  first
    | exact Polynomial.natDegree_le_of_degree_le (by compute_degree!)
    | compute_degree!

theorem M106 : Polynomial.map (Int.castRingHom (ZMod 3)) (([-3, 0, 9, 0, -6, 0, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) = (Polynomial.X - Polynomial.C (0 : ZMod 3)) ^ 6 := by
  have hm : (([-3, 0, 9, 0, -6, 0, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) = (Polynomial.C (-3 : ℤ) + Polynomial.X * (Polynomial.C (0 : ℤ) + Polynomial.X * (Polynomial.C (9 : ℤ) + Polynomial.X * (Polynomial.C (0 : ℤ) + Polynomial.X * (Polynomial.C (-6 : ℤ) + Polynomial.X * (Polynomial.C (0 : ℤ) + Polynomial.X * (Polynomial.C (1 : ℤ)))))))) := by
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    ring
  rw [hm]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 3) (-3) = 0 by decide, show Int.castRingHom (ZMod 3) 9 = 0 by decide, show Int.castRingHom (ZMod 3) (-6) = 0 by decide, show Int.castRingHom (ZMod 3) 0 = 0 by decide, show Int.castRingHom (ZMod 3) 1 = 1 by decide, Polynomial.C_0, Polynomial.C_1, Polynomial.map_zero, Polynomial.map_one]
  ring

theorem G106 : ∀ (p q : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod 3)) p = (Polynomial.X - Polynomial.C (0 : ZMod 3)) ^ 6 → (Polynomial.map (Int.castRingHom (ZMod 3)) q).natDegree ≤ 5 → ((Polynomial.resultant p q 6 5 : ℤ) : ZMod 3) = ((Polynomial.eval 0 q : ℤ) : ZMod 3) ^ 6 := by
  intro p q hm hd
  have h1 := Polynomial.resultant_map_map p q 6 5 (Int.castRingHom (ZMod 3))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 3) (Polynomial.resultant p q 6 5) = ((Polynomial.eval 0 q : ℤ) : ZMod 3) ^ 6
  rw [← h1]
  congr 1
  have h0 : (0 : ZMod 3) = ((0 : ℤ) : ZMod 3) := by decide
  rw [h0, Polynomial.eval_intCast_map]
  simp

theorem E106 : ∀ A B C D E F : ℤ, Polynomial.eval 0 (([A, B, C, D, E, F].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) = A := by
  intro A B C D E F
  have h : (([A, B, C, D, E, F].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) = (Polynomial.C A + Polynomial.X * (Polynomial.C B + Polynomial.X * (Polynomial.C C + Polynomial.X * (Polynomial.C D + Polynomial.X * (Polynomial.C E + Polynomial.X * (Polynomial.C F)))))) := by
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    ring
  rw [h]
  simp

theorem R106 : ∀ A B C D E F : ℤ, ((Polynomial.resultant (([-3, 0, 9, 0, -6, 0, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 6 5 : ℤ) : ZMod 3) = ((A : ℤ) : ZMod 3) ^ 6 := by
  intro A B C D E F
  have hd : (Polynomial.map (Int.castRingHom (ZMod 3)) (([A, B, C, D, E, F].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0)).natDegree ≤ 5 :=
    le_trans Polynomial.natDegree_map_le (D106 A B C D E F)
  rw [G106 _ _ M106 hd, E106]

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiThirtySixTraceNormSieve : ∀ A B C D E F sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([-3, 0, 9, 0, -6, 0, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 6 5 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, A = sgn + 3 * wit) → (res = 1 ∨ res = (-2) ∨ res = (-5)) := by
  intro A B C D E F sgn res hsgn hres hset hwit
  obtain ⟨wit, hwit⟩ := hwit
  have hmod : ((res : ℤ) : ZMod 3) = (1 : ZMod 3) := by
    rw [hres, R106, hwit]
    have hcast : (((sgn + 3 * wit : ℤ)) : ZMod 3) = (sgn : ZMod 3) := by
      push_cast
      rw [show (3 : ZMod 3) = 0 by decide]
      simp
    rw [hcast]
    rcases hsgn with rfl | rfl <;> decide
  have hdvd : (3 : ℤ) ∣ res - 1 := by
    have hmeq := (ZMod.intCast_eq_intCast_iff res 1 3).mp hmod
    have hd := (Int.modEq_iff_dvd).mp hmeq
    exact dvd_neg.mp (by simpa using hd)
  obtain ⟨M, hM⟩ := hdvd
  rcases hset with h | h | h | h | h | h <;> omega
