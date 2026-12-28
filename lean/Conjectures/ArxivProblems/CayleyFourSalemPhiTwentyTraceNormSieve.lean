import Mathlib

theorem D105 : ∀ A B C D : ℤ, ((([A, B, C, D].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) : Polynomial ℤ).natDegree ≤ 3 := by
  intro A B C D
  have h : (([A, B, C, D].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) = (Polynomial.C A + Polynomial.X * (Polynomial.C B + Polynomial.X * (Polynomial.C C + Polynomial.X * (Polynomial.C D)))) := by
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    ring
  rw [h]
  first
    | exact Polynomial.natDegree_le_of_degree_le (by compute_degree!)
    | compute_degree!

theorem M105 : Polynomial.map (Int.castRingHom (ZMod 5)) (([5, 0, -5, 0, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) = (Polynomial.X - Polynomial.C (0 : ZMod 5)) ^ 4 := by
  have hm : (([5, 0, -5, 0, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) = (Polynomial.C (5 : ℤ) + Polynomial.X * (Polynomial.C (0 : ℤ) + Polynomial.X * (Polynomial.C (-5 : ℤ) + Polynomial.X * (Polynomial.C (0 : ℤ) + Polynomial.X * (Polynomial.C (1 : ℤ)))))) := by
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    ring
  rw [hm]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
  have h5 : (5 : Polynomial (ZMod 5)) = 0 := by
    rw [← Polynomial.C_ofNat, show (5 : ZMod 5) = 0 by decide]
    exact Polynomial.C_0
  have hm5 : (-5 : Polynomial (ZMod 5)) = 0 := by
    rw [show (-5 : Polynomial (ZMod 5)) = -(5 : Polynomial (ZMod 5)) by norm_num, h5]
    simp
  rw [h5]
  ring

theorem G105 : ∀ (p q : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod 5)) p = (Polynomial.X - Polynomial.C (0 : ZMod 5)) ^ 4 → (Polynomial.map (Int.castRingHom (ZMod 5)) q).natDegree ≤ 3 → ((Polynomial.resultant p q 4 3 : ℤ) : ZMod 5) = ((Polynomial.eval 0 q : ℤ) : ZMod 5) ^ 4 := by
  intro p q hm hd
  have h1 := Polynomial.resultant_map_map p q 4 3 (Int.castRingHom (ZMod 5))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 5) (Polynomial.resultant p q 4 3) = ((Polynomial.eval 0 q : ℤ) : ZMod 5) ^ 4
  rw [← h1]
  congr 1
  have h0 : (0 : ZMod 5) = ((0 : ℤ) : ZMod 5) := by decide
  rw [h0, Polynomial.eval_intCast_map]
  simp

theorem E105 : ∀ A B C D : ℤ, Polynomial.eval 0 (([A, B, C, D].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) = A := by
  intro A B C D
  have h : (([A, B, C, D].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) = (Polynomial.C A + Polynomial.X * (Polynomial.C B + Polynomial.X * (Polynomial.C C + Polynomial.X * (Polynomial.C D)))) := by
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    ring
  rw [h]
  simp

theorem R105 : ∀ A B C D : ℤ, ((Polynomial.resultant (([5, 0, -5, 0, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 4 3 : ℤ) : ZMod 5) = ((A : ℤ) : ZMod 5) ^ 4 := by
  intro A B C D
  have hd : (Polynomial.map (Int.castRingHom (ZMod 5)) (([A, B, C, D].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0)).natDegree ≤ 3 :=
    le_trans Polynomial.natDegree_map_le (D105 A B C D)
  rw [G105 _ _ M105 hd, E105]

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiTwentyTraceNormSieve : ∀ A B C D sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([5, 0, -5, 0, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 4 3 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, A = sgn + 5 * wit) → res = 1 := by
  intro A B C D sgn res hsgn hres hset hwit
  obtain ⟨wit, hwit⟩ := hwit
  have hmod : ((res : ℤ) : ZMod 5) = (1 : ZMod 5) := by
    rw [hres, R105, hwit]
    have hcast : (((sgn + 5 * wit : ℤ)) : ZMod 5) = (sgn : ZMod 5) := by
      push_cast
      rw [show (5 : ZMod 5) = 0 by decide]
      simp
    rw [hcast]
    rcases hsgn with rfl | rfl <;> decide
  have hdvd : (5 : ℤ) ∣ res - 1 := by
    have hmeq := (ZMod.intCast_eq_intCast_iff res 1 5).mp hmod
    have hd := (Int.modEq_iff_dvd).mp hmeq
    exact dvd_neg.mp (by simpa using hd)
  obtain ⟨M, hM⟩ := hdvd
  rcases hset with h | h | h | h | h | h <;> omega
