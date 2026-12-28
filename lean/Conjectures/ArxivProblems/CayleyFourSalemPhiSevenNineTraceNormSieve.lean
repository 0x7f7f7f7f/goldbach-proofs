import Mathlib

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSevenNineTraceNormSieveAux7 : ∀ A B C S : ℤ, (S = 1 ∨ S = (-1)) → ((A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = 1 ∨ (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = (-1) ∨ (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = 2 ∨ (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = (-2) ∨ (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = 5 ∨ (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = (-5)) → (∃ K : ℤ, A + 2 * B + 4 * C = S + 7 * K) → (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = S := by
  intro A B C S hS h7 hcong
  obtain ⟨K, hK⟩ := hcong
  have hmod : (((A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) : ℤ) : ZMod 7) = (S : ZMod 7) := by
    have hidZ : (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = (A + 2 * B + 4 * C) ^ 3 + 7 * (-(A ^ 2 * B + A ^ 2 * C + 2 * A * B ^ 2 + 7 * A * B * C + 6 * A * C ^ 2 + B ^ 3 + 7 * B ^ 2 * C + 14 * B * C ^ 2 + 9 * C ^ 3)) := by ring
    have hid : (((A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) : ℤ) : ZMod 7) = (((A + 2 * B + 4 * C : ℤ)) : ZMod 7) ^ 3 := by
      have h := congrArg (fun x : ℤ => (x : ZMod 7)) hidZ
      push_cast at h
      rw [show (7 : ZMod 7) = 0 by decide] at h
      push_cast
      simpa using h
    have hu : (((A + 2 * B + 4 * C : ℤ)) : ZMod 7) = (S : ZMod 7) := by
      rw [hK]
      push_cast
      rw [show (7 : ZMod 7) = 0 by decide]
      simp
    rw [hid, hu]
    rcases hS with rfl | rfl <;> decide
  have hdvd : (7 : ℤ) ∣ (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) - S := by
    have hmeq := (ZMod.intCast_eq_intCast_iff (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) S 7).mp hmod
    have hd := (Int.modEq_iff_dvd).mp hmeq
    exact dvd_neg.mp (by simpa using hd)
  obtain ⟨M, hM⟩ := hdvd
  rcases hS with rfl | rfl <;> rcases h7 with h | h | h | h | h | h <;> omega

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSevenNineTraceNormSieveAux9 : ∀ D E F S : ℤ, (S = 1 ∨ S = (-1)) → ((D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = 1 ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = (-1) ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = 2 ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = (-2) ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = 5 ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = (-5)) → (∃ L : ℤ, D + 2 * E + 4 * F = S + 3 * L) → ((S = 1 ∧ ((D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = 1 ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = (-2) ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = (-5))) ∨ (S = (-1) ∧ ((D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = (-1) ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = 2 ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = 5))) := by
  intro D E F S hS h9 hcong
  obtain ⟨L, hL⟩ := hcong
  have hmod : (((D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) : ℤ) : ZMod 3) = (S : ZMod 3) := by
    have hidZ : (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = (D + 2 * E + 4 * F) ^ 3 + 3 * (-(2 * D ^ 2 * E + 2 * D ^ 2 * F + 5 * D * E ^ 2 + 15 * D * E * F + 13 * D * F ^ 2 + 3 * E ^ 3 + 16 * E ^ 2 * F + 31 * E * F ^ 2 + 21 * F ^ 3)) := by ring
    have hid : (((D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) : ℤ) : ZMod 3) = (((D + 2 * E + 4 * F : ℤ)) : ZMod 3) ^ 3 := by
      rw [hidZ]
      push_cast
      rw [show (3 : ZMod 3) = 0 by decide]
      simp
    have hu : (((D + 2 * E + 4 * F : ℤ)) : ZMod 3) = (S : ZMod 3) := by
      rw [hL]
      push_cast
      rw [show (3 : ZMod 3) = 0 by decide]
      simp
    rw [hid, hu]
    rcases hS with rfl | rfl <;> decide
  have hdvd : (3 : ℤ) ∣ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) - S := by
    have hmeq := (ZMod.intCast_eq_intCast_iff (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) S 3).mp hmod
    have hd := (Int.modEq_iff_dvd).mp hmeq
    exact dvd_neg.mp (by simpa using hd)
  obtain ⟨M, hM⟩ := hdvd
  rcases hS with rfl | rfl <;> rcases h9 with h | h | h | h | h | h <;> omega

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiSevenNineTraceNormSieve : ∀ A B C D E F S : ℤ, (S = 1 ∨ S = (-1)) → ((A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = 1 ∨ (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = (-1) ∨ (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = 2 ∨ (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = (-2) ∨ (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = 5 ∨ (A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = (-5)) → ((D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = 1 ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = (-1) ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = 2 ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = (-2) ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = 5 ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = (-5)) → (∃ K : ℤ, A + 2 * B + 4 * C = S + 7 * K) → (∃ L : ℤ, D + 2 * E + 4 * F = S + 3 * L) → ((A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C + 6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3) = S ∧ ((S = 1 ∧ ((D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = 1 ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = (-2) ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = (-5))) ∨ (S = (-1) ∧ ((D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = (-1) ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = 2 ∨ (D ^ 3 + 6 * D ^ 2 * F - 3 * D * E ^ 2 + 3 * D * E * F + 9 * D * F ^ 2 - E ^ 3 + 3 * E * F ^ 2 + F ^ 3) = 5)))) := by
  intro A B C D E F S hS h7 h9 hcong7 hcong9
  exact ⟨Conjectures.ArxivProblems.CayleyFourSalemPhiSevenNineTraceNormSieveAux7 A B C S hS h7 hcong7, Conjectures.ArxivProblems.CayleyFourSalemPhiSevenNineTraceNormSieveAux9 D E F S hS h9 hcong9⟩
