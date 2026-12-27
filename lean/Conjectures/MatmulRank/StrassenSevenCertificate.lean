import Mathlib

theorem Conjectures.MatmulRank.StrassenSevenCertificate : ∀ (R : Type) [CommRing R], ∃ (U V W : Fin 7 → Fin 2 → Fin 2 → R), Fintype.card (Fin 7) = 7 ∧ 7 < 8 ∧ ∀ (i i' j j' k k' : Fin 2), (∑ q : Fin 7, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
  intro R _
  refine ⟨fun q i j => if (q = 0 ∧ i = 0 ∧ j = 0) ∨ (q = 0 ∧ i = 1 ∧ j = 1) ∨ (q = 1 ∧ i = 1 ∧ j = 0) ∨ (q = 1 ∧ i = 1 ∧ j = 1) ∨ (q = 2 ∧ i = 0 ∧ j = 0) ∨ (q = 3 ∧ i = 1 ∧ j = 1) ∨ (q = 4 ∧ i = 0 ∧ j = 0) ∨ (q = 4 ∧ i = 0 ∧ j = 1) ∨ (q = 5 ∧ i = 1 ∧ j = 0) ∨ (q = 6 ∧ i = 0 ∧ j = 1) then 1 else if (q = 5 ∧ i = 0 ∧ j = 0) ∨ (q = 6 ∧ i = 1 ∧ j = 1) then -1 else 0, fun q i j => if (q = 0 ∧ i = 0 ∧ j = 0) ∨ (q = 0 ∧ i = 1 ∧ j = 1) ∨ (q = 1 ∧ i = 0 ∧ j = 0) ∨ (q = 2 ∧ i = 0 ∧ j = 1) ∨ (q = 3 ∧ i = 1 ∧ j = 0) ∨ (q = 4 ∧ i = 1 ∧ j = 1) ∨ (q = 5 ∧ i = 0 ∧ j = 0) ∨ (q = 5 ∧ i = 0 ∧ j = 1) ∨ (q = 6 ∧ i = 1 ∧ j = 0) ∨ (q = 6 ∧ i = 1 ∧ j = 1) then 1 else if (q = 2 ∧ i = 1 ∧ j = 1) ∨ (q = 3 ∧ i = 0 ∧ j = 0) then -1 else 0, fun q i j => if (q = 0 ∧ i = 0 ∧ j = 0) ∨ (q = 0 ∧ i = 1 ∧ j = 1) ∨ (q = 1 ∧ i = 1 ∧ j = 0) ∨ (q = 2 ∧ i = 0 ∧ j = 1) ∨ (q = 2 ∧ i = 1 ∧ j = 1) ∨ (q = 3 ∧ i = 0 ∧ j = 0) ∨ (q = 3 ∧ i = 1 ∧ j = 0) ∨ (q = 4 ∧ i = 0 ∧ j = 1) ∨ (q = 5 ∧ i = 1 ∧ j = 1) ∨ (q = 6 ∧ i = 0 ∧ j = 0) then 1 else if (q = 1 ∧ i = 1 ∧ j = 1) ∨ (q = 4 ∧ i = 0 ∧ j = 0) then -1 else 0, by simp, by norm_num, ?_⟩
  intro i i' j j' k k'
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;> fin_cases k <;> fin_cases k' <;>
    simp (config := {decide := true}) [Fin.sum_univ_seven]
