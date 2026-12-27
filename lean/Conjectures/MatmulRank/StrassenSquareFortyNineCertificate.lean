import Mathlib

theorem Conjectures.MatmulRank.StrassenSquareFortyNineCertificate : ∀ (R : Type) [CommRing R], (∃ (U V W : Fin 7 → Fin 2 → Fin 2 → R), Fintype.card (Fin 7) = 7 ∧ ∀ (i i' j j' k k' : Fin 2), (∑ q : Fin 7, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) ∧ (∃ (U V W : (Fin 7 × Fin 7) → (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → R), Fintype.card (Fin 7 × Fin 7) = 49 ∧ ∀ (i i' j j' k k' : Fin 2 × Fin 2), (∑ q : Fin 7 × Fin 7, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) ∧ (∃ (U V W : (Fin 3 × Fin 3 × Fin 3) → Fin 3 → Fin 3 → R), Fintype.card (Fin 3 × Fin 3 × Fin 3) = 27 ∧ ∀ (i i' j j' k k' : Fin 3), (∑ q : Fin 3 × Fin 3 × Fin 3, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) ∧ 7 < 8 ∧ 49 < 64 ∧ 7 ^ 3 = 343 ∧ 343 < 8 ^ 3 := by
  intro R _
  obtain ⟨U2, V2, W2, h2⟩ : ∃ (U V W : Fin 7 → Fin 2 → Fin 2 → R),
      ∀ (i i' j j' k k' : Fin 2), (∑ q : Fin 7, U q i j * V q j' k * W q i' k') =
        if i = i' ∧ j = j' ∧ k = k' then 1 else 0 :=
    ⟨fun q i j => if (q = 0 ∧ i = 0 ∧ j = 0) ∨ (q = 0 ∧ i = 1 ∧ j = 1) ∨ (q = 1 ∧ i = 1 ∧ j = 0) ∨ (q = 1 ∧ i = 1 ∧ j = 1) ∨ (q = 2 ∧ i = 0 ∧ j = 0) ∨ (q = 3 ∧ i = 1 ∧ j = 1) ∨ (q = 4 ∧ i = 0 ∧ j = 0) ∨ (q = 4 ∧ i = 0 ∧ j = 1) ∨ (q = 5 ∧ i = 1 ∧ j = 0) ∨ (q = 6 ∧ i = 0 ∧ j = 1) then 1 else if (q = 5 ∧ i = 0 ∧ j = 0) ∨ (q = 6 ∧ i = 1 ∧ j = 1) then -1 else 0, fun q i j => if (q = 0 ∧ i = 0 ∧ j = 0) ∨ (q = 0 ∧ i = 1 ∧ j = 1) ∨ (q = 1 ∧ i = 0 ∧ j = 0) ∨ (q = 2 ∧ i = 0 ∧ j = 1) ∨ (q = 3 ∧ i = 1 ∧ j = 0) ∨ (q = 4 ∧ i = 1 ∧ j = 1) ∨ (q = 5 ∧ i = 0 ∧ j = 0) ∨ (q = 5 ∧ i = 0 ∧ j = 1) ∨ (q = 6 ∧ i = 1 ∧ j = 0) ∨ (q = 6 ∧ i = 1 ∧ j = 1) then 1 else if (q = 2 ∧ i = 1 ∧ j = 1) ∨ (q = 3 ∧ i = 0 ∧ j = 0) then -1 else 0, fun q i j => if (q = 0 ∧ i = 0 ∧ j = 0) ∨ (q = 0 ∧ i = 1 ∧ j = 1) ∨ (q = 1 ∧ i = 1 ∧ j = 0) ∨ (q = 2 ∧ i = 0 ∧ j = 1) ∨ (q = 2 ∧ i = 1 ∧ j = 1) ∨ (q = 3 ∧ i = 0 ∧ j = 0) ∨ (q = 3 ∧ i = 1 ∧ j = 0) ∨ (q = 4 ∧ i = 0 ∧ j = 1) ∨ (q = 5 ∧ i = 1 ∧ j = 1) ∨ (q = 6 ∧ i = 0 ∧ j = 0) then 1 else if (q = 1 ∧ i = 1 ∧ j = 1) ∨ (q = 4 ∧ i = 0 ∧ j = 0) then -1 else 0, by
      intro i i' j j' k k'
      fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
        fin_cases k <;> fin_cases k' <;>
        simp (config := {decide := true}) [Fin.sum_univ_seven]⟩
  refine ⟨⟨U2, V2, W2, by simp, h2⟩, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  · refine ⟨fun q i j => U2 q.1 i.1 j.1 * U2 q.2 i.2 j.2,
      fun q j k => V2 q.1 j.1 k.1 * V2 q.2 j.2 k.2,
      fun q i k => W2 q.1 i.1 k.1 * W2 q.2 i.2 k.2, by simp, ?_⟩
    intro i i' j j' k k'
    have hfact : (∑ q : Fin 7 × Fin 7,
          (U2 q.1 i.1 j.1 * U2 q.2 i.2 j.2) * (V2 q.1 j'.1 k.1 * V2 q.2 j'.2 k.2) *
            (W2 q.1 i'.1 k'.1 * W2 q.2 i'.2 k'.2)) =
        (∑ q : Fin 7, U2 q i.1 j.1 * V2 q j'.1 k.1 * W2 q i'.1 k'.1) *
        (∑ q : Fin 7, U2 q i.2 j.2 * V2 q j'.2 k.2 * W2 q i'.2 k'.2) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro q1 _
      apply Finset.sum_congr rfl
      intro q2 _
      ring
    rw [hfact, h2 i.1 i'.1 j.1 j'.1 k.1 k'.1, h2 i.2 i'.2 j.2 j'.2 k.2 k'.2]
    by_cases h1 : i.1 = i'.1 ∧ j.1 = j'.1 ∧ k.1 = k'.1 <;>
      by_cases h2' : i.2 = i'.2 ∧ j.2 = j'.2 ∧ k.2 = k'.2 <;>
      simp [h1, h2', Prod.ext_iff, and_assoc, and_left_comm, and_comm]
  · refine ⟨fun q i j => if q.1 = i ∧ q.2.1 = j then 1 else 0,
      fun q j k => if q.2.1 = j ∧ q.2.2 = k then 1 else 0,
      fun q i k => if q.1 = i ∧ q.2.2 = k then 1 else 0, by simp, ?_⟩
    intro i i' j j' k k'
    have hsingle : (∑ q : Fin 3 × Fin 3 × Fin 3,
          (if q.1 = i ∧ q.2.1 = j then (1 : R) else 0) *
          (if q.2.1 = j' ∧ q.2.2 = k then 1 else 0) *
          (if q.1 = i' ∧ q.2.2 = k' then 1 else 0)) =
        (if (i, j, k).1 = i ∧ (i, j, k).2.1 = j then (1 : R) else 0) *
        (if (i, j, k).2.1 = j' ∧ (i, j, k).2.2 = k then 1 else 0) *
        (if (i, j, k).1 = i' ∧ (i, j, k).2.2 = k' then 1 else 0) := by
      apply Finset.sum_eq_single (i, j, k)
      · intro q _ hq
        by_cases h1 : q.1 = i ∧ q.2.1 = j
        · by_cases h2'' : q.2.1 = j' ∧ q.2.2 = k
          · by_cases h3 : q.1 = i' ∧ q.2.2 = k'
            · exact absurd (Prod.ext h1.1 (Prod.ext h1.2 h2''.2)) hq
            · simp [ite_eq_right h3]
          · simp [ite_eq_right h2'']
        · simp [ite_eq_right h1]
      · intro hmem
        exact absurd (Finset.mem_univ (i, j, k)) hmem
    rw [hsingle]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
      simp [hi, hj, hk]
