import Mathlib

theorem Conjectures.MatmulRank.ThreeNaiveBilinearCertificate : ∀ (R : Type) [CommRing R], ∃ (U V W : (Fin 3 × Fin 3 × Fin 3) → Fin 3 → Fin 3 → R), Fintype.card (Fin 3 × Fin 3 × Fin 3) = 27 ∧ ∀ (i i' j j' k k' : Fin 3), (∑ q : Fin 3 × Fin 3 × Fin 3, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
  intro R _
  refine ⟨fun q i j => if q.1 = i ∧ q.2.1 = j then 1 else 0,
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
      · by_cases h2 : q.2.1 = j' ∧ q.2.2 = k
        · by_cases h3 : q.1 = i' ∧ q.2.2 = k'
          · exact absurd (Prod.ext h1.1 (Prod.ext h1.2 h2.2)) hq
          · simp [ite_eq_right h3]
        · simp [ite_eq_right h2]
      · simp [ite_eq_right h1]
    · intro hmem
      exact absurd (Finset.mem_univ (i, j, k)) hmem
  rw [hsingle]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
    simp [hi, hj, hk]
