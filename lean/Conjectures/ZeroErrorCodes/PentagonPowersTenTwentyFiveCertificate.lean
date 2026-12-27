import Mathlib

theorem Conjectures.ZeroErrorCodes.PentagonPowersTenTwentyFiveCertificate : ((∀ K : Finset (Fin 5), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (b = a + 1 ∨ a = b + 1)) → K.card ≤ 2) ∧ (∃ K : Finset (Fin 5), K.card = 2 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (b = a + 1 ∨ a = b + 1)) ∧ (∃ K : Finset (Fin 5 × Fin 5), K.card = 5 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1 ∨ a.2 = b.2 + 1))) ∧ (∃ K : Finset ((Fin 5 × Fin 5) × Fin 5), K.card = 10 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((b.1.1 = a.1.1 ∨ b.1.1 = a.1.1 + 1 ∨ a.1.1 = b.1.1 + 1) ∧ (b.1.2 = a.1.2 ∨ b.1.2 = a.1.2 + 1 ∨ a.1.2 = b.1.2 + 1)) ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1 ∨ a.2 = b.2 + 1))) ∧ (∃ K : Finset ((Fin 5 × Fin 5) × (Fin 5 × Fin 5)), K.card = 25 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((b.1.1 = a.1.1 ∨ b.1.1 = a.1.1 + 1 ∨ a.1.1 = b.1.1 + 1) ∧ (b.1.2 = a.1.2 ∨ b.1.2 = a.1.2 + 1 ∨ a.1.2 = b.1.2 + 1)) ∧ ((b.2.1 = a.2.1 ∨ b.2.1 = a.2.1 + 1 ∨ a.2.1 = b.2.1 + 1) ∧ (b.2.2 = a.2.2 ∨ b.2.2 = a.2.2 + 1 ∨ a.2.2 = b.2.2 + 1)))) ∧ 2 ^ 3 < 10 ∧ 2 ^ 4 < 25 ∧ 2 * 5 = 10 ∧ 5 * 5 = 25) := by
  constructor
  · intro K h
    let T := K.image (fun i => i + 1)
    have e : T.card = K.card := Finset.card_image_of_injective _ (fun _ _ => add_right_cancel)
    have d : Disjoint K T := by
      apply Finset.disjoint_left.mpr
      intro x a b
      obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp b
      exact h i u _ a (by omega) (Or.inl rfl)
    have c := Finset.card_le_univ (K ∪ T)
    rw [Finset.card_union_of_disjoint d,e,Fintype.card_fin] at c
    omega
  · let K : Finset (Fin 5 × Fin 5) := {(0,0),(1,2),(2,4),(3,1),(4,3)}
    exact ⟨⟨{0,2},by decide,by decide⟩,⟨K,by decide +revert,by decide +kernel +revert⟩,⟨K ×ˢ {0,2},by decide +kernel +revert,by decide +kernel +revert⟩,⟨K ×ˢ K,by decide +kernel +revert,by decide +kernel +revert⟩,by decide,by decide,by decide,by decide⟩
