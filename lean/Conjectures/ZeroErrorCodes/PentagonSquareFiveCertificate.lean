import Mathlib

theorem Conjectures.ZeroErrorCodes.PentagonSquareFiveCertificate : (∀ K : Finset (Fin 5), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (b = a + 1 ∨ a = b + 1)) → K.card ≤ 2) ∧ (∃ K : Finset (Fin 5), K.card = 2 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (b = a + 1 ∨ a = b + 1)) ∧ (∃ K : Finset (Fin 5 × Fin 5), K.card = 5 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1 ∨ a.2 = b.2 + 1))) ∧ 2 * 2 < 5 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro K hK
    have hdisj : Disjoint K (K.image fun a : Fin 5 => a + 1) := by
      rw [Finset.disjoint_left]
      intro x hxK hxIm
      obtain ⟨b, hbK, hbx⟩ := Finset.mem_image.mp hxIm
      have hxlt := x.2
      by_cases hbeq : b = x
      · subst hbeq
        have hv := congrArg Fin.val hbx
        simp only [Fin.val_add, Fin.val_one] at hv
        omega
      · exact hK b hbK x hxK hbeq (Or.inl hbx.symm)
    have hinj : Function.Injective (fun a : Fin 5 => a + 1) := by
      intro a b h
      have h' := congrArg (fun y : Fin 5 => y - 1) h
      simpa using h'
    have hcard : (K ∪ K.image (fun a : Fin 5 => a + 1)).card = K.card + K.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective K hinj]
    have hle : (K ∪ K.image (fun a : Fin 5 => a + 1)).card ≤ 5 := by
      have h := Finset.card_le_card (Finset.subset_univ (K ∪ K.image (fun a : Fin 5 => a + 1)))
      rwa [Finset.card_univ, Fintype.card_fin] at h
    omega
  · refine ⟨{0, 2}, by decide, ?_⟩
    intro a ha b hb _hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  · refine ⟨{(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)}, by decide, ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp_all
