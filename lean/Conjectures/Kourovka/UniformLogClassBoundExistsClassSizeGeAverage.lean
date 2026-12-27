import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundExistsClassSizeGeAverage : ((∀ (G : Type) [Group G] [Fintype G], ∃ c : ConjClasses G, Nat.card G ≤ Nat.card (ConjClasses G) * Nat.card c.carrier)) := by
  classical
  intro G _ _
  letI := Fintype.ofFinite (ConjClasses G)
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (ConjClasses G))
    (fun x => x.carrier.ncard) ⟨ConjClasses.mk 1, Finset.mem_univ _⟩
  refine ⟨c, ?_⟩
  rw [← Group.sum_card_conj_classes_eq_card, finsum_eq_sum_of_fintype]
  calc
    _ ≤ ∑ _x : ConjClasses G, c.carrier.ncard := Finset.sum_le_sum hc
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card (α := ConjClasses G), Nat.card_coe_set_eq]
