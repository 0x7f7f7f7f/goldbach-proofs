import Mathlib

theorem Conjectures.PaperProblems.MarkelQuotientCentralizerDvd : (∀ (G : Type) [Group G] [Fintype G] (N : Subgroup G) [N.Normal] (g : G), orderOf (QuotientGroup.mk' N g) ∣ Nat.card (Subgroup.centralizer ({g} : Set G)) ∧ Nat.card (Subgroup.centralizer ({g} : Set G)) ∣ Nat.card N * Nat.card (Subgroup.centralizer ({QuotientGroup.mk' N g} : Set (G ⧸ N)))) := by
  intro G _ _ N _ g
  let f := QuotientGroup.mk' N
  let C := Subgroup.centralizer ({g} : Set G)
  let D := Subgroup.centralizer ({f g} : Set (G ⧸ N))
  have sub : C ≤ D.comap f := fun x hx =>
    Subgroup.mem_centralizer_singleton_iff.mpr
      ((Subgroup.mem_centralizer_singleton_iff.mp hx).map f)
  refine ⟨(orderOf_map_dvd f g).trans (C.orderOf_dvd_natCard
    (Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl g))), ?_⟩
  have hi : D.index ∣ C.index := by
    rw [← Subgroup.index_comap_of_surjective D (QuotientGroup.mk'_surjective N)]
    exact Subgroup.index_dvd_of_le sub
  apply Nat.dvd_of_mul_dvd_mul_right D.index_pos
  calc
    Nat.card C * D.index ∣ Nat.card C * C.index := Nat.mul_dvd_mul_left _ hi
    _ = Nat.card G := C.card_mul_index
    _ = Nat.card N * Nat.card D * D.index := by
      rw [mul_assoc, D.card_mul_index, N.card_eq_card_quotient_mul_card_subgroup, mul_comm]
