import Mathlib

theorem Conjectures.PaperProblems.MarkelCentralizerDvdNormalQuotientCentralizer : (∀ (G : Type) [Group G] [Fintype G] (N : Subgroup G) [N.Normal] (g : G), Nat.card (Subgroup.centralizer ({g} : Set G)) ∣ Nat.card N * Nat.card (Subgroup.centralizer ({QuotientGroup.mk' N g} : Set (G ⧸ N)))) := by
  intro G _ _ N _ g
  let C := Subgroup.centralizer ({g} : Set G)
  let f := QuotientGroup.mk' N
  let h := f.comp C.subtype
  rw [← Subgroup.card_ker_mul_card_range h]
  apply Nat.mul_dvd_mul
  · have eq : h.ker = N.comap C.subtype := by
      ext x
      exact QuotientGroup.eq_one_iff x.val
    rw [eq]
    exact Subgroup.card_comap_dvd_of_injective N C.subtype Subtype.val_injective
  · apply Subgroup.card_dvd_of_le
    rintro _ ⟨x, rfl⟩
    have hx := Subgroup.map_centralizer_le_centralizer_image ({g} : Set G) f
    rw [Set.image_singleton] at hx
    exact hx ⟨x.val, x.property, rfl⟩
