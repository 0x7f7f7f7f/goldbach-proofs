import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.EighteenLiftLeave : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), ∀ x : Fin 21, x ∉ Y →
      ∀ P : Finset (Finset (Fin 21)), (∀ B ∈ P, B ⊆ Y) →
      let L := (Y.powersetCard 4).filter (fun Q => ∀ B ∈ P, ¬ Q ⊆ B)
      ∀ A : Finset (Finset (Fin 21)), A ⊆ L →
      let D := P ∪ A.image (fun Q => insert x Q)
      let W := (Y.powersetCard 3).filter (fun T => ∀ Q ∈ A, ¬ T ⊆ Q)
      ((insert x Y).powersetCard 4).filter (fun Q => ∀ B ∈ D, ¬ Q ⊆ B) = (L \ A) ∪ W.image (fun T => insert x T)) := by
  classical
  intro Y x hx P hp L A ha D W
  have hs {T Q : Finset (Fin 21)} (ht : T ⊆ Y) (h : T ⊆ insert x Q) : T ⊆ Q := by
    intro a hat
    exact (Finset.mem_insert.mp (h hat)).resolve_left (fun e => hx (e ▸ ht hat))
  ext Q
  rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨⟨hq,hc⟩,hu⟩
    by_cases he : x ∈ Q
    · right
      refine ⟨Q.erase x, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩,
        Finset.insert_erase he⟩
      · intro y hy
        exact (Finset.mem_insert.mp (hq (Finset.mem_erase.mp hy).2)).resolve_left
          (Finset.mem_erase.mp hy).1
      · rw [Finset.card_erase_of_mem he,hc]
      · intro T ht h
        apply hu (insert x T) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
        simpa [Finset.insert_erase he] using (Finset.insert_subset_insert x h)
    · left
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,hc⟩,
        fun B hb => hu B (Finset.mem_union_left _ hb)⟩, ?_⟩
      · intro y hy
        exact (Finset.mem_insert.mp (hq hy)).resolve_left (fun e => he (e ▸ hy))
      · intro h
        exact hu (insert x Q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
          (Finset.subset_insert _ _)
  · rintro (⟨hq, hn⟩|⟨T, ht, rfl⟩)
    · obtain ⟨he,hu⟩ := Finset.mem_filter.mp hq
      obtain ⟨hy, hc⟩ := Finset.mem_powersetCard.mp he
      refine ⟨⟨hy.trans (Finset.subset_insert x _),hc⟩, ?_⟩
      intro B hb sub
      rcases Finset.mem_union.mp hb with h | h
      · exact hu _ h sub
      · obtain ⟨R,hr,rfl⟩ := Finset.mem_image.mp h
        have cr := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (ha hr)).1).2
        exact hn ((Finset.eq_of_subset_of_card_le (hs hy sub) (by omega)).symm ▸ hr)
    · obtain ⟨he,hu⟩ := Finset.mem_filter.mp ht
      obtain ⟨hy,hc⟩ := Finset.mem_powersetCard.mp he
      refine ⟨⟨Finset.insert_subset_insert x hy, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem (fun h => hx (hy h)),hc]
      · intro B hb sub
        rcases Finset.mem_union.mp hb with h | h
        · exact hx (hp B h (sub (Finset.mem_insert_self _ _)))
        · obtain ⟨R,hr,rfl⟩ := Finset.mem_image.mp h
          exact hu R hr (hs hy ((Finset.subset_insert _ _).trans sub))

