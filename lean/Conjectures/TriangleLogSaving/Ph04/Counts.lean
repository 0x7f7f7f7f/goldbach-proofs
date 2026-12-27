import Conjectures.TriangleLogSaving.Ph04.Probes

namespace F.FourEdits
open Finset Cup Cup.PB06

/-- A choice of one covering row for each probe. The coverage requirement alone
    forces six particular assignments to exhaust the zero labels. -/
theorem outside {S : Finset ℕ} (r : ready S) (size : S.card = 15)
    (low : 9 ≤ (nz S).card) (laws : ∀ i ∈ S, Rule i) :
    4 ≤ (S \ masterIx).card := by
  choose! f hf using r.2
  have sa : ∀ t ∈ anchors, t < 784 := by decide
  have sd : ∀ t ∈ demands, t < 784 := by decide
  have ha (t : ℕ) (ht : t ∈ anchors) : t ∈ serves anchors (f t) :=
    mem_filter.mpr ⟨ht, (hf t (sa t ht)).2⟩
  have hd (t : ℕ) (ht : t ∈ demands) : t ∈ serves demands (f t) :=
    mem_filter.mpr ⟨ht, (hf t (sd t ht)).2⟩
  have injA : Set.InjOn f (↑anchors : Set ℕ) := by
    intro t ht u hu he
    apply card_le_one.mp (laws _ (hf t (sa t ht)).1).1 t (ha t ht) u
    rw [he]
    exact ha u hu
  have sent : anchors.image f ⊆ S \ nz S := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    have hS := (hf t (sa t ht)).1
    refine mem_sdiff.mpr ⟨hS, fun h => ?_⟩
    exact (mem_filter.mp h).2 ((laws _ hS).2.1 (card_pos.mpr ⟨t, ha t ht⟩))
  have exhausted : anchors.image f = S \ nz S := by
    apply eq_of_subset_of_card_le sent
    rw [card_image_of_injOn injA, show anchors.card = 6 by decide,
      card_sdiff_of_subset (show nz S ⊆ S from filter_subset _ _)]
    omega
  have useful (i : ℕ) (hi : i ∈ S) : tag i ≠ 0 ∨ 0 < (serves anchors i).card := by
    by_cases hit : i ∈ nz S
    · exact Or.inl (mem_filter.mp hit).2
    have hi' : i ∈ anchors.image f := exhausted.symm ▸ mem_sdiff.mpr ⟨hi,hit⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi'
    exact Or.inr (card_pos.mpr ⟨t,ha t ht⟩)
  have cut (t : ℕ) (ht : t ∈ demands) :
      f t ∉ masterIx ∧ (serves demands (f t)).card ≤ 1 := by
    have hS := (hf t (sd t ht)).1
    exact (laws _ hS).2.2 (useful _ hS) (card_pos.mpr ⟨t,hd t ht⟩)
  have injD : Set.InjOn f (↑demands : Set ℕ) := by
    intro t ht u hu he
    apply card_le_one.mp (cut t ht).2 t (hd t ht) u
    rw [he]
    exact hd u hu
  have sub : demands.image f ⊆ S \ masterIx := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    exact mem_sdiff.mpr ⟨(hf t (sd t ht)).1,(cut t ht).1⟩
  have lower := card_le_card sub
  rwa [card_image_of_injOn injD, show demands.card = 4 by decide] at lower

end F.FourEdits
