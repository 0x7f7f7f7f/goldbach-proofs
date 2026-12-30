import Mathlib

theorem Conjectures.LanglandsBridges.DanusSplitLoopOrbitClosure : (by
  classical
  exact
    ∀ (J Y X : Type) [Group J] [TopologicalSpace Y] [TopologicalSpace X]
      [MulAction J Y] (G K T : Subgroup J) (ι : X → Y) (x : X),
      Topology.IsClosedEmbedding ι →
      (∀ j ∈ K, ∃ g ∈ G ⊓ K, ∃ t ∈ T, j = g*t) →
      (∀ t ∈ T, t • ι x = ι x) →
      (∀ g ∈ G ⊓ K, g • ι x ∈ Set.range ι) →
      let S := {y : X | ∃ g ∈ G ⊓ K, ι y = g • ι x}
      let U := {y : Y | ∃ j ∈ K, y = j • ι x}
      ι '' S = U ∧ ι '' closure S = closure U ∧
        ∀ y ∈ closure U, ∃! w ∈ closure S, ι w = y) := by
  intro J Y X _ _ _ _ G K T ι x hi h ht hg S U
  have he : ι '' S = U := by
    ext y
    constructor
    · rintro ⟨w,⟨g,hg',e⟩,rfl⟩
      exact ⟨g,hg'.2,e⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨g,hg',t,ht',rfl⟩ := h j hj
      rw [mul_smul,ht t ht']
      obtain ⟨w,hw⟩ := hg g hg'
      exact ⟨w,⟨g,hg',hw⟩,hw⟩
  have hc : ι '' closure S = closure U := by
    rw [← he]
    exact Set.Subset.antisymm (image_closure_subset_closure_image hi.continuous) (closure_minimal (Set.image_mono subset_closure) (hi.isClosedMap _ isClosed_closure))
  refine ⟨he,hc,?_⟩
  intro y hy
  rw [← hc] at hy
  obtain ⟨w,hw,rfl⟩ := hy
  exact ⟨w,⟨hw,rfl⟩,fun z hz => hi.injective hz.2⟩
