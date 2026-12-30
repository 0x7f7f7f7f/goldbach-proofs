import Mathlib

theorem Conjectures.LanglandsBridges.DanusLevelExtensionChoice : (by
  classical
  exact
    ∀ (E Q : Type) [Group E] [Group Q] [TopologicalSpace E] [TopologicalSpace Q]
      (p : E →* Q) (R : Subgroup E) (h : ↥p.ker → ℂ),
      Continuous p →
      (∃ U : Set Q, IsOpen U ∧ 1 ∈ U ∧ ∀ q ∈ R.map p, q ∈ U → q = 1) →
      (∀ U : Set E, IsOpen U → (1 : E) ∈ U →
        ∃ J : Subgroup E, IsOpen (J : Set E) ∧ IsCompact (J : Set E) ∧ (J : Set E) ⊆ U) →
      (∃ L : Subgroup (↥p.ker), IsOpen (L : Set (↥p.ker)) ∧
        ∀ x, ∀ l ∈ L, h (x*l) = h x) →
      ∃ J : Subgroup E, IsOpen (J : Set E) ∧ IsCompact (J : Set E) ∧
        R.map p ⊓ J.map p = ⊥ ∧
        ∀ x j : ↥p.ker, j.val ∈ J → h (x*j) = h x) := by
  intro E Q _ _ _ _ p R h hp ⟨U, hU, h1U, hRU⟩ hJ ⟨L, hL, hLh⟩
  obtain ⟨V, hV, hVL⟩ := isOpen_induced_iff.1 hL
  have hLV : ∀ x : ↥p.ker, x.val ∈ V ↔ x ∈ L := fun x => by
    change x ∈ Subtype.val ⁻¹' V ↔ x ∈ (L : Set _)
    rw [hVL]
  have h1V : (1 : E) ∈ V := (hLV 1).2 L.one_mem
  obtain ⟨J, hJo, hJc, hJs⟩ := hJ (p ⁻¹' U ∩ V) ((hU.preimage hp).inter hV) ⟨by simpa using h1U, h1V⟩
  refine ⟨J, hJo, hJc, ?_, fun x j hj => hLh x j ((hLV j).1 (hJs hj).2)⟩
  rw [eq_bot_iff]
  rintro q ⟨hqR, e, he, rfl⟩
  exact hRU _ hqR (hJs he).1
