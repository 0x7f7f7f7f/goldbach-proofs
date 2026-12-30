import Mathlib

theorem Conjectures.LanglandsBridges.DanusShrinkBadLevel : (by
  classical
  exact
    ∀ (A B V : Type) [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
      [IsTopologicalGroup A] [IsTopologicalGroup B]
      [AddCommGroup V] [Module ℂ V] (P : Subgroup (A × B)) (K : Subgroup A)
      (τ : Representation ℂ (↥P) V) (v : V),
      IsCompact (K : Set A) → IsClosed (P : Set (A × B)) →
      (∀ U : Set B, IsOpen U → (1 : B) ∈ U →
        ∃ L : Subgroup B, IsOpen (L : Set B) ∧ IsCompact (L : Set B) ∧ (L : Set B) ⊆ U) →
      IsLocallyConstant (fun p : ↥P => τ p v) →
      (∀ p : ↥P, p.val.1 ∈ K → p.val.2 = 1 → τ p v = v) →
      ∃ L : Subgroup B, IsOpen (L : Set B) ∧ IsCompact (L : Set B) ∧
        ∀ p : ↥P, p.val.1 ∈ K → p.val.2 ∈ L → τ p v = v) := by
  classical
  intro A B V _ _ _ _ _ _ _ _ P K τ v hK hP hnbhd hloc hfix
  let badP : Set ↥P := {p : ↥P | τ p v ≠ v}
  have hbadP_closed : IsClosed badP := by
    change IsClosed (((fun p : ↥P => τ p v) ⁻¹' {v})ᶜ)
    exact (hloc {v}).isClosed_compl
  let bad : Set (A × B) := Subtype.val '' badP
  have hbad_closed : IsClosed bad := hP.isClosedMap_subtype_val badP hbadP_closed
  let W : Set (A × B) := badᶜ
  have hW_open : IsOpen W := hbad_closed.isOpen_compl
  have hsub : (K : Set A) ×ˢ ({(1 : B)} : Set B) ⊆ W := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨p, hp, hpeq⟩
    simp only [Set.mem_singleton_iff] at hb
    subst hb
    have h1 : p.val.1 = a := congrArg Prod.fst hpeq
    have h2 : p.val.2 = 1 := congrArg Prod.snd hpeq
    exact hp (hfix p (h1 ▸ ha) h2)
  obtain ⟨U₁, U₂, hU₁, hU₂, hKU₁, h1U₂, hprod⟩ :=
    generalized_tube_lemma hK isCompact_singleton hW_open hsub
  obtain ⟨L, hLopen, hLcomp, hLU₂⟩ :=
    hnbhd U₂ hU₂ (h1U₂ (Set.mem_singleton (1 : B)))
  refine ⟨L, hLopen, hLcomp, fun p hpK hpL => ?_⟩
  by_contra hne
  exact hprod ⟨hKU₁ hpK, hLU₂ hpL⟩ ⟨p, hne, rfl⟩
