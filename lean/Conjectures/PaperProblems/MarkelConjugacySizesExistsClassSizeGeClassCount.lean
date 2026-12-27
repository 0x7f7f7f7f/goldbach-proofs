import Mathlib

theorem Conjectures.PaperProblems.MarkelConjugacySizesExistsClassSizeGeClassCount : ∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∃ c : ConjClasses G, Nat.card (ConjClasses G) ≤ Nat.card c.carrier := by
  intro G _ _ hdist
  classical
  haveI : Fintype (ConjClasses G) := Fintype.ofFinite _
  by_contra hcon
  push_neg at hcon
  set f : ConjClasses G → ℕ := fun c => Nat.card c.carrier with hf
  have hinj : Function.Injective f := fun c d h => hdist c d h
  have hpos : ∀ c : ConjClasses G, 0 < f c := by
    intro c
    obtain ⟨g, hg⟩ := ConjClasses.mk_surjective c
    have hmem : g ∈ c.carrier := by
      rw [ConjClasses.mem_carrier_iff_mk_eq]
      exact hg
    haveI : Nonempty c.carrier := ⟨⟨g, hmem⟩⟩
    exact Nat.card_pos
  have hsub : Finset.univ.image f ⊆
      Finset.Icc 1 (Nat.card (ConjClasses G) - 1) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨c, _, rfl⟩ := hv
    rw [Finset.mem_Icc]
    have hlt : f c < Nat.card (ConjClasses G) := hcon c
    have hp := hpos c
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_Icc] at hcard
  haveI : Nonempty (ConjClasses G) := ⟨ConjClasses.mk 1⟩
  have hkpos : 0 < Nat.card (ConjClasses G) := Nat.card_pos
  omega
