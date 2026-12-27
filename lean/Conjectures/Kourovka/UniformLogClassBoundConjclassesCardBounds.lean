import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundConjclassesCardBounds : ∀ (G : Type) [Group G] [Fintype G], 1 ≤ Nat.card (ConjClasses G) ∧ Nat.card (ConjClasses G) ≤ Nat.card G := by
  intro G _ _
  classical
  haveI : Fintype (ConjClasses G) := Fintype.ofFinite _
  haveI : Nonempty (ConjClasses G) := ⟨ConjClasses.mk (1 : G)⟩
  choose rep hrep using fun c : ConjClasses G => ConjClasses.exists_rep c
  have hrep_inj : Function.Injective rep := by
    intro c e hce
    rw [← hrep c, ← hrep e, hce]
  refine ⟨Nat.card_pos, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective _ hrep_inj
