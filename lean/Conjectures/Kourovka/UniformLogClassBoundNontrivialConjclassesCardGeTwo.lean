import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundNontrivialConjclassesCardGeTwo : ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], 2 ≤ Nat.card (ConjClasses G) := by
  intro G _ _ _
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  have hne : ConjClasses.mk a ≠ ConjClasses.mk (1 : G) := by
    intro h
    exact ha (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  haveI : Nontrivial (ConjClasses G) := ⟨ConjClasses.mk a, ConjClasses.mk 1, hne⟩
  exact Finite.one_lt_card
