import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundTwoLeCard : (∀ (G : Type) [Group G] [Finite G] [Nontrivial G], 2 ≤ Nat.card (ConjClasses G)) := by
  intro G _ _ _
  classical
  obtain ⟨x,n⟩ := exists_ne (1 : G)
  letI : Nontrivial (ConjClasses G) := ⟨⟨ConjClasses.mk x, ConjClasses.mk 1,fun e => by
    obtain ⟨v,h⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp e
    exact n (mul_left_cancel (show v.val * x = v.val * 1 by rw [show v.val * x = 1 * v.val from h];simp))⟩⟩
  letI := Fintype.ofFinite (ConjClasses G)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card
