import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundIdentityClassCard : (∀ (G : Type) [Group G], Nat.card (ConjClasses.mk (1 : G)).carrier = 1) := by
  intro G _
  have u : (ConjClasses.mk (1:G)).carrier = {1} := by
    ext y
    change IsConj 1 y ↔ y = 1
    constructor
    · rintro ⟨v,w⟩; exact mul_right_cancel (show y * v.val = 1 * v.val by rw [← show v.val * 1 = y * v.val from w]; simp)
    · rintro rfl; exact IsConj.refl _
  rw [u]
  simp
