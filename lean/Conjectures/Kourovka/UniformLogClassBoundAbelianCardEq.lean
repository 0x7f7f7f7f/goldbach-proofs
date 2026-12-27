import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundAbelianCardEq : (∀ (G : Type) [Group G] [Fintype G], (∀ x y : G, x * y = y * x) → Nat.card (ConjClasses G) = Nat.card G) := by
  intro G _ _ h
  symm
  apply Nat.card_congr
  exact Equiv.ofBijective (ConjClasses.mk : G → ConjClasses G) ⟨fun x y e => by
    obtain ⟨u,t⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp e
    exact mul_right_cancel ((h x u.val).trans t), fun y => ⟨y.out,Quotient.out_eq _⟩⟩
