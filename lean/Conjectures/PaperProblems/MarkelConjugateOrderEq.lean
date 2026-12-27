import Mathlib

theorem Conjectures.PaperProblems.MarkelConjugateOrderEq : (∀ (G : Type) [Group G] (x y : G), IsConj x y → orderOf x = orderOf y) := by
  rintro G _ x y ⟨u,h⟩
  exact SemiconjBy.orderOf_eq _ h
