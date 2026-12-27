import Mathlib

theorem Conjectures.PaperProblems.MarkelQuotientClassPreimageCard : (∀ (G : Type) [Group G] [Fintype G] (N : Subgroup G) [N.Normal] (g : G), Nat.card {u : G // IsConj (QuotientGroup.mk' N u) (QuotientGroup.mk' N g)} = Nat.card N * Nat.card {y : G ⧸ N // IsConj y (QuotientGroup.mk' N g)}) := by
  intro G _ _ N _ g
  let e : G ≃ (G ⧸ N) × N := Subgroup.groupEquivQuotientProdSubgroup
  let P := fun y : G ⧸ N => IsConj y (QuotientGroup.mk' N g)
  have h (u : G) : (e u).1 = QuotientGroup.mk' N u := rfl
  let a : {u : G // P (QuotientGroup.mk' N u)} ≃ {v : (G ⧸ N) × N // P v.1} :=
    e.subtypeEquiv (fun u => by change P (QuotientGroup.mk' N u) ↔ P (e u).1; rw [h])
  let b : {v : (G ⧸ N) × N // P v.1} ≃ N × {y : G ⧸ N // P y} :=
    { toFun := fun v => (v.1.2, ⟨v.1.1, v.2⟩)
      invFun := fun w => ⟨(w.2.1,w.1), w.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_prod]
  exact Nat.card_congr (a.trans b)
