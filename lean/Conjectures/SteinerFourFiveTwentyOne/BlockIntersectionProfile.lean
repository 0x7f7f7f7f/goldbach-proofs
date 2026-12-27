import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.BlockIntersectionProfile : (∀ (α : Type) [DecidableEq α] (P : Finset (Finset α)) (B0 : Finset α), B0 ∈ P → (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → (∑ B ∈ P.erase B0, (B ∩ B0).card) = ∑ x ∈ B0, ((P.filter fun B => x ∈ B).card - 1) ∧ (∑ B ∈ P.erase B0, ((B ∩ B0).powersetCard 2).card) = ∑ Q ∈ B0.powersetCard 2, ((P.filter fun B => Q ⊆ B).card - 1) ∧ ∀ B ∈ P.erase B0, (B ∩ B0).card ≤ 3) := by
  intro α _ P b hb _ h
  have dbl {β : Type} (X : Finset β) (R : β → Finset α → Prop) [∀ x, DecidablePred (R x)]
      (all : ∀ x ∈ X, R x b) :
      (∑ a ∈ P.erase b, (X.filter fun x => R x a).card) =
        ∑ x ∈ X, ((P.filter (R x)).card - 1) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.card_filter, ← Finset.card_filter]
    have t : (P.erase b).filter (R x) = (P.filter (R x)).erase b := by ext; simp [and_assoc]
    rw [t, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb,all x hx⟩)]
  refine ⟨?_,?_,?_⟩
  · rw [← dbl b (fun x a => x ∈ a) (fun _ h => h)]
    exact Finset.sum_congr rfl fun a _ => congrArg Finset.card (by ext; simp [and_comm])
  · rw [← dbl (b.powersetCard 2) (fun Q a => Q ⊆ a)
        (fun _ h => (Finset.mem_powersetCard.mp h).1)]
    apply Finset.sum_congr rfl
    intro a _
    apply congrArg Finset.card
    ext Q
    simp only [Finset.mem_powersetCard,Finset.mem_filter,Finset.subset_inter_iff]
    tauto
  · intro a ha
    exact h a (Finset.mem_erase.mp ha).2 b hb (Finset.mem_erase.mp ha).1
