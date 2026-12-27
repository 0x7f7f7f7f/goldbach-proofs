import Mathlib

theorem Conjectures.ZeroErrorCodes.MaximalIndependentExtensionCertificate : (∀ (α : Type) [DecidableEq α] [Fintype α] (R : α → α → Prop) (K : Finset α), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ R a b) → ∃ M : Finset α, K ⊆ M ∧ (∀ a ∈ M, ∀ b ∈ M, a ≠ b → ¬ R a b) ∧ K.card ≤ M.card ∧ ∀ a ∉ M, ∃ b ∈ M, b ≠ a ∧ (R a b ∨ R b a)) := by
  classical
  intro α _ _ R K h
  let P := fun M : Finset α => K ⊆ M ∧ ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ¬ R a b
  obtain ⟨M,u,v⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card ⟨K,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.refl _,h⟩⟩
  obtain ⟨k,t⟩ := (Finset.mem_filter.mp u).2
  refine ⟨M,k,t,Finset.card_le_card k,?_⟩
  intro a ha
  by_contra! n
  have z := v (insert a M) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k.trans (Finset.subset_insert _ _),by
    intro x hx y hy ne
    rw [Finset.mem_insert] at hx hy; rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · contradiction
    · exact (n _ hy ne.symm).1
    · exact (n _ hx ne).2
    · exact t _ hx _ hy ne⟩)
  rw [Finset.card_insert_of_notMem ha] at z
  omega
