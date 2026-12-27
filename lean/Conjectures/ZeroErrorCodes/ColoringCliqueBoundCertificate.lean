import Mathlib

theorem Conjectures.ZeroErrorCodes.ColoringCliqueBoundCertificate : (∀ (α : Type) [DecidableEq α] [Fintype α] (R : α → α → Prop) (k : ℕ) (c : α → Fin k), (∀ a b : α, a ≠ b → R a b → c a ≠ c b) → ∀ K : Finset α, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → R a b) → K.card ≤ k ∧ Function.Injective (fun a : K => c a.1) ∧ (∑ i : Fin k, (Finset.univ.filter fun a => c a = i).card) = Fintype.card α ∧ ∀ i : Fin k, ∀ a ∈ Finset.univ.filter (fun a => c a = i), ∀ b ∈ Finset.univ.filter (fun a => c a = i), a ≠ b → ¬ R a b) := by
  intro α _ _ R k c h K t
  have f : Function.Injective (fun a : K => c a.1) := by
    intro a b e
    apply Subtype.ext
    exact Classical.byContradiction fun n => h _ _ n (t _ a.2 _ b.2 n) e
  refine ⟨by simpa using Fintype.card_le_of_injective _ f,f,?_,?_⟩
  · simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  · intro i a ha b hb n r
    exact h a b n r (((Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2.symm)
