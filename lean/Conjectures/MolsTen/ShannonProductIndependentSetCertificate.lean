import Mathlib

theorem Conjectures.MolsTen.ShannonProductIndependentSetCertificate : (∀ (α : Type) (R : α → α → Prop) (I J : Finset α), (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ R a b) → (∀ a ∈ J, ∀ b ∈ J, a ≠ b → ¬ R a b) → (I ×ˢ J).card = I.card * J.card ∧ (∀ p ∈ I ×ˢ J, ∀ q ∈ I ×ˢ J, p ≠ q → ¬ ((p.1 = q.1 ∨ R p.1 q.1) ∧ (p.2 = q.2 ∨ R p.2 q.2))) ∧ (∀ a ∈ I, ∀ b ∈ J, (a, b) ∈ I ×ˢ J)) := by
  intro α R I J hI hJ
  refine ⟨Finset.card_product _ _, ?_, fun a ha b hb => Finset.mem_product.mpr ⟨ha,hb⟩⟩
  intro p hp q hq hne hr
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
  obtain ⟨hq₁,hq₂⟩ := Finset.mem_product.mp hq
  apply hne
  apply Prod.ext
  · exact hr.1.elim id fun h => Classical.byContradiction fun hh => hI _ hp₁ _ hq₁ hh h
  · exact hr.2.elim id fun h => Classical.byContradiction fun hh => hJ _ hp₂ _ hq₂ hh h
