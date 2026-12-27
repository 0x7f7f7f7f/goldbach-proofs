import Mathlib

theorem Conjectures.MolsTen.SteinerPackingFourSubsetCountingCertificate : ∀ (α : Type) [DecidableEq α] (P : Finset (Finset α)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → (P.biUnion fun B => B.powersetCard 4).card = 5 * P.card ∧ (∀ Q ∈ P.biUnion fun B => B.powersetCard 4, ∃! B, B ∈ P ∧ Q ⊆ B) ∧ ∑ B ∈ P, (B.powersetCard 3).card = 10 * P.card := by
  intro α _ P hcard hinter
  have hdisj : ∀ B ∈ P, ∀ C ∈ P, B ≠ C →
      Disjoint (B.powersetCard 4) (C.powersetCard 4) := by
    intro B hB C hC hBC
    rw [Finset.disjoint_left]
    intro Q hQB hQC
    obtain ⟨hQsubB, hQcard⟩ := Finset.mem_powersetCard.mp hQB
    obtain ⟨hQsubC, -⟩ := Finset.mem_powersetCard.mp hQC
    have hsub : Q ⊆ B ∩ C := Finset.subset_inter hQsubB hQsubC
    have hle := Finset.card_le_card hsub
    have := hinter B hB C hC hBC
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_biUnion hdisj]
    have : ∑ B ∈ P, (B.powersetCard 4).card = ∑ B ∈ P, 5 := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [Finset.card_powersetCard, hcard B hB]
      decide
    rw [this]; simp [Finset.sum_const, mul_comm]
  · intro Q hQ
    obtain ⟨B, hB, hQB⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨hQsubB, hQcard⟩ := Finset.mem_powersetCard.mp hQB
    refine ⟨B, ⟨hB, hQsubB⟩, ?_⟩
    intro C ⟨hC, hQsubC⟩
    by_contra hne
    have hsub : Q ⊆ C ∩ B := Finset.subset_inter hQsubC hQsubB
    have hle := Finset.card_le_card hsub
    have := hinter C hC B hB hne
    omega
  · have : ∑ B ∈ P, (B.powersetCard 3).card = ∑ B ∈ P, 10 := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [Finset.card_powersetCard, hcard B hB]
      decide
    rw [this]; simp [Finset.sum_const, mul_comm]
