import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.FourSubsetCountingBoundCertificate : ∀ (P : Finset (Finset (Fin 21))), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → (∀ Q : Finset (Fin 21), Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ 5 * P.card ≤ 5985 ∧ P.card ≤ 1197 := by
  intro P hcard hinter
  have hunique : ∀ Q : Finset (Fin 21), Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1 := by
    intro Q hQ
    rw [Finset.card_le_one]
    intro B hB C hC
    obtain ⟨hBP, hQB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hCP, hQC⟩ := Finset.mem_filter.mp hC
    by_contra hBC
    have hsub : Q ⊆ B ∩ C := fun w hw => Finset.mem_inter.mpr ⟨hQB hw, hQC hw⟩
    have hle1 : Q.card ≤ (B ∩ C).card := Finset.card_le_card hsub
    have hle2 := hinter B hBP C hCP hBC
    omega
  have hdisj : ∀ B ∈ P, ∀ C ∈ P, B ≠ C →
      Disjoint (B.powersetCard 4) (C.powersetCard 4) := by
    intro B hBP C hCP hBC
    rw [Finset.disjoint_left]
    intro Q hQB hQC
    obtain ⟨hQBsub, hQcard⟩ := Finset.mem_powersetCard.mp hQB
    obtain ⟨hQCsub, -⟩ := Finset.mem_powersetCard.mp hQC
    have hsub : Q ⊆ B ∩ C := fun w hw => Finset.mem_inter.mpr ⟨hQBsub hw, hQCsub hw⟩
    have hle1 : Q.card ≤ (B ∩ C).card := Finset.card_le_card hsub
    have hle2 := hinter B hBP C hCP hBC
    omega
  have hcardS : (P.biUnion fun B => B.powersetCard 4).card = 5 * P.card := by
    rw [Finset.card_biUnion hdisj]
    calc (∑ B ∈ P, (B.powersetCard 4).card) = ∑ _B ∈ P, 5 :=
          Finset.sum_congr rfl fun B hB => by
            rw [Finset.card_powersetCard, hcard B hB]; decide
      _ = 5 * P.card := by rw [Finset.sum_const]; simp [mul_comm]
  have hsubS : (P.biUnion fun B => B.powersetCard 4) ⊆
      Finset.univ.powersetCard 4 := by
    intro Q hQ
    obtain ⟨B, -, hQB⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨-, hQcard⟩ := Finset.mem_powersetCard.mp hQB
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Q, hQcard⟩
  have hle := Finset.card_le_card hsubS
  rw [hcardS, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
  have hchoose : Nat.choose 21 4 = 5985 := by decide
  rw [hchoose] at hle
  exact ⟨hunique, hle, by omega⟩
