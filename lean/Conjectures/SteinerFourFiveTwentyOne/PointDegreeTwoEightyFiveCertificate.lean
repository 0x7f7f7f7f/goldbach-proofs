import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.PointDegreeTwoEightyFiveCertificate : ∀ (P : Finset (Finset (Fin 21))), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → (∀ (x : Fin 21) (Q : Finset (Fin 21)), Q.card = 3 → x ∉ Q → (P.filter fun B => insert x Q ⊆ B).card ≤ 1) ∧ ∀ x : Fin 21, 4 * (P.filter fun B => x ∈ B).card ≤ 1140 ∧ (P.filter fun B => x ∈ B).card ≤ 285 := by
  intro P hcard hinter
  have hunique : ∀ (x : Fin 21) (Q : Finset (Fin 21)), Q.card = 3 → x ∉ Q →
      (P.filter fun B => insert x Q ⊆ B).card ≤ 1 := by
    intro x Q hQ hxQ
    rw [Finset.card_le_one]
    intro B hB C hC
    obtain ⟨hBP, hQB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hCP, hQC⟩ := Finset.mem_filter.mp hC
    by_contra hBC
    have hsub : insert x Q ⊆ B ∩ C := fun w hw => Finset.mem_inter.mpr ⟨hQB hw, hQC hw⟩
    have hle1 : (insert x Q).card ≤ (B ∩ C).card := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hxQ, hQ] at hle1
    have hle2 := hinter B hBP C hCP hBC
    omega
  refine ⟨hunique, ?_⟩
  intro x
  set Px := P.filter fun B => x ∈ B with hPx
  have hdisj : ∀ B ∈ Px, ∀ C ∈ Px, B ≠ C →
      Disjoint ((B.erase x).powersetCard 3) ((C.erase x).powersetCard 3) := by
    intro B hB C hC hBC
    obtain ⟨hBP, hxB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hCP, hxC⟩ := Finset.mem_filter.mp hC
    rw [Finset.disjoint_left]
    intro Q hQB hQC
    obtain ⟨hQBsub, hQcard⟩ := Finset.mem_powersetCard.mp hQB
    obtain ⟨hQCsub, -⟩ := Finset.mem_powersetCard.mp hQC
    have hxQ : x ∉ Q := fun hx => by
      have := hQBsub hx
      simp at this
    have hsub : insert x Q ⊆ B ∩ C := by
      intro w hw
      rw [Finset.mem_insert] at hw
      apply Finset.mem_inter.mpr
      rcases hw with rfl | hw
      · exact ⟨hxB, hxC⟩
      · exact ⟨Finset.mem_of_mem_erase (hQBsub hw), Finset.mem_of_mem_erase (hQCsub hw)⟩
    have hle1 : (insert x Q).card ≤ (B ∩ C).card := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hxQ, hQcard] at hle1
    have hle2 := hinter B hBP C hCP hBC
    omega
  have hcardS : (Px.biUnion fun B => (B.erase x).powersetCard 3).card = 4 * Px.card := by
    rw [Finset.card_biUnion hdisj]
    calc (∑ B ∈ Px, ((B.erase x).powersetCard 3).card) = ∑ _B ∈ Px, 4 :=
          Finset.sum_congr rfl fun B hB => by
            obtain ⟨hBP, hxB⟩ := Finset.mem_filter.mp hB
            rw [Finset.card_powersetCard, Finset.card_erase_of_mem hxB, hcard B hBP]; decide
      _ = 4 * Px.card := by rw [Finset.sum_const]; simp [mul_comm]
  have hsubS : (Px.biUnion fun B => (B.erase x).powersetCard 3) ⊆
      (Finset.univ.erase x).powersetCard 3 := by
    intro Q hQ
    obtain ⟨B, -, hQB⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨hQBsub, hQcard⟩ := Finset.mem_powersetCard.mp hQB
    refine Finset.mem_powersetCard.mpr ⟨?_, hQcard⟩
    intro w hw
    have hwB := hQBsub hw
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwB).1, Finset.mem_univ w⟩
  have hle := Finset.card_le_card hsubS
  rw [hcardS, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, Fintype.card_fin] at hle
  have hchoose : Nat.choose 20 3 = 1140 := by decide
  rw [hchoose] at hle
  exact ⟨hle, by omega⟩
