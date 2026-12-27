import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.PairTripleQuadDegreeCertificate : ∀ (P : Finset (Finset (Fin 21))), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → (∀ x y : Fin 21, x ≠ y → 3 * (P.filter fun B => x ∈ B ∧ y ∈ B).card ≤ 171 ∧ (P.filter fun B => x ∈ B ∧ y ∈ B).card ≤ 57) ∧ (∀ Q : Finset (Fin 21), Q.card = 3 → 2 * (P.filter fun B => Q ⊆ B).card ≤ 18 ∧ (P.filter fun B => Q ⊆ B).card ≤ 9) ∧ (∀ Q : Finset (Fin 21), Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ Nat.choose 19 2 = 171 ∧ Nat.choose 20 3 = 1140 := by
  intro P hcard hinter
  have hquad : ∀ Q : Finset (Fin 21), Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1 := by
    intro Q hQ
    rw [Finset.card_le_one]
    intro B hB C hC
    obtain ⟨hBP, hQB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hCP, hQC⟩ := Finset.mem_filter.mp hC
    by_contra hBC
    have hsub : Q ⊆ B ∩ C := fun w hw => Finset.mem_inter.mpr ⟨hQB hw, hQC hw⟩
    have hle1 : Q.card ≤ (B ∩ C).card := Finset.card_le_card hsub
    rw [hQ] at hle1
    have hle2 := hinter B hBP C hCP hBC
    omega
  have hpair : ∀ x y : Fin 21, x ≠ y →
      3 * (P.filter fun B => x ∈ B ∧ y ∈ B).card ≤ 171 ∧
      (P.filter fun B => x ∈ B ∧ y ∈ B).card ≤ 57 := by
    intro x y hxy
    set Px := P.filter fun B => x ∈ B ∧ y ∈ B with hPx
    have hdisj : ∀ B ∈ Px, ∀ C ∈ Px, B ≠ C →
        Disjoint (((B.erase x).erase y).powersetCard 2)
          (((C.erase x).erase y).powersetCard 2) := by
      intro B hB C hC hBC
      obtain ⟨hBP, hxB, hyB⟩ := Finset.mem_filter.mp hB
      obtain ⟨hCP, hxC, hyC⟩ := Finset.mem_filter.mp hC
      rw [Finset.disjoint_left]
      intro Q hQB hQC
      obtain ⟨hQBsub, hQcard⟩ := Finset.mem_powersetCard.mp hQB
      obtain ⟨hQCsub, -⟩ := Finset.mem_powersetCard.mp hQC
      have hxQ : x ∉ Q := fun hx => (Finset.mem_erase.mp (Finset.mem_erase.mp (hQBsub hx)).2).1 rfl
      have hyQ : y ∉ Q := fun hy => (Finset.mem_erase.mp (hQBsub hy)).1 rfl
      have hsub : insert x (insert y Q) ⊆ B ∩ C := by
        intro w hw
        rw [Finset.mem_insert, Finset.mem_insert] at hw
        apply Finset.mem_inter.mpr
        rcases hw with rfl | rfl | hw
        · exact ⟨hxB, hxC⟩
        · exact ⟨hyB, hyC⟩
        · exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hQBsub hw)),
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hQCsub hw))⟩
      have hle1 : (insert x (insert y Q)).card ≤ (B ∩ C).card := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxQ]),
        Finset.card_insert_of_notMem hyQ, hQcard] at hle1
      have hle2 := hinter B hBP C hCP hBC
      omega
    have hcardS : (Px.biUnion fun B => ((B.erase x).erase y).powersetCard 2).card =
        3 * Px.card := by
      rw [Finset.card_biUnion hdisj]
      calc (∑ B ∈ Px, (((B.erase x).erase y).powersetCard 2).card) = ∑ _B ∈ Px, 3 :=
            Finset.sum_congr rfl fun B hB => by
              obtain ⟨hBP, hxB, hyB⟩ := Finset.mem_filter.mp hB
              rw [Finset.card_powersetCard,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyB⟩),
                Finset.card_erase_of_mem hxB, hcard B hBP]; decide
        _ = 3 * Px.card := by rw [Finset.sum_const]; simp [mul_comm]
    have hsubS : (Px.biUnion fun B => ((B.erase x).erase y).powersetCard 2) ⊆
        ((Finset.univ.erase x).erase y).powersetCard 2 := by
      intro Q hQ
      obtain ⟨B, -, hQB⟩ := Finset.mem_biUnion.mp hQ
      obtain ⟨hQBsub, hQcard⟩ := Finset.mem_powersetCard.mp hQB
      refine Finset.mem_powersetCard.mpr ⟨?_, hQcard⟩
      intro w hw
      have hwB := hQBsub hw
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwB).1,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hwB)).1,
          Finset.mem_univ w⟩⟩
    have hle := Finset.card_le_card hsubS
    rw [hcardS, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hle
    have hchoose : Nat.choose 19 2 = 171 := by decide
    rw [hchoose] at hle
    exact ⟨hle, by omega⟩
  have htriple : ∀ Q : Finset (Fin 21), Q.card = 3 →
      2 * (P.filter fun B => Q ⊆ B).card ≤ 18 ∧ (P.filter fun B => Q ⊆ B).card ≤ 9 := by
    intro Q hQ
    set Px := P.filter fun B => Q ⊆ B with hPx
    have hdisj : ∀ B ∈ Px, ∀ C ∈ Px, B ≠ C → Disjoint (B \ Q) (C \ Q) := by
      intro B hB C hC hBC
      obtain ⟨hBP, hQB⟩ := Finset.mem_filter.mp hB
      obtain ⟨hCP, hQC⟩ := Finset.mem_filter.mp hC
      rw [Finset.disjoint_left]
      intro w hwB hwC
      obtain ⟨hwBmem, hwQ⟩ := Finset.mem_sdiff.mp hwB
      obtain ⟨hwCmem, -⟩ := Finset.mem_sdiff.mp hwC
      have hsub : insert w Q ⊆ B ∩ C := by
        intro v hv
        rw [Finset.mem_insert] at hv
        apply Finset.mem_inter.mpr
        rcases hv with rfl | hv
        · exact ⟨hwBmem, hwCmem⟩
        · exact ⟨hQB hv, hQC hv⟩
      have hle1 : (insert w Q).card ≤ (B ∩ C).card := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hwQ, hQ] at hle1
      have hle2 := hinter B hBP C hCP hBC
      omega
    have hcardS : (Px.biUnion fun B => B \ Q).card = 2 * Px.card := by
      rw [Finset.card_biUnion hdisj]
      calc (∑ B ∈ Px, (B \ Q).card) = ∑ _B ∈ Px, 2 :=
            Finset.sum_congr rfl fun B hB => by
              obtain ⟨hBP, hQB⟩ := Finset.mem_filter.mp hB
              rw [Finset.card_sdiff_of_subset hQB, hcard B hBP, hQ]
        _ = 2 * Px.card := by rw [Finset.sum_const]; simp [mul_comm]
    have hsubS : (Px.biUnion fun B => B \ Q) ⊆ Finset.univ \ Q := by
      intro w hw
      obtain ⟨B, -, hwB⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, (Finset.mem_sdiff.mp hwB).2⟩
    have hle := Finset.card_le_card hsubS
    rw [hcardS, Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ,
      Fintype.card_fin, hQ] at hle
    exact ⟨hle, by omega⟩
  exact ⟨hpair, htriple, hquad, by decide, by decide⟩
