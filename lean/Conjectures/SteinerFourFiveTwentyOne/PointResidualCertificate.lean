import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.PointResidualCertificate : ∀ (α : Type) [DecidableEq α] (P : Finset (Finset α)) (x : α), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → (∀ D ∈ (P.filter fun B => x ∈ B).image (fun B => B.erase x), D.card = 4 ∧ x ∉ D) ∧ (∀ D ∈ (P.filter fun B => x ∈ B).image (fun B => B.erase x), ∀ E ∈ (P.filter fun B => x ∈ B).image (fun B => B.erase x), D ≠ E → (D ∩ E).card ≤ 2) ∧ ((P.filter fun B => x ∈ B).image (fun B => B.erase x)).card = (P.filter fun B => x ∈ B).card ∧ (∀ Q : Finset α, Q.card = 3 → x ∉ Q → (((P.filter fun B => x ∈ B).image (fun B => B.erase x)).filter fun D => Q ⊆ D).card ≤ 1) := by
  intro α _ P x hcard hinter
  have hmem : ∀ D : Finset α, D ∈ (P.filter fun B => x ∈ B).image (fun B => B.erase x) →
      ∃ B ∈ P, x ∈ B ∧ B.erase x = D := by
    intro D hD
    obtain ⟨B, hB, hBD⟩ := Finset.mem_image.mp hD
    obtain ⟨hBP, hxB⟩ := Finset.mem_filter.mp hB
    exact ⟨B, hBP, hxB, hBD⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨B, hBP, hxB, rfl⟩ := hmem D hD
    constructor
    · rw [Finset.card_erase_of_mem hxB, hcard B hBP]
    · simp
  · intro D hD E hE hDE
    obtain ⟨B, hBP, hxB, rfl⟩ := hmem D hD
    obtain ⟨C, hCP, hxC, rfl⟩ := hmem E hE
    have hBC : B ≠ C := fun h => hDE (by rw [h])
    have hset : B.erase x ∩ C.erase x = (B ∩ C).erase x := by
      ext y
      simp [Finset.mem_erase, Finset.mem_inter, and_assoc, and_left_comm, and_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hxB, hxC⟩)]
    have hle := hinter B hBP C hCP hBC
    omega
  · apply Finset.card_image_of_injOn
    intro B hB C hC h
    obtain ⟨hBP, hxB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hCP, hxC⟩ := Finset.mem_filter.mp hC
    ext y
    by_cases hy : y = x
    · subst hy
      simp [hxB, hxC]
    · have h1 : y ∈ B ↔ y ∈ B.erase x := by
        rw [Finset.mem_erase]
        exact ⟨fun hyB => ⟨hy, hyB⟩, fun h => h.2⟩
      have h2 : y ∈ C ↔ y ∈ C.erase x := by
        rw [Finset.mem_erase]
        exact ⟨fun hyC => ⟨hy, hyC⟩, fun h => h.2⟩
      have h' : B.erase x = C.erase x := h
      rw [h1, h2, h']
  · intro Q hQcard hxQ
    rw [Finset.card_le_one]
    intro D hD E hE
    obtain ⟨hD', hQD⟩ := Finset.mem_filter.mp hD
    obtain ⟨hE', hQE⟩ := Finset.mem_filter.mp hE
    obtain ⟨B, hBP, hxB, rfl⟩ := hmem D hD'
    obtain ⟨C, hCP, hxC, rfl⟩ := hmem E hE'
    by_contra hne
    have hBC : B ≠ C := fun h => hne (by rw [h])
    have hsub : insert x Q ⊆ B ∩ C := by
      intro y hy
      rw [Finset.mem_insert] at hy
      rw [Finset.mem_inter]
      rcases hy with rfl | hyQ
      · exact ⟨hxB, hxC⟩
      · exact ⟨Finset.mem_of_mem_erase (hQD hyQ), Finset.mem_of_mem_erase (hQE hyQ)⟩
    have hle1 : (insert x Q).card ≤ (B ∩ C).card := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hxQ, hQcard] at hle1
    have hle2 := hinter B hBP C hCP hBC
    omega
