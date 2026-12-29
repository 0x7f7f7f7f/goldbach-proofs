import Mathlib

theorem Conjectures.Goldbach.RoughShiftOverlapEnergy : (by
  classical
  exact ∀ A B : Finset ℕ,
    (∑ a ∈ A, ∑ b ∈ A.erase a,
      ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card) + A.card * B.card
    = ∑ p ∈ A ×ˢ B, ((A ×ˢ B).filter (fun q => q.1 + q.2 = p.1 + p.2)).card) := by
  classical
  intro A B
  have hdiag : ∀ a : ℕ,
      ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + a)).card = B.card := by
    intro a
    have hset : (B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + a)
        = B.image (fun u => (u, u)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, _⟩, h⟩
        exact ⟨u, hu, rfl, by omega⟩
      · rintro ⟨w, hw, rfl, rfl⟩
        exact ⟨⟨hw, hw⟩, rfl⟩
    rw [hset]
    exact Finset.card_image_of_injective B (fun x y h => (Prod.ext_iff.mp h).1)
  have hsplit :
      (∑ a ∈ A, ∑ b ∈ A,
        ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card)
      = (∑ a ∈ A, ∑ b ∈ A.erase a,
          ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card)
        + A.card * B.card := by
    calc (∑ a ∈ A, ∑ b ∈ A,
            ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card)
        = ∑ a ∈ A, ((∑ b ∈ A.erase a,
            ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card) + B.card) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [← Finset.add_sum_erase A _ ha, hdiag a, Nat.add_comm]
      _ = (∑ a ∈ A, ∑ b ∈ A.erase a,
            ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card)
          + ∑ _a ∈ A, B.card := Finset.sum_add_distrib
      _ = (∑ a ∈ A, ∑ b ∈ A.erase a,
            ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card)
          + A.card * B.card := by
          rw [Finset.sum_const, smul_eq_mul]
  have henergy :
      (∑ a ∈ A, ∑ b ∈ A,
        ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card)
      = ∑ p ∈ A ×ˢ B, ((A ×ˢ B).filter (fun q => q.1 + q.2 = p.1 + p.2)).card := by
    have step1 :
        (∑ a ∈ A, ∑ b ∈ A,
          ((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card)
        = ∑ a ∈ A, ∑ u ∈ B, ∑ b ∈ A, ∑ v ∈ B,
            (if u + a = v + b then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      trans ∑ b ∈ A, ∑ u ∈ B, ∑ v ∈ B, (if u + a = v + b then 1 else 0)
      · apply Finset.sum_congr rfl
        intro b _
        rw [Finset.card_filter, Finset.sum_product]
      · exact Finset.sum_comm
    have step2 :
        (∑ p ∈ A ×ˢ B, ((A ×ˢ B).filter (fun q => q.1 + q.2 = p.1 + p.2)).card)
        = ∑ a ∈ A, ∑ u ∈ B, ∑ b ∈ A, ∑ v ∈ B,
            (if u + a = v + b then 1 else 0) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro v _
      have hiff : (b + v = a + u) ↔ (u + a = v + b) := by omega
      simp [hiff]
    rw [step1, step2]
  rw [← hsplit, henergy]
