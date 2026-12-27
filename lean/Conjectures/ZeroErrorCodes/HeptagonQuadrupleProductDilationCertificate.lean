import Mathlib

theorem Conjectures.ZeroErrorCodes.HeptagonQuadrupleProductDilationCertificate : (∀ {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (closeA : α → α → Prop) (closeB : β → β → Prop) (closeC : γ → γ → Prop) (closeD : δ → δ → Prop) (K : Finset α) (L : Finset β) (M : Finset γ) (N : Finset δ), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ closeA a b) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ closeB a b) → (∀ a ∈ M, ∀ b ∈ M, a ≠ b → ¬ closeC a b) → (∀ a ∈ N, ∀ b ∈ N, a ≠ b → ¬ closeD a b) → (((K ×ˢ L) ×ˢ M) ×ˢ N).card = K.card * L.card * M.card * N.card ∧ ∀ a ∈ ((K ×ˢ L) ×ˢ M) ×ˢ N, ∀ b ∈ ((K ×ˢ L) ×ˢ M) ×ˢ N, a ≠ b → ¬ (((closeA a.1.1.1 b.1.1.1 ∧ closeB a.1.1.2 b.1.1.2) ∧ closeC a.1.2 b.1.2) ∧ closeD a.2 b.2))∧(∀ {α : Type} [AddCommGroup α] [Fintype α] [DecidableEq α] (close : α → α → Prop), (∀ a b v w : α, b + w = a + v → close v w → close a b) → ∀ K S : Finset α, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ close a b) → (∀ v ∈ S, ∀ w ∈ S, close v w) → (∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (K.image fun x => x + v) (K.image fun x => x + w)) ∧ S.card * K.card ≤ Fintype.card α)∧(∀ p q : ZMod 7, (3 * (q - p) ∈ ({0, 3, 4} : Finset (ZMod 7)) ↔ q - p ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (4 * (q - p) ∈ ({0, 3, 4} : Finset (ZMod 7)) ↔ q - p ∈ ({0, 1, 6} : Finset (ZMod 7))))∧(∃ K : Finset ((((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))), 1000000≤K.card∧∀ a∈K, ∀ b∈K, a≠b→¬ (((((b.1.1.1.1-a.1.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.1.2-a.1.1.1.2∈({0,1,6} : Finset _)))∧((b.1.1.2.1-a.1.1.2.1∈({0,1,6} : Finset _))∧(b.1.1.2.2-a.1.1.2.2∈({0,1,6} : Finset _))))∧((b.1.2.1-a.1.2.1∈({0,1,6} : Finset _))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧((b.2.2.1-a.2.2.1∈({0,1,6} : Finset _))∧(b.2.2.2-a.2.2.2∈({0,1,6} : Finset _))))))∧(∀ K : Finset ((((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))), (∀ a∈K, ∀ b∈K, a≠b→¬ (((((b.1.1.1.1-a.1.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.1.2-a.1.1.1.2∈({0,1,6} : Finset _)))∧((b.1.1.2.1-a.1.1.2.1∈({0,1,6} : Finset _))∧(b.1.1.2.2-a.1.1.2.2∈({0,1,6} : Finset _))))∧((b.1.2.1-a.1.2.1∈({0,1,6} : Finset _))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧((b.2.2.1-a.2.2.1∈({0,1,6} : Finset _))∧(b.2.2.2-a.2.2.2∈({0,1,6} : Finset _))))))→K.card≤3379220)∧(∃ K : Finset ((((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7)))), 10000000≤K.card∧∀ a∈K, ∀ b∈K, a≠b→¬ (((((b.1.1.1.1-a.1.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.1.2-a.1.1.1.2∈({0,1,6} : Finset _)))∧((b.1.1.2.1-a.1.1.2.1∈({0,1,6} : Finset _))∧(b.1.1.2.2-a.1.1.2.2∈({0,1,6} : Finset _))))∧((b.1.2.1-a.1.2.1∈({0,1,6} : Finset _))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧(((b.2.2.1.1-a.2.2.1.1∈({0,1,6} : Finset _))∧(b.2.2.1.2-a.2.2.1.2∈({0,1,6} : Finset _)))∧((b.2.2.2.1-a.2.2.2.1∈({0,1,6} : Finset _))∧(b.2.2.2.2-a.2.2.2.2∈({0,1,6} : Finset _)))))))∧(∀ K : Finset ((((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7)))), (∀ a∈K, ∀ b∈K, a≠b→¬ (((((b.1.1.1.1-a.1.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.1.2-a.1.1.1.2∈({0,1,6} : Finset _)))∧((b.1.1.2.1-a.1.1.2.1∈({0,1,6} : Finset _))∧(b.1.1.2.2-a.1.1.2.2∈({0,1,6} : Finset _))))∧((b.1.2.1-a.1.2.1∈({0,1,6} : Finset _))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧(((b.2.2.1.1-a.2.2.1.1∈({0,1,6} : Finset _))∧(b.2.2.1.2-a.2.2.1.2∈({0,1,6} : Finset _)))∧((b.2.2.2.1-a.2.2.2.1∈({0,1,6} : Finset _))∧(b.2.2.2.2-a.2.2.2.2∈({0,1,6} : Finset _)))))))→K.card≤41395451)∧(∃ K : Finset ((((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7)))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7)))), 100000000≤K.card∧∀ a∈K, ∀ b∈K, a≠b→¬ (((((b.1.1.1.1-a.1.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.1.2-a.1.1.1.2∈({0,1,6} : Finset _)))∧((b.1.1.2.1-a.1.1.2.1∈({0,1,6} : Finset _))∧(b.1.1.2.2-a.1.1.2.2∈({0,1,6} : Finset _))))∧(((b.1.2.1.1-a.1.2.1.1∈({0,1,6} : Finset _))∧(b.1.2.1.2-a.1.2.1.2∈({0,1,6} : Finset _)))∧((b.1.2.2.1-a.1.2.2.1∈({0,1,6} : Finset _))∧(b.1.2.2.2-a.1.2.2.2∈({0,1,6} : Finset _)))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧(((b.2.2.1.1-a.2.2.1.1∈({0,1,6} : Finset _))∧(b.2.2.1.2-a.2.2.1.2∈({0,1,6} : Finset _)))∧((b.2.2.2.1-a.2.2.2.1∈({0,1,6} : Finset _))∧(b.2.2.2.2-a.2.2.2.2∈({0,1,6} : Finset _)))))))∧(∀ K : Finset ((((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7)))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7)))), (∀ a∈K, ∀ b∈K, a≠b→¬ (((((b.1.1.1.1-a.1.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.1.2-a.1.1.1.2∈({0,1,6} : Finset _)))∧((b.1.1.2.1-a.1.1.2.1∈({0,1,6} : Finset _))∧(b.1.1.2.2-a.1.1.2.2∈({0,1,6} : Finset _))))∧(((b.1.2.1.1-a.1.2.1.1∈({0,1,6} : Finset _))∧(b.1.2.1.2-a.1.2.1.2∈({0,1,6} : Finset _)))∧((b.1.2.2.1-a.1.2.2.1∈({0,1,6} : Finset _))∧(b.1.2.2.2-a.1.2.2.2∈({0,1,6} : Finset _)))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧(((b.2.2.1.1-a.2.2.1.1∈({0,1,6} : Finset _))∧(b.2.2.1.2-a.2.2.1.2∈({0,1,6} : Finset _)))∧((b.2.2.2.1-a.2.2.2.1∈({0,1,6} : Finset _))∧(b.2.2.2.2-a.2.2.2.2∈({0,1,6} : Finset _)))))))→K.card≤507094277)∧3^12<1000000∧1000000≤3379220∧4096*3379220≤13841287201∧3^14<10000000∧10000000≤41395451∧16384*41395451≤678223072849∧3^16<100000000∧100000000≤507094277∧65536*507094277≤33232930569601 := by
  have hcoord : ∀ (p q r s : ZMod 7), r + s = p + q →
      s - q ∈ ({0, 1, 6} : Finset (ZMod 7)) →
      r - p ∈ ({0, 1, 6} : Finset (ZMod 7)) := by
    intro p q r s e hs
    have h : s - q = 0 ∨ s - q = 1 ∨ s - q = 6 := by
      simpa using hs
    rcases h with h | h | h
    · have h2 : r - p = 0 := by linear_combination e - h
      simp [h2]
    · have h2 : r - p = -1 := by linear_combination e - h
      rw [h2]; decide
    · have h2 : r - p = -6 := by linear_combination e - h
      rw [h2]; decide
  have hupper : ∀ {α : Type} [AddCommGroup α] [Fintype α] [DecidableEq α] (close : α → α → Prop),
      (∀ a b v w : α, b + w = a + v → close v w → close a b) →
      ∀ K S : Finset α, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ close a b) →
      (∀ v ∈ S, ∀ w ∈ S, close v w) → S.card * K.card ≤ Fintype.card α := by
    intro α _ _ _ close htrans K S hK hS
    have hdisj : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
        Disjoint (K.image fun x => x + v) (K.image fun x => x + w) := by
      intro v hv w hw hvw
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, hbw⟩ := Finset.mem_image.mp hy
      have hab : a ≠ b := by
        rintro rfl
        exact hvw (add_left_cancel hbw).symm
      exact hK a ha b hb hab (htrans a b v w hbw (hS v hv w hw))
    have hunion : (S.biUnion fun v => K.image fun x => x + v).card =
        S.card * K.card := by
      rw [Finset.card_biUnion hdisj]
      calc (∑ v ∈ S, (K.image fun x => x + v).card)
          = ∑ _v ∈ S, K.card :=
            Finset.sum_congr rfl fun v _ =>
              Finset.card_image_of_injective K (fun x y h => add_right_cancel h)
        _ = S.card * K.card := by
            rw [Finset.sum_const, smul_eq_mul]
    have hle : (S.biUnion fun v => K.image fun x => x + v).card ≤
        Fintype.card α := by
      have h := Finset.card_le_card (Finset.subset_univ
        (S.biUnion fun v => K.image fun x => x + v))
      rwa [Finset.card_univ] at h
    omega
  have hlower : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (closeA : α → α → Prop) (closeB : β → β → Prop)
      (K : Finset α) (L : Finset β),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ closeA a b) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ closeB a b) →
      (K ×ˢ L).card = K.card * L.card ∧
      ∀ a ∈ K ×ˢ L, ∀ b ∈ K ×ˢ L, a ≠ b → ¬ (closeA a.1 b.1 ∧ closeB a.2 b.2) := by
    intro α β _ _ closeA closeB K L hK hL
    refine ⟨Finset.card_product K L, ?_⟩
    intro a ha b hb hab hclose
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hb
    by_cases h1 : a.1 = b.1
    · have h2 : a.2 ≠ b.2 := fun h => hab (Prod.ext h1 h)
      exact hL a.2 ha2 b.2 hb2 h2 hclose.2
    · exact hK a.1 ha1 b.1 hb1 h1 hclose.1
  have hK10 : ∀ a ∈ ({(0, 4), (0, 6), (1, 2), (2, 4), (3, 1), (3, 6), (4, 3), (5, 0),
        (5, 5), (6, 2)} : Finset (ZMod 7 × ZMod 7)),
      ∀ b ∈ ({(0, 4), (0, 6), (1, 2), (2, 4), (3, 1), (3, 6), (4, 3), (5, 0),
        (5, 5), (6, 2)} : Finset (ZMod 7 × ZMod 7)), a ≠ b →
      ¬ ((b.1 - a.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | decide
  have hK3 : ∀ a ∈ ({0, 2, 4} : Finset (ZMod 7)),
      ∀ b ∈ ({0, 2, 4} : Finset (ZMod 7)), a ≠ b →
      ¬ (b - a ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | decide
  have hclose2 : ∀ a ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} :
        Finset (ZMod 7 × ZMod 7)), ∀ b ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} :
        Finset (ZMod 7 × ZMod 7)),
      (b.1 - a.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      decide
  have hclose1 : ∀ a ∈ ({0, 1} : Finset (ZMod 7)),
      ∀ b ∈ ({0, 1} : Finset (ZMod 7)),
      b - a ∈ ({0, 1, 6} : Finset (ZMod 7)) := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  obtain ⟨hcard4, hindep4⟩ := hlower
    (fun a b : ZMod 7 × ZMod 7 => (b.1 - a.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
      (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    (fun a b : ZMod 7 × ZMod 7 => (b.1 - a.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
      (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    _ _ hK10 hK10
  obtain ⟨hcard3', hindep3'⟩ := hlower
    (fun a b : ZMod 7 × ZMod 7 => (b.1 - a.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
      (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    (fun a b : ZMod 7 => b - a ∈ ({0, 1, 6} : Finset (ZMod 7))) _ _ hK10 hK3
  obtain ⟨hcard5, hindep5⟩ := hlower
    (fun a b : ZMod 7 × ZMod 7 => (b.1 - a.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
      (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    (fun a b : (ZMod 7 × ZMod 7) × ZMod 7 =>
      ((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    _ _ hK10 hindep3'
  obtain ⟨hcard6, hindep6⟩ := hlower
    (fun a b : (ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7) =>
      ((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))
    (fun a b : ZMod 7 × ZMod 7 => (b.1 - a.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
      (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    _ _ hindep4 hK10
  have hupper4 : ∀ K : Finset ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) → K.card ≤ 150 := by
    intro K hK
    have h := hupper
      (fun a b : (ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7) =>
        ((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
          (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
          (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))
      (by
        intro a b v w e hclose
        have e11 : b.1.1 + w.1.1 = a.1.1 + v.1.1 := congrArg (fun x => x.1.1) e
        have e12 : b.1.2 + w.1.2 = a.1.2 + v.1.2 := congrArg (fun x => x.1.2) e
        have e21 : b.2.1 + w.2.1 = a.2.1 + v.2.1 := congrArg (fun x => x.2.1) e
        have e22 : b.2.2 + w.2.2 = a.2.2 + v.2.2 := congrArg (fun x => x.2.2) e
        exact ⟨⟨hcoord a.1.1 v.1.1 b.1.1 w.1.1 e11 hclose.1.1,
          hcoord a.1.2 v.1.2 b.1.2 w.1.2 e12 hclose.1.2⟩,
          ⟨hcoord a.2.1 v.2.1 b.2.1 w.2.1 e21 hclose.2.1,
          hcoord a.2.2 v.2.2 b.2.2 w.2.2 e22 hclose.2.2⟩⟩)
      K (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ
        ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7))) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        exact ⟨hclose2 v.1 hv1 w.1 hw1, hclose2 v.2 hv2 w.2 hw2⟩)
    rw [Finset.card_product] at h
    have hcardS : ({(0, 0), (1, 0), (0, 1), (1, 1)} :
        Finset (ZMod 7 × ZMod 7)).card = 4 := by decide
    rw [hcardS] at h
    have htotal : Fintype.card ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) = 2401 := by
      simp [Fintype.card_prod]
    omega
  have hupper5 : ∀ K : Finset ((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) → K.card ≤ 525 := by
    intro K hK
    have h := hupper
      (fun a b : (ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7) =>
        ((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
          (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
          (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))
      (by
        intro a b v w e hclose
        have e11 : b.1.1 + w.1.1 = a.1.1 + v.1.1 := congrArg (fun x => x.1.1) e
        have e12 : b.1.2 + w.1.2 = a.1.2 + v.1.2 := congrArg (fun x => x.1.2) e
        have e211 : b.2.1.1 + w.2.1.1 = a.2.1.1 + v.2.1.1 :=
          congrArg (fun x => x.2.1.1) e
        have e212 : b.2.1.2 + w.2.1.2 = a.2.1.2 + v.2.1.2 :=
          congrArg (fun x => x.2.1.2) e
        have e22 : b.2.2 + w.2.2 = a.2.2 + v.2.2 := congrArg (fun x => x.2.2) e
        exact ⟨⟨hcoord a.1.1 v.1.1 b.1.1 w.1.1 e11 hclose.1.1,
          hcoord a.1.2 v.1.2 b.1.2 w.1.2 e12 hclose.1.2⟩,
          ⟨⟨hcoord a.2.1.1 v.2.1.1 b.2.1.1 w.2.1.1 e211 hclose.2.1.1,
          hcoord a.2.1.2 v.2.1.2 b.2.1.2 w.2.1.2 e212 hclose.2.1.2⟩,
          hcoord a.2.2 v.2.2 b.2.2 w.2.2 e22 hclose.2.2⟩⟩)
      K (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ
        (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ
          ({0, 1} : Finset (ZMod 7)))) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        obtain ⟨hv21, hv22⟩ := Finset.mem_product.mp hv2
        obtain ⟨hw21, hw22⟩ := Finset.mem_product.mp hw2
        exact ⟨hclose2 v.1 hv1 w.1 hw1,
          ⟨hclose2 v.2.1 hv21 w.2.1 hw21, hclose1 v.2.2 hv22 w.2.2 hw22⟩⟩)
    rw [Finset.card_product, Finset.card_product] at h
    have hcardS : ({(0, 0), (1, 0), (0, 1), (1, 1)} :
        Finset (ZMod 7 × ZMod 7)).card = 4 := by decide
    have hcardS1 : ({0, 1} : Finset (ZMod 7)).card = 2 := by decide
    rw [hcardS, hcardS1] at h
    have htotal : Fintype.card ((ZMod 7 × ZMod 7) ×
        ((ZMod 7 × ZMod 7) × ZMod 7)) = 16807 := by
      simp [Fintype.card_prod]
    omega
  have hupper6 : ∀ K : Finset (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) ×
        (ZMod 7 × ZMod 7)),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) →
      K.card ≤ 1838 := by
    intro K hK
    have h := hupper
      (fun a b : ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7) =>
        (((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
          (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
          (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
          (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))
      (by
        intro a b v w e hclose
        have e111 : b.1.1.1 + w.1.1.1 = a.1.1.1 + v.1.1.1 :=
          congrArg (fun x => x.1.1.1) e
        have e112 : b.1.1.2 + w.1.1.2 = a.1.1.2 + v.1.1.2 :=
          congrArg (fun x => x.1.1.2) e
        have e121 : b.1.2.1 + w.1.2.1 = a.1.2.1 + v.1.2.1 :=
          congrArg (fun x => x.1.2.1) e
        have e122 : b.1.2.2 + w.1.2.2 = a.1.2.2 + v.1.2.2 :=
          congrArg (fun x => x.1.2.2) e
        have e21 : b.2.1 + w.2.1 = a.2.1 + v.2.1 := congrArg (fun x => x.2.1) e
        have e22 : b.2.2 + w.2.2 = a.2.2 + v.2.2 := congrArg (fun x => x.2.2) e
        exact ⟨⟨⟨hcoord a.1.1.1 v.1.1.1 b.1.1.1 w.1.1.1 e111 hclose.1.1.1,
          hcoord a.1.1.2 v.1.1.2 b.1.1.2 w.1.1.2 e112 hclose.1.1.2⟩,
          ⟨hcoord a.1.2.1 v.1.2.1 b.1.2.1 w.1.2.1 e121 hclose.1.2.1,
          hcoord a.1.2.2 v.1.2.2 b.1.2.2 w.1.2.2 e122 hclose.1.2.2⟩⟩,
          ⟨hcoord a.2.1 v.2.1 b.2.1 w.2.1 e21 hclose.2.1,
          hcoord a.2.2 v.2.2 b.2.2 w.2.2 e22 hclose.2.2⟩⟩)
      K ((({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ
        ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7))) ×ˢ
        ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7))) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
        obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
        exact ⟨⟨hclose2 v.1.1 hv11 w.1.1 hw11, hclose2 v.1.2 hv12 w.1.2 hw12⟩,
          hclose2 v.2 hv2 w.2 hw2⟩)
    rw [Finset.card_product, Finset.card_product] at h
    have hcardS : ({(0, 0), (1, 0), (0, 1), (1, 1)} :
        Finset (ZMod 7 × ZMod 7)).card = 4 := by decide
    rw [hcardS] at h
    have htotal : Fintype.card (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) ×
        (ZMod 7 × ZMod 7)) = 117649 := by
      simp [Fintype.card_prod]
    omega
  obtain ⟨hcard7, hindep7⟩ := hlower
    (fun a b : (ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7) =>
      ((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))
    (fun a b : (ZMod 7 × ZMod 7) × ZMod 7 =>
      ((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) _ _ hindep4 hindep3'
  have hupper7 : ∀ K : Finset (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) → K.card ≤ 6433 := by
    intro K hK
    have h := hupper
      (fun a b : ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7) => (((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1 + w.1.1.1 = a.1.1.1 + v.1.1.1 := congrArg (fun x => x.1.1.1) e
        have e1 : b.1.1.2 + w.1.1.2 = a.1.1.2 + v.1.1.2 := congrArg (fun x => x.1.1.2) e
        have e2 : b.1.2.1 + w.1.2.1 = a.1.2.1 + v.1.2.1 := congrArg (fun x => x.1.2.1) e
        have e3 : b.1.2.2 + w.1.2.2 = a.1.2.2 + v.1.2.2 := congrArg (fun x => x.1.2.2) e
        have e4 : b.2.1.1 + w.2.1.1 = a.2.1.1 + v.2.1.1 := congrArg (fun x => x.2.1.1) e
        have e5 : b.2.1.2 + w.2.1.2 = a.2.1.2 + v.2.1.2 := congrArg (fun x => x.2.1.2) e
        have e6 : b.2.2 + w.2.2 = a.2.2 + v.2.2 := congrArg (fun x => x.2.2) e
        exact ⟨⟨⟨hcoord a.1.1.1 v.1.1.1 b.1.1.1 w.1.1.1 e0 hclose.1.1.1, hcoord a.1.1.2 v.1.1.2 b.1.1.2 w.1.1.2 e1 hclose.1.1.2⟩, ⟨hcoord a.1.2.1 v.1.2.1 b.1.2.1 w.1.2.1 e2 hclose.1.2.1, hcoord a.1.2.2 v.1.2.2 b.1.2.2 w.1.2.2 e3 hclose.1.2.2⟩⟩,
          ⟨⟨hcoord a.2.1.1 v.2.1.1 b.2.1.1 w.2.1.1 e4 hclose.2.1.1, hcoord a.2.1.2 v.2.1.2 b.2.1.2 w.2.1.2 e5 hclose.2.1.2⟩, hcoord a.2.2 v.2.2 b.2.2 w.2.2 e6 hclose.2.2⟩⟩)
      K ((({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ
        ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7))) ×ˢ
        (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ
        ({0, 1} : Finset (ZMod 7)))) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
        obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
        obtain ⟨hv21, hv22⟩ := Finset.mem_product.mp hv2
        obtain ⟨hw21, hw22⟩ := Finset.mem_product.mp hw2
        exact ⟨⟨hclose2 v.1.1 hv11 w.1.1 hw11,
          hclose2 v.1.2 hv12 w.1.2 hw12⟩,
          ⟨hclose2 v.2.1 hv21 w.2.1 hw21, hclose1 v.2.2 hv22 w.2.2 hw22⟩⟩)
    rw [Finset.card_product, Finset.card_product, Finset.card_product] at h
    have hcardS : ({(0, 0), (1, 0), (0, 1), (1, 1)} :
        Finset (ZMod 7 × ZMod 7)).card = 4 := by decide
    have hcardS1 : ({0, 1} : Finset (ZMod 7)).card = 2 := by decide
    rw [hcardS, hcardS1] at h
    have htotal : Fintype.card (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)) = 823543 := by
      simp [Fintype.card_prod]
    omega
  obtain ⟨hcard8, hindep8⟩ := hlower
    (fun a b : (ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7) =>
      ((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))
    (fun a b : (ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7) =>
      ((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) _ _ hindep4 hindep4
  have hupper8 : ∀ K : Finset (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) → K.card ≤ 22518 := by
    intro K hK
    have h := hupper
      (fun a b : ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) => (((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1 + w.1.1.1 = a.1.1.1 + v.1.1.1 := congrArg (fun x => x.1.1.1) e
        have e1 : b.1.1.2 + w.1.1.2 = a.1.1.2 + v.1.1.2 := congrArg (fun x => x.1.1.2) e
        have e2 : b.1.2.1 + w.1.2.1 = a.1.2.1 + v.1.2.1 := congrArg (fun x => x.1.2.1) e
        have e3 : b.1.2.2 + w.1.2.2 = a.1.2.2 + v.1.2.2 := congrArg (fun x => x.1.2.2) e
        have e4 : b.2.1.1 + w.2.1.1 = a.2.1.1 + v.2.1.1 := congrArg (fun x => x.2.1.1) e
        have e5 : b.2.1.2 + w.2.1.2 = a.2.1.2 + v.2.1.2 := congrArg (fun x => x.2.1.2) e
        have e6 : b.2.2.1 + w.2.2.1 = a.2.2.1 + v.2.2.1 := congrArg (fun x => x.2.2.1) e
        have e7 : b.2.2.2 + w.2.2.2 = a.2.2.2 + v.2.2.2 := congrArg (fun x => x.2.2.2) e
        exact ⟨⟨⟨hcoord a.1.1.1 v.1.1.1 b.1.1.1 w.1.1.1 e0 hclose.1.1.1, hcoord a.1.1.2 v.1.1.2 b.1.1.2 w.1.1.2 e1 hclose.1.1.2⟩, ⟨hcoord a.1.2.1 v.1.2.1 b.1.2.1 w.1.2.1 e2 hclose.1.2.1, hcoord a.1.2.2 v.1.2.2 b.1.2.2 w.1.2.2 e3 hclose.1.2.2⟩⟩,
          ⟨⟨hcoord a.2.1.1 v.2.1.1 b.2.1.1 w.2.1.1 e4 hclose.2.1.1, hcoord a.2.1.2 v.2.1.2 b.2.1.2 w.2.1.2 e5 hclose.2.1.2⟩, ⟨hcoord a.2.2.1 v.2.2.1 b.2.2.1 w.2.2.1 e6 hclose.2.2.1, hcoord a.2.2.2 v.2.2.2 b.2.2.2 w.2.2.2 e7 hclose.2.2.2⟩⟩⟩)
      K ((({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7))) ×ˢ (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)))) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
        obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
        obtain ⟨hv21, hv22⟩ := Finset.mem_product.mp hv2
        obtain ⟨hw21, hw22⟩ := Finset.mem_product.mp hw2
        exact ⟨⟨hclose2 v.1.1 hv11 w.1.1 hw11,
          hclose2 v.1.2 hv12 w.1.2 hw12⟩,
          ⟨hclose2 v.2.1 hv21 w.2.1 hw21,
          hclose2 v.2.2 hv22 w.2.2 hw22⟩⟩)
    simp only [Finset.card_product] at h
    have hcardS : ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)).card = 4 := by decide
    rw [hcardS] at h
    have htotal : Fintype.card (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) = 5764801 := by
      simp [Fintype.card_prod]
    omega
  obtain ⟨hcard9, hindep9⟩ := hlower
    (fun a b : ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) =>
      ((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))
    (fun a b : ((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)) =>
      ((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) _ _ hindep4 hindep5
  have hupper9 : ∀ K : Finset ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)))),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (((b.2.2.1.1 - a.2.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.1.2 - a.2.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) → K.card ≤ 78815 := by
    intro K hK
    have h := hupper
      (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7))) => (((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (((b.2.2.1.1 - a.2.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.1.2 - a.2.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1 + w.1.1.1 = a.1.1.1 + v.1.1.1 := congrArg (fun x => x.1.1.1) e
        have e1 : b.1.1.2 + w.1.1.2 = a.1.1.2 + v.1.1.2 := congrArg (fun x => x.1.1.2) e
        have e2 : b.1.2.1 + w.1.2.1 = a.1.2.1 + v.1.2.1 := congrArg (fun x => x.1.2.1) e
        have e3 : b.1.2.2 + w.1.2.2 = a.1.2.2 + v.1.2.2 := congrArg (fun x => x.1.2.2) e
        have e4 : b.2.1.1 + w.2.1.1 = a.2.1.1 + v.2.1.1 := congrArg (fun x => x.2.1.1) e
        have e5 : b.2.1.2 + w.2.1.2 = a.2.1.2 + v.2.1.2 := congrArg (fun x => x.2.1.2) e
        have e6 : b.2.2.1.1 + w.2.2.1.1 = a.2.2.1.1 + v.2.2.1.1 := congrArg (fun x => x.2.2.1.1) e
        have e7 : b.2.2.1.2 + w.2.2.1.2 = a.2.2.1.2 + v.2.2.1.2 := congrArg (fun x => x.2.2.1.2) e
        have e8 : b.2.2.2 + w.2.2.2 = a.2.2.2 + v.2.2.2 := congrArg (fun x => x.2.2.2) e
        exact ⟨⟨⟨hcoord a.1.1.1 v.1.1.1 b.1.1.1 w.1.1.1 e0 hclose.1.1.1, hcoord a.1.1.2 v.1.1.2 b.1.1.2 w.1.1.2 e1 hclose.1.1.2⟩, ⟨hcoord a.1.2.1 v.1.2.1 b.1.2.1 w.1.2.1 e2 hclose.1.2.1, hcoord a.1.2.2 v.1.2.2 b.1.2.2 w.1.2.2 e3 hclose.1.2.2⟩⟩,
          ⟨⟨hcoord a.2.1.1 v.2.1.1 b.2.1.1 w.2.1.1 e4 hclose.2.1.1, hcoord a.2.1.2 v.2.1.2 b.2.1.2 w.2.1.2 e5 hclose.2.1.2⟩, ⟨⟨hcoord a.2.2.1.1 v.2.2.1.1 b.2.2.1.1 w.2.2.1.1 e6 hclose.2.2.1.1, hcoord a.2.2.1.2 v.2.2.1.2 b.2.2.1.2 w.2.2.1.2 e7 hclose.2.2.1.2⟩, hcoord a.2.2.2 v.2.2.2 b.2.2.2 w.2.2.2 e8 hclose.2.2.2⟩⟩⟩)
      K ((({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7))) ×ˢ (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7))))) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
        obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
        obtain ⟨hv21, hv22⟩ := Finset.mem_product.mp hv2
        obtain ⟨hw21, hw22⟩ := Finset.mem_product.mp hw2
        obtain ⟨hv221, hv222⟩ := Finset.mem_product.mp hv22
        obtain ⟨hw221, hw222⟩ := Finset.mem_product.mp hw22
        exact ⟨⟨hclose2 v.1.1 hv11 w.1.1 hw11,
          hclose2 v.1.2 hv12 w.1.2 hw12⟩,
          ⟨hclose2 v.2.1 hv21 w.2.1 hw21,
          ⟨hclose2 v.2.2.1 hv221 w.2.2.1 hw221,
          hclose1 v.2.2.2 hv222 w.2.2.2 hw222⟩⟩⟩)
    simp only [Finset.card_product] at h
    have hcardS : ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)).card = 4 := by decide
    have hcardS1 : ({0, 1} : Finset (ZMod 7)).card = 2 := by decide
    rw [hcardS, hcardS1] at h
    have htotal : Fintype.card ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)))) = 40353607 := by
      simp [Fintype.card_prod]
    omega
  obtain ⟨hcard10, hindep10⟩ := hlower
    (fun a b : ((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)) =>
      (((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))
    (fun a b : ((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)) =>
      (((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) _ _ hindep5 hindep5
  have hupper10 : ∀ K : Finset ((((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)) × ((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)))),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (((b.1.2.1.1 - a.1.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.1.2 - a.1.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (((b.2.2.1.1 - a.2.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.1.2 - a.2.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))))) → K.card ≤ 275854 := by
    intro K hK
    have h := hupper
      (fun a b : (((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)) × ((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (((b.1.2.1.1 - a.1.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.1.2 - a.1.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (((b.2.2.1.1 - a.2.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.1.2 - a.2.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))))
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1 + w.1.1.1 = a.1.1.1 + v.1.1.1 := congrArg (fun x => x.1.1.1) e
        have e1 : b.1.1.2 + w.1.1.2 = a.1.1.2 + v.1.1.2 := congrArg (fun x => x.1.1.2) e
        have e2 : b.1.2.1.1 + w.1.2.1.1 = a.1.2.1.1 + v.1.2.1.1 := congrArg (fun x => x.1.2.1.1) e
        have e3 : b.1.2.1.2 + w.1.2.1.2 = a.1.2.1.2 + v.1.2.1.2 := congrArg (fun x => x.1.2.1.2) e
        have e4 : b.1.2.2 + w.1.2.2 = a.1.2.2 + v.1.2.2 := congrArg (fun x => x.1.2.2) e
        have e5 : b.2.1.1 + w.2.1.1 = a.2.1.1 + v.2.1.1 := congrArg (fun x => x.2.1.1) e
        have e6 : b.2.1.2 + w.2.1.2 = a.2.1.2 + v.2.1.2 := congrArg (fun x => x.2.1.2) e
        have e7 : b.2.2.1.1 + w.2.2.1.1 = a.2.2.1.1 + v.2.2.1.1 := congrArg (fun x => x.2.2.1.1) e
        have e8 : b.2.2.1.2 + w.2.2.1.2 = a.2.2.1.2 + v.2.2.1.2 := congrArg (fun x => x.2.2.1.2) e
        have e9 : b.2.2.2 + w.2.2.2 = a.2.2.2 + v.2.2.2 := congrArg (fun x => x.2.2.2) e
        exact ⟨⟨⟨hcoord a.1.1.1 v.1.1.1 b.1.1.1 w.1.1.1 e0 hclose.1.1.1, hcoord a.1.1.2 v.1.1.2 b.1.1.2 w.1.1.2 e1 hclose.1.1.2⟩, ⟨⟨hcoord a.1.2.1.1 v.1.2.1.1 b.1.2.1.1 w.1.2.1.1 e2 hclose.1.2.1.1, hcoord a.1.2.1.2 v.1.2.1.2 b.1.2.1.2 w.1.2.1.2 e3 hclose.1.2.1.2⟩, hcoord a.1.2.2 v.1.2.2 b.1.2.2 w.1.2.2 e4 hclose.1.2.2⟩⟩,
          ⟨⟨hcoord a.2.1.1 v.2.1.1 b.2.1.1 w.2.1.1 e5 hclose.2.1.1, hcoord a.2.1.2 v.2.1.2 b.2.1.2 w.2.1.2 e6 hclose.2.1.2⟩, ⟨⟨hcoord a.2.2.1.1 v.2.2.1.1 b.2.2.1.1 w.2.2.1.1 e7 hclose.2.2.1.1, hcoord a.2.2.1.2 v.2.2.1.2 b.2.2.1.2 w.2.2.1.2 e8 hclose.2.2.1.2⟩, hcoord a.2.2.2 v.2.2.2 b.2.2.2 w.2.2.2 e9 hclose.2.2.2⟩⟩⟩)
      K ((({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7)))) ×ˢ (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7))))) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
        obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
        obtain ⟨hv121, hv122⟩ := Finset.mem_product.mp hv12
        obtain ⟨hw121, hw122⟩ := Finset.mem_product.mp hw12
        obtain ⟨hv21, hv22⟩ := Finset.mem_product.mp hv2
        obtain ⟨hw21, hw22⟩ := Finset.mem_product.mp hw2
        obtain ⟨hv221, hv222⟩ := Finset.mem_product.mp hv22
        obtain ⟨hw221, hw222⟩ := Finset.mem_product.mp hw22
        exact ⟨⟨hclose2 v.1.1 hv11 w.1.1 hw11,
          ⟨hclose2 v.1.2.1 hv121 w.1.2.1 hw121,
            hclose1 v.1.2.2 hv122 w.1.2.2 hw122⟩⟩,
          ⟨hclose2 v.2.1 hv21 w.2.1 hw21,
            ⟨hclose2 v.2.2.1 hv221 w.2.2.1 hw221,
              hclose1 v.2.2.2 hv222 w.2.2.2 hw222⟩⟩⟩)
    simp only [Finset.card_product] at h
    have hcardS : ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)).card = 4 := by decide
    have hcardS1 : ({0, 1} : Finset (ZMod 7)).card = 2 := by decide
    rw [hcardS, hcardS1] at h
    have htotal : Fintype.card ((((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)) × ((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)))) = 282475249 := by
      simp [Fintype.card_prod]
    omega
  obtain ⟨hcard11, hindep11⟩ := hlower
    (fun a b : ((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)) =>
      (((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))
    (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) _ _ hindep5 hindep6
  have hupper11 : ∀ K : Finset ((((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)))),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (((b.1.2.1.1 - a.1.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.1.2 - a.1.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ ((((b.2.1.1.1 - a.2.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.1.2 - a.2.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.1.2.1 - a.2.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2.2 - a.2.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))))) → K.card ≤ 965491 := by
    intro K hK
    have h := hupper
      (fun a b : (((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (((b.1.2.1.1 - a.1.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.1.2 - a.1.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ ((((b.2.1.1.1 - a.2.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.1.2 - a.2.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.1.2.1 - a.2.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2.2 - a.2.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))))
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1 + w.1.1.1 = a.1.1.1 + v.1.1.1 := congrArg (fun x => x.1.1.1) e
        have e1 : b.1.1.2 + w.1.1.2 = a.1.1.2 + v.1.1.2 := congrArg (fun x => x.1.1.2) e
        have e2 : b.1.2.1.1 + w.1.2.1.1 = a.1.2.1.1 + v.1.2.1.1 := congrArg (fun x => x.1.2.1.1) e
        have e3 : b.1.2.1.2 + w.1.2.1.2 = a.1.2.1.2 + v.1.2.1.2 := congrArg (fun x => x.1.2.1.2) e
        have e4 : b.1.2.2 + w.1.2.2 = a.1.2.2 + v.1.2.2 := congrArg (fun x => x.1.2.2) e
        have e5 : b.2.1.1.1 + w.2.1.1.1 = a.2.1.1.1 + v.2.1.1.1 := congrArg (fun x => x.2.1.1.1) e
        have e6 : b.2.1.1.2 + w.2.1.1.2 = a.2.1.1.2 + v.2.1.1.2 := congrArg (fun x => x.2.1.1.2) e
        have e7 : b.2.1.2.1 + w.2.1.2.1 = a.2.1.2.1 + v.2.1.2.1 := congrArg (fun x => x.2.1.2.1) e
        have e8 : b.2.1.2.2 + w.2.1.2.2 = a.2.1.2.2 + v.2.1.2.2 := congrArg (fun x => x.2.1.2.2) e
        have e9 : b.2.2.1 + w.2.2.1 = a.2.2.1 + v.2.2.1 := congrArg (fun x => x.2.2.1) e
        have e10 : b.2.2.2 + w.2.2.2 = a.2.2.2 + v.2.2.2 := congrArg (fun x => x.2.2.2) e
        exact ⟨⟨⟨hcoord a.1.1.1 v.1.1.1 b.1.1.1 w.1.1.1 e0 hclose.1.1.1, hcoord a.1.1.2 v.1.1.2 b.1.1.2 w.1.1.2 e1 hclose.1.1.2⟩, ⟨⟨hcoord a.1.2.1.1 v.1.2.1.1 b.1.2.1.1 w.1.2.1.1 e2 hclose.1.2.1.1, hcoord a.1.2.1.2 v.1.2.1.2 b.1.2.1.2 w.1.2.1.2 e3 hclose.1.2.1.2⟩, hcoord a.1.2.2 v.1.2.2 b.1.2.2 w.1.2.2 e4 hclose.1.2.2⟩⟩,
          ⟨⟨⟨hcoord a.2.1.1.1 v.2.1.1.1 b.2.1.1.1 w.2.1.1.1 e5 hclose.2.1.1.1, hcoord a.2.1.1.2 v.2.1.1.2 b.2.1.1.2 w.2.1.1.2 e6 hclose.2.1.1.2⟩, ⟨hcoord a.2.1.2.1 v.2.1.2.1 b.2.1.2.1 w.2.1.2.1 e7 hclose.2.1.2.1, hcoord a.2.1.2.2 v.2.1.2.2 b.2.1.2.2 w.2.1.2.2 e8 hclose.2.1.2.2⟩⟩,
            ⟨hcoord a.2.2.1 v.2.2.1 b.2.2.1 w.2.2.1 e9 hclose.2.2.1, hcoord a.2.2.2 v.2.2.2 b.2.2.2 w.2.2.2 e10 hclose.2.2.2⟩⟩⟩)
      K ((({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7)))) ×ˢ ((({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7))) ×ˢ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)))) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
        obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
        obtain ⟨hv121, hv122⟩ := Finset.mem_product.mp hv12
        obtain ⟨hw121, hw122⟩ := Finset.mem_product.mp hw12
        obtain ⟨hv21, hv22⟩ := Finset.mem_product.mp hv2
        obtain ⟨hw21, hw22⟩ := Finset.mem_product.mp hw2
        obtain ⟨hv211, hv212⟩ := Finset.mem_product.mp hv21
        obtain ⟨hw211, hw212⟩ := Finset.mem_product.mp hw21
        exact ⟨⟨hclose2 v.1.1 hv11 w.1.1 hw11,
          ⟨hclose2 v.1.2.1 hv121 w.1.2.1 hw121,
            hclose1 v.1.2.2 hv122 w.1.2.2 hw122⟩⟩,
          ⟨⟨hclose2 v.2.1.1 hv211 w.2.1.1 hw211,
            hclose2 v.2.1.2 hv212 w.2.1.2 hw212⟩,
            hclose2 v.2.2 hv22 w.2.2 hw22⟩⟩)
    simp only [Finset.card_product] at h
    have hcardS : ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)).card = 4 := by decide
    have hcardS1 : ({0, 1} : Finset (ZMod 7)).card = 2 := by decide
    rw [hcardS, hcardS1] at h
    have htotal : Fintype.card ((((ZMod 7 × ZMod 7) × ((ZMod 7 × ZMod 7) × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)))) = 1977326743 := by
      simp [Fintype.card_prod]
    omega
  obtain ⟨hcard12, hindep12⟩ := hlower
    (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))
    (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) _ _ hindep6 hindep6
  obtain ⟨S6v, hS6card, hclose6S⟩ : ∃ S : Finset ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7))), S.card = 64 ∧
      ∀ v ∈ S, ∀ w ∈ S, (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) v w := by
    refine ⟨((({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7))) ×ˢ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7))), ?_, ?_⟩
    · simp only [Finset.card_product]
      have hcardS : ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)).card = 4 := by decide
      rw [hcardS]
    · intro v hv w hw
      obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
      obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
      obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
      obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
      exact ⟨⟨hclose2 v.1.1 hv11 w.1.1 hw11,
        hclose2 v.1.2 hv12 w.1.2 hw12⟩, hclose2 v.2 hv2 w.2 hw2⟩
  have hupper12 : ∀ K : Finset (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)))),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7))) => (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) a.1 b.1 ∧ (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) a.2 b.2) a b)) →
      K.card ≤ 3379220 := by
    intro K hK
    have h := hupper (fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7))) => (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) a.1 b.1 ∧ (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) a.2 b.2)
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1.1 + w.1.1.1.1 = a.1.1.1.1 + v.1.1.1.1 := congrArg (fun x => x.1.1.1.1) e
        have e1 : b.1.1.1.2 + w.1.1.1.2 = a.1.1.1.2 + v.1.1.1.2 := congrArg (fun x => x.1.1.1.2) e
        have e2 : b.1.1.2.1 + w.1.1.2.1 = a.1.1.2.1 + v.1.1.2.1 := congrArg (fun x => x.1.1.2.1) e
        have e3 : b.1.1.2.2 + w.1.1.2.2 = a.1.1.2.2 + v.1.1.2.2 := congrArg (fun x => x.1.1.2.2) e
        have e4 : b.1.2.1 + w.1.2.1 = a.1.2.1 + v.1.2.1 := congrArg (fun x => x.1.2.1) e
        have e5 : b.1.2.2 + w.1.2.2 = a.1.2.2 + v.1.2.2 := congrArg (fun x => x.1.2.2) e
        have e6 : b.2.1.1.1 + w.2.1.1.1 = a.2.1.1.1 + v.2.1.1.1 := congrArg (fun x => x.2.1.1.1) e
        have e7 : b.2.1.1.2 + w.2.1.1.2 = a.2.1.1.2 + v.2.1.1.2 := congrArg (fun x => x.2.1.1.2) e
        have e8 : b.2.1.2.1 + w.2.1.2.1 = a.2.1.2.1 + v.2.1.2.1 := congrArg (fun x => x.2.1.2.1) e
        have e9 : b.2.1.2.2 + w.2.1.2.2 = a.2.1.2.2 + v.2.1.2.2 := congrArg (fun x => x.2.1.2.2) e
        have e10 : b.2.2.1 + w.2.2.1 = a.2.2.1 + v.2.2.1 := congrArg (fun x => x.2.2.1) e
        have e11 : b.2.2.2 + w.2.2.2 = a.2.2.2 + v.2.2.2 := congrArg (fun x => x.2.2.2) e
        exact ⟨⟨⟨⟨hcoord a.1.1.1.1 v.1.1.1.1 b.1.1.1.1 w.1.1.1.1 e0 hclose.1.1.1.1, hcoord a.1.1.1.2 v.1.1.1.2 b.1.1.1.2 w.1.1.1.2 e1 hclose.1.1.1.2⟩, ⟨hcoord a.1.1.2.1 v.1.1.2.1 b.1.1.2.1 w.1.1.2.1 e2 hclose.1.1.2.1, hcoord a.1.1.2.2 v.1.1.2.2 b.1.1.2.2 w.1.1.2.2 e3 hclose.1.1.2.2⟩⟩, ⟨hcoord a.1.2.1 v.1.2.1 b.1.2.1 w.1.2.1 e4 hclose.1.2.1, hcoord a.1.2.2 v.1.2.2 b.1.2.2 w.1.2.2 e5 hclose.1.2.2⟩⟩, ⟨⟨⟨hcoord a.2.1.1.1 v.2.1.1.1 b.2.1.1.1 w.2.1.1.1 e6 hclose.2.1.1.1, hcoord a.2.1.1.2 v.2.1.1.2 b.2.1.1.2 w.2.1.1.2 e7 hclose.2.1.1.2⟩, ⟨hcoord a.2.1.2.1 v.2.1.2.1 b.2.1.2.1 w.2.1.2.1 e8 hclose.2.1.2.1, hcoord a.2.1.2.2 v.2.1.2.2 b.2.1.2.2 w.2.1.2.2 e9 hclose.2.1.2.2⟩⟩, ⟨hcoord a.2.2.1 v.2.2.1 b.2.2.1 w.2.2.1 e10 hclose.2.2.1, hcoord a.2.2.2 v.2.2.2 b.2.2.2 w.2.2.2 e11 hclose.2.2.2⟩⟩⟩)
      K (S6v ×ˢ S6v) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        exact ⟨hclose6S v.1 hv1 w.1 hw1, hclose6S v.2 hv2 w.2 hw2⟩)
    simp only [Finset.card_product] at h
    rw [hS6card] at h
    have htotal : Fintype.card (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)))) = 13841287201 := by
      simp [Fintype.card_prod]
    omega
  obtain ⟨hcard13, hindep13⟩ := hlower
    (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))
    (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) _ _ hindep6 hindep7
  obtain ⟨S7v, hS7card, hclose7S⟩ : ∃ S : Finset ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7))), S.card = 128 ∧
      ∀ v ∈ S, ∀ w ∈ S, (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) v w := by
    refine ⟨((({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7))) ×ˢ (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7)))), ?_, ?_⟩
    · simp only [Finset.card_product]
      have hcardS : ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)).card = 4 := by decide
      have hcardS1 : ({0, 1} : Finset (ZMod 7)).card = 2 := by decide
      rw [hcardS, hcardS1]
    · intro v hv w hw
      obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
      obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
      obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
      obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
      obtain ⟨hv21, hv22⟩ := Finset.mem_product.mp hv2
      obtain ⟨hw21, hw22⟩ := Finset.mem_product.mp hw2
      exact ⟨⟨hclose2 v.1.1 hv11 w.1.1 hw11,
        hclose2 v.1.2 hv12 w.1.2 hw12⟩,
        ⟨hclose2 v.2.1 hv21 w.2.1 hw21, hclose1 v.2.2 hv22 w.2.2 hw22⟩⟩
  have hupper13 : ∀ K : Finset (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)))),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7))) => (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) a.1 b.1 ∧ (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) a.2 b.2) a b)) →
      K.card ≤ 11827271 := by
    intro K hK
    have h := hupper (fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7))) => (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) a.1 b.1 ∧ (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)) =>
      ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧
        (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) a.2 b.2)
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1.1 + w.1.1.1.1 = a.1.1.1.1 + v.1.1.1.1 := congrArg (fun x => x.1.1.1.1) e
        have e1 : b.1.1.1.2 + w.1.1.1.2 = a.1.1.1.2 + v.1.1.1.2 := congrArg (fun x => x.1.1.1.2) e
        have e2 : b.1.1.2.1 + w.1.1.2.1 = a.1.1.2.1 + v.1.1.2.1 := congrArg (fun x => x.1.1.2.1) e
        have e3 : b.1.1.2.2 + w.1.1.2.2 = a.1.1.2.2 + v.1.1.2.2 := congrArg (fun x => x.1.1.2.2) e
        have e4 : b.1.2.1 + w.1.2.1 = a.1.2.1 + v.1.2.1 := congrArg (fun x => x.1.2.1) e
        have e5 : b.1.2.2 + w.1.2.2 = a.1.2.2 + v.1.2.2 := congrArg (fun x => x.1.2.2) e
        have e6 : b.2.1.1.1 + w.2.1.1.1 = a.2.1.1.1 + v.2.1.1.1 := congrArg (fun x => x.2.1.1.1) e
        have e7 : b.2.1.1.2 + w.2.1.1.2 = a.2.1.1.2 + v.2.1.1.2 := congrArg (fun x => x.2.1.1.2) e
        have e8 : b.2.1.2.1 + w.2.1.2.1 = a.2.1.2.1 + v.2.1.2.1 := congrArg (fun x => x.2.1.2.1) e
        have e9 : b.2.1.2.2 + w.2.1.2.2 = a.2.1.2.2 + v.2.1.2.2 := congrArg (fun x => x.2.1.2.2) e
        have e10 : b.2.2.1.1 + w.2.2.1.1 = a.2.2.1.1 + v.2.2.1.1 := congrArg (fun x => x.2.2.1.1) e
        have e11 : b.2.2.1.2 + w.2.2.1.2 = a.2.2.1.2 + v.2.2.1.2 := congrArg (fun x => x.2.2.1.2) e
        have e12 : b.2.2.2 + w.2.2.2 = a.2.2.2 + v.2.2.2 := congrArg (fun x => x.2.2.2) e
        exact ⟨⟨⟨⟨hcoord a.1.1.1.1 v.1.1.1.1 b.1.1.1.1 w.1.1.1.1 e0 hclose.1.1.1.1, hcoord a.1.1.1.2 v.1.1.1.2 b.1.1.1.2 w.1.1.1.2 e1 hclose.1.1.1.2⟩, ⟨hcoord a.1.1.2.1 v.1.1.2.1 b.1.1.2.1 w.1.1.2.1 e2 hclose.1.1.2.1, hcoord a.1.1.2.2 v.1.1.2.2 b.1.1.2.2 w.1.1.2.2 e3 hclose.1.1.2.2⟩⟩, ⟨hcoord a.1.2.1 v.1.2.1 b.1.2.1 w.1.2.1 e4 hclose.1.2.1, hcoord a.1.2.2 v.1.2.2 b.1.2.2 w.1.2.2 e5 hclose.1.2.2⟩⟩, ⟨⟨⟨hcoord a.2.1.1.1 v.2.1.1.1 b.2.1.1.1 w.2.1.1.1 e6 hclose.2.1.1.1, hcoord a.2.1.1.2 v.2.1.1.2 b.2.1.1.2 w.2.1.1.2 e7 hclose.2.1.1.2⟩, ⟨hcoord a.2.1.2.1 v.2.1.2.1 b.2.1.2.1 w.2.1.2.1 e8 hclose.2.1.2.1, hcoord a.2.1.2.2 v.2.1.2.2 b.2.1.2.2 w.2.1.2.2 e9 hclose.2.1.2.2⟩⟩, ⟨⟨hcoord a.2.2.1.1 v.2.2.1.1 b.2.2.1.1 w.2.2.1.1 e10 hclose.2.2.1.1, hcoord a.2.2.1.2 v.2.2.1.2 b.2.2.1.2 w.2.2.1.2 e11 hclose.2.2.1.2⟩, hcoord a.2.2.2 v.2.2.2 b.2.2.2 w.2.2.2 e12 hclose.2.2.2⟩⟩⟩)
      K (S6v ×ˢ S7v) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        exact ⟨hclose6S v.1 hv1 w.1 hw1, hclose7S v.2 hv2 w.2 hw2⟩)
    simp only [Finset.card_product] at h
    rw [hS6card, hS7card] at h
    have htotal : Fintype.card (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)))) = 96889010407 := by
      simp [Fintype.card_prod]
    omega
  obtain ⟨S8v, hS8card, hclose8S⟩ : ∃ S : Finset (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))), S.card = 256 ∧
      ∀ v ∈ S, ∀ w ∈ S, (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) v w := by
    refine ⟨((({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7))) ×ˢ (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)))), ?_, ?_⟩
    · simp only [Finset.card_product]
      have hcardS : ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)).card = 4 := by decide
      rw [hcardS]
    · intro v hv w hw
      obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
      obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
      obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
      obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
      obtain ⟨hv21, hv22⟩ := Finset.mem_product.mp hv2
      obtain ⟨hw21, hw22⟩ := Finset.mem_product.mp hw2
      exact ⟨⟨hclose2 v.1.1 hv11 w.1.1 hw11,
        hclose2 v.1.2 hv12 w.1.2 hw12⟩,
        ⟨hclose2 v.2.1 hv21 w.2.1 hw21,
        hclose2 v.2.2 hv22 w.2.2 hw22⟩⟩
  obtain ⟨hcard14, hindep14⟩ := hlower
    (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))
    (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) _ _ hindep6 hindep8
  have hupper14 : ∀ K : Finset ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) => (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) a.1 b.1 ∧ (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) a.2 b.2) a b)) →
      K.card ≤ 41395451 := by
    intro K hK
    classical
    have h := hupper (fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) => (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) a.1 b.1 ∧ (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) a.2 b.2)
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1.1 + w.1.1.1.1 = a.1.1.1.1 + v.1.1.1.1 := congrArg (fun x => x.1.1.1.1) e
        have e1 : b.1.1.1.2 + w.1.1.1.2 = a.1.1.1.2 + v.1.1.1.2 := congrArg (fun x => x.1.1.1.2) e
        have e2 : b.1.1.2.1 + w.1.1.2.1 = a.1.1.2.1 + v.1.1.2.1 := congrArg (fun x => x.1.1.2.1) e
        have e3 : b.1.1.2.2 + w.1.1.2.2 = a.1.1.2.2 + v.1.1.2.2 := congrArg (fun x => x.1.1.2.2) e
        have e4 : b.1.2.1 + w.1.2.1 = a.1.2.1 + v.1.2.1 := congrArg (fun x => x.1.2.1) e
        have e5 : b.1.2.2 + w.1.2.2 = a.1.2.2 + v.1.2.2 := congrArg (fun x => x.1.2.2) e
        have e6 : b.2.1.1.1 + w.2.1.1.1 = a.2.1.1.1 + v.2.1.1.1 := congrArg (fun x => x.2.1.1.1) e
        have e7 : b.2.1.1.2 + w.2.1.1.2 = a.2.1.1.2 + v.2.1.1.2 := congrArg (fun x => x.2.1.1.2) e
        have e8 : b.2.1.2.1 + w.2.1.2.1 = a.2.1.2.1 + v.2.1.2.1 := congrArg (fun x => x.2.1.2.1) e
        have e9 : b.2.1.2.2 + w.2.1.2.2 = a.2.1.2.2 + v.2.1.2.2 := congrArg (fun x => x.2.1.2.2) e
        have e10 : b.2.2.1.1 + w.2.2.1.1 = a.2.2.1.1 + v.2.2.1.1 := congrArg (fun x => x.2.2.1.1) e
        have e11 : b.2.2.1.2 + w.2.2.1.2 = a.2.2.1.2 + v.2.2.1.2 := congrArg (fun x => x.2.2.1.2) e
        have e12 : b.2.2.2.1 + w.2.2.2.1 = a.2.2.2.1 + v.2.2.2.1 := congrArg (fun x => x.2.2.2.1) e
        have e13 : b.2.2.2.2 + w.2.2.2.2 = a.2.2.2.2 + v.2.2.2.2 := congrArg (fun x => x.2.2.2.2) e
        exact ⟨⟨⟨⟨hcoord a.1.1.1.1 v.1.1.1.1 b.1.1.1.1 w.1.1.1.1 e0 hclose.1.1.1.1, hcoord a.1.1.1.2 v.1.1.1.2 b.1.1.1.2 w.1.1.1.2 e1 hclose.1.1.1.2⟩, ⟨hcoord a.1.1.2.1 v.1.1.2.1 b.1.1.2.1 w.1.1.2.1 e2 hclose.1.1.2.1, hcoord a.1.1.2.2 v.1.1.2.2 b.1.1.2.2 w.1.1.2.2 e3 hclose.1.1.2.2⟩⟩, ⟨hcoord a.1.2.1 v.1.2.1 b.1.2.1 w.1.2.1 e4 hclose.1.2.1, hcoord a.1.2.2 v.1.2.2 b.1.2.2 w.1.2.2 e5 hclose.1.2.2⟩⟩, ⟨⟨⟨hcoord a.2.1.1.1 v.2.1.1.1 b.2.1.1.1 w.2.1.1.1 e6 hclose.2.1.1.1, hcoord a.2.1.1.2 v.2.1.1.2 b.2.1.1.2 w.2.1.1.2 e7 hclose.2.1.1.2⟩, ⟨hcoord a.2.1.2.1 v.2.1.2.1 b.2.1.2.1 w.2.1.2.1 e8 hclose.2.1.2.1, hcoord a.2.1.2.2 v.2.1.2.2 b.2.1.2.2 w.2.1.2.2 e9 hclose.2.1.2.2⟩⟩, ⟨⟨hcoord a.2.2.1.1 v.2.2.1.1 b.2.2.1.1 w.2.2.1.1 e10 hclose.2.2.1.1, hcoord a.2.2.1.2 v.2.2.1.2 b.2.2.1.2 w.2.2.1.2 e11 hclose.2.2.1.2⟩, ⟨hcoord a.2.2.2.1 v.2.2.2.1 b.2.2.2.1 w.2.2.2.1 e12 hclose.2.2.2.1, hcoord a.2.2.2.2 v.2.2.2.2 b.2.2.2.2 w.2.2.2.2 e13 hclose.2.2.2.2⟩⟩⟩⟩)
      K (S6v ×ˢ S8v) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        exact ⟨hclose6S v.1 hv1 w.1 hw1, hclose8S v.2 hv2 w.2 hw2⟩)
    simp only [Finset.card_product] at h
    rw [hS6card, hS8card] at h
    have htotal : Fintype.card ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) = 678223072849 := by
      simp [Fintype.card_prod]
    omega
  obtain ⟨hcard15, hindep15⟩ := hlower
    (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))
    (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) _ _ hindep7 hindep8
  have hupper15 : ∀ K : Finset ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) => (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) a.1 b.1 ∧ (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) a.2 b.2) a b)) →
      K.card ≤ 144884079 := by
    intro K hK
    classical
    have h := hupper (fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) => (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))) a.1 b.1 ∧ (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) a.2 b.2)
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1.1 + w.1.1.1.1 = a.1.1.1.1 + v.1.1.1.1 := congrArg (fun x => x.1.1.1.1) e
        have e1 : b.1.1.1.2 + w.1.1.1.2 = a.1.1.1.2 + v.1.1.1.2 := congrArg (fun x => x.1.1.1.2) e
        have e2 : b.1.1.2.1 + w.1.1.2.1 = a.1.1.2.1 + v.1.1.2.1 := congrArg (fun x => x.1.1.2.1) e
        have e3 : b.1.1.2.2 + w.1.1.2.2 = a.1.1.2.2 + v.1.1.2.2 := congrArg (fun x => x.1.1.2.2) e
        have e4 : b.1.2.1.1 + w.1.2.1.1 = a.1.2.1.1 + v.1.2.1.1 := congrArg (fun x => x.1.2.1.1) e
        have e5 : b.1.2.1.2 + w.1.2.1.2 = a.1.2.1.2 + v.1.2.1.2 := congrArg (fun x => x.1.2.1.2) e
        have e6 : b.1.2.2 + w.1.2.2 = a.1.2.2 + v.1.2.2 := congrArg (fun x => x.1.2.2) e
        have e7 : b.2.1.1.1 + w.2.1.1.1 = a.2.1.1.1 + v.2.1.1.1 := congrArg (fun x => x.2.1.1.1) e
        have e8 : b.2.1.1.2 + w.2.1.1.2 = a.2.1.1.2 + v.2.1.1.2 := congrArg (fun x => x.2.1.1.2) e
        have e9 : b.2.1.2.1 + w.2.1.2.1 = a.2.1.2.1 + v.2.1.2.1 := congrArg (fun x => x.2.1.2.1) e
        have e10 : b.2.1.2.2 + w.2.1.2.2 = a.2.1.2.2 + v.2.1.2.2 := congrArg (fun x => x.2.1.2.2) e
        have e11 : b.2.2.1.1 + w.2.2.1.1 = a.2.2.1.1 + v.2.2.1.1 := congrArg (fun x => x.2.2.1.1) e
        have e12 : b.2.2.1.2 + w.2.2.1.2 = a.2.2.1.2 + v.2.2.1.2 := congrArg (fun x => x.2.2.1.2) e
        have e13 : b.2.2.2.1 + w.2.2.2.1 = a.2.2.2.1 + v.2.2.2.1 := congrArg (fun x => x.2.2.2.1) e
        have e14 : b.2.2.2.2 + w.2.2.2.2 = a.2.2.2.2 + v.2.2.2.2 := congrArg (fun x => x.2.2.2.2) e
        exact ⟨⟨⟨⟨hcoord a.1.1.1.1 v.1.1.1.1 b.1.1.1.1 w.1.1.1.1 e0 hclose.1.1.1.1, hcoord a.1.1.1.2 v.1.1.1.2 b.1.1.1.2 w.1.1.1.2 e1 hclose.1.1.1.2⟩, ⟨hcoord a.1.1.2.1 v.1.1.2.1 b.1.1.2.1 w.1.1.2.1 e2 hclose.1.1.2.1, hcoord a.1.1.2.2 v.1.1.2.2 b.1.1.2.2 w.1.1.2.2 e3 hclose.1.1.2.2⟩⟩, ⟨⟨hcoord a.1.2.1.1 v.1.2.1.1 b.1.2.1.1 w.1.2.1.1 e4 hclose.1.2.1.1, hcoord a.1.2.1.2 v.1.2.1.2 b.1.2.1.2 w.1.2.1.2 e5 hclose.1.2.1.2⟩, hcoord a.1.2.2 v.1.2.2 b.1.2.2 w.1.2.2 e6 hclose.1.2.2⟩⟩, ⟨⟨⟨hcoord a.2.1.1.1 v.2.1.1.1 b.2.1.1.1 w.2.1.1.1 e7 hclose.2.1.1.1, hcoord a.2.1.1.2 v.2.1.1.2 b.2.1.1.2 w.2.1.1.2 e8 hclose.2.1.1.2⟩, ⟨hcoord a.2.1.2.1 v.2.1.2.1 b.2.1.2.1 w.2.1.2.1 e9 hclose.2.1.2.1, hcoord a.2.1.2.2 v.2.1.2.2 b.2.1.2.2 w.2.1.2.2 e10 hclose.2.1.2.2⟩⟩, ⟨⟨hcoord a.2.2.1.1 v.2.2.1.1 b.2.2.1.1 w.2.2.1.1 e11 hclose.2.2.1.1, hcoord a.2.2.1.2 v.2.2.1.2 b.2.2.1.2 w.2.2.1.2 e12 hclose.2.2.1.2⟩, ⟨hcoord a.2.2.2.1 v.2.2.2.1 b.2.2.2.1 w.2.2.2.1 e13 hclose.2.2.2.1, hcoord a.2.2.2.2 v.2.2.2.2 b.2.2.2.2 w.2.2.2.2 e14 hclose.2.2.2.2⟩⟩⟩⟩)
      K (S7v ×ˢ S8v) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        exact ⟨hclose7S v.1 hv1 w.1 hw1, hclose8S v.2 hv2 w.2 hw2⟩)
    simp only [Finset.card_product] at h
    rw [hS7card, hS8card] at h
    have htotal : Fintype.card ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) = 4747561509943 := by
      simp [Fintype.card_prod]
    omega
  obtain ⟨hcard16, hindep16⟩ := hlower
    (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))))
    (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) _ _ hindep8 hindep8
  have hupper16 : ∀ K : Finset ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) => (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) a.1 b.1 ∧ (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) a.2 b.2) a b)) →
      K.card ≤ 507094277 := by
    intro K hK
    classical
    have h := hupper (fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) => (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) a.1 b.1 ∧ (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))))) a.2 b.2)
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1.1 + w.1.1.1.1 = a.1.1.1.1 + v.1.1.1.1 := congrArg (fun x => x.1.1.1.1) e
        have e1 : b.1.1.1.2 + w.1.1.1.2 = a.1.1.1.2 + v.1.1.1.2 := congrArg (fun x => x.1.1.1.2) e
        have e2 : b.1.1.2.1 + w.1.1.2.1 = a.1.1.2.1 + v.1.1.2.1 := congrArg (fun x => x.1.1.2.1) e
        have e3 : b.1.1.2.2 + w.1.1.2.2 = a.1.1.2.2 + v.1.1.2.2 := congrArg (fun x => x.1.1.2.2) e
        have e4 : b.1.2.1.1 + w.1.2.1.1 = a.1.2.1.1 + v.1.2.1.1 := congrArg (fun x => x.1.2.1.1) e
        have e5 : b.1.2.1.2 + w.1.2.1.2 = a.1.2.1.2 + v.1.2.1.2 := congrArg (fun x => x.1.2.1.2) e
        have e6 : b.1.2.2.1 + w.1.2.2.1 = a.1.2.2.1 + v.1.2.2.1 := congrArg (fun x => x.1.2.2.1) e
        have e7 : b.1.2.2.2 + w.1.2.2.2 = a.1.2.2.2 + v.1.2.2.2 := congrArg (fun x => x.1.2.2.2) e
        have e8 : b.2.1.1.1 + w.2.1.1.1 = a.2.1.1.1 + v.2.1.1.1 := congrArg (fun x => x.2.1.1.1) e
        have e9 : b.2.1.1.2 + w.2.1.1.2 = a.2.1.1.2 + v.2.1.1.2 := congrArg (fun x => x.2.1.1.2) e
        have e10 : b.2.1.2.1 + w.2.1.2.1 = a.2.1.2.1 + v.2.1.2.1 := congrArg (fun x => x.2.1.2.1) e
        have e11 : b.2.1.2.2 + w.2.1.2.2 = a.2.1.2.2 + v.2.1.2.2 := congrArg (fun x => x.2.1.2.2) e
        have e12 : b.2.2.1.1 + w.2.2.1.1 = a.2.2.1.1 + v.2.2.1.1 := congrArg (fun x => x.2.2.1.1) e
        have e13 : b.2.2.1.2 + w.2.2.1.2 = a.2.2.1.2 + v.2.2.1.2 := congrArg (fun x => x.2.2.1.2) e
        have e14 : b.2.2.2.1 + w.2.2.2.1 = a.2.2.2.1 + v.2.2.2.1 := congrArg (fun x => x.2.2.2.1) e
        have e15 : b.2.2.2.2 + w.2.2.2.2 = a.2.2.2.2 + v.2.2.2.2 := congrArg (fun x => x.2.2.2.2) e
        exact ⟨⟨⟨⟨hcoord a.1.1.1.1 v.1.1.1.1 b.1.1.1.1 w.1.1.1.1 e0 hclose.1.1.1.1, hcoord a.1.1.1.2 v.1.1.1.2 b.1.1.1.2 w.1.1.1.2 e1 hclose.1.1.1.2⟩, ⟨hcoord a.1.1.2.1 v.1.1.2.1 b.1.1.2.1 w.1.1.2.1 e2 hclose.1.1.2.1, hcoord a.1.1.2.2 v.1.1.2.2 b.1.1.2.2 w.1.1.2.2 e3 hclose.1.1.2.2⟩⟩, ⟨⟨hcoord a.1.2.1.1 v.1.2.1.1 b.1.2.1.1 w.1.2.1.1 e4 hclose.1.2.1.1, hcoord a.1.2.1.2 v.1.2.1.2 b.1.2.1.2 w.1.2.1.2 e5 hclose.1.2.1.2⟩, ⟨hcoord a.1.2.2.1 v.1.2.2.1 b.1.2.2.1 w.1.2.2.1 e6 hclose.1.2.2.1, hcoord a.1.2.2.2 v.1.2.2.2 b.1.2.2.2 w.1.2.2.2 e7 hclose.1.2.2.2⟩⟩⟩, ⟨⟨⟨hcoord a.2.1.1.1 v.2.1.1.1 b.2.1.1.1 w.2.1.1.1 e8 hclose.2.1.1.1, hcoord a.2.1.1.2 v.2.1.1.2 b.2.1.1.2 w.2.1.1.2 e9 hclose.2.1.1.2⟩, ⟨hcoord a.2.1.2.1 v.2.1.2.1 b.2.1.2.1 w.2.1.2.1 e10 hclose.2.1.2.1, hcoord a.2.1.2.2 v.2.1.2.2 b.2.1.2.2 w.2.1.2.2 e11 hclose.2.1.2.2⟩⟩, ⟨⟨hcoord a.2.2.1.1 v.2.2.1.1 b.2.2.1.1 w.2.2.1.1 e12 hclose.2.2.1.1, hcoord a.2.2.1.2 v.2.2.1.2 b.2.2.1.2 w.2.2.1.2 e13 hclose.2.2.1.2⟩, ⟨hcoord a.2.2.2.1 v.2.2.2.1 b.2.2.2.1 w.2.2.2.1 e14 hclose.2.2.2.1, hcoord a.2.2.2.2 v.2.2.2.2 b.2.2.2.2 w.2.2.2.2 e15 hclose.2.2.2.2⟩⟩⟩⟩)
      K (S8v ×ˢ S8v) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        exact ⟨hclose8S v.1 hv1 w.1 hw1, hclose8S v.2 hv2 w.2 hw2⟩)
    simp only [Finset.card_product] at h
    rw [hS8card] at h
    have htotal : Fintype.card ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) = 33232930569601 := by
      simp [Fintype.card_prod]
    omega
  have hquad : ∀ {α β γ δ : Type} [DecidableEq α] [DecidableEq β]
      [DecidableEq γ] [DecidableEq δ] (closeA : α → α → Prop)
      (closeB : β → β → Prop) (closeC : γ → γ → Prop) (closeD : δ → δ → Prop)
      (K : Finset α) (L : Finset β) (M : Finset γ) (N : Finset δ),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ closeA a b) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ closeB a b) →
      (∀ a ∈ M, ∀ b ∈ M, a ≠ b → ¬ closeC a b) →
      (∀ a ∈ N, ∀ b ∈ N, a ≠ b → ¬ closeD a b) →
      (((K ×ˢ L) ×ˢ M) ×ˢ N).card = K.card * L.card * M.card * N.card ∧
      ∀ a ∈ ((K ×ˢ L) ×ˢ M) ×ˢ N, ∀ b ∈ ((K ×ˢ L) ×ˢ M) ×ˢ N, a ≠ b →
      ¬ (((closeA a.1.1.1 b.1.1.1 ∧ closeB a.1.1.2 b.1.1.2) ∧
        closeC a.1.2 b.1.2) ∧ closeD a.2 b.2) := by
    intro α β γ δ _ _ _ _ closeA closeB closeC closeD K L M N hK hL hM hN
    obtain ⟨hc1, hi1⟩ := hlower closeA closeB K L hK hL
    obtain ⟨hc2, hi2⟩ := hlower
      (fun a b : α × β => closeA a.1 b.1 ∧ closeB a.2 b.2) closeC
      (K ×ˢ L) M hi1 hM
    obtain ⟨hc3, hi3⟩ := hlower
      (fun a b : (α × β) × γ =>
        (closeA a.1.1 b.1.1 ∧ closeB a.1.2 b.1.2) ∧ closeC a.2 b.2) closeD
      ((K ×ˢ L) ×ˢ M) N hi2 hN
    exact ⟨by rw [hc3, hc2, hc1], hi3⟩
  have hpack : ∀ {α : Type} [AddCommGroup α] [Fintype α] [DecidableEq α]
      (close : α → α → Prop),
      (∀ a b v w : α, b + w = a + v → close v w → close a b) →
      ∀ K S : Finset α, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ close a b) →
      (∀ v ∈ S, ∀ w ∈ S, close v w) →
      (∀ v ∈ S, ∀ w ∈ S, v ≠ w →
        Disjoint (K.image fun x => x + v) (K.image fun x => x + w)) ∧
      S.card * K.card ≤ Fintype.card α := by
    intro α _ _ _ close htrans K S hK hS
    refine ⟨?_, hupper close htrans K S hK hS⟩
    intro v hv w hw hvw
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hbw⟩ := Finset.mem_image.mp hy
    have hab : a ≠ b := by
      rintro rfl
      exact hvw (add_left_cancel hbw).symm
    exact hK a ha b hb hab (htrans a b v w hbw (hS v hv w hw))
  have hdil : ∀ p q : ZMod 7,
      (3 * (q - p) ∈ ({0, 3, 4} : Finset (ZMod 7)) ↔
        q - p ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
      (4 * (q - p) ∈ ({0, 3, 4} : Finset (ZMod 7)) ↔
        q - p ∈ ({0, 1, 6} : Finset (ZMod 7))) := by decide
  refine ⟨hquad, hpack, hdil,
    ⟨_, by rw [hcard12, hcard6, hcard4]; decide, hindep12⟩, hupper12,
    ⟨_, by rw [hcard14, hcard6, hcard8, hcard4]; decide, hindep14⟩, hupper14,
    ⟨_, by rw [hcard16, hcard8, hcard4]; decide, hindep16⟩, hupper16,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

