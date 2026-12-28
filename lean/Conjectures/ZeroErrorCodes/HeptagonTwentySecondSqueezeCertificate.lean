import Mathlib

theorem Conjectures.ZeroErrorCodes.HeptagonTwentySecondSqueezeCertificate : (∃ K : Finset (((((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × ZMod 7) × ZMod 7), 90000000000 ≤ K.card ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((((((b.1.1.1.1.1.1.1 - a.1.1.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.1.1.2.1 - a.1.1.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.1.2.2 - a.1.1.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.1.1.2.1.1 - a.1.1.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2.1.2 - a.1.1.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.1.2.2.1 - a.1.1.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2.2.2 - a.1.1.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.1.1.1.2.1.1.1 - a.1.1.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.1.1.2 - a.1.1.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.1.2.1 - a.1.1.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.1.2.2 - a.1.1.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.1.2.2.1.1 - a.1.1.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2.1.2 - a.1.1.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.2.2.1 - a.1.1.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2.2.2 - a.1.1.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ (((b.1.1.2.1.1 - a.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.2 - a.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.2.1 - a.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.2 - a.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (∀ K : Finset (((((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × ZMod 7) × ZMod 7), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((((((b.1.1.1.1.1.1.1 - a.1.1.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.1.1.2.1 - a.1.1.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.1.2.2 - a.1.1.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.1.1.2.1.1 - a.1.1.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2.1.2 - a.1.1.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.1.2.2.1 - a.1.1.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2.2.2 - a.1.1.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.1.1.1.2.1.1.1 - a.1.1.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.1.1.2 - a.1.1.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.1.2.1 - a.1.1.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.1.2.2 - a.1.1.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.1.2.2.1.1 - a.1.1.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2.1.2 - a.1.1.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.2.2.1 - a.1.1.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2.2.2 - a.1.1.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ (((b.1.1.2.1.1 - a.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.2 - a.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.2.1 - a.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.2 - a.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _)))) → K.card ≤ 932173978944) ∧ 3 ^ 22 < 90000000000 ∧ 90000000000 ≤ 932173978944 ∧ 4194304 * 932173978944 ≤ 3909821048582988049 := by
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
  have hclose2 : ∀ a ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} :
        Finset (ZMod 7 × ZMod 7)), ∀ b ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} :
        Finset (ZMod 7 × ZMod 7)),
      (b.1 - a.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      decide
  obtain ⟨hcard4, hindep4⟩ := hlower
    (fun a b : ZMod 7 × ZMod 7 => (b.1 - a.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
      (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    (fun a b : ZMod 7 × ZMod 7 => (b.1 - a.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
      (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    _ _ hK10 hK10
  obtain ⟨hcard6, hindep6⟩ := hlower
    (fun a b : (ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7) =>
      ((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))
    (fun a b : ZMod 7 × ZMod 7 => (b.1 - a.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
      (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    _ _ hindep4 hK10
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
  have hK3 : ∀ a ∈ ({0, 2, 4} : Finset (ZMod 7)),
      ∀ b ∈ ({0, 2, 4} : Finset (ZMod 7)), a ≠ b →
      ¬ (b - a ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | decide
  obtain ⟨hcard15, hindep15⟩ := hlower
    (fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) => (((((b.1.1.1.1 - a.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2 - a.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.1 - a.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2 - a.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ ((((b.2.1.1.1 - a.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.1.2 - a.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.1.2.1 - a.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.2.2 - a.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.2.2.1.1 - a.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.1.2 - a.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.2.2.1 - a.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.2.2 - a.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))))
    (fun a b : ZMod 7 => (b - a ∈ ({0, 1, 6} : Finset _)))
    _ _ hindep14 hK3
  have hupper15 : ∀ K : Finset (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ZMod 7),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((((b.1.1.1.1.1 - a.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2 - a.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.1 - a.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2 - a.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ ((b.1.1.2.1 - a.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2 - a.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ ((((b.1.2.1.1.1 - a.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.1.2 - a.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.1.2.1 - a.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2.2 - a.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.2.2.1.1 - a.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.1.2 - a.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.2.1 - a.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2.2 - a.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _)))) →
      K.card ≤ 144884079 := by
    intro K hK
    classical
    have h := hupper (fun a b : (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ZMod 7) => ((((((b.1.1.1.1.1 - a.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2 - a.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.1 - a.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2 - a.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ ((b.1.1.2.1 - a.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2 - a.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ ((((b.1.2.1.1.1 - a.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.1.2 - a.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.1.2.1 - a.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2.2 - a.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.2.2.1.1 - a.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.1.2 - a.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.2.1 - a.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2.2 - a.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _))))
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1.1.1 + w.1.1.1.1.1 = a.1.1.1.1.1 + v.1.1.1.1.1 := congrArg (fun x => x.1.1.1.1.1) e
        have e1 : b.1.1.1.1.2 + w.1.1.1.1.2 = a.1.1.1.1.2 + v.1.1.1.1.2 := congrArg (fun x => x.1.1.1.1.2) e
        have e2 : b.1.1.1.2.1 + w.1.1.1.2.1 = a.1.1.1.2.1 + v.1.1.1.2.1 := congrArg (fun x => x.1.1.1.2.1) e
        have e3 : b.1.1.1.2.2 + w.1.1.1.2.2 = a.1.1.1.2.2 + v.1.1.1.2.2 := congrArg (fun x => x.1.1.1.2.2) e
        have e4 : b.1.1.2.1 + w.1.1.2.1 = a.1.1.2.1 + v.1.1.2.1 := congrArg (fun x => x.1.1.2.1) e
        have e5 : b.1.1.2.2 + w.1.1.2.2 = a.1.1.2.2 + v.1.1.2.2 := congrArg (fun x => x.1.1.2.2) e
        have e6 : b.1.2.1.1.1 + w.1.2.1.1.1 = a.1.2.1.1.1 + v.1.2.1.1.1 := congrArg (fun x => x.1.2.1.1.1) e
        have e7 : b.1.2.1.1.2 + w.1.2.1.1.2 = a.1.2.1.1.2 + v.1.2.1.1.2 := congrArg (fun x => x.1.2.1.1.2) e
        have e8 : b.1.2.1.2.1 + w.1.2.1.2.1 = a.1.2.1.2.1 + v.1.2.1.2.1 := congrArg (fun x => x.1.2.1.2.1) e
        have e9 : b.1.2.1.2.2 + w.1.2.1.2.2 = a.1.2.1.2.2 + v.1.2.1.2.2 := congrArg (fun x => x.1.2.1.2.2) e
        have e10 : b.1.2.2.1.1 + w.1.2.2.1.1 = a.1.2.2.1.1 + v.1.2.2.1.1 := congrArg (fun x => x.1.2.2.1.1) e
        have e11 : b.1.2.2.1.2 + w.1.2.2.1.2 = a.1.2.2.1.2 + v.1.2.2.1.2 := congrArg (fun x => x.1.2.2.1.2) e
        have e12 : b.1.2.2.2.1 + w.1.2.2.2.1 = a.1.2.2.2.1 + v.1.2.2.2.1 := congrArg (fun x => x.1.2.2.2.1) e
        have e13 : b.1.2.2.2.2 + w.1.2.2.2.2 = a.1.2.2.2.2 + v.1.2.2.2.2 := congrArg (fun x => x.1.2.2.2.2) e
        have e14 : b.2 + w.2 = a.2 + v.2 := congrArg (fun x => x.2) e
        exact ⟨⟨⟨⟨⟨hcoord a.1.1.1.1.1 v.1.1.1.1.1 b.1.1.1.1.1 w.1.1.1.1.1 e0 hclose.1.1.1.1.1, hcoord a.1.1.1.1.2 v.1.1.1.1.2 b.1.1.1.1.2 w.1.1.1.1.2 e1 hclose.1.1.1.1.2⟩, ⟨hcoord a.1.1.1.2.1 v.1.1.1.2.1 b.1.1.1.2.1 w.1.1.1.2.1 e2 hclose.1.1.1.2.1, hcoord a.1.1.1.2.2 v.1.1.1.2.2 b.1.1.1.2.2 w.1.1.1.2.2 e3 hclose.1.1.1.2.2⟩⟩, ⟨hcoord a.1.1.2.1 v.1.1.2.1 b.1.1.2.1 w.1.1.2.1 e4 hclose.1.1.2.1, hcoord a.1.1.2.2 v.1.1.2.2 b.1.1.2.2 w.1.1.2.2 e5 hclose.1.1.2.2⟩⟩, ⟨⟨⟨hcoord a.1.2.1.1.1 v.1.2.1.1.1 b.1.2.1.1.1 w.1.2.1.1.1 e6 hclose.1.2.1.1.1, hcoord a.1.2.1.1.2 v.1.2.1.1.2 b.1.2.1.1.2 w.1.2.1.1.2 e7 hclose.1.2.1.1.2⟩, ⟨hcoord a.1.2.1.2.1 v.1.2.1.2.1 b.1.2.1.2.1 w.1.2.1.2.1 e8 hclose.1.2.1.2.1, hcoord a.1.2.1.2.2 v.1.2.1.2.2 b.1.2.1.2.2 w.1.2.1.2.2 e9 hclose.1.2.1.2.2⟩⟩, ⟨⟨hcoord a.1.2.2.1.1 v.1.2.2.1.1 b.1.2.2.1.1 w.1.2.2.1.1 e10 hclose.1.2.2.1.1, hcoord a.1.2.2.1.2 v.1.2.2.1.2 b.1.2.2.1.2 w.1.2.2.1.2 e11 hclose.1.2.2.1.2⟩, ⟨hcoord a.1.2.2.2.1 v.1.2.2.2.1 b.1.2.2.2.1 w.1.2.2.2.1 e12 hclose.1.2.2.2.1, hcoord a.1.2.2.2.2 v.1.2.2.2.2 b.1.2.2.2.2 w.1.2.2.2.2 e13 hclose.1.2.2.2.2⟩⟩⟩⟩, hcoord a.2 v.2 b.2 w.2 e14 hclose.2⟩)
      K ((S6v ×ˢ S8v) ×ˢ ({0, 1} : Finset (ZMod 7))) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
        obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
        refine ⟨⟨hclose6S v.1.1 hv11 w.1.1 hw11,
          hclose8S v.1.2 hv12 w.1.2 hw12⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv2 hw2
        rcases hv2 with h1 | h1 <;> rcases hw2 with h2 | h2 <;> rw [h1, h2] <;> decide)
    simp only [Finset.card_product] at h
    rw [hS6card, hS8card,
      show ({0, 1} : Finset (ZMod 7)).card = 2 from by decide] at h
    have htotal : Fintype.card (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ZMod 7) = 4747561509943 := by
      simp [Fintype.card_prod]
    omega
  obtain ⟨hcard16, hindep16⟩ := hlower
    (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset _))))))
    (fun a b : (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((b.1.1.1 - a.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset _))))))
    _ _ hindep8 hindep8
  have hupper16 : ∀ K : Finset ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((b.1.1.1.1 - a.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2 - a.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.1 - a.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2 - a.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.2.1.1 - a.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2 - a.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.1 - a.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2 - a.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.2.1.1.1 - a.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.1.2 - a.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.1.2.1 - a.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.2.2 - a.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.2.2.1.1 - a.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.1.2 - a.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.2.2.1 - a.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.2.2 - a.2.2.2.2 ∈ ({0, 1, 6} : Finset _))))))) →
      K.card ≤ 507094277 := by
    intro K hK
    classical
    have h := hupper (fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) => (((((b.1.1.1.1 - a.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2 - a.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.1 - a.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2 - a.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.2.1.1 - a.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2 - a.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.1 - a.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2 - a.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.2.1.1.1 - a.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.1.2 - a.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.1.2.1 - a.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.2.2 - a.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.2.2.1.1 - a.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.1.2 - a.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.2.2.1 - a.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.2.2 - a.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))))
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
  obtain ⟨hcard18, hindep18⟩ := hlower
    (fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) => (((((b.1.1.1.1 - a.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2 - a.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.1 - a.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2 - a.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.2.1.1 - a.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2 - a.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.1 - a.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2 - a.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.2.1.1.1 - a.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.1.2 - a.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.1.2.1 - a.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.2.2 - a.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.2.2.1.1 - a.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.1.2 - a.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.2.2.1 - a.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.2.2 - a.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))))
    (fun a b : (ZMod 7 × ZMod 7) => ((b.1 - a.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _))))
    _ _ hindep16 hK10
  have hupper18 : ∀ K : Finset (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × (ZMod 7 × ZMod 7)),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((((b.1.1.1.1.1 - a.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2 - a.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.1 - a.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2 - a.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.2.1.1 - a.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.2 - a.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.2.1 - a.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.2 - a.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.1.2.1.1.1 - a.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.1.2 - a.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.1.2.1 - a.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2.2 - a.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.2.2.1.1 - a.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.1.2 - a.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.2.1 - a.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2.2 - a.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset _))))) →
      K.card ≤ 6211904899 := by
    intro K hK
    classical
    have h := hupper (fun a b : (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × (ZMod 7 × ZMod 7)) => ((((((b.1.1.1.1.1 - a.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2 - a.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.1 - a.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2 - a.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.2.1.1 - a.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.2 - a.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.2.1 - a.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.2 - a.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.1.2.1.1.1 - a.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.1.2 - a.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.1.2.1 - a.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2.2 - a.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.2.2.1.1 - a.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.1.2 - a.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.2.1 - a.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2.2 - a.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset _)))))
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1.1.1 + w.1.1.1.1.1 = a.1.1.1.1.1 + v.1.1.1.1.1 := congrArg (fun x => x.1.1.1.1.1) e
        have e1 : b.1.1.1.1.2 + w.1.1.1.1.2 = a.1.1.1.1.2 + v.1.1.1.1.2 := congrArg (fun x => x.1.1.1.1.2) e
        have e2 : b.1.1.1.2.1 + w.1.1.1.2.1 = a.1.1.1.2.1 + v.1.1.1.2.1 := congrArg (fun x => x.1.1.1.2.1) e
        have e3 : b.1.1.1.2.2 + w.1.1.1.2.2 = a.1.1.1.2.2 + v.1.1.1.2.2 := congrArg (fun x => x.1.1.1.2.2) e
        have e4 : b.1.1.2.1.1 + w.1.1.2.1.1 = a.1.1.2.1.1 + v.1.1.2.1.1 := congrArg (fun x => x.1.1.2.1.1) e
        have e5 : b.1.1.2.1.2 + w.1.1.2.1.2 = a.1.1.2.1.2 + v.1.1.2.1.2 := congrArg (fun x => x.1.1.2.1.2) e
        have e6 : b.1.1.2.2.1 + w.1.1.2.2.1 = a.1.1.2.2.1 + v.1.1.2.2.1 := congrArg (fun x => x.1.1.2.2.1) e
        have e7 : b.1.1.2.2.2 + w.1.1.2.2.2 = a.1.1.2.2.2 + v.1.1.2.2.2 := congrArg (fun x => x.1.1.2.2.2) e
        have e8 : b.1.2.1.1.1 + w.1.2.1.1.1 = a.1.2.1.1.1 + v.1.2.1.1.1 := congrArg (fun x => x.1.2.1.1.1) e
        have e9 : b.1.2.1.1.2 + w.1.2.1.1.2 = a.1.2.1.1.2 + v.1.2.1.1.2 := congrArg (fun x => x.1.2.1.1.2) e
        have e10 : b.1.2.1.2.1 + w.1.2.1.2.1 = a.1.2.1.2.1 + v.1.2.1.2.1 := congrArg (fun x => x.1.2.1.2.1) e
        have e11 : b.1.2.1.2.2 + w.1.2.1.2.2 = a.1.2.1.2.2 + v.1.2.1.2.2 := congrArg (fun x => x.1.2.1.2.2) e
        have e12 : b.1.2.2.1.1 + w.1.2.2.1.1 = a.1.2.2.1.1 + v.1.2.2.1.1 := congrArg (fun x => x.1.2.2.1.1) e
        have e13 : b.1.2.2.1.2 + w.1.2.2.1.2 = a.1.2.2.1.2 + v.1.2.2.1.2 := congrArg (fun x => x.1.2.2.1.2) e
        have e14 : b.1.2.2.2.1 + w.1.2.2.2.1 = a.1.2.2.2.1 + v.1.2.2.2.1 := congrArg (fun x => x.1.2.2.2.1) e
        have e15 : b.1.2.2.2.2 + w.1.2.2.2.2 = a.1.2.2.2.2 + v.1.2.2.2.2 := congrArg (fun x => x.1.2.2.2.2) e
        have e16 : b.2.1 + w.2.1 = a.2.1 + v.2.1 := congrArg (fun x => x.2.1) e
        have e17 : b.2.2 + w.2.2 = a.2.2 + v.2.2 := congrArg (fun x => x.2.2) e
        exact ⟨⟨⟨⟨⟨hcoord a.1.1.1.1.1 v.1.1.1.1.1 b.1.1.1.1.1 w.1.1.1.1.1 e0 hclose.1.1.1.1.1, hcoord a.1.1.1.1.2 v.1.1.1.1.2 b.1.1.1.1.2 w.1.1.1.1.2 e1 hclose.1.1.1.1.2⟩, ⟨hcoord a.1.1.1.2.1 v.1.1.1.2.1 b.1.1.1.2.1 w.1.1.1.2.1 e2 hclose.1.1.1.2.1, hcoord a.1.1.1.2.2 v.1.1.1.2.2 b.1.1.1.2.2 w.1.1.1.2.2 e3 hclose.1.1.1.2.2⟩⟩, ⟨⟨hcoord a.1.1.2.1.1 v.1.1.2.1.1 b.1.1.2.1.1 w.1.1.2.1.1 e4 hclose.1.1.2.1.1, hcoord a.1.1.2.1.2 v.1.1.2.1.2 b.1.1.2.1.2 w.1.1.2.1.2 e5 hclose.1.1.2.1.2⟩, ⟨hcoord a.1.1.2.2.1 v.1.1.2.2.1 b.1.1.2.2.1 w.1.1.2.2.1 e6 hclose.1.1.2.2.1, hcoord a.1.1.2.2.2 v.1.1.2.2.2 b.1.1.2.2.2 w.1.1.2.2.2 e7 hclose.1.1.2.2.2⟩⟩⟩, ⟨⟨⟨hcoord a.1.2.1.1.1 v.1.2.1.1.1 b.1.2.1.1.1 w.1.2.1.1.1 e8 hclose.1.2.1.1.1, hcoord a.1.2.1.1.2 v.1.2.1.1.2 b.1.2.1.1.2 w.1.2.1.1.2 e9 hclose.1.2.1.1.2⟩, ⟨hcoord a.1.2.1.2.1 v.1.2.1.2.1 b.1.2.1.2.1 w.1.2.1.2.1 e10 hclose.1.2.1.2.1, hcoord a.1.2.1.2.2 v.1.2.1.2.2 b.1.2.1.2.2 w.1.2.1.2.2 e11 hclose.1.2.1.2.2⟩⟩, ⟨⟨hcoord a.1.2.2.1.1 v.1.2.2.1.1 b.1.2.2.1.1 w.1.2.2.1.1 e12 hclose.1.2.2.1.1, hcoord a.1.2.2.1.2 v.1.2.2.1.2 b.1.2.2.1.2 w.1.2.2.1.2 e13 hclose.1.2.2.1.2⟩, ⟨hcoord a.1.2.2.2.1 v.1.2.2.2.1 b.1.2.2.2.1 w.1.2.2.2.1 e14 hclose.1.2.2.2.1, hcoord a.1.2.2.2.2 v.1.2.2.2.2 b.1.2.2.2.2 w.1.2.2.2.2 e15 hclose.1.2.2.2.2⟩⟩⟩⟩, ⟨hcoord a.2.1 v.2.1 b.2.1 w.2.1 e16 hclose.2.1, hcoord a.2.2 v.2.2 b.2.2 w.2.2 e17 hclose.2.2⟩⟩)
      K ((S8v ×ˢ S8v) ×ˢ (({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7)))) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
        obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
        obtain ⟨hv21, hv22⟩ := Finset.mem_product.mp hv2
        obtain ⟨hw21, hw22⟩ := Finset.mem_product.mp hw2
        refine ⟨⟨hclose8S v.1.1 hv11 w.1.1 hw11,
          hclose8S v.1.2 hv12 w.1.2 hw12⟩, ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv21 hw21
          rcases hv21 with h1 | h1 <;> rcases hw21 with h2 | h2 <;> rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv22 hw22
          rcases hv22 with h1 | h1 <;> rcases hw22 with h2 | h2 <;> rw [h1, h2] <;> decide)
    simp only [Finset.card_product] at h
    rw [hS8card,
      show ({0, 1} : Finset (ZMod 7)).card = 2 from by decide] at h
    have htotal : Fintype.card (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × (ZMod 7 × ZMod 7)) = 1628413597910449 := by
      simp [Fintype.card_prod]
    omega
  obtain ⟨hcard20, hindep20⟩ := hlower
    (fun a b : ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) => (((((b.1.1.1.1 - a.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2 - a.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.1 - a.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2 - a.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.2.1.1 - a.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2 - a.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.1 - a.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2 - a.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.2.1.1.1 - a.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.1.2 - a.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.1.2.1 - a.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.2.2 - a.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.2.2.1.1 - a.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.1.2 - a.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.2.2.1 - a.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.2.2 - a.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))))
    (fun a b : ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) => (((b.1.1 - a.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.1 - a.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2 - a.2.2 ∈ ({0, 1, 6} : Finset _)))))
    _ _ hindep16 hindep4
  have hupper20 : ∀ K : Finset (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((((b.1.1.1.1.1 - a.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2 - a.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.1 - a.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2 - a.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.2.1.1 - a.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.2 - a.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.2.1 - a.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.2 - a.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.1.2.1.1.1 - a.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.1.2 - a.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.1.2.1 - a.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2.2 - a.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.2.2.1.1 - a.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.1.2 - a.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.2.1 - a.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2.2 - a.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) →
      K.card ≤ 76095835015 := by
    intro K hK
    classical
    have h := hupper (fun a b : (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((((b.1.1.1.1.1 - a.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2 - a.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.1 - a.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2 - a.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.2.1.1 - a.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.2 - a.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.2.1 - a.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.2 - a.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.1.2.1.1.1 - a.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.1.2 - a.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.1.2.1 - a.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2.2 - a.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.2.2.1.1 - a.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.1.2 - a.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.2.1 - a.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2.2 - a.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset _))))))
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1.1.1 + w.1.1.1.1.1 = a.1.1.1.1.1 + v.1.1.1.1.1 := congrArg (fun x => x.1.1.1.1.1) e
        have e1 : b.1.1.1.1.2 + w.1.1.1.1.2 = a.1.1.1.1.2 + v.1.1.1.1.2 := congrArg (fun x => x.1.1.1.1.2) e
        have e2 : b.1.1.1.2.1 + w.1.1.1.2.1 = a.1.1.1.2.1 + v.1.1.1.2.1 := congrArg (fun x => x.1.1.1.2.1) e
        have e3 : b.1.1.1.2.2 + w.1.1.1.2.2 = a.1.1.1.2.2 + v.1.1.1.2.2 := congrArg (fun x => x.1.1.1.2.2) e
        have e4 : b.1.1.2.1.1 + w.1.1.2.1.1 = a.1.1.2.1.1 + v.1.1.2.1.1 := congrArg (fun x => x.1.1.2.1.1) e
        have e5 : b.1.1.2.1.2 + w.1.1.2.1.2 = a.1.1.2.1.2 + v.1.1.2.1.2 := congrArg (fun x => x.1.1.2.1.2) e
        have e6 : b.1.1.2.2.1 + w.1.1.2.2.1 = a.1.1.2.2.1 + v.1.1.2.2.1 := congrArg (fun x => x.1.1.2.2.1) e
        have e7 : b.1.1.2.2.2 + w.1.1.2.2.2 = a.1.1.2.2.2 + v.1.1.2.2.2 := congrArg (fun x => x.1.1.2.2.2) e
        have e8 : b.1.2.1.1.1 + w.1.2.1.1.1 = a.1.2.1.1.1 + v.1.2.1.1.1 := congrArg (fun x => x.1.2.1.1.1) e
        have e9 : b.1.2.1.1.2 + w.1.2.1.1.2 = a.1.2.1.1.2 + v.1.2.1.1.2 := congrArg (fun x => x.1.2.1.1.2) e
        have e10 : b.1.2.1.2.1 + w.1.2.1.2.1 = a.1.2.1.2.1 + v.1.2.1.2.1 := congrArg (fun x => x.1.2.1.2.1) e
        have e11 : b.1.2.1.2.2 + w.1.2.1.2.2 = a.1.2.1.2.2 + v.1.2.1.2.2 := congrArg (fun x => x.1.2.1.2.2) e
        have e12 : b.1.2.2.1.1 + w.1.2.2.1.1 = a.1.2.2.1.1 + v.1.2.2.1.1 := congrArg (fun x => x.1.2.2.1.1) e
        have e13 : b.1.2.2.1.2 + w.1.2.2.1.2 = a.1.2.2.1.2 + v.1.2.2.1.2 := congrArg (fun x => x.1.2.2.1.2) e
        have e14 : b.1.2.2.2.1 + w.1.2.2.2.1 = a.1.2.2.2.1 + v.1.2.2.2.1 := congrArg (fun x => x.1.2.2.2.1) e
        have e15 : b.1.2.2.2.2 + w.1.2.2.2.2 = a.1.2.2.2.2 + v.1.2.2.2.2 := congrArg (fun x => x.1.2.2.2.2) e
        have e16 : b.2.1.1 + w.2.1.1 = a.2.1.1 + v.2.1.1 := congrArg (fun x => x.2.1.1) e
        have e17 : b.2.1.2 + w.2.1.2 = a.2.1.2 + v.2.1.2 := congrArg (fun x => x.2.1.2) e
        have e18 : b.2.2.1 + w.2.2.1 = a.2.2.1 + v.2.2.1 := congrArg (fun x => x.2.2.1) e
        have e19 : b.2.2.2 + w.2.2.2 = a.2.2.2 + v.2.2.2 := congrArg (fun x => x.2.2.2) e
        exact ⟨⟨⟨⟨⟨hcoord a.1.1.1.1.1 v.1.1.1.1.1 b.1.1.1.1.1 w.1.1.1.1.1 e0 hclose.1.1.1.1.1, hcoord a.1.1.1.1.2 v.1.1.1.1.2 b.1.1.1.1.2 w.1.1.1.1.2 e1 hclose.1.1.1.1.2⟩, ⟨hcoord a.1.1.1.2.1 v.1.1.1.2.1 b.1.1.1.2.1 w.1.1.1.2.1 e2 hclose.1.1.1.2.1, hcoord a.1.1.1.2.2 v.1.1.1.2.2 b.1.1.1.2.2 w.1.1.1.2.2 e3 hclose.1.1.1.2.2⟩⟩, ⟨⟨hcoord a.1.1.2.1.1 v.1.1.2.1.1 b.1.1.2.1.1 w.1.1.2.1.1 e4 hclose.1.1.2.1.1, hcoord a.1.1.2.1.2 v.1.1.2.1.2 b.1.1.2.1.2 w.1.1.2.1.2 e5 hclose.1.1.2.1.2⟩, ⟨hcoord a.1.1.2.2.1 v.1.1.2.2.1 b.1.1.2.2.1 w.1.1.2.2.1 e6 hclose.1.1.2.2.1, hcoord a.1.1.2.2.2 v.1.1.2.2.2 b.1.1.2.2.2 w.1.1.2.2.2 e7 hclose.1.1.2.2.2⟩⟩⟩, ⟨⟨⟨hcoord a.1.2.1.1.1 v.1.2.1.1.1 b.1.2.1.1.1 w.1.2.1.1.1 e8 hclose.1.2.1.1.1, hcoord a.1.2.1.1.2 v.1.2.1.1.2 b.1.2.1.1.2 w.1.2.1.1.2 e9 hclose.1.2.1.1.2⟩, ⟨hcoord a.1.2.1.2.1 v.1.2.1.2.1 b.1.2.1.2.1 w.1.2.1.2.1 e10 hclose.1.2.1.2.1, hcoord a.1.2.1.2.2 v.1.2.1.2.2 b.1.2.1.2.2 w.1.2.1.2.2 e11 hclose.1.2.1.2.2⟩⟩, ⟨⟨hcoord a.1.2.2.1.1 v.1.2.2.1.1 b.1.2.2.1.1 w.1.2.2.1.1 e12 hclose.1.2.2.1.1, hcoord a.1.2.2.1.2 v.1.2.2.1.2 b.1.2.2.1.2 w.1.2.2.1.2 e13 hclose.1.2.2.1.2⟩, ⟨hcoord a.1.2.2.2.1 v.1.2.2.2.1 b.1.2.2.2.1 w.1.2.2.2.1 e14 hclose.1.2.2.2.1, hcoord a.1.2.2.2.2 v.1.2.2.2.2 b.1.2.2.2.2 w.1.2.2.2.2 e15 hclose.1.2.2.2.2⟩⟩⟩⟩, ⟨⟨hcoord a.2.1.1 v.2.1.1 b.2.1.1 w.2.1.1 e16 hclose.2.1.1, hcoord a.2.1.2 v.2.1.2 b.2.1.2 w.2.1.2 e17 hclose.2.1.2⟩, ⟨hcoord a.2.2.1 v.2.2.1 b.2.2.1 w.2.2.1 e18 hclose.2.2.1, hcoord a.2.2.2 v.2.2.2 b.2.2.2 w.2.2.2 e19 hclose.2.2.2⟩⟩⟩)
      K ((S8v ×ˢ S8v) ×ˢ ((({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ (({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7))))) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
        obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
        obtain ⟨hv21, hv22⟩ := Finset.mem_product.mp hv2
        obtain ⟨hw21, hw22⟩ := Finset.mem_product.mp hw2
        obtain ⟨hv211, hv212⟩ := Finset.mem_product.mp hv21
        obtain ⟨hw211, hw212⟩ := Finset.mem_product.mp hw21
        obtain ⟨hv221, hv222⟩ := Finset.mem_product.mp hv22
        obtain ⟨hw221, hw222⟩ := Finset.mem_product.mp hw22
        refine ⟨⟨hclose8S v.1.1 hv11 w.1.1 hw11,
          hclose8S v.1.2 hv12 w.1.2 hw12⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv211 hw211
          rcases hv211 with h1 | h1 <;> rcases hw211 with h2 | h2 <;> rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv212 hw212
          rcases hv212 with h1 | h1 <;> rcases hw212 with h2 | h2 <;> rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv221 hw221
          rcases hv221 with h1 | h1 <;> rcases hw221 with h2 | h2 <;> rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv222 hw222
          rcases hv222 with h1 | h1 <;> rcases hw222 with h2 | h2 <;> rw [h1, h2] <;> decide)
    simp only [Finset.card_product] at h
    rw [hS8card,
      show ({0, 1} : Finset (ZMod 7)).card = 2 from by decide] at h
    have htotal : Fintype.card (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) = 79792266297612001 := by
      simp [Fintype.card_prod]
    omega
  haveI : DecidableEq (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) := Classical.decEq _
  haveI : DecidableEq ((((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × ZMod 7) := Classical.decEq _
  obtain ⟨hcard21, hindep21⟩ := hlower
    (fun a b : (((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) => ((((((b.1.1.1.1.1 - a.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2 - a.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.1 - a.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2 - a.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.2.1.1 - a.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.2 - a.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.2.1 - a.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.2 - a.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.1.2.1.1.1 - a.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.1.2 - a.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.1.2.1 - a.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2.2 - a.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.2.2.1.1 - a.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.1.2 - a.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.2.1 - a.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2.2 - a.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ (((b.2.1.1 - a.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.2 - a.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.2.1 - a.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset _))))))
    (fun a b : ZMod 7 => (b - a ∈ ({0, 1, 6} : Finset _)))
    _ _ hindep20 hK3
  have hupper21 : ∀ K : Finset ((((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × ZMod 7),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((((b.1.1.1.1.1.1 - a.1.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.1.2 - a.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.1.2.1 - a.1.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2.2 - a.1.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.1.2.1.1 - a.1.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.1.2 - a.1.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.2.1 - a.1.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2.2 - a.1.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.1.1.2.1.1.1 - a.1.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.1.2 - a.1.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.1.2.1 - a.1.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.2.2 - a.1.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.2.2.1.1 - a.1.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.1.2 - a.1.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.2.2.1 - a.1.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.2.2 - a.1.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ (((b.1.2.1.1 - a.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2 - a.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.1 - a.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2 - a.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _)))) →
      K.card ≤ 266335422555 := by
    intro K hK
    classical
    have h := hupper (fun a b : ((((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × ZMod 7) => (((((((b.1.1.1.1.1.1 - a.1.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.1.2 - a.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.1.2.1 - a.1.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2.2 - a.1.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.1.2.1.1 - a.1.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.1.2 - a.1.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.2.1 - a.1.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2.2 - a.1.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.1.1.2.1.1.1 - a.1.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.1.2 - a.1.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.1.2.1 - a.1.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.2.2 - a.1.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.2.2.1.1 - a.1.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.1.2 - a.1.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.2.2.1 - a.1.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.2.2 - a.1.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ (((b.1.2.1.1 - a.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2 - a.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.1 - a.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2 - a.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _))))
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1.1.1.1 + w.1.1.1.1.1.1 = a.1.1.1.1.1.1 + v.1.1.1.1.1.1 := congrArg (fun x => x.1.1.1.1.1.1) e
        have e1 : b.1.1.1.1.1.2 + w.1.1.1.1.1.2 = a.1.1.1.1.1.2 + v.1.1.1.1.1.2 := congrArg (fun x => x.1.1.1.1.1.2) e
        have e2 : b.1.1.1.1.2.1 + w.1.1.1.1.2.1 = a.1.1.1.1.2.1 + v.1.1.1.1.2.1 := congrArg (fun x => x.1.1.1.1.2.1) e
        have e3 : b.1.1.1.1.2.2 + w.1.1.1.1.2.2 = a.1.1.1.1.2.2 + v.1.1.1.1.2.2 := congrArg (fun x => x.1.1.1.1.2.2) e
        have e4 : b.1.1.1.2.1.1 + w.1.1.1.2.1.1 = a.1.1.1.2.1.1 + v.1.1.1.2.1.1 := congrArg (fun x => x.1.1.1.2.1.1) e
        have e5 : b.1.1.1.2.1.2 + w.1.1.1.2.1.2 = a.1.1.1.2.1.2 + v.1.1.1.2.1.2 := congrArg (fun x => x.1.1.1.2.1.2) e
        have e6 : b.1.1.1.2.2.1 + w.1.1.1.2.2.1 = a.1.1.1.2.2.1 + v.1.1.1.2.2.1 := congrArg (fun x => x.1.1.1.2.2.1) e
        have e7 : b.1.1.1.2.2.2 + w.1.1.1.2.2.2 = a.1.1.1.2.2.2 + v.1.1.1.2.2.2 := congrArg (fun x => x.1.1.1.2.2.2) e
        have e8 : b.1.1.2.1.1.1 + w.1.1.2.1.1.1 = a.1.1.2.1.1.1 + v.1.1.2.1.1.1 := congrArg (fun x => x.1.1.2.1.1.1) e
        have e9 : b.1.1.2.1.1.2 + w.1.1.2.1.1.2 = a.1.1.2.1.1.2 + v.1.1.2.1.1.2 := congrArg (fun x => x.1.1.2.1.1.2) e
        have e10 : b.1.1.2.1.2.1 + w.1.1.2.1.2.1 = a.1.1.2.1.2.1 + v.1.1.2.1.2.1 := congrArg (fun x => x.1.1.2.1.2.1) e
        have e11 : b.1.1.2.1.2.2 + w.1.1.2.1.2.2 = a.1.1.2.1.2.2 + v.1.1.2.1.2.2 := congrArg (fun x => x.1.1.2.1.2.2) e
        have e12 : b.1.1.2.2.1.1 + w.1.1.2.2.1.1 = a.1.1.2.2.1.1 + v.1.1.2.2.1.1 := congrArg (fun x => x.1.1.2.2.1.1) e
        have e13 : b.1.1.2.2.1.2 + w.1.1.2.2.1.2 = a.1.1.2.2.1.2 + v.1.1.2.2.1.2 := congrArg (fun x => x.1.1.2.2.1.2) e
        have e14 : b.1.1.2.2.2.1 + w.1.1.2.2.2.1 = a.1.1.2.2.2.1 + v.1.1.2.2.2.1 := congrArg (fun x => x.1.1.2.2.2.1) e
        have e15 : b.1.1.2.2.2.2 + w.1.1.2.2.2.2 = a.1.1.2.2.2.2 + v.1.1.2.2.2.2 := congrArg (fun x => x.1.1.2.2.2.2) e
        have e16 : b.1.2.1.1 + w.1.2.1.1 = a.1.2.1.1 + v.1.2.1.1 := congrArg (fun x => x.1.2.1.1) e
        have e17 : b.1.2.1.2 + w.1.2.1.2 = a.1.2.1.2 + v.1.2.1.2 := congrArg (fun x => x.1.2.1.2) e
        have e18 : b.1.2.2.1 + w.1.2.2.1 = a.1.2.2.1 + v.1.2.2.1 := congrArg (fun x => x.1.2.2.1) e
        have e19 : b.1.2.2.2 + w.1.2.2.2 = a.1.2.2.2 + v.1.2.2.2 := congrArg (fun x => x.1.2.2.2) e
        have e20 : b.2 + w.2 = a.2 + v.2 := congrArg (fun x => x.2) e
        exact ⟨⟨⟨⟨⟨⟨hcoord a.1.1.1.1.1.1 v.1.1.1.1.1.1 b.1.1.1.1.1.1 w.1.1.1.1.1.1 e0 hclose.1.1.1.1.1.1, hcoord a.1.1.1.1.1.2 v.1.1.1.1.1.2 b.1.1.1.1.1.2 w.1.1.1.1.1.2 e1 hclose.1.1.1.1.1.2⟩, ⟨hcoord a.1.1.1.1.2.1 v.1.1.1.1.2.1 b.1.1.1.1.2.1 w.1.1.1.1.2.1 e2 hclose.1.1.1.1.2.1, hcoord a.1.1.1.1.2.2 v.1.1.1.1.2.2 b.1.1.1.1.2.2 w.1.1.1.1.2.2 e3 hclose.1.1.1.1.2.2⟩⟩, ⟨⟨hcoord a.1.1.1.2.1.1 v.1.1.1.2.1.1 b.1.1.1.2.1.1 w.1.1.1.2.1.1 e4 hclose.1.1.1.2.1.1, hcoord a.1.1.1.2.1.2 v.1.1.1.2.1.2 b.1.1.1.2.1.2 w.1.1.1.2.1.2 e5 hclose.1.1.1.2.1.2⟩, ⟨hcoord a.1.1.1.2.2.1 v.1.1.1.2.2.1 b.1.1.1.2.2.1 w.1.1.1.2.2.1 e6 hclose.1.1.1.2.2.1, hcoord a.1.1.1.2.2.2 v.1.1.1.2.2.2 b.1.1.1.2.2.2 w.1.1.1.2.2.2 e7 hclose.1.1.1.2.2.2⟩⟩⟩, ⟨⟨⟨hcoord a.1.1.2.1.1.1 v.1.1.2.1.1.1 b.1.1.2.1.1.1 w.1.1.2.1.1.1 e8 hclose.1.1.2.1.1.1, hcoord a.1.1.2.1.1.2 v.1.1.2.1.1.2 b.1.1.2.1.1.2 w.1.1.2.1.1.2 e9 hclose.1.1.2.1.1.2⟩, ⟨hcoord a.1.1.2.1.2.1 v.1.1.2.1.2.1 b.1.1.2.1.2.1 w.1.1.2.1.2.1 e10 hclose.1.1.2.1.2.1, hcoord a.1.1.2.1.2.2 v.1.1.2.1.2.2 b.1.1.2.1.2.2 w.1.1.2.1.2.2 e11 hclose.1.1.2.1.2.2⟩⟩, ⟨⟨hcoord a.1.1.2.2.1.1 v.1.1.2.2.1.1 b.1.1.2.2.1.1 w.1.1.2.2.1.1 e12 hclose.1.1.2.2.1.1, hcoord a.1.1.2.2.1.2 v.1.1.2.2.1.2 b.1.1.2.2.1.2 w.1.1.2.2.1.2 e13 hclose.1.1.2.2.1.2⟩, ⟨hcoord a.1.1.2.2.2.1 v.1.1.2.2.2.1 b.1.1.2.2.2.1 w.1.1.2.2.2.1 e14 hclose.1.1.2.2.2.1, hcoord a.1.1.2.2.2.2 v.1.1.2.2.2.2 b.1.1.2.2.2.2 w.1.1.2.2.2.2 e15 hclose.1.1.2.2.2.2⟩⟩⟩⟩, ⟨⟨hcoord a.1.2.1.1 v.1.2.1.1 b.1.2.1.1 w.1.2.1.1 e16 hclose.1.2.1.1, hcoord a.1.2.1.2 v.1.2.1.2 b.1.2.1.2 w.1.2.1.2 e17 hclose.1.2.1.2⟩, ⟨hcoord a.1.2.2.1 v.1.2.2.1 b.1.2.2.1 w.1.2.2.1 e18 hclose.1.2.2.1, hcoord a.1.2.2.2 v.1.2.2.2 b.1.2.2.2 w.1.2.2.2 e19 hclose.1.2.2.2⟩⟩⟩, hcoord a.2 v.2 b.2 w.2 e20 hclose.2⟩)
      K (((S8v ×ˢ S8v) ×ˢ ((({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ (({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7))))) ×ˢ ({0, 1} : Finset (ZMod 7))) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
        obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
        obtain ⟨hv111, hv112⟩ := Finset.mem_product.mp hv11
        obtain ⟨hw111, hw112⟩ := Finset.mem_product.mp hw11
        obtain ⟨hv121, hv122⟩ := Finset.mem_product.mp hv12
        obtain ⟨hw121, hw122⟩ := Finset.mem_product.mp hw12
        obtain ⟨hv1211, hv1212⟩ := Finset.mem_product.mp hv121
        obtain ⟨hw1211, hw1212⟩ := Finset.mem_product.mp hw121
        obtain ⟨hv1221, hv1222⟩ := Finset.mem_product.mp hv122
        obtain ⟨hw1221, hw1222⟩ := Finset.mem_product.mp hw122
        refine ⟨⟨⟨hclose8S v.1.1.1 hv111 w.1.1.1 hw111,
          hclose8S v.1.1.2 hv112 w.1.1.2 hw112⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv1211 hw1211
          rcases hv1211 with h1 | h1 <;> rcases hw1211 with h2 | h2 <;> rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv1212 hw1212
          rcases hv1212 with h1 | h1 <;> rcases hw1212 with h2 | h2 <;> rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv1221 hw1221
          rcases hv1221 with h1 | h1 <;> rcases hw1221 with h2 | h2 <;> rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv1222 hw1222
          rcases hv1222 with h1 | h1 <;> rcases hw1222 with h2 | h2 <;> rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv2 hw2
          rcases hv2 with h1 | h1 <;> rcases hw2 with h2 | h2 <;> rw [h1, h2] <;> decide)
    simp only [Finset.card_product] at h
    rw [hS8card,
      show ({0, 1} : Finset (ZMod 7)).card = 2 from by decide] at h
    have htotal : Fintype.card ((((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × ZMod 7) = 558545864083284007 := by
      simp [Fintype.card_prod]
    omega
  haveI : DecidableEq (((((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × ZMod 7) × ZMod 7) := Classical.decEq _
  obtain ⟨hcard22, hindep22⟩ := hlower
    (fun a b : ((((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × ZMod 7) => (((((((b.1.1.1.1.1.1 - a.1.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.1.2 - a.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.1.2.1 - a.1.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2.2 - a.1.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.1.2.1.1 - a.1.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.1.2 - a.1.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.2.1 - a.1.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2.2 - a.1.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.1.1.2.1.1.1 - a.1.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.1.2 - a.1.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.1.2.1 - a.1.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.2.2 - a.1.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.2.2.1.1 - a.1.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.1.2 - a.1.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.2.2.1 - a.1.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.2.2 - a.1.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ (((b.1.2.1.1 - a.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.1.2 - a.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.2.2.1 - a.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2.2 - a.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _))))
    (fun a b : ZMod 7 => (b - a ∈ ({0, 1, 6} : Finset _)))
    _ _ hindep21 hK3
  have hupper22 : ∀ K : Finset (((((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × ZMod 7) × ZMod 7),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((((((b.1.1.1.1.1.1.1 - a.1.1.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.1.1.2.1 - a.1.1.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.1.2.2 - a.1.1.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.1.1.2.1.1 - a.1.1.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2.1.2 - a.1.1.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.1.2.2.1 - a.1.1.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2.2.2 - a.1.1.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.1.1.1.2.1.1.1 - a.1.1.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.1.1.2 - a.1.1.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.1.2.1 - a.1.1.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.1.2.2 - a.1.1.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.1.2.2.1.1 - a.1.1.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2.1.2 - a.1.1.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.2.2.1 - a.1.1.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2.2.2 - a.1.1.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ (((b.1.1.2.1.1 - a.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.2 - a.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.2.1 - a.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.2 - a.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _)))) →
      K.card ≤ 932173978944 := by
    intro K hK
    classical
    have h := hupper (fun a b : (((((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × ZMod 7) × ZMod 7) => ((((((((b.1.1.1.1.1.1.1 - a.1.1.1.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.1.1.2.1 - a.1.1.1.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.1.2.2 - a.1.1.1.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.1.1.2.1.1 - a.1.1.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2.1.2 - a.1.1.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.1.2.2.1 - a.1.1.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.1.2.2.2 - a.1.1.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ ((((b.1.1.1.2.1.1.1 - a.1.1.1.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.1.1.2 - a.1.1.1.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.1.2.1 - a.1.1.1.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.1.2.2 - a.1.1.1.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.1.1.1.2.2.1.1 - a.1.1.1.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2.1.2 - a.1.1.1.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.1.2.2.2.1 - a.1.1.1.2.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2.2.2.2 - a.1.1.1.2.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ (((b.1.1.2.1.1 - a.1.1.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.1.2 - a.1.1.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.2.1 - a.1.1.2.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2.2 - a.1.1.2.2.2 ∈ ({0, 1, 6} : Finset _))))) ∧ (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _))))
      (by
        intro a b v w e hclose
        have e0 : b.1.1.1.1.1.1.1 + w.1.1.1.1.1.1.1 = a.1.1.1.1.1.1.1 + v.1.1.1.1.1.1.1 := congrArg (fun x => x.1.1.1.1.1.1.1) e
        have e1 : b.1.1.1.1.1.1.2 + w.1.1.1.1.1.1.2 = a.1.1.1.1.1.1.2 + v.1.1.1.1.1.1.2 := congrArg (fun x => x.1.1.1.1.1.1.2) e
        have e2 : b.1.1.1.1.1.2.1 + w.1.1.1.1.1.2.1 = a.1.1.1.1.1.2.1 + v.1.1.1.1.1.2.1 := congrArg (fun x => x.1.1.1.1.1.2.1) e
        have e3 : b.1.1.1.1.1.2.2 + w.1.1.1.1.1.2.2 = a.1.1.1.1.1.2.2 + v.1.1.1.1.1.2.2 := congrArg (fun x => x.1.1.1.1.1.2.2) e
        have e4 : b.1.1.1.1.2.1.1 + w.1.1.1.1.2.1.1 = a.1.1.1.1.2.1.1 + v.1.1.1.1.2.1.1 := congrArg (fun x => x.1.1.1.1.2.1.1) e
        have e5 : b.1.1.1.1.2.1.2 + w.1.1.1.1.2.1.2 = a.1.1.1.1.2.1.2 + v.1.1.1.1.2.1.2 := congrArg (fun x => x.1.1.1.1.2.1.2) e
        have e6 : b.1.1.1.1.2.2.1 + w.1.1.1.1.2.2.1 = a.1.1.1.1.2.2.1 + v.1.1.1.1.2.2.1 := congrArg (fun x => x.1.1.1.1.2.2.1) e
        have e7 : b.1.1.1.1.2.2.2 + w.1.1.1.1.2.2.2 = a.1.1.1.1.2.2.2 + v.1.1.1.1.2.2.2 := congrArg (fun x => x.1.1.1.1.2.2.2) e
        have e8 : b.1.1.1.2.1.1.1 + w.1.1.1.2.1.1.1 = a.1.1.1.2.1.1.1 + v.1.1.1.2.1.1.1 := congrArg (fun x => x.1.1.1.2.1.1.1) e
        have e9 : b.1.1.1.2.1.1.2 + w.1.1.1.2.1.1.2 = a.1.1.1.2.1.1.2 + v.1.1.1.2.1.1.2 := congrArg (fun x => x.1.1.1.2.1.1.2) e
        have e10 : b.1.1.1.2.1.2.1 + w.1.1.1.2.1.2.1 = a.1.1.1.2.1.2.1 + v.1.1.1.2.1.2.1 := congrArg (fun x => x.1.1.1.2.1.2.1) e
        have e11 : b.1.1.1.2.1.2.2 + w.1.1.1.2.1.2.2 = a.1.1.1.2.1.2.2 + v.1.1.1.2.1.2.2 := congrArg (fun x => x.1.1.1.2.1.2.2) e
        have e12 : b.1.1.1.2.2.1.1 + w.1.1.1.2.2.1.1 = a.1.1.1.2.2.1.1 + v.1.1.1.2.2.1.1 := congrArg (fun x => x.1.1.1.2.2.1.1) e
        have e13 : b.1.1.1.2.2.1.2 + w.1.1.1.2.2.1.2 = a.1.1.1.2.2.1.2 + v.1.1.1.2.2.1.2 := congrArg (fun x => x.1.1.1.2.2.1.2) e
        have e14 : b.1.1.1.2.2.2.1 + w.1.1.1.2.2.2.1 = a.1.1.1.2.2.2.1 + v.1.1.1.2.2.2.1 := congrArg (fun x => x.1.1.1.2.2.2.1) e
        have e15 : b.1.1.1.2.2.2.2 + w.1.1.1.2.2.2.2 = a.1.1.1.2.2.2.2 + v.1.1.1.2.2.2.2 := congrArg (fun x => x.1.1.1.2.2.2.2) e
        have e16 : b.1.1.2.1.1 + w.1.1.2.1.1 = a.1.1.2.1.1 + v.1.1.2.1.1 := congrArg (fun x => x.1.1.2.1.1) e
        have e17 : b.1.1.2.1.2 + w.1.1.2.1.2 = a.1.1.2.1.2 + v.1.1.2.1.2 := congrArg (fun x => x.1.1.2.1.2) e
        have e18 : b.1.1.2.2.1 + w.1.1.2.2.1 = a.1.1.2.2.1 + v.1.1.2.2.1 := congrArg (fun x => x.1.1.2.2.1) e
        have e19 : b.1.1.2.2.2 + w.1.1.2.2.2 = a.1.1.2.2.2 + v.1.1.2.2.2 := congrArg (fun x => x.1.1.2.2.2) e
        have e20 : b.1.2 + w.1.2 = a.1.2 + v.1.2 := congrArg (fun x => x.1.2) e
        have e21 : b.2 + w.2 = a.2 + v.2 := congrArg (fun x => x.2) e
        exact ⟨⟨⟨⟨⟨⟨⟨hcoord a.1.1.1.1.1.1.1 v.1.1.1.1.1.1.1 b.1.1.1.1.1.1.1 w.1.1.1.1.1.1.1 e0 hclose.1.1.1.1.1.1.1, hcoord a.1.1.1.1.1.1.2 v.1.1.1.1.1.1.2 b.1.1.1.1.1.1.2 w.1.1.1.1.1.1.2 e1 hclose.1.1.1.1.1.1.2⟩, ⟨hcoord a.1.1.1.1.1.2.1 v.1.1.1.1.1.2.1 b.1.1.1.1.1.2.1 w.1.1.1.1.1.2.1 e2 hclose.1.1.1.1.1.2.1, hcoord a.1.1.1.1.1.2.2 v.1.1.1.1.1.2.2 b.1.1.1.1.1.2.2 w.1.1.1.1.1.2.2 e3 hclose.1.1.1.1.1.2.2⟩⟩, ⟨⟨hcoord a.1.1.1.1.2.1.1 v.1.1.1.1.2.1.1 b.1.1.1.1.2.1.1 w.1.1.1.1.2.1.1 e4 hclose.1.1.1.1.2.1.1, hcoord a.1.1.1.1.2.1.2 v.1.1.1.1.2.1.2 b.1.1.1.1.2.1.2 w.1.1.1.1.2.1.2 e5 hclose.1.1.1.1.2.1.2⟩, ⟨hcoord a.1.1.1.1.2.2.1 v.1.1.1.1.2.2.1 b.1.1.1.1.2.2.1 w.1.1.1.1.2.2.1 e6 hclose.1.1.1.1.2.2.1, hcoord a.1.1.1.1.2.2.2 v.1.1.1.1.2.2.2 b.1.1.1.1.2.2.2 w.1.1.1.1.2.2.2 e7 hclose.1.1.1.1.2.2.2⟩⟩⟩, ⟨⟨⟨hcoord a.1.1.1.2.1.1.1 v.1.1.1.2.1.1.1 b.1.1.1.2.1.1.1 w.1.1.1.2.1.1.1 e8 hclose.1.1.1.2.1.1.1, hcoord a.1.1.1.2.1.1.2 v.1.1.1.2.1.1.2 b.1.1.1.2.1.1.2 w.1.1.1.2.1.1.2 e9 hclose.1.1.1.2.1.1.2⟩, ⟨hcoord a.1.1.1.2.1.2.1 v.1.1.1.2.1.2.1 b.1.1.1.2.1.2.1 w.1.1.1.2.1.2.1 e10 hclose.1.1.1.2.1.2.1, hcoord a.1.1.1.2.1.2.2 v.1.1.1.2.1.2.2 b.1.1.1.2.1.2.2 w.1.1.1.2.1.2.2 e11 hclose.1.1.1.2.1.2.2⟩⟩, ⟨⟨hcoord a.1.1.1.2.2.1.1 v.1.1.1.2.2.1.1 b.1.1.1.2.2.1.1 w.1.1.1.2.2.1.1 e12 hclose.1.1.1.2.2.1.1, hcoord a.1.1.1.2.2.1.2 v.1.1.1.2.2.1.2 b.1.1.1.2.2.1.2 w.1.1.1.2.2.1.2 e13 hclose.1.1.1.2.2.1.2⟩, ⟨hcoord a.1.1.1.2.2.2.1 v.1.1.1.2.2.2.1 b.1.1.1.2.2.2.1 w.1.1.1.2.2.2.1 e14 hclose.1.1.1.2.2.2.1, hcoord a.1.1.1.2.2.2.2 v.1.1.1.2.2.2.2 b.1.1.1.2.2.2.2 w.1.1.1.2.2.2.2 e15 hclose.1.1.1.2.2.2.2⟩⟩⟩⟩, ⟨⟨hcoord a.1.1.2.1.1 v.1.1.2.1.1 b.1.1.2.1.1 w.1.1.2.1.1 e16 hclose.1.1.2.1.1, hcoord a.1.1.2.1.2 v.1.1.2.1.2 b.1.1.2.1.2 w.1.1.2.1.2 e17 hclose.1.1.2.1.2⟩, ⟨hcoord a.1.1.2.2.1 v.1.1.2.2.1 b.1.1.2.2.1 w.1.1.2.2.1 e18 hclose.1.1.2.2.1, hcoord a.1.1.2.2.2 v.1.1.2.2.2 b.1.1.2.2.2 w.1.1.2.2.2 e19 hclose.1.1.2.2.2⟩⟩⟩, hcoord a.1.2 v.1.2 b.1.2 w.1.2 e20 hclose.1.2⟩, hcoord a.2 v.2 b.2 w.2 e21 hclose.2⟩)
      K ((((S8v ×ˢ S8v) ×ˢ ((({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ (({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7))))) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ ({0, 1} : Finset (ZMod 7))) hK
      (by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
        obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
        obtain ⟨hv111, hv112⟩ := Finset.mem_product.mp hv11
        obtain ⟨hw111, hw112⟩ := Finset.mem_product.mp hw11
        obtain ⟨hv1111, hv1112⟩ := Finset.mem_product.mp hv111
        obtain ⟨hw1111, hw1112⟩ := Finset.mem_product.mp hw111
        obtain ⟨hv1121, hv1122⟩ := Finset.mem_product.mp hv112
        obtain ⟨hw1121, hw1122⟩ := Finset.mem_product.mp hw112
        obtain ⟨hv11211, hv11212⟩ := Finset.mem_product.mp hv1121
        obtain ⟨hw11211, hw11212⟩ := Finset.mem_product.mp hw1121
        obtain ⟨hv11221, hv11222⟩ := Finset.mem_product.mp hv1122
        obtain ⟨hw11221, hw11222⟩ := Finset.mem_product.mp hw1122
        refine ⟨⟨⟨⟨hclose8S v.1.1.1.1 hv1111 w.1.1.1.1 hw1111,
          hclose8S v.1.1.1.2 hv1112 w.1.1.1.2 hw1112⟩,
          ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩, ?_⟩, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv11211 hw11211
          rcases hv11211 with h1 | h1 <;> rcases hw11211 with h2 | h2 <;> rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv11212 hw11212
          rcases hv11212 with h1 | h1 <;> rcases hw11212 with h2 | h2 <;> rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv11221 hw11221
          rcases hv11221 with h1 | h1 <;> rcases hw11221 with h2 | h2 <;> rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv11222 hw11222
          rcases hv11222 with h1 | h1 <;> rcases hw11222 with h2 | h2 <;> rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv12 hw12
          rcases hv12 with h1 | h1 <;> rcases hw12 with h2 | h2 <;> rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv2 hw2
          rcases hv2 with h1 | h1 <;> rcases hw2 with h2 | h2 <;> rw [h1, h2] <;> decide)
    simp only [Finset.card_product] at h
    rw [hS8card,
      show ({0, 1} : Finset (ZMod 7)).card = 2 from by decide] at h
    have htotal : Fintype.card (((((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)))) × ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))) × ZMod 7) × ZMod 7) = 3909821048582988049 := by
      simp [Fintype.card_prod]
    omega
  refine ⟨⟨_, by rw [hcard22, hcard21, hcard20, hcard16, hcard8, hcard4,
      show ({0, 2, 4} : Finset (ZMod 7)).card = 3 from by decide]; decide, hindep22⟩,
    hupper22, by norm_num, by norm_num, by norm_num⟩

