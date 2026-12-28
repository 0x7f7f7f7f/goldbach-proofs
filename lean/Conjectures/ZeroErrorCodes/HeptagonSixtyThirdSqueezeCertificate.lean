import Mathlib

theorem Conjectures.ZeroErrorCodes.HeptagonSixtyThirdSqueezeCertificate : (∃ K : Finset ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7), 21870000000000000000000000000000 ≤ K.card ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((((((∀ i : Fin 28, ((b.1.1.1.1.1.1.1 i).1 - (a.1.1.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1.1.1.1 i).2 - (a.1.1.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.2 - a.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.2 - a.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.2 - a.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (∀ K : Finset ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((((((∀ i : Fin 28, ((b.1.1.1.1.1.1.1 i).1 - (a.1.1.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1.1.1.1 i).2 - (a.1.1.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.2 - a.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.2 - a.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.2 - a.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _)))) → K.card ≤ 18892385294382161947138193207276406) ∧ 3 ^ 63 < 21870000000000000000000000000000 ∧ 21870000000000000000000000000000 ≤ 18892385294382161947138193207276406 := by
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
  obtain ⟨K10v, hK10card, hK10v'⟩ : ∃ S : Finset (ZMod 7 × ZMod 7),
      S.card = 10 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ¬ ((b.1 - a.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) :=
    ⟨({(0, 4), (0, 6), (1, 2), (2, 4), (3, 1), (3, 6), (4, 3), (5, 0), (5, 5), (6, 2)} : Finset (ZMod 7 × ZMod 7)), by decide, hK10⟩
  have hkpi : (Fintype.piFinset (fun _ : Fin 28 => K10v)).card = 10 ^ 28 := by
    rw [Fintype.card_piFinset]
    calc (∏ i : Fin 28, K10v.card) = ∏ _i : Fin 28, 10 :=
          Finset.prod_congr rfl (fun i _ => hK10card)
      _ = 10 ^ 28 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpi_indep : ∀ a ∈ (Fintype.piFinset (fun _ : Fin 28 => K10v)), ∀ b ∈ (Fintype.piFinset (fun _ : Fin 28 => K10v)), a ≠ b →
      ¬ (∀ i : Fin 28, ((b i).1 - (a i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        ((b i).2 - (a i).2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) := by
    intro a ha b hb hab hclose
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    have ha10 : a j ∈ K10v := Fintype.mem_piFinset.mp ha j
    have hb10 : b j ∈ K10v := Fintype.mem_piFinset.mp hb j
    exact hK10v' (a j) ha10 (b j) hb10 hj (hclose j)
  have hsingle : ∀ a ∈ ({0, 2, 4} : Finset (ZMod 7)),
      ∀ b ∈ ({0, 2, 4} : Finset (ZMod 7)), a ≠ b →
      ¬ (b - a ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | decide
  obtain ⟨hcardprod, hindep⟩ := hlower
    (fun x y : Fin 28 → (ZMod 7 × ZMod 7) => ∀ i : Fin 28,
      ((y i).1 - (x i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
      ((y i).2 - (x i).2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    (fun x y : ZMod 7 => y - x ∈ ({0, 1, 6} : Finset (ZMod 7)))
    (Fintype.piFinset (fun _ : Fin 28 => K10v)) ({0, 2, 4} : Finset (ZMod 7)) hpi_indep hsingle
  obtain ⟨hcardprod2, hindep2⟩ := hlower
    (fun x y : (Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7 =>
      (∀ i : Fin 28, ((y.1 i).1 - (x.1 i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        ((y.1 i).2 - (x.1 i).2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (y.2 - x.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    (fun x y : ZMod 7 => y - x ∈ ({0, 1, 6} : Finset (ZMod 7)))
    ((Fintype.piFinset (fun _ : Fin 28 => K10v)) ×ˢ ({0, 2, 4} : Finset (ZMod 7)))
    ({0, 2, 4} : Finset (ZMod 7)) hindep hsingle
  obtain ⟨hcardprod3, hindep3⟩ := hlower
    (fun x y : ((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7 =>
      ((∀ i : Fin 28, ((y.1.1 i).1 - (x.1.1 i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        ((y.1.1 i).2 - (x.1.1 i).2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (y.1.2 - x.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (y.2 - x.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    (fun x y : ZMod 7 => y - x ∈ ({0, 1, 6} : Finset (ZMod 7)))
    (((Fintype.piFinset (fun _ : Fin 28 => K10v)) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ
      ({0, 2, 4} : Finset (ZMod 7)))
    ({0, 2, 4} : Finset (ZMod 7)) hindep2 hsingle
  obtain ⟨hcardprod4, hindep4⟩ := hlower
    (fun x y : (((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7 =>
      (((∀ i : Fin 28, ((y.1.1.1 i).1 - (x.1.1.1 i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
        ((y.1.1.1 i).2 - (x.1.1.1 i).2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (y.1.1.2 - x.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (y.1.2 - x.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧
      (y.2 - x.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    (fun x y : ZMod 7 => y - x ∈ ({0, 1, 6} : Finset (ZMod 7)))
    ((((Fintype.piFinset (fun _ : Fin 28 => K10v)) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ
      ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7)))
    ({0, 2, 4} : Finset (ZMod 7)) hindep3 hsingle
  letI : DecidableEq (((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := Classical.decEq _
  obtain ⟨hcardprod5, hindep5⟩ := hlower
    (fun x y : (((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) => (((((∀ i : Fin 28, ((y.1.1.1.1 i).1 - (x.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ ((y.1.1.1.1 i).2 - (x.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.1.1.1.2 - x.1.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.1.1.2 - x.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.1.2 - x.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.2 - x.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))
    (fun x y : ZMod 7 => y - x ∈ ({0, 1, 6} : Finset (ZMod 7)))
    (((((Fintype.piFinset (fun _ : Fin 28 => K10v)) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7)))
    ({0, 2, 4} : Finset (ZMod 7)) hindep4 hsingle
  letI : DecidableEq ((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := Classical.decEq _
  obtain ⟨hcardprod6, hindep6⟩ := hlower
    (fun x y : ((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) => ((((((∀ i : Fin 28, ((y.1.1.1.1.1 i).1 - (x.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ ((y.1.1.1.1.1 i).2 - (x.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.1.1.1.1.2 - x.1.1.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.1.1.1.2 - x.1.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.1.1.2 - x.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.1.2 - x.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.2 - x.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))
    (fun x y : ZMod 7 => y - x ∈ ({0, 1, 6} : Finset (ZMod 7)))
    ((((((Fintype.piFinset (fun _ : Fin 28 => K10v)) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7)))
    ({0, 2, 4} : Finset (ZMod 7)) hindep5 hsingle
  letI : DecidableEq (((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := Classical.decEq _
  obtain ⟨hcardprod7, hindep7⟩ := hlower
    (fun x y : (((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) => (((((((∀ i : Fin 28, ((y.1.1.1.1.1.1 i).1 - (x.1.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ ((y.1.1.1.1.1.1 i).2 - (x.1.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.1.1.1.1.1.2 - x.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.1.1.1.1.2 - x.1.1.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.1.1.1.2 - x.1.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.1.1.2 - x.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.1.2 - x.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (y.2 - x.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))))
    (fun x y : ZMod 7 => y - x ∈ ({0, 1, 6} : Finset (ZMod 7)))
    (((((((Fintype.piFinset (fun _ : Fin 28 => K10v)) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7)))
    ({0, 2, 4} : Finset (ZMod 7)) hindep6 hsingle
  refine ⟨⟨((((((((Fintype.piFinset (fun _ : Fin 28 => K10v)) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))) ×ˢ ({0, 2, 4} : Finset (ZMod 7))), ?_, hindep7⟩,
    ?_, by decide, by decide⟩
  · have h3 : ({0, 2, 4} : Finset (ZMod 7)).card = 3 := by decide
    rw [hcardprod7, hcardprod6, hcardprod5, hcardprod4, hcardprod3, hcardprod2, hcardprod, hkpi, h3]
    decide
  · intro K hK
    have hpi : (Fintype.piFinset (fun _ : Fin 28 => ({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7)))).card = 72057594037927936 := by
      rw [Fintype.card_piFinset]
      calc (∏ i : Fin 28, (({0, 1} : Finset (ZMod 7)) ×ˢ
              ({0, 1} : Finset (ZMod 7))).card) = ∏ _i : Fin 28, 4 :=
            Finset.prod_congr rfl (fun i _ => by decide)
        _ = 72057594037927936 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            norm_num
    have h01 : ({0, 1} : Finset (ZMod 7)).card = 2 := by decide
    obtain ⟨Pv, hPvcard, hPvclose⟩ : ∃ P : Finset (Fin 28 → (ZMod 7 × ZMod 7)),
        P.card = 72057594037927936 ∧ ∀ v ∈ P, ∀ w ∈ P, ∀ i : Fin 28,
          ((w i).1 - (v i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
          ((w i).2 - (v i).2 ∈ ({0, 1, 6} : Finset (ZMod 7))) :=
      ⟨(Fintype.piFinset (fun _ : Fin 28 => ({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7)))), hpi, by
        intro v hv w hw i
        simp only [Fintype.mem_piFinset] at hv hw
        have hvi : v i ∈ ({0, 1} : Finset (ZMod 7)) ×ˢ
            ({0, 1} : Finset (ZMod 7)) := hv i
        have hwi : w i ∈ ({0, 1} : Finset (ZMod 7)) ×ˢ
            ({0, 1} : Finset (ZMod 7)) := hw i
        obtain ⟨hv1a, hv1b⟩ := Finset.mem_product.mp hvi
        obtain ⟨hw1a, hw1b⟩ := Finset.mem_product.mp hwi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1a hw1a hv1b hw1b
        rcases hv1a with h1 | h1 <;> rcases hw1a with h2 | h2 <;>
          rcases hv1b with h3 | h3 <;> rcases hw1b with h4 | h4 <;>
          rw [h1, h2, h3, h4] <;> decide⟩
    have hScard : (((((((Pv ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ ({0, 1} : Finset (ZMod 7))).card = 9223372036854775808 := by
      rw [Finset.card_product, Finset.card_product, Finset.card_product,
        Finset.card_product, Finset.card_product, Finset.card_product,
        Finset.card_product, hPvcard, h01]
    have htotal : Fintype.card ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) =
        174251498233690814305510551794710260107945042018748343 := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
      simp [Fintype.card_pi]
    obtain ⟨Sv, hSvcard, hSvclose⟩ : ∃ S : Finset ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7),
        S.card = 9223372036854775808 ∧ ∀ v ∈ S, ∀ w ∈ S, ((((((((∀ i : Fin 28, ((w.1.1.1.1.1.1.1 i).1 - (v.1.1.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ ((w.1.1.1.1.1.1.1 i).2 - (v.1.1.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (w.1.1.1.1.1.1.2 - v.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (w.1.1.1.1.1.2 - v.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (w.1.1.1.1.2 - v.1.1.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (w.1.1.1.2 - v.1.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (w.1.1.2 - v.1.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (w.1.2 - v.1.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (w.2 - v.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) :=
      ⟨(((((((Pv ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ ({0, 1} : Finset (ZMod 7))) ×ˢ ({0, 1} : Finset (ZMod 7))), hScard, by
        intro v hv w hw
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
        obtain ⟨hv11, hv12⟩ := Finset.mem_product.mp hv1
        obtain ⟨hv111, hv112⟩ := Finset.mem_product.mp hv11
        obtain ⟨hv1111, hv1112⟩ := Finset.mem_product.mp hv111
        obtain ⟨hv11111, hv11112⟩ := Finset.mem_product.mp hv1111
        obtain ⟨hv111111, hv111112⟩ := Finset.mem_product.mp hv11111
        obtain ⟨hv1111111, hv1111112⟩ := Finset.mem_product.mp hv111111
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
        obtain ⟨hw11, hw12⟩ := Finset.mem_product.mp hw1
        obtain ⟨hw111, hw112⟩ := Finset.mem_product.mp hw11
        obtain ⟨hw1111, hw1112⟩ := Finset.mem_product.mp hw111
        obtain ⟨hw11111, hw11112⟩ := Finset.mem_product.mp hw1111
        obtain ⟨hw111111, hw111112⟩ := Finset.mem_product.mp hw11111
        obtain ⟨hw1111111, hw1111112⟩ := Finset.mem_product.mp hw111111
        refine ⟨⟨⟨⟨⟨⟨⟨hPvclose v.1.1.1.1.1.1.1 hv1111111 w.1.1.1.1.1.1.1 hw1111111, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv1111112 hw1111112
          rcases hv1111112 with h1 | h1 <;> rcases hw1111112 with h2 | h2 <;>
            rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv111112 hw111112
          rcases hv111112 with h1 | h1 <;> rcases hw111112 with h2 | h2 <;>
            rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv11112 hw11112
          rcases hv11112 with h1 | h1 <;> rcases hw11112 with h2 | h2 <;>
            rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv1112 hw1112
          rcases hv1112 with h1 | h1 <;> rcases hw1112 with h2 | h2 <;>
            rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv112 hw112
          rcases hv112 with h1 | h1 <;> rcases hw112 with h2 | h2 <;>
            rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv12 hw12
          rcases hv12 with h1 | h1 <;> rcases hw12 with h2 | h2 <;>
            rw [h1, h2] <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv2 hw2
          rcases hv2 with h1 | h1 <;> rcases hw2 with h2 | h2 <;>
            rw [h1, h2] <;> decide⟩
    letI : DecidableEq ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := Classical.decEq _
    have h := hupper (fun a b : ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) => ((((((((∀ i : Fin 28, ((b.1.1.1.1.1.1.1 i).1 - (a.1.1.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1.1.1.1 i).2 - (a.1.1.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.2 - a.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.2 - a.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.2 - a.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _))))
      (by
        intro a b v w e hclose
        refine ⟨⟨⟨⟨⟨⟨⟨fun i => ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · have ef1 : b.1 + w.1 = a.1 + v.1 := congrArg Prod.fst e
          have ef2 : b.1.1 + w.1.1 = a.1.1 + v.1.1 := congrArg Prod.fst ef1
          have ef3 : b.1.1.1 + w.1.1.1 = a.1.1.1 + v.1.1.1 := congrArg Prod.fst ef2
          have ef4 : b.1.1.1.1 + w.1.1.1.1 = a.1.1.1.1 + v.1.1.1.1 := congrArg Prod.fst ef3
          have ef5 : b.1.1.1.1.1 + w.1.1.1.1.1 = a.1.1.1.1.1 + v.1.1.1.1.1 := congrArg Prod.fst ef4
          have ef6 : b.1.1.1.1.1.1 + w.1.1.1.1.1.1 = a.1.1.1.1.1.1 + v.1.1.1.1.1.1 := congrArg Prod.fst ef5
          have ef7 : b.1.1.1.1.1.1.1 + w.1.1.1.1.1.1.1 = a.1.1.1.1.1.1.1 + v.1.1.1.1.1.1.1 := congrArg Prod.fst ef6
          have ei : b.1.1.1.1.1.1.1 i + w.1.1.1.1.1.1.1 i = a.1.1.1.1.1.1.1 i + v.1.1.1.1.1.1.1 i :=
            congrFun ef7 i
          have ei1 : (b.1.1.1.1.1.1.1 i).1 + (w.1.1.1.1.1.1.1 i).1 =
              (a.1.1.1.1.1.1.1 i).1 + (v.1.1.1.1.1.1.1 i).1 := congrArg Prod.fst ei
          have ei2 : (b.1.1.1.1.1.1.1 i).2 + (w.1.1.1.1.1.1.1 i).2 =
              (a.1.1.1.1.1.1.1 i).2 + (v.1.1.1.1.1.1.1 i).2 := congrArg Prod.snd ei
          exact ⟨hcoord (a.1.1.1.1.1.1.1 i).1 (v.1.1.1.1.1.1.1 i).1 (b.1.1.1.1.1.1.1 i).1
              (w.1.1.1.1.1.1.1 i).1 ei1 (hclose.1.1.1.1.1.1.1 i).1,
            hcoord (a.1.1.1.1.1.1.1 i).2 (v.1.1.1.1.1.1.1 i).2 (b.1.1.1.1.1.1.1 i).2
              (w.1.1.1.1.1.1.1 i).2 ei2 (hclose.1.1.1.1.1.1.1 i).2⟩
        · have ef1 : b.1 + w.1 = a.1 + v.1 := congrArg Prod.fst e
          have ef2 : b.1.1 + w.1.1 = a.1.1 + v.1.1 := congrArg Prod.fst ef1
          have ef3 : b.1.1.1 + w.1.1.1 = a.1.1.1 + v.1.1.1 := congrArg Prod.fst ef2
          have ef4 : b.1.1.1.1 + w.1.1.1.1 = a.1.1.1.1 + v.1.1.1.1 := congrArg Prod.fst ef3
          have ef5 : b.1.1.1.1.1 + w.1.1.1.1.1 = a.1.1.1.1.1 + v.1.1.1.1.1 := congrArg Prod.fst ef4
          have ef6 : b.1.1.1.1.1.1 + w.1.1.1.1.1.1 = a.1.1.1.1.1.1 + v.1.1.1.1.1.1 := congrArg Prod.fst ef5
          exact hcoord a.1.1.1.1.1.1.2 v.1.1.1.1.1.1.2 b.1.1.1.1.1.1.2 w.1.1.1.1.1.1.2 (congrArg Prod.snd ef6) hclose.1.1.1.1.1.1.2
        · have ef1 : b.1 + w.1 = a.1 + v.1 := congrArg Prod.fst e
          have ef2 : b.1.1 + w.1.1 = a.1.1 + v.1.1 := congrArg Prod.fst ef1
          have ef3 : b.1.1.1 + w.1.1.1 = a.1.1.1 + v.1.1.1 := congrArg Prod.fst ef2
          have ef4 : b.1.1.1.1 + w.1.1.1.1 = a.1.1.1.1 + v.1.1.1.1 := congrArg Prod.fst ef3
          have ef5 : b.1.1.1.1.1 + w.1.1.1.1.1 = a.1.1.1.1.1 + v.1.1.1.1.1 := congrArg Prod.fst ef4
          exact hcoord a.1.1.1.1.1.2 v.1.1.1.1.1.2 b.1.1.1.1.1.2 w.1.1.1.1.1.2 (congrArg Prod.snd ef5) hclose.1.1.1.1.1.2
        · have ef1 : b.1 + w.1 = a.1 + v.1 := congrArg Prod.fst e
          have ef2 : b.1.1 + w.1.1 = a.1.1 + v.1.1 := congrArg Prod.fst ef1
          have ef3 : b.1.1.1 + w.1.1.1 = a.1.1.1 + v.1.1.1 := congrArg Prod.fst ef2
          have ef4 : b.1.1.1.1 + w.1.1.1.1 = a.1.1.1.1 + v.1.1.1.1 := congrArg Prod.fst ef3
          exact hcoord a.1.1.1.1.2 v.1.1.1.1.2 b.1.1.1.1.2 w.1.1.1.1.2 (congrArg Prod.snd ef4) hclose.1.1.1.1.2
        · have ef1 : b.1 + w.1 = a.1 + v.1 := congrArg Prod.fst e
          have ef2 : b.1.1 + w.1.1 = a.1.1 + v.1.1 := congrArg Prod.fst ef1
          have ef3 : b.1.1.1 + w.1.1.1 = a.1.1.1 + v.1.1.1 := congrArg Prod.fst ef2
          exact hcoord a.1.1.1.2 v.1.1.1.2 b.1.1.1.2 w.1.1.1.2 (congrArg Prod.snd ef3) hclose.1.1.1.2
        · have ef1 : b.1 + w.1 = a.1 + v.1 := congrArg Prod.fst e
          have ef2 : b.1.1 + w.1.1 = a.1.1 + v.1.1 := congrArg Prod.fst ef1
          exact hcoord a.1.1.2 v.1.1.2 b.1.1.2 w.1.1.2 (congrArg Prod.snd ef2) hclose.1.1.2
        · have ef1 : b.1 + w.1 = a.1 + v.1 := congrArg Prod.fst e
          exact hcoord a.1.2 v.1.2 b.1.2 w.1.2 (congrArg Prod.snd ef1) hclose.1.2
        ·           exact hcoord a.2 v.2 b.2 w.2 (congrArg Prod.snd e) hclose.2)
      K Sv hK hSvclose
    rw [hSvcard, htotal] at h
    have hU : 174251498233690814305510551794710260107945042018748343 / 9223372036854775808 =
        18892385294382161947138193207276406 := by decide
    rw [← hU]
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    rw [mul_comm]
    exact h

