import Mathlib

theorem Conjectures.ZeroErrorCodes.HeptagonOneHundredFiftyFirstBlockSqueezeCertificate : (∃ K : Finset ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)), 21208951470453141194916095875128447436300721070000000000000000000000000000 ≤ K.card ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((((∀ i : Fin 28, ((b.1.1.1.1.1 i).1 - (a.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1.1 i).2 - (a.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 21, b.1.1.1.1.2 j - a.1.1.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 20, b.1.1.1.2 k - a.1.1.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 19, b.1.1.2 l - a.1.1.2 l ∈ ({0, 1, 6} : Finset _))) ∧ (∀ m : Fin 18, b.1.2 m - a.1.2 m ∈ ({0, 1, 6} : Finset _))) ∧ (∀ n : Fin 17, b.2 n - a.2 n ∈ ({0, 1, 6} : Finset _)))) ∧ (∀ K : Finset ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((((∀ i : Fin 28, ((b.1.1.1.1.1 i).1 - (a.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1.1 i).2 - (a.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 21, b.1.1.1.1.2 j - a.1.1.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 20, b.1.1.1.2 k - a.1.1.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 19, b.1.1.2 l - a.1.1.2 l ∈ ({0, 1, 6} : Finset _))) ∧ (∀ m : Fin 18, b.1.2 m - a.1.2 m ∈ ({0, 1, 6} : Finset _))) ∧ (∀ n : Fin 17, b.2 n - a.2 n ∈ ({0, 1, 6} : Finset _)))) → K.card ≤ 14265095941254894420274522896226377686909604706110353417100761311172366169806025031) ∧ 3 ^ 151 < 21208951470453141194916095875128447436300721070000000000000000000000000000 ∧ 21208951470453141194916095875128447436300721070000000000000000000000000000 ≤ 14265095941254894420274522896226377686909604706110353417100761311172366169806025031 := by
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
  have hkpi2 : (Fintype.piFinset (fun _ : Fin 21 => ({0, 2, 4} : Finset (ZMod 7)))).card = 3 ^ 21 := by
    rw [Fintype.card_piFinset]
    calc (∏ i : Fin 21, ({0, 2, 4} : Finset (ZMod 7)).card) = ∏ _i : Fin 21, 3 :=
          Finset.prod_congr rfl (fun i _ => by decide)
      _ = 3 ^ 21 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsingles2 : ∀ a ∈ (Fintype.piFinset (fun _ : Fin 21 => ({0, 2, 4} : Finset (ZMod 7)))),
      ∀ b ∈ (Fintype.piFinset (fun _ : Fin 21 => ({0, 2, 4} : Finset (ZMod 7)))), a ≠ b →
      ¬ (∀ j : Fin 21, b j - a j ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro a ha b hb hab hclose
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    exact hsingle (a j) (Fintype.mem_piFinset.mp ha j) (b j)
      (Fintype.mem_piFinset.mp hb j) hj (hclose j)
  have hkpi3 : (Fintype.piFinset (fun _ : Fin 20 => ({0, 2, 4} : Finset (ZMod 7)))).card = 3 ^ 20 := by
    rw [Fintype.card_piFinset]
    calc (∏ i : Fin 20, ({0, 2, 4} : Finset (ZMod 7)).card) = ∏ _i : Fin 20, 3 :=
          Finset.prod_congr rfl (fun i _ => by decide)
      _ = 3 ^ 20 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsingles3 : ∀ a ∈ (Fintype.piFinset (fun _ : Fin 20 => ({0, 2, 4} : Finset (ZMod 7)))),
      ∀ b ∈ (Fintype.piFinset (fun _ : Fin 20 => ({0, 2, 4} : Finset (ZMod 7)))), a ≠ b →
      ¬ (∀ j : Fin 20, b j - a j ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro a ha b hb hab hclose
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    exact hsingle (a j) (Fintype.mem_piFinset.mp ha j) (b j)
      (Fintype.mem_piFinset.mp hb j) hj (hclose j)
  have hkpi4 : (Fintype.piFinset (fun _ : Fin 19 => ({0, 2, 4} : Finset (ZMod 7)))).card = 3 ^ 19 := by
    rw [Fintype.card_piFinset]
    calc (∏ i : Fin 19, ({0, 2, 4} : Finset (ZMod 7)).card) = ∏ _i : Fin 19, 3 :=
          Finset.prod_congr rfl (fun i _ => by decide)
      _ = 3 ^ 19 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsingles4 : ∀ a ∈ (Fintype.piFinset (fun _ : Fin 19 => ({0, 2, 4} : Finset (ZMod 7)))),
      ∀ b ∈ (Fintype.piFinset (fun _ : Fin 19 => ({0, 2, 4} : Finset (ZMod 7)))), a ≠ b →
      ¬ (∀ j : Fin 19, b j - a j ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro a ha b hb hab hclose
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    exact hsingle (a j) (Fintype.mem_piFinset.mp ha j) (b j)
      (Fintype.mem_piFinset.mp hb j) hj (hclose j)
  have hkpi5 : (Fintype.piFinset (fun _ : Fin 18 => ({0, 2, 4} : Finset (ZMod 7)))).card = 3 ^ 18 := by
    rw [Fintype.card_piFinset]
    calc (∏ i : Fin 18, ({0, 2, 4} : Finset (ZMod 7)).card) = ∏ _i : Fin 18, 3 :=
          Finset.prod_congr rfl (fun i _ => by decide)
      _ = 3 ^ 18 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsingles5 : ∀ a ∈ (Fintype.piFinset (fun _ : Fin 18 => ({0, 2, 4} : Finset (ZMod 7)))),
      ∀ b ∈ (Fintype.piFinset (fun _ : Fin 18 => ({0, 2, 4} : Finset (ZMod 7)))), a ≠ b →
      ¬ (∀ j : Fin 18, b j - a j ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro a ha b hb hab hclose
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    exact hsingle (a j) (Fintype.mem_piFinset.mp ha j) (b j)
      (Fintype.mem_piFinset.mp hb j) hj (hclose j)
  have hkpi6 : (Fintype.piFinset (fun _ : Fin 17 => ({0, 2, 4} : Finset (ZMod 7)))).card = 3 ^ 17 := by
    rw [Fintype.card_piFinset]
    calc (∏ i : Fin 17, ({0, 2, 4} : Finset (ZMod 7)).card) = ∏ _i : Fin 17, 3 :=
          Finset.prod_congr rfl (fun i _ => by decide)
      _ = 3 ^ 17 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsingles6 : ∀ a ∈ (Fintype.piFinset (fun _ : Fin 17 => ({0, 2, 4} : Finset (ZMod 7)))),
      ∀ b ∈ (Fintype.piFinset (fun _ : Fin 17 => ({0, 2, 4} : Finset (ZMod 7)))), a ≠ b →
      ¬ (∀ j : Fin 17, b j - a j ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro a ha b hb hab hclose
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    exact hsingle (a j) (Fintype.mem_piFinset.mp ha j) (b j)
      (Fintype.mem_piFinset.mp hb j) hj (hclose j)
  obtain ⟨hcardprodA, hindepA⟩ := hlower
    (fun x y : Fin 28 → (ZMod 7 × ZMod 7) => ∀ i : Fin 28,
      ((y i).1 - (x i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
      ((y i).2 - (x i).2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    (fun x y : Fin 21 → ZMod 7 => ∀ j : Fin 21,
      y j - x j ∈ ({0, 1, 6} : Finset (ZMod 7)))
    (Fintype.piFinset (fun _ : Fin 28 => K10v))
    (Fintype.piFinset (fun _ : Fin 21 => ({0, 2, 4} : Finset (ZMod 7))))
    hpi_indep hsingles2
  letI : DecidableEq ((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) :=
    Classical.decEq _
  obtain ⟨hcardprodB, hindepB⟩ := hlower _ _ _ _ hindepA hsingles3
  letI : DecidableEq (((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) :=
    Classical.decEq _
  obtain ⟨hcardprodC, hindepC⟩ := hlower _ _ _ _ hindepB hsingles4
  letI : DecidableEq ((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) :=
    Classical.decEq _
  obtain ⟨hcardprodD, hindepD⟩ := hlower _ _ _ _ hindepC hsingles5
  letI : DecidableEq (((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) :=
    Classical.decEq _
  obtain ⟨hcardprod, hindep⟩ := hlower _ _ _ _ hindepD hsingles6
  refine ⟨⟨((((((Fintype.piFinset (fun _ : Fin 28 => K10v)) ×ˢ
      (Fintype.piFinset (fun _ : Fin 21 => ({0, 2, 4} : Finset (ZMod 7))))) ×ˢ
      (Fintype.piFinset (fun _ : Fin 20 => ({0, 2, 4} : Finset (ZMod 7))))) ×ˢ
      (Fintype.piFinset (fun _ : Fin 19 => ({0, 2, 4} : Finset (ZMod 7))))) ×ˢ
      (Fintype.piFinset (fun _ : Fin 18 => ({0, 2, 4} : Finset (ZMod 7))))) ×ˢ
      (Fintype.piFinset (fun _ : Fin 17 => ({0, 2, 4} : Finset (ZMod 7))))),
      ?_, hindep⟩, ?_, by decide, by decide⟩
  · rw [hcardprod, hcardprodD, hcardprodC, hcardprodB, hcardprodA, hkpi, hkpi2, hkpi3, hkpi4, hkpi5, hkpi6]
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
    have hpi2 : (Fintype.piFinset (fun _ : Fin 21 => ({0, 1} : Finset (ZMod 7)))).card = 2 ^ 21 := by
      rw [Fintype.card_piFinset]
      calc (∏ i : Fin 21, ({0, 1} : Finset (ZMod 7)).card) = ∏ _i : Fin 21, 2 :=
            Finset.prod_congr rfl (fun i _ => h01)
        _ = 2 ^ 21 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpi3 : (Fintype.piFinset (fun _ : Fin 20 => ({0, 1} : Finset (ZMod 7)))).card = 2 ^ 20 := by
      rw [Fintype.card_piFinset]
      calc (∏ i : Fin 20, ({0, 1} : Finset (ZMod 7)).card) = ∏ _i : Fin 20, 2 :=
            Finset.prod_congr rfl (fun i _ => h01)
        _ = 2 ^ 20 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpi4 : (Fintype.piFinset (fun _ : Fin 19 => ({0, 1} : Finset (ZMod 7)))).card = 2 ^ 19 := by
      rw [Fintype.card_piFinset]
      calc (∏ i : Fin 19, ({0, 1} : Finset (ZMod 7)).card) = ∏ _i : Fin 19, 2 :=
            Finset.prod_congr rfl (fun i _ => h01)
        _ = 2 ^ 19 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpi5 : (Fintype.piFinset (fun _ : Fin 18 => ({0, 1} : Finset (ZMod 7)))).card = 2 ^ 18 := by
      rw [Fintype.card_piFinset]
      calc (∏ i : Fin 18, ({0, 1} : Finset (ZMod 7)).card) = ∏ _i : Fin 18, 2 :=
            Finset.prod_congr rfl (fun i _ => h01)
        _ = 2 ^ 18 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpi6 : (Fintype.piFinset (fun _ : Fin 17 => ({0, 1} : Finset (ZMod 7)))).card = 2 ^ 17 := by
      rw [Fintype.card_piFinset]
      calc (∏ i : Fin 17, ({0, 1} : Finset (ZMod 7)).card) = ∏ _i : Fin 17, 2 :=
            Finset.prod_congr rfl (fun i _ => h01)
        _ = 2 ^ 17 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hScard : ((((((Pv ×ˢ (Fintype.piFinset (fun _ : Fin 21 => ({0, 1} : Finset (ZMod 7))))) ×ˢ
        (Fintype.piFinset (fun _ : Fin 20 => ({0, 1} : Finset (ZMod 7))))) ×ˢ
        (Fintype.piFinset (fun _ : Fin 19 => ({0, 1} : Finset (ZMod 7))))) ×ˢ
        (Fintype.piFinset (fun _ : Fin 18 => ({0, 1} : Finset (ZMod 7))))) ×ˢ
        (Fintype.piFinset (fun _ : Fin 17 => ({0, 1} : Finset (ZMod 7)))))).card =
        2854495385411919762116571938898990272765493248 := by
      rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product, hPvcard, hpi2, hpi3, hpi4, hpi5, hpi6]
      decide
    have htotal : Fintype.card ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) = 40719650536770402158027668023741838154439017548035383728392970453253598013240498968966127955259475305067793295352047892473338743 := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
      simp [Fintype.card_pi]
    letI : DecidableEq ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) := Classical.decEq _
    obtain ⟨Sv, hSvcard, hSvclose⟩ : ∃ S : Finset ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)),
        S.card = 2854495385411919762116571938898990272765493248 ∧ ∀ v ∈ S, ∀ w ∈ S, ((((((∀ i : Fin 28, ((w.1.1.1.1.1 i).1 - (v.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ ((w.1.1.1.1.1 i).2 - (v.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (∀ j : Fin 21, w.1.1.1.1.2 j - v.1.1.1.1.2 j ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (∀ k : Fin 20, w.1.1.1.2 k - v.1.1.1.2 k ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (∀ l : Fin 19, w.1.1.2 l - v.1.1.2 l ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (∀ m : Fin 18, w.1.2 m - v.1.2 m ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (∀ n : Fin 17, w.2 n - v.2 n ∈ ({0, 1, 6} : Finset (ZMod 7)))) :=
      ⟨((((((Pv ×ˢ (Fintype.piFinset (fun _ : Fin 21 => ({0, 1} : Finset (ZMod 7))))) ×ˢ
        (Fintype.piFinset (fun _ : Fin 20 => ({0, 1} : Finset (ZMod 7))))) ×ˢ
        (Fintype.piFinset (fun _ : Fin 19 => ({0, 1} : Finset (ZMod 7))))) ×ˢ
        (Fintype.piFinset (fun _ : Fin 18 => ({0, 1} : Finset (ZMod 7))))) ×ˢ
        (Fintype.piFinset (fun _ : Fin 17 => ({0, 1} : Finset (ZMod 7)))))), hScard, by
        intro v hv w hw
        obtain ⟨hvD, hv6⟩ := Finset.mem_product.mp hv
        obtain ⟨hwD, hw6⟩ := Finset.mem_product.mp hw
        obtain ⟨hvC, hv5⟩ := Finset.mem_product.mp hvD
        obtain ⟨hwC, hw5⟩ := Finset.mem_product.mp hwD
        obtain ⟨hvB, hv4⟩ := Finset.mem_product.mp hvC
        obtain ⟨hwB, hw4⟩ := Finset.mem_product.mp hwC
        obtain ⟨hvA, hv3⟩ := Finset.mem_product.mp hvB
        obtain ⟨hwA, hw3⟩ := Finset.mem_product.mp hwB
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hvA
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hwA
        refine ⟨⟨⟨⟨⟨hPvclose v.1.1.1.1.1 hv1 w.1.1.1.1.1 hw1, fun j => ?_⟩, fun k => ?_⟩, fun l => ?_⟩, fun m => ?_⟩, fun n => ?_⟩
        · have hjv : v.1.1.1.1.2 j ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hv2 j
          have hjw : w.1.1.1.1.2 j ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hw2 j
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjv hjw
          rcases hjv with h1 | h1 <;> rcases hjw with h2 | h2 <;>
            rw [h1, h2] <;> decide
        · have hkv : v.1.1.1.2 k ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hv3 k
          have hkw : w.1.1.1.2 k ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hw3 k
          simp only [Finset.mem_insert, Finset.mem_singleton] at hkv hkw
          rcases hkv with h1 | h1 <;> rcases hkw with h2 | h2 <;>
            rw [h1, h2] <;> decide
        · have hlv : v.1.1.2 l ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hv4 l
          have hlw : w.1.1.2 l ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hw4 l
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlv hlw
          rcases hlv with h1 | h1 <;> rcases hlw with h2 | h2 <;>
            rw [h1, h2] <;> decide
        · have hmv : v.1.2 m ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hv5 m
          have hmw : w.1.2 m ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hw5 m
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmv hmw
          rcases hmv with h1 | h1 <;> rcases hmw with h2 | h2 <;>
            rw [h1, h2] <;> decide
        · have hnv : v.2 n ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hv6 n
          have hnw : w.2 n ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hw6 n
          simp only [Finset.mem_insert, Finset.mem_singleton] at hnv hnw
          rcases hnv with h1 | h1 <;> rcases hnw with h2 | h2 <;>
            rw [h1, h2] <;> decide⟩
    have h := hupper (fun a b : ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) => ((((((∀ i : Fin 28, ((b.1.1.1.1.1 i).1 - (a.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1.1 i).2 - (a.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 21, b.1.1.1.1.2 j - a.1.1.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 20, b.1.1.1.2 k - a.1.1.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 19, b.1.1.2 l - a.1.1.2 l ∈ ({0, 1, 6} : Finset _))) ∧ (∀ m : Fin 18, b.1.2 m - a.1.2 m ∈ ({0, 1, 6} : Finset _))) ∧ (∀ n : Fin 17, b.2 n - a.2 n ∈ ({0, 1, 6} : Finset _))))
      (by
        intro a b v w e hclose
        refine ⟨⟨⟨⟨⟨fun i => ?_, fun j => ?_⟩, fun k => ?_⟩, fun l => ?_⟩, fun m => ?_⟩, fun n => ?_⟩
        · have ei := congrFun (congrArg Prod.fst (congrArg Prod.fst (congrArg Prod.fst (congrArg Prod.fst (congrArg Prod.fst e))))) i
          exact ⟨hcoord (a.1.1.1.1.1 i).1 (v.1.1.1.1.1 i).1 (b.1.1.1.1.1 i).1 (w.1.1.1.1.1 i).1
              (congrArg Prod.fst ei) (hclose.1.1.1.1.1 i).1,
            hcoord (a.1.1.1.1.1 i).2 (v.1.1.1.1.1 i).2 (b.1.1.1.1.1 i).2 (w.1.1.1.1.1 i).2
              (congrArg Prod.snd ei) (hclose.1.1.1.1.1 i).2⟩
        · exact hcoord (a.1.1.1.1.2 j) (v.1.1.1.1.2 j) (b.1.1.1.1.2 j) (w.1.1.1.1.2 j)
            (congrFun (congrArg Prod.snd (congrArg Prod.fst (congrArg Prod.fst (congrArg Prod.fst (congrArg Prod.fst e))))) j) (hclose.1.1.1.1.2 j)
        · exact hcoord (a.1.1.1.2 k) (v.1.1.1.2 k) (b.1.1.1.2 k) (w.1.1.1.2 k)
            (congrFun (congrArg Prod.snd (congrArg Prod.fst (congrArg Prod.fst (congrArg Prod.fst e)))) k) (hclose.1.1.1.2 k)
        · exact hcoord (a.1.1.2 l) (v.1.1.2 l) (b.1.1.2 l) (w.1.1.2 l)
            (congrFun (congrArg Prod.snd (congrArg Prod.fst (congrArg Prod.fst e))) l) (hclose.1.1.2 l)
        · exact hcoord (a.1.2 m) (v.1.2 m) (b.1.2 m) (w.1.2 m)
            (congrFun (congrArg Prod.snd (congrArg Prod.fst e)) m) (hclose.1.2 m)
        · exact hcoord (a.2 n) (v.2 n) (b.2 n) (w.2 n)
            (congrFun (congrArg Prod.snd e) n) (hclose.2 n))
      K Sv hK hSvclose
    rw [hSvcard, htotal] at h
    have hU : 40719650536770402158027668023741838154439017548035383728392970453253598013240498968966127955259475305067793295352047892473338743 / 2854495385411919762116571938898990272765493248 = 14265095941254894420274522896226377686909604706110353417100761311172366169806025031 := by decide
    rw [← hU]
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    rw [mul_comm]
    exact h
