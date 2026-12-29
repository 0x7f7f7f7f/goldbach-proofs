import Mathlib

theorem Conjectures.ZeroErrorCodes.ParametrizedPairBlockBoundCertificate : ∀ a b c d : ℕ, 0 < a →
  (∃ K : Finset ((((Fin a → (ZMod 7 × ZMod 7)) × (Fin b → ZMod 7)) × (Fin c → ZMod 7)) × (Fin d → ZMod 7)),
    10 ^ a * 3 ^ (b + c + d) ≤ K.card ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ ((((∀ i, ((y.1.1.1 i).1 - (x.1.1.1 i).1 ∈ ({0,1,6} : Finset _)) ∧ ((y.1.1.1 i).2 - (x.1.1.1 i).2 ∈ ({0,1,6} : Finset _))) ∧ (∀ j, y.1.1.2 j - x.1.1.2 j ∈ ({0,1,6} : Finset _))) ∧ (∀ k, y.1.2 k - x.1.2 k ∈ ({0,1,6} : Finset _))) ∧ (∀ l, y.2 l - x.2 l ∈ ({0,1,6} : Finset _)))) ∧
  (∀ K : Finset ((((Fin a → (ZMod 7 × ZMod 7)) × (Fin b → ZMod 7)) × (Fin c → ZMod 7)) × (Fin d → ZMod 7)),
    (∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ ((((∀ i, ((y.1.1.1 i).1 - (x.1.1.1 i).1 ∈ ({0,1,6} : Finset _)) ∧ ((y.1.1.1 i).2 - (x.1.1.1 i).2 ∈ ({0,1,6} : Finset _))) ∧ (∀ j, y.1.1.2 j - x.1.1.2 j ∈ ({0,1,6} : Finset _))) ∧ (∀ k, y.1.2 k - x.1.2 k ∈ ({0,1,6} : Finset _))) ∧ (∀ l, y.2 l - x.2 l ∈ ({0,1,6} : Finset _)))) →
    2 ^ (2 * a + b + c + d) * K.card ≤ 7 ^ (2 * a + b + c + d)) ∧
  3 ^ (2 * a + b + c + d) < 10 ^ a * 3 ^ (b + c + d) := by
  intro na nb nc nd ha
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
  have hkpi : (Fintype.piFinset (fun _ : Fin na => K10v)).card = 10 ^ na := by
    rw [Fintype.card_piFinset]
    calc (∏ i : Fin na, K10v.card) = ∏ _i : Fin na, 10 :=
          Finset.prod_congr rfl (fun i _ => hK10card)
      _ = 10 ^ na := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpi_indep : ∀ a ∈ (Fintype.piFinset (fun _ : Fin na => K10v)), ∀ b ∈ (Fintype.piFinset (fun _ : Fin na => K10v)), a ≠ b →
      ¬ (∀ i : Fin na, ((b i).1 - (a i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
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
  have hkpi2 : (Fintype.piFinset (fun _ : Fin nb => ({0, 2, 4} : Finset (ZMod 7)))).card = 3 ^ nb := by
    rw [Fintype.card_piFinset]
    calc (∏ i : Fin nb, ({0, 2, 4} : Finset (ZMod 7)).card) = ∏ _i : Fin nb, 3 :=
          Finset.prod_congr rfl (fun i _ => by decide)
      _ = 3 ^ nb := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsingles2 : ∀ a ∈ (Fintype.piFinset (fun _ : Fin nb => ({0, 2, 4} : Finset (ZMod 7)))),
      ∀ b ∈ (Fintype.piFinset (fun _ : Fin nb => ({0, 2, 4} : Finset (ZMod 7)))), a ≠ b →
      ¬ (∀ j : Fin nb, b j - a j ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro a ha b hb hab hclose
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    exact hsingle (a j) (Fintype.mem_piFinset.mp ha j) (b j)
      (Fintype.mem_piFinset.mp hb j) hj (hclose j)
  have hkpi3 : (Fintype.piFinset (fun _ : Fin nc => ({0, 2, 4} : Finset (ZMod 7)))).card = 3 ^ nc := by
    rw [Fintype.card_piFinset]
    calc (∏ i : Fin nc, ({0, 2, 4} : Finset (ZMod 7)).card) = ∏ _i : Fin nc, 3 :=
          Finset.prod_congr rfl (fun i _ => by decide)
      _ = 3 ^ nc := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsingles3 : ∀ a ∈ (Fintype.piFinset (fun _ : Fin nc => ({0, 2, 4} : Finset (ZMod 7)))),
      ∀ b ∈ (Fintype.piFinset (fun _ : Fin nc => ({0, 2, 4} : Finset (ZMod 7)))), a ≠ b →
      ¬ (∀ j : Fin nc, b j - a j ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro a ha b hb hab hclose
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    exact hsingle (a j) (Fintype.mem_piFinset.mp ha j) (b j)
      (Fintype.mem_piFinset.mp hb j) hj (hclose j)
  have hkpi4 : (Fintype.piFinset (fun _ : Fin nd => ({0, 2, 4} : Finset (ZMod 7)))).card = 3 ^ nd := by
    rw [Fintype.card_piFinset]
    calc (∏ i : Fin nd, ({0, 2, 4} : Finset (ZMod 7)).card) = ∏ _i : Fin nd, 3 :=
          Finset.prod_congr rfl (fun i _ => by decide)
      _ = 3 ^ nd := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsingles4 : ∀ a ∈ (Fintype.piFinset (fun _ : Fin nd => ({0, 2, 4} : Finset (ZMod 7)))),
      ∀ b ∈ (Fintype.piFinset (fun _ : Fin nd => ({0, 2, 4} : Finset (ZMod 7)))), a ≠ b →
      ¬ (∀ j : Fin nd, b j - a j ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro a ha b hb hab hclose
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    exact hsingle (a j) (Fintype.mem_piFinset.mp ha j) (b j)
      (Fintype.mem_piFinset.mp hb j) hj (hclose j)
  obtain ⟨hcardprodA, hindepA⟩ := hlower
    (fun x y : Fin na → (ZMod 7 × ZMod 7) => ∀ i : Fin na,
      ((y i).1 - (x i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
      ((y i).2 - (x i).2 ∈ ({0, 1, 6} : Finset (ZMod 7))))
    (fun x y : Fin nb → ZMod 7 => ∀ j : Fin nb,
      y j - x j ∈ ({0, 1, 6} : Finset (ZMod 7)))
    (Fintype.piFinset (fun _ : Fin na => K10v))
    (Fintype.piFinset (fun _ : Fin nb => ({0, 2, 4} : Finset (ZMod 7))))
    hpi_indep hsingles2
  letI : DecidableEq ((Fin na → (ZMod 7 × ZMod 7)) × (Fin nb → ZMod 7)) :=
    Classical.decEq _
  obtain ⟨hcardprodB, hindepB⟩ := hlower _ _ _ _ hindepA hsingles3
  letI : DecidableEq (((Fin na → (ZMod 7 × ZMod 7)) × (Fin nb → ZMod 7)) × (Fin nc → ZMod 7)) :=
    Classical.decEq _
  obtain ⟨hcardprod, hindep⟩ := hlower _ _ _ _ hindepB hsingles4
  refine ⟨⟨((((Fintype.piFinset (fun _ : Fin na => K10v)) ×ˢ (Fintype.piFinset (fun _ : Fin nb => ({0, 2, 4} : Finset (ZMod 7))))) ×ˢ (Fintype.piFinset (fun _ : Fin nc => ({0, 2, 4} : Finset (ZMod 7))))) ×ˢ (Fintype.piFinset (fun _ : Fin nd => ({0, 2, 4} : Finset (ZMod 7))))),
      ?_, hindep⟩, ?_, ?_⟩
  · rw [hcardprod, hcardprodB, hcardprodA, hkpi, hkpi2, hkpi3, hkpi4, pow_add, pow_add]
    exact le_of_eq (by ring)
  · intro K hK
    have hpi : (Fintype.piFinset (fun _ : Fin na => ({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7)))).card = 4 ^ na := by
      rw [Fintype.card_piFinset]
      calc (∏ i : Fin na, (({0, 1} : Finset (ZMod 7)) ×ˢ
              ({0, 1} : Finset (ZMod 7))).card) = ∏ _i : Fin na, 4 :=
            Finset.prod_congr rfl (fun i _ => by decide)
        _ = 4 ^ na := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h01 : ({0, 1} : Finset (ZMod 7)).card = 2 := by decide
    obtain ⟨Pv, hPvcard, hPvclose⟩ : ∃ P : Finset (Fin na → (ZMod 7 × ZMod 7)),
        P.card = 4 ^ na ∧ ∀ v ∈ P, ∀ w ∈ P, ∀ i : Fin na,
          ((w i).1 - (v i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧
          ((w i).2 - (v i).2 ∈ ({0, 1, 6} : Finset (ZMod 7))) :=
      ⟨(Fintype.piFinset (fun _ : Fin na => ({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7)))), hpi, by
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
    have hpi2 : (Fintype.piFinset (fun _ : Fin nb => ({0, 1} : Finset (ZMod 7)))).card = 2 ^ nb := by
      rw [Fintype.card_piFinset]
      calc (∏ i : Fin nb, ({0, 1} : Finset (ZMod 7)).card) = ∏ _i : Fin nb, 2 :=
            Finset.prod_congr rfl (fun i _ => h01)
        _ = 2 ^ nb := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpi3 : (Fintype.piFinset (fun _ : Fin nc => ({0, 1} : Finset (ZMod 7)))).card = 2 ^ nc := by
      rw [Fintype.card_piFinset]
      calc (∏ i : Fin nc, ({0, 1} : Finset (ZMod 7)).card) = ∏ _i : Fin nc, 2 :=
            Finset.prod_congr rfl (fun i _ => h01)
        _ = 2 ^ nc := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpi4 : (Fintype.piFinset (fun _ : Fin nd => ({0, 1} : Finset (ZMod 7)))).card = 2 ^ nd := by
      rw [Fintype.card_piFinset]
      calc (∏ i : Fin nd, ({0, 1} : Finset (ZMod 7)).card) = ∏ _i : Fin nd, 2 :=
            Finset.prod_congr rfl (fun i _ => h01)
        _ = 2 ^ nd := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hScard : ((((Pv ×ˢ (Fintype.piFinset (fun _ : Fin nb => ({0, 1} : Finset (ZMod 7))))) ×ˢ (Fintype.piFinset (fun _ : Fin nc => ({0, 1} : Finset (ZMod 7))))) ×ˢ (Fintype.piFinset (fun _ : Fin nd => ({0, 1} : Finset (ZMod 7)))))).card =
        2 ^ (2 * na + nb + nc + nd) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_product, hPvcard, hpi2, hpi3, hpi4,
        show (4 : ℕ) ^ na = 2 ^ (2 * na) by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul],
        pow_add, pow_add, pow_add]
    have htotal : Fintype.card ((((Fin na → (ZMod 7 × ZMod 7)) × (Fin nb → ZMod 7)) × (Fin nc → ZMod 7)) × (Fin nd → ZMod 7)) =
        7 ^ (2 * na + nb + nc + nd) := by
      simp [Fintype.card_prod, Fintype.card_pi, pow_add, pow_mul, mul_pow]
    letI : DecidableEq ((((Fin na → (ZMod 7 × ZMod 7)) × (Fin nb → ZMod 7)) × (Fin nc → ZMod 7)) × (Fin nd → ZMod 7)) := Classical.decEq _
    obtain ⟨Sv, hSvcard, hSvclose⟩ : ∃ S : Finset ((((Fin na → (ZMod 7 × ZMod 7)) × (Fin nb → ZMod 7)) × (Fin nc → ZMod 7)) × (Fin nd → ZMod 7)),
        S.card = 2 ^ (2 * na + nb + nc + nd) ∧ ∀ v ∈ S, ∀ w ∈ S, ((((∀ i : Fin na, ((w.1.1.1 i).1 - (v.1.1.1 i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ ((w.1.1.1 i).2 - (v.1.1.1 i).2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (∀ j : Fin nb, w.1.1.2 j - v.1.1.2 j ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (∀ k : Fin nc, w.1.2 k - v.1.2 k ∈ ({0, 1, 6} : Finset (ZMod 7)))) ∧ (∀ l : Fin nd, w.2 l - v.2 l ∈ ({0, 1, 6} : Finset (ZMod 7)))) :=
      ⟨(((Pv ×ˢ (Fintype.piFinset (fun _ : Fin nb => ({0, 1} : Finset (ZMod 7))))) ×ˢ (Fintype.piFinset (fun _ : Fin nc => ({0, 1} : Finset (ZMod 7))))) ×ˢ (Fintype.piFinset (fun _ : Fin nd => ({0, 1} : Finset (ZMod 7))))), hScard, by
        intro v hv w hw
        obtain ⟨hvX3, hv4⟩ := Finset.mem_product.mp hv
        obtain ⟨hwX3, hw4⟩ := Finset.mem_product.mp hw
        obtain ⟨hvX3X2, hv3⟩ := Finset.mem_product.mp hvX3
        obtain ⟨hwX3X2, hw3⟩ := Finset.mem_product.mp hwX3
        obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hvX3X2
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hwX3X2
        refine ⟨⟨⟨hPvclose v.1.1.1 hv1 w.1.1.1 hw1, fun j => ?_⟩, fun k => ?_⟩, fun l => ?_⟩
        · have hjv : v.1.1.2 j ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hv2 j
          have hjw : w.1.1.2 j ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hw2 j
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjv hjw
          rcases hjv with h1 | h1 <;> rcases hjw with h2 | h2 <;>
            rw [h1, h2] <;> decide
        · have hkv : v.1.2 k ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hv3 k
          have hkw : w.1.2 k ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hw3 k
          simp only [Finset.mem_insert, Finset.mem_singleton] at hkv hkw
          rcases hkv with h1 | h1 <;> rcases hkw with h2 | h2 <;>
            rw [h1, h2] <;> decide
        · have hlv : v.2 l ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hv4 l
          have hlw : w.2 l ∈ ({0, 1} : Finset (ZMod 7)) :=
            Fintype.mem_piFinset.mp hw4 l
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlv hlw
          rcases hlv with h1 | h1 <;> rcases hlw with h2 | h2 <;>
            rw [h1, h2] <;> decide⟩
    have h := hupper (fun a b : ((((Fin na → (ZMod 7 × ZMod 7)) × (Fin nb → ZMod 7)) × (Fin nc → ZMod 7)) × (Fin nd → ZMod 7)) => ((((∀ i : Fin na, ((b.1.1.1 i).1 - (a.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1 i).2 - (a.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin nb, b.1.1.2 j - a.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin nc, b.1.2 k - a.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin nd, b.2 l - a.2 l ∈ ({0, 1, 6} : Finset _))))
      (by
        intro a b v w e hclose
        refine ⟨⟨⟨fun i => ?_, fun j => ?_⟩, fun k => ?_⟩, fun l => ?_⟩
        · have ei := congrFun (congrArg Prod.fst (congrArg Prod.fst (congrArg Prod.fst e))) i
          exact ⟨hcoord (a.1.1.1 i).1 (v.1.1.1 i).1 (b.1.1.1 i).1 (w.1.1.1 i).1
              (congrArg Prod.fst ei) (hclose.1.1.1 i).1,
            hcoord (a.1.1.1 i).2 (v.1.1.1 i).2 (b.1.1.1 i).2 (w.1.1.1 i).2
              (congrArg Prod.snd ei) (hclose.1.1.1 i).2⟩
        · exact hcoord (a.1.1.2 j) (v.1.1.2 j) (b.1.1.2 j) (w.1.1.2 j)
            (congrFun (congrArg Prod.snd (congrArg Prod.fst (congrArg Prod.fst e))) j) (hclose.1.1.2 j)
        · exact hcoord (a.1.2 k) (v.1.2 k) (b.1.2 k) (w.1.2 k)
            (congrFun (congrArg Prod.snd (congrArg Prod.fst e)) k) (hclose.1.2 k)
        · exact hcoord (a.2 l) (v.2 l) (b.2 l) (w.2 l)
            (congrFun (congrArg Prod.snd e) l) (hclose.2 l) )
      K Sv hK hSvclose
    rw [hSvcard, htotal] at h
    exact h
  · have h9 : 9 ^ na < 10 ^ na := by
      apply pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have hdecomp : 3 ^ (2 * na + nb + nc + nd) = 9 ^ na * 3 ^ (nb + nc + nd) := by
      rw [show 2 * na + nb + nc + nd = 2 * na + (nb + nc + nd) by ring, pow_add,
        show 3 ^ (2 * na) = 9 ^ na by rw [show (9 : ℕ) = 3 ^ 2 from rfl, ← pow_mul]]
    rw [hdecomp]
    exact mul_lt_mul_of_pos_right h9 (by positivity)
