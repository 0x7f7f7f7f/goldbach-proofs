import Mathlib

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.ZeroErrorCodes.HeptagonOneHundredSixtySeventhBlockSqueezeCertificate : ((∃ K : Finset (((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) × (Fin 16 → ZMod 7)), 912975816651136112591159797545905115953602411999111470000000000000000000000000000 ≤ K.card ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((((∀ i : Fin 28, ((b.1.1.1.1.1.1 i).1 - (a.1.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1.1.1 i).2 - (a.1.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 21, b.1.1.1.1.1.2 j - a.1.1.1.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 20, b.1.1.1.1.2 k - a.1.1.1.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 19, b.1.1.1.2 l - a.1.1.1.2 l ∈ ({0, 1, 6} : Finset _))) ∧ (∀ m : Fin 18, b.1.1.2 m - a.1.1.2 m ∈ ({0, 1, 6} : Finset _))) ∧ (∀ n : Fin 17, b.1.2 n - a.1.2 n ∈ ({0, 1, 6} : Finset _))) ∧ (∀ o : Fin 16, b.2 o - a.2 o ∈ ({0, 1, 6} : Finset _)))) ∧ (∀ K : Finset (((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) × (Fin 16 → ZMod 7)), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((((∀ i : Fin 28, ((b.1.1.1.1.1.1 i).1 - (a.1.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1.1.1 i).2 - (a.1.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 21, b.1.1.1.1.1.2 j - a.1.1.1.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 20, b.1.1.1.1.2 k - a.1.1.1.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 19, b.1.1.1.2 l - a.1.1.1.2 l ∈ ({0, 1, 6} : Finset _))) ∧ (∀ m : Fin 18, b.1.1.2 m - a.1.1.2 m ∈ ({0, 1, 6} : Finset _))) ∧ (∀ n : Fin 17, b.1.2 n - a.1.2 n ∈ ({0, 1, 6} : Finset _))) ∧ (∀ o : Fin 16, b.2 o - a.2 o ∈ ({0, 1, 6} : Finset _)))) → K.card ≤ 7233748519659743219926497144721633759095302831531275903181973576887667945260966280366794154) ∧ 3 ^ 167 < 912975816651136112591159797545905115953602411999111470000000000000000000000000000 ∧ 912975816651136112591159797545905115953602411999111470000000000000000000000000000 ≤ 7233748519659743219926497144721633759095302831531275903181973576887667945260966280366794154) := by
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
  obtain ⟨K10v, hK10card, hK10⟩ : ∃ S : Finset (ZMod 7 × ZMod 7), S.card = 10 ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ ((b.1 - a.1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7))))) :=
    ⟨({(0, 4), (0, 6), (1, 2), (2, 4), (3, 1), (3, 6), (4, 3), (5, 0), (5, 5), (6, 2)} : Finset (ZMod 7 × ZMod 7)), by decide, by decide⟩
  obtain ⟨Kzv, hKzcard, hKzind⟩ : ∃ S : Finset (ZMod 7), S.card = 3 ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (b - a ∈ ({0, 1, 6} : Finset (ZMod 7)))) :=
    ⟨({0, 2, 4} : Finset (ZMod 7)), by decide, by decide⟩
  obtain ⟨Szv, hSzeq, hSzcard, hSzclose⟩ : ∃ S : Finset (ZMod 7),
      S = (({0, 1} : Finset (ZMod 7))) ∧ S.card = 2 ∧
      (∀ v ∈ S, ∀ w ∈ S, w - v ∈ ({0, 1, 6} : Finset (ZMod 7))) :=
    ⟨({0, 1} : Finset (ZMod 7)), rfl, by decide, by decide⟩
  have stepKg : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (c : α → α → Prop) (Kα : Finset α),
      (∀ a ∈ Kα, ∀ b ∈ Kα, a ≠ b → ¬ c a b) →
      ∀ (d : β → β → Prop) (Kβ : Finset β),
      (∀ a ∈ Kβ, ∀ b ∈ Kβ, a ≠ b → ¬ d a b) →
      ∀ a ∈ Kα ×ˢ Kβ, ∀ b ∈ Kα ×ˢ Kβ, a ≠ b → ¬ (c a.1 b.1 ∧ d a.2 b.2) := by
    intro α β _ _ c Kα hKα d Kβ hKβ a ha b hb hab hc
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hb
    by_cases h1 : a.1 = b.1
    · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h1 h2)
      exact hKβ a.2 ha2 b.2 hb2 h2 hc.2
    · exact hKα a.1 ha1 b.1 hb1 h1 hc.1
  have stepTg : ∀ {α : Type} [AddCommGroup α] [DecidableEq α]
      (c : α → α → Prop)
      (ht : ∀ a b v w : α, b + w = a + v → c v w → c a b),
      ∀ (m : ℕ) (a b v w : α × (Fin m → ZMod 7)), b + w = a + v →
        (c v.1 w.1 ∧ (∀ j : Fin m, w.2 j - v.2 j ∈ ({0, 1, 6} : Finset (ZMod 7)))) →
        (c a.1 b.1 ∧ (∀ j : Fin m, b.2 j - a.2 j ∈ ({0, 1, 6} : Finset (ZMod 7)))) := by
    intro α _ _ c ht m a b v w e hc
    have e1 : b.1 + w.1 = a.1 + v.1 := congrArg Prod.fst e
    have e2 : ∀ j : Fin m, b.2 j + w.2 j = a.2 j + v.2 j := fun j =>
      congrArg (fun f : (Fin m → ZMod 7) => f j) (congrArg Prod.snd e)
    exact ⟨ht a.1 b.1 v.1 w.1 e1 hc.1, fun j =>
      hcoord (a.2 j) (v.2 j) (b.2 j) (w.2 j) (e2 j) (hc.2 j)⟩
  have libS : ∀ {α : Type} [DecidableEq α] (c : α → α → Prop) (Sα : Finset α),
      (∀ v ∈ Sα, ∀ w ∈ Sα, c v w) →
      ∀ (m : ℕ) (Sβ : Finset (Fin m → ZMod 7)),
      (∀ v ∈ Sβ, ∀ w ∈ Sβ, ∀ j : Fin m, w j - v j ∈ ({0, 1, 6} : Finset (ZMod 7))) →
      ∀ v ∈ Sα ×ˢ Sβ, ∀ w ∈ Sα ×ˢ Sβ,
        c v.1 w.1 ∧ (∀ j : Fin m, w.2 j - v.2 j ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro α _ c Sα hS m Sβ hSβ v hv w hw
    obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
    obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
    exact ⟨hS v.1 hv1 w.1 hw1, hSβ v.2 hv2 w.2 hw2⟩
  let K0 : Finset (Fin 28 → (ZMod 7 × ZMod 7)) := Fintype.piFinset (fun _ : Fin 28 => K10v)
  let S0 : Finset (Fin 28 → (ZMod 7 × ZMod 7)) := Fintype.piFinset (fun _ : Fin 28 => Szv ×ˢ Szv)
  let c0 : (Fin 28 → (ZMod 7 × ZMod 7)) → (Fin 28 → (ZMod 7 × ZMod 7)) → Prop := fun a b =>
      ∀ i : Fin 28, ((b i).1 - (a i).1 ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ ((b i).2 - (a i).2 ∈ ({0, 1, 6} : Finset (ZMod 7)))
  have hK0 : ∀ a ∈ K0, ∀ b ∈ K0, a ≠ b → ¬ c0 a b := by
    intro a ha b hb hab hc
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    have haj : a j ∈ K10v := Fintype.mem_piFinset.mp ha j
    have hbj : b j ∈ K10v := Fintype.mem_piFinset.mp hb j
    exact hK10 (a j) haj (b j) hbj hj (hc j)
  have hT0 : ∀ a b v w : (Fin 28 → (ZMod 7 × ZMod 7)), b + w = a + v → c0 v w → c0 a b := by
    intro a b v w e hc i
    have ei : b i + w i = a i + v i := congrFun e i
    have ei1 : (b i).1 + (w i).1 = (a i).1 + (v i).1 := congrArg Prod.fst ei
    have ei2 : (b i).2 + (w i).2 = (a i).2 + (v i).2 := congrArg Prod.snd ei
    exact ⟨hcoord (a i).1 (v i).1 (b i).1 (w i).1 ei1 (hc i).1,
      hcoord (a i).2 (v i).2 (b i).2 (w i).2 ei2 (hc i).2⟩
  have hS0 : ∀ v ∈ S0, ∀ w ∈ S0, c0 v w := by
    intro v hv w hw i
    have hvi : v i ∈ Szv ×ˢ Szv := Fintype.mem_piFinset.mp hv i
    have hwi : w i ∈ Szv ×ˢ Szv := Fintype.mem_piFinset.mp hw i
    obtain ⟨hv1a0, hv1b0⟩ := Finset.mem_product.mp hvi
    obtain ⟨hw1a0, hw1b0⟩ := Finset.mem_product.mp hwi
    have hv1a : (v i).1 ∈ ({0, 1} : Finset (ZMod 7)) := by rw [← hSzeq]; exact hv1a0
    have hv1b : (v i).2 ∈ ({0, 1} : Finset (ZMod 7)) := by rw [← hSzeq]; exact hv1b0
    have hw1a : (w i).1 ∈ ({0, 1} : Finset (ZMod 7)) := by rw [← hSzeq]; exact hw1a0
    have hw1b : (w i).2 ∈ ({0, 1} : Finset (ZMod 7)) := by rw [← hSzeq]; exact hw1b0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1a hw1a hv1b hw1b
    rcases hv1a with h1 | h1 <;> rcases hw1a with h2 | h2 <;>
      rcases hv1b with h3 | h3 <;> rcases hw1b with h4 | h4 <;>
      rw [h1, h2, h3, h4] <;> decide
  have hK0card : K0.card = 10 ^ 28 := by
    rw [Fintype.card_piFinset]
    calc (∏ _i : Fin 28, K10v.card)
        = ∏ _i : Fin 28, 10 := Finset.prod_congr rfl (fun _ _ => hK10card)
      _ = 10 ^ 28 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hS0card : S0.card = 2 ^ 56 := by
    rw [Fintype.card_piFinset]
    calc (∏ _i : Fin 28, (Szv ×ˢ Szv).card)
        = ∏ _i : Fin 28, 4 := Finset.prod_congr rfl (fun _ _ => by rw [Finset.card_product, hSzcard])
      _ = 2 ^ 56 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          norm_num
  haveI : DecidableEq (Fin 28 → (ZMod 7 × ZMod 7)) := inferInstance
  have hT0card : Fintype.card (Fin 28 → (ZMod 7 × ZMod 7)) = 7 ^ 56 := by
    rw [Fintype.card_pi_const (ZMod 7 × ZMod 7) 28, Fintype.card_prod, ZMod.card]
    norm_num
  haveI : DecidableEq ((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) := inferInstance
  obtain ⟨M1v, hM1eq, hM1card, hM1⟩ : ∃ S : Finset (Fin 21 → ZMod 7),
      S = Fintype.piFinset (fun _ : Fin 21 => Kzv) ∧ S.card = 3 ^ 21 ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (∀ j : Fin 21, b j - a j ∈ ({0, 1, 6} : Finset _))) := by
    refine ⟨Fintype.piFinset (fun _ : Fin 21 => Kzv), rfl, ?_, ?_⟩
    · rw [Fintype.card_piFinset_const, hKzcard]
    · intro a ha b hb hab hc
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
      exact hKzind (a j) (Fintype.mem_piFinset.mp ha j) (b j) (Fintype.mem_piFinset.mp hb j) hj (hc j)
  obtain ⟨C1v, hC1eq, hC1card, hC1close⟩ : ∃ S : Finset (Fin 21 → ZMod 7),
      S = Fintype.piFinset (fun _ : Fin 21 => Szv) ∧ S.card = 2 ^ 21 ∧
      (∀ v ∈ S, ∀ w ∈ S, ∀ j : Fin 21, w j - v j ∈ ({0, 1, 6} : Finset _)) := by
    refine ⟨Fintype.piFinset (fun _ : Fin 21 => Szv), rfl, ?_, ?_⟩
    · rw [Fintype.card_piFinset_const, hSzcard]
    · intro v hv w hw j
      exact hSzclose (v j) (Fintype.mem_piFinset.mp hv j) (w j) (Fintype.mem_piFinset.mp hw j)
  let K1 : Finset ((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) := K0 ×ˢ M1v
  let S1 : Finset ((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) := S0 ×ˢ C1v
  let c1 : ((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) → ((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) → Prop :=
      fun a b => c0 a.1 b.1 ∧ (∀ j : Fin 21, b.2 j - a.2 j ∈ ({0, 1, 6} : Finset _))
  have hK1 : ∀ a ∈ K1, ∀ b ∈ K1, a ≠ b → ¬ c1 a b :=
    fun a ha b hb hab hc =>
      stepKg c0 K0 hK0 (fun x y => ∀ j : Fin 21, y j - x j ∈ ({0, 1, 6} : Finset _)) M1v hM1 a ha b hb hab hc
  have hT1 : ∀ a b v w : ((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)), b + w = a + v → c1 v w → c1 a b :=
    stepTg c0 hT0 21
  have hS1 : ∀ v ∈ S1, ∀ w ∈ S1, c1 v w :=
    libS c0 S0 hS0 21 C1v hC1close
  have hK1card : K1.card = K0.card * 3 ^ 21 := by
    rw [Finset.card_product, hM1card]
  have hS1card : S1.card = S0.card * 2 ^ 21 := by
    rw [Finset.card_product, hC1card]
  have hT1card : Fintype.card ((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) = Fintype.card (Fin 28 → (ZMod 7 × ZMod 7)) * 7 ^ 21 := by
    rw [Fintype.card_prod, Fintype.card_pi_const (ZMod 7) 21, ZMod.card]
  haveI : DecidableEq (((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) := inferInstance
  obtain ⟨M2v, hM2eq, hM2card, hM2⟩ : ∃ S : Finset (Fin 20 → ZMod 7),
      S = Fintype.piFinset (fun _ : Fin 20 => Kzv) ∧ S.card = 3 ^ 20 ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (∀ j : Fin 20, b j - a j ∈ ({0, 1, 6} : Finset _))) := by
    refine ⟨Fintype.piFinset (fun _ : Fin 20 => Kzv), rfl, ?_, ?_⟩
    · rw [Fintype.card_piFinset_const, hKzcard]
    · intro a ha b hb hab hc
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
      exact hKzind (a j) (Fintype.mem_piFinset.mp ha j) (b j) (Fintype.mem_piFinset.mp hb j) hj (hc j)
  obtain ⟨C2v, hC2eq, hC2card, hC2close⟩ : ∃ S : Finset (Fin 20 → ZMod 7),
      S = Fintype.piFinset (fun _ : Fin 20 => Szv) ∧ S.card = 2 ^ 20 ∧
      (∀ v ∈ S, ∀ w ∈ S, ∀ j : Fin 20, w j - v j ∈ ({0, 1, 6} : Finset _)) := by
    refine ⟨Fintype.piFinset (fun _ : Fin 20 => Szv), rfl, ?_, ?_⟩
    · rw [Fintype.card_piFinset_const, hSzcard]
    · intro v hv w hw j
      exact hSzclose (v j) (Fintype.mem_piFinset.mp hv j) (w j) (Fintype.mem_piFinset.mp hw j)
  let K2 : Finset (((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) := K1 ×ˢ M2v
  let S2 : Finset (((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) := S1 ×ˢ C2v
  let c2 : (((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) → (((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) → Prop :=
      fun a b => c1 a.1 b.1 ∧ (∀ j : Fin 20, b.2 j - a.2 j ∈ ({0, 1, 6} : Finset _))
  have hK2 : ∀ a ∈ K2, ∀ b ∈ K2, a ≠ b → ¬ c2 a b :=
    fun a ha b hb hab hc =>
      stepKg c1 K1 hK1 (fun x y => ∀ j : Fin 20, y j - x j ∈ ({0, 1, 6} : Finset _)) M2v hM2 a ha b hb hab hc
  have hT2 : ∀ a b v w : (((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)), b + w = a + v → c2 v w → c2 a b :=
    stepTg c1 hT1 20
  have hS2 : ∀ v ∈ S2, ∀ w ∈ S2, c2 v w :=
    libS c1 S1 hS1 20 C2v hC2close
  have hK2card : K2.card = K1.card * 3 ^ 20 := by
    rw [Finset.card_product, hM2card]
  have hS2card : S2.card = S1.card * 2 ^ 20 := by
    rw [Finset.card_product, hC2card]
  have hT2card : Fintype.card (((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) = Fintype.card ((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) * 7 ^ 20 := by
    rw [Fintype.card_prod, Fintype.card_pi_const (ZMod 7) 20, ZMod.card]
  haveI : DecidableEq ((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) := inferInstance
  obtain ⟨M3v, hM3eq, hM3card, hM3⟩ : ∃ S : Finset (Fin 19 → ZMod 7),
      S = Fintype.piFinset (fun _ : Fin 19 => Kzv) ∧ S.card = 3 ^ 19 ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (∀ j : Fin 19, b j - a j ∈ ({0, 1, 6} : Finset _))) := by
    refine ⟨Fintype.piFinset (fun _ : Fin 19 => Kzv), rfl, ?_, ?_⟩
    · rw [Fintype.card_piFinset_const, hKzcard]
    · intro a ha b hb hab hc
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
      exact hKzind (a j) (Fintype.mem_piFinset.mp ha j) (b j) (Fintype.mem_piFinset.mp hb j) hj (hc j)
  obtain ⟨C3v, hC3eq, hC3card, hC3close⟩ : ∃ S : Finset (Fin 19 → ZMod 7),
      S = Fintype.piFinset (fun _ : Fin 19 => Szv) ∧ S.card = 2 ^ 19 ∧
      (∀ v ∈ S, ∀ w ∈ S, ∀ j : Fin 19, w j - v j ∈ ({0, 1, 6} : Finset _)) := by
    refine ⟨Fintype.piFinset (fun _ : Fin 19 => Szv), rfl, ?_, ?_⟩
    · rw [Fintype.card_piFinset_const, hSzcard]
    · intro v hv w hw j
      exact hSzclose (v j) (Fintype.mem_piFinset.mp hv j) (w j) (Fintype.mem_piFinset.mp hw j)
  let K3 : Finset ((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) := K2 ×ˢ M3v
  let S3 : Finset ((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) := S2 ×ˢ C3v
  let c3 : ((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) → ((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) → Prop :=
      fun a b => c2 a.1 b.1 ∧ (∀ j : Fin 19, b.2 j - a.2 j ∈ ({0, 1, 6} : Finset _))
  have hK3 : ∀ a ∈ K3, ∀ b ∈ K3, a ≠ b → ¬ c3 a b :=
    fun a ha b hb hab hc =>
      stepKg c2 K2 hK2 (fun x y => ∀ j : Fin 19, y j - x j ∈ ({0, 1, 6} : Finset _)) M3v hM3 a ha b hb hab hc
  have hT3 : ∀ a b v w : ((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)), b + w = a + v → c3 v w → c3 a b :=
    stepTg c2 hT2 19
  have hS3 : ∀ v ∈ S3, ∀ w ∈ S3, c3 v w :=
    libS c2 S2 hS2 19 C3v hC3close
  have hK3card : K3.card = K2.card * 3 ^ 19 := by
    rw [Finset.card_product, hM3card]
  have hS3card : S3.card = S2.card * 2 ^ 19 := by
    rw [Finset.card_product, hC3card]
  have hT3card : Fintype.card ((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) = Fintype.card (((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) * 7 ^ 19 := by
    rw [Fintype.card_prod, Fintype.card_pi_const (ZMod 7) 19, ZMod.card]
  haveI : DecidableEq (((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) := inferInstance
  obtain ⟨M4v, hM4eq, hM4card, hM4⟩ : ∃ S : Finset (Fin 18 → ZMod 7),
      S = Fintype.piFinset (fun _ : Fin 18 => Kzv) ∧ S.card = 3 ^ 18 ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (∀ j : Fin 18, b j - a j ∈ ({0, 1, 6} : Finset _))) := by
    refine ⟨Fintype.piFinset (fun _ : Fin 18 => Kzv), rfl, ?_, ?_⟩
    · rw [Fintype.card_piFinset_const, hKzcard]
    · intro a ha b hb hab hc
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
      exact hKzind (a j) (Fintype.mem_piFinset.mp ha j) (b j) (Fintype.mem_piFinset.mp hb j) hj (hc j)
  obtain ⟨C4v, hC4eq, hC4card, hC4close⟩ : ∃ S : Finset (Fin 18 → ZMod 7),
      S = Fintype.piFinset (fun _ : Fin 18 => Szv) ∧ S.card = 2 ^ 18 ∧
      (∀ v ∈ S, ∀ w ∈ S, ∀ j : Fin 18, w j - v j ∈ ({0, 1, 6} : Finset _)) := by
    refine ⟨Fintype.piFinset (fun _ : Fin 18 => Szv), rfl, ?_, ?_⟩
    · rw [Fintype.card_piFinset_const, hSzcard]
    · intro v hv w hw j
      exact hSzclose (v j) (Fintype.mem_piFinset.mp hv j) (w j) (Fintype.mem_piFinset.mp hw j)
  let K4 : Finset (((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) := K3 ×ˢ M4v
  let S4 : Finset (((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) := S3 ×ˢ C4v
  let c4 : (((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) → (((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) → Prop :=
      fun a b => c3 a.1 b.1 ∧ (∀ j : Fin 18, b.2 j - a.2 j ∈ ({0, 1, 6} : Finset _))
  have hK4 : ∀ a ∈ K4, ∀ b ∈ K4, a ≠ b → ¬ c4 a b :=
    fun a ha b hb hab hc =>
      stepKg c3 K3 hK3 (fun x y => ∀ j : Fin 18, y j - x j ∈ ({0, 1, 6} : Finset _)) M4v hM4 a ha b hb hab hc
  have hT4 : ∀ a b v w : (((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)), b + w = a + v → c4 v w → c4 a b :=
    stepTg c3 hT3 18
  have hS4 : ∀ v ∈ S4, ∀ w ∈ S4, c4 v w :=
    libS c3 S3 hS3 18 C4v hC4close
  have hK4card : K4.card = K3.card * 3 ^ 18 := by
    rw [Finset.card_product, hM4card]
  have hS4card : S4.card = S3.card * 2 ^ 18 := by
    rw [Finset.card_product, hC4card]
  have hT4card : Fintype.card (((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) = Fintype.card ((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) * 7 ^ 18 := by
    rw [Fintype.card_prod, Fintype.card_pi_const (ZMod 7) 18, ZMod.card]
  haveI : DecidableEq ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) := inferInstance
  obtain ⟨M5v, hM5eq, hM5card, hM5⟩ : ∃ S : Finset (Fin 17 → ZMod 7),
      S = Fintype.piFinset (fun _ : Fin 17 => Kzv) ∧ S.card = 3 ^ 17 ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (∀ j : Fin 17, b j - a j ∈ ({0, 1, 6} : Finset _))) := by
    refine ⟨Fintype.piFinset (fun _ : Fin 17 => Kzv), rfl, ?_, ?_⟩
    · rw [Fintype.card_piFinset_const, hKzcard]
    · intro a ha b hb hab hc
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
      exact hKzind (a j) (Fintype.mem_piFinset.mp ha j) (b j) (Fintype.mem_piFinset.mp hb j) hj (hc j)
  obtain ⟨C5v, hC5eq, hC5card, hC5close⟩ : ∃ S : Finset (Fin 17 → ZMod 7),
      S = Fintype.piFinset (fun _ : Fin 17 => Szv) ∧ S.card = 2 ^ 17 ∧
      (∀ v ∈ S, ∀ w ∈ S, ∀ j : Fin 17, w j - v j ∈ ({0, 1, 6} : Finset _)) := by
    refine ⟨Fintype.piFinset (fun _ : Fin 17 => Szv), rfl, ?_, ?_⟩
    · rw [Fintype.card_piFinset_const, hSzcard]
    · intro v hv w hw j
      exact hSzclose (v j) (Fintype.mem_piFinset.mp hv j) (w j) (Fintype.mem_piFinset.mp hw j)
  let K5 : Finset ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) := K4 ×ˢ M5v
  let S5 : Finset ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) := S4 ×ˢ C5v
  let c5 : ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) → ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) → Prop :=
      fun a b => c4 a.1 b.1 ∧ (∀ j : Fin 17, b.2 j - a.2 j ∈ ({0, 1, 6} : Finset _))
  have hK5 : ∀ a ∈ K5, ∀ b ∈ K5, a ≠ b → ¬ c5 a b :=
    fun a ha b hb hab hc =>
      stepKg c4 K4 hK4 (fun x y => ∀ j : Fin 17, y j - x j ∈ ({0, 1, 6} : Finset _)) M5v hM5 a ha b hb hab hc
  have hT5 : ∀ a b v w : ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)), b + w = a + v → c5 v w → c5 a b :=
    stepTg c4 hT4 17
  have hS5 : ∀ v ∈ S5, ∀ w ∈ S5, c5 v w :=
    libS c4 S4 hS4 17 C5v hC5close
  have hK5card : K5.card = K4.card * 3 ^ 17 := by
    rw [Finset.card_product, hM5card]
  have hS5card : S5.card = S4.card * 2 ^ 17 := by
    rw [Finset.card_product, hC5card]
  have hT5card : Fintype.card ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) = Fintype.card (((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) * 7 ^ 17 := by
    rw [Fintype.card_prod, Fintype.card_pi_const (ZMod 7) 17, ZMod.card]
  haveI : DecidableEq (((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) × (Fin 16 → ZMod 7)) := inferInstance
  obtain ⟨M6v, hM6eq, hM6card, hM6⟩ : ∃ S : Finset (Fin 16 → ZMod 7),
      S = Fintype.piFinset (fun _ : Fin 16 => Kzv) ∧ S.card = 3 ^ 16 ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (∀ j : Fin 16, b j - a j ∈ ({0, 1, 6} : Finset _))) := by
    refine ⟨Fintype.piFinset (fun _ : Fin 16 => Kzv), rfl, ?_, ?_⟩
    · rw [Fintype.card_piFinset_const, hKzcard]
    · intro a ha b hb hab hc
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
      exact hKzind (a j) (Fintype.mem_piFinset.mp ha j) (b j) (Fintype.mem_piFinset.mp hb j) hj (hc j)
  obtain ⟨C6v, hC6eq, hC6card, hC6close⟩ : ∃ S : Finset (Fin 16 → ZMod 7),
      S = Fintype.piFinset (fun _ : Fin 16 => Szv) ∧ S.card = 2 ^ 16 ∧
      (∀ v ∈ S, ∀ w ∈ S, ∀ j : Fin 16, w j - v j ∈ ({0, 1, 6} : Finset _)) := by
    refine ⟨Fintype.piFinset (fun _ : Fin 16 => Szv), rfl, ?_, ?_⟩
    · rw [Fintype.card_piFinset_const, hSzcard]
    · intro v hv w hw j
      exact hSzclose (v j) (Fintype.mem_piFinset.mp hv j) (w j) (Fintype.mem_piFinset.mp hw j)
  let K6 : Finset (((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) × (Fin 16 → ZMod 7)) := K5 ×ˢ M6v
  let S6 : Finset (((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) × (Fin 16 → ZMod 7)) := S5 ×ˢ C6v
  let c6 : (((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) × (Fin 16 → ZMod 7)) → (((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) × (Fin 16 → ZMod 7)) → Prop :=
      fun a b => c5 a.1 b.1 ∧ (∀ j : Fin 16, b.2 j - a.2 j ∈ ({0, 1, 6} : Finset _))
  have hK6 : ∀ a ∈ K6, ∀ b ∈ K6, a ≠ b → ¬ c6 a b :=
    fun a ha b hb hab hc =>
      stepKg c5 K5 hK5 (fun x y => ∀ j : Fin 16, y j - x j ∈ ({0, 1, 6} : Finset _)) M6v hM6 a ha b hb hab hc
  have hT6 : ∀ a b v w : (((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) × (Fin 16 → ZMod 7)), b + w = a + v → c6 v w → c6 a b :=
    stepTg c5 hT5 16
  have hS6 : ∀ v ∈ S6, ∀ w ∈ S6, c6 v w :=
    libS c5 S5 hS5 16 C6v hC6close
  have hK6card : K6.card = K5.card * 3 ^ 16 := by
    rw [Finset.card_product, hM6card]
  have hS6card : S6.card = S5.card * 2 ^ 16 := by
    rw [Finset.card_product, hC6card]
  have hT6card : Fintype.card (((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) × (Fin 16 → ZMod 7)) = Fintype.card ((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) * 7 ^ 16 := by
    rw [Fintype.card_prod, Fintype.card_pi_const (ZMod 7) 16, ZMod.card]
  have hKcard : K6.card = 912975816651136112591159797545905115953602411999111470000000000000000000000000000 := by
    rw [hK6card, hK5card, hK4card, hK3card, hK2card, hK1card, hK0card]
    decide
  have hScard : S6.card = 187072209578355573530071658587684226515959365500928 := by
    rw [hS6card, hS5card, hS4card, hS3card, hS2card, hS1card, hS0card]
    decide
  have htotal : Fintype.card (((((((Fin 28 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) × (Fin 16 → ZMod 7)) = 1353233319106906866384540269110968579449175814049250379347325206641409458165863257340524955930256724093799013080824061793035824913113211351543 := by
    rw [hT6card, hT5card, hT4card, hT3card, hT2card, hT1card, hT0card]
    decide
  refine ⟨⟨K6, ?_, ?_⟩, ?_, by decide, by decide⟩
  · rw [hKcard]
  · intro a ha b hb hab
    exact hK6 a ha b hb hab
  · intro K hK
    have h := hupper c6 hT6 K S6 hK hS6
    rw [hScard, htotal] at h
    omega
