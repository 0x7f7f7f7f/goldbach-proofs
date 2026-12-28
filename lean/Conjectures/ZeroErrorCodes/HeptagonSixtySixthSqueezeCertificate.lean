import Mathlib

set_option maxHeartbeats 2000000 in
theorem Conjectures.ZeroErrorCodes.HeptagonSixtySixthSqueezeCertificate : ((∃ K : Finset (((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7), 590490000000000000000000000000000 ≤ K.card ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((((((((∀ i : Fin 28, ((b.1.1.1.1.1.1.1.1.1.1 i).1 - (a.1.1.1.1.1.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1.1.1.1.1.1.1 i).2 - (a.1.1.1.1.1.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.2 - a.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.2 - a.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.2 - a.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (∀ K : Finset (((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((((((((∀ i : Fin 28, ((b.1.1.1.1.1.1.1.1.1.1 i).1 - (a.1.1.1.1.1.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1.1.1.1.1.1.1 i).2 - (a.1.1.1.1.1.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.1.2 - a.1.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.1.2 - a.1.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.1.2 - a.1.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.1.2 - a.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.1.2 - a.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.1.2 - a.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset _)))) → K.card ≤ 810011019496635193483550033761975920) ∧ 3 ^ 66 < 590490000000000000000000000000000 ∧ 590490000000000000000000000000000 ≤ 810011019496635193483550033761975920) := by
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
  have stepK : ∀ {α : Type} [DecidableEq α] (c : α → α → Prop) (Kα : Finset α),
      (∀ a ∈ Kα, ∀ b ∈ Kα, a ≠ b → ¬ c a b) →
      ∀ a ∈ Kα ×ˢ Kzv, ∀ b ∈ Kα ×ˢ Kzv, a ≠ b →
        ¬ (c a.1 b.1 ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) := by
    intro α _ c Kα hK a ha b hb hab hc
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hb
    by_cases h1 : a.1 = b.1
    · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h1 h2)
      exact hKzind a.2 ha2 b.2 hb2 h2 hc.2
    · exact hK a.1 ha1 b.1 hb1 h1 hc.1
  have stepT : ∀ {α : Type} [AddCommGroup α] [DecidableEq α]
      (c : α → α → Prop)
      (ht : ∀ a b v w : α, b + w = a + v → c v w → c a b),
      ∀ a b v w : α × ZMod 7, b + w = a + v →
        (c v.1 w.1 ∧ (w.2 - v.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) →
        (c a.1 b.1 ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))) := by
    intro α _ _ c ht a b v w e hc
    have e1 : b.1 + w.1 = a.1 + v.1 := congrArg Prod.fst e
    have e2 : b.2 + w.2 = a.2 + v.2 := congrArg Prod.snd e
    exact ⟨ht a.1 b.1 v.1 w.1 e1 hc.1, hcoord a.2 v.2 b.2 w.2 e2 hc.2⟩
  have stepS : ∀ {α : Type} [DecidableEq α] (c : α → α → Prop) (Sα : Finset α),
      (∀ v ∈ Sα, ∀ w ∈ Sα, c v w) →
      ∀ v ∈ Sα ×ˢ Szv, ∀ w ∈ Sα ×ˢ Szv,
        c v.1 w.1 ∧ (w.2 - v.2 ∈ ({0, 1, 6} : Finset (ZMod 7))) := by
    intro α _ c Sα hS v hv w hw
    obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
    obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hw
    exact ⟨hS v.1 hv1 w.1 hw1, hSzclose v.2 hv2 w.2 hw2⟩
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
  have hT0card : Fintype.card (Fin 28 → (ZMod 7 × ZMod 7)) = 7 ^ 56 := by
    rw [Fintype.card_pi]
    simp [ZMod.card, Fintype.card_fin]
  haveI : DecidableEq ((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) := inferInstance
  let K1 : Finset ((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) := K0 ×ˢ Kzv
  let S1 : Finset ((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) := S0 ×ˢ Szv
  let c1 : ((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) → ((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) → Prop := fun a b => c0 a.1 b.1 ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))
  have hK1 : ∀ a ∈ K1, ∀ b ∈ K1, a ≠ b → ¬ c1 a b :=
    stepK c0 K0 hK0
  have hT1 : ∀ a b v w : ((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7), b + w = a + v → c1 v w → c1 a b :=
    stepT c0 hT0
  have hS1 : ∀ v ∈ S1, ∀ w ∈ S1, c1 v w :=
    stepS c0 S0 hS0
  have hK1card : K1.card = K0.card * 3 := by
    rw [Finset.card_product, hKzcard]
  have hS1card : S1.card = S0.card * 2 := by
    rw [Finset.card_product, hSzcard]
  have hT1card : Fintype.card ((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) = Fintype.card (Fin 28 → (ZMod 7 × ZMod 7)) * 7 := by
    rw [Fintype.card_prod, ZMod.card]
  haveI : DecidableEq (((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) := inferInstance
  let K2 : Finset (((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) := K1 ×ˢ Kzv
  let S2 : Finset (((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) := S1 ×ˢ Szv
  let c2 : (((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) → (((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) → Prop := fun a b => c1 a.1 b.1 ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))
  have hK2 : ∀ a ∈ K2, ∀ b ∈ K2, a ≠ b → ¬ c2 a b :=
    stepK c1 K1 hK1
  have hT2 : ∀ a b v w : (((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7), b + w = a + v → c2 v w → c2 a b :=
    stepT c1 hT1
  have hS2 : ∀ v ∈ S2, ∀ w ∈ S2, c2 v w :=
    stepS c1 S1 hS1
  have hK2card : K2.card = K1.card * 3 := by
    rw [Finset.card_product, hKzcard]
  have hS2card : S2.card = S1.card * 2 := by
    rw [Finset.card_product, hSzcard]
  have hT2card : Fintype.card (((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) = Fintype.card ((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) * 7 := by
    rw [Fintype.card_prod, ZMod.card]
  haveI : DecidableEq ((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) := inferInstance
  let K3 : Finset ((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) := K2 ×ˢ Kzv
  let S3 : Finset ((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) := S2 ×ˢ Szv
  let c3 : ((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) → ((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) → Prop := fun a b => c2 a.1 b.1 ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))
  have hK3 : ∀ a ∈ K3, ∀ b ∈ K3, a ≠ b → ¬ c3 a b :=
    stepK c2 K2 hK2
  have hT3 : ∀ a b v w : ((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7), b + w = a + v → c3 v w → c3 a b :=
    stepT c2 hT2
  have hS3 : ∀ v ∈ S3, ∀ w ∈ S3, c3 v w :=
    stepS c2 S2 hS2
  have hK3card : K3.card = K2.card * 3 := by
    rw [Finset.card_product, hKzcard]
  have hS3card : S3.card = S2.card * 2 := by
    rw [Finset.card_product, hSzcard]
  have hT3card : Fintype.card ((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) = Fintype.card (((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) * 7 := by
    rw [Fintype.card_prod, ZMod.card]
  haveI : DecidableEq (((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := inferInstance
  let K4 : Finset (((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := K3 ×ˢ Kzv
  let S4 : Finset (((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := S3 ×ˢ Szv
  let c4 : (((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → (((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → Prop := fun a b => c3 a.1 b.1 ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))
  have hK4 : ∀ a ∈ K4, ∀ b ∈ K4, a ≠ b → ¬ c4 a b :=
    stepK c3 K3 hK3
  have hT4 : ∀ a b v w : (((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7), b + w = a + v → c4 v w → c4 a b :=
    stepT c3 hT3
  have hS4 : ∀ v ∈ S4, ∀ w ∈ S4, c4 v w :=
    stepS c3 S3 hS3
  have hK4card : K4.card = K3.card * 3 := by
    rw [Finset.card_product, hKzcard]
  have hS4card : S4.card = S3.card * 2 := by
    rw [Finset.card_product, hSzcard]
  have hT4card : Fintype.card (((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) = Fintype.card ((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) * 7 := by
    rw [Fintype.card_prod, ZMod.card]
  haveI : DecidableEq ((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := inferInstance
  let K5 : Finset ((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := K4 ×ˢ Kzv
  let S5 : Finset ((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := S4 ×ˢ Szv
  let c5 : ((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → ((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → Prop := fun a b => c4 a.1 b.1 ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))
  have hK5 : ∀ a ∈ K5, ∀ b ∈ K5, a ≠ b → ¬ c5 a b :=
    stepK c4 K4 hK4
  have hT5 : ∀ a b v w : ((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7), b + w = a + v → c5 v w → c5 a b :=
    stepT c4 hT4
  have hS5 : ∀ v ∈ S5, ∀ w ∈ S5, c5 v w :=
    stepS c4 S4 hS4
  have hK5card : K5.card = K4.card * 3 := by
    rw [Finset.card_product, hKzcard]
  have hS5card : S5.card = S4.card * 2 := by
    rw [Finset.card_product, hSzcard]
  have hT5card : Fintype.card ((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) = Fintype.card (((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) * 7 := by
    rw [Fintype.card_prod, ZMod.card]
  haveI : DecidableEq (((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := inferInstance
  let K6 : Finset (((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := K5 ×ˢ Kzv
  let S6 : Finset (((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := S5 ×ˢ Szv
  let c6 : (((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → (((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → Prop := fun a b => c5 a.1 b.1 ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))
  have hK6 : ∀ a ∈ K6, ∀ b ∈ K6, a ≠ b → ¬ c6 a b :=
    stepK c5 K5 hK5
  have hT6 : ∀ a b v w : (((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7), b + w = a + v → c6 v w → c6 a b :=
    stepT c5 hT5
  have hS6 : ∀ v ∈ S6, ∀ w ∈ S6, c6 v w :=
    stepS c5 S5 hS5
  have hK6card : K6.card = K5.card * 3 := by
    rw [Finset.card_product, hKzcard]
  have hS6card : S6.card = S5.card * 2 := by
    rw [Finset.card_product, hSzcard]
  have hT6card : Fintype.card (((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) = Fintype.card ((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) * 7 := by
    rw [Fintype.card_prod, ZMod.card]
  haveI : DecidableEq ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := inferInstance
  let K7 : Finset ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := K6 ×ˢ Kzv
  let S7 : Finset ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := S6 ×ˢ Szv
  let c7 : ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → Prop := fun a b => c6 a.1 b.1 ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))
  have hK7 : ∀ a ∈ K7, ∀ b ∈ K7, a ≠ b → ¬ c7 a b :=
    stepK c6 K6 hK6
  have hT7 : ∀ a b v w : ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7), b + w = a + v → c7 v w → c7 a b :=
    stepT c6 hT6
  have hS7 : ∀ v ∈ S7, ∀ w ∈ S7, c7 v w :=
    stepS c6 S6 hS6
  have hK7card : K7.card = K6.card * 3 := by
    rw [Finset.card_product, hKzcard]
  have hS7card : S7.card = S6.card * 2 := by
    rw [Finset.card_product, hSzcard]
  have hT7card : Fintype.card ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) = Fintype.card (((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) * 7 := by
    rw [Fintype.card_prod, ZMod.card]
  haveI : DecidableEq (((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := inferInstance
  let K8 : Finset (((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := K7 ×ˢ Kzv
  let S8 : Finset (((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := S7 ×ˢ Szv
  let c8 : (((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → (((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → Prop := fun a b => c7 a.1 b.1 ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))
  have hK8 : ∀ a ∈ K8, ∀ b ∈ K8, a ≠ b → ¬ c8 a b :=
    stepK c7 K7 hK7
  have hT8 : ∀ a b v w : (((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7), b + w = a + v → c8 v w → c8 a b :=
    stepT c7 hT7
  have hS8 : ∀ v ∈ S8, ∀ w ∈ S8, c8 v w :=
    stepS c7 S7 hS7
  have hK8card : K8.card = K7.card * 3 := by
    rw [Finset.card_product, hKzcard]
  have hS8card : S8.card = S7.card * 2 := by
    rw [Finset.card_product, hSzcard]
  have hT8card : Fintype.card (((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) = Fintype.card ((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) * 7 := by
    rw [Fintype.card_prod, ZMod.card]
  haveI : DecidableEq ((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := inferInstance
  let K9 : Finset ((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := K8 ×ˢ Kzv
  let S9 : Finset ((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := S8 ×ˢ Szv
  let c9 : ((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → ((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → Prop := fun a b => c8 a.1 b.1 ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))
  have hK9 : ∀ a ∈ K9, ∀ b ∈ K9, a ≠ b → ¬ c9 a b :=
    stepK c8 K8 hK8
  have hT9 : ∀ a b v w : ((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7), b + w = a + v → c9 v w → c9 a b :=
    stepT c8 hT8
  have hS9 : ∀ v ∈ S9, ∀ w ∈ S9, c9 v w :=
    stepS c8 S8 hS8
  have hK9card : K9.card = K8.card * 3 := by
    rw [Finset.card_product, hKzcard]
  have hS9card : S9.card = S8.card * 2 := by
    rw [Finset.card_product, hSzcard]
  have hT9card : Fintype.card ((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) = Fintype.card (((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) * 7 := by
    rw [Fintype.card_prod, ZMod.card]
  haveI : DecidableEq (((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := inferInstance
  let K10 : Finset (((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := K9 ×ˢ Kzv
  let S10 : Finset (((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) := S9 ×ˢ Szv
  let c10 : (((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → (((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) → Prop := fun a b => c9 a.1 b.1 ∧ (b.2 - a.2 ∈ ({0, 1, 6} : Finset (ZMod 7)))
  have hK10 : ∀ a ∈ K10, ∀ b ∈ K10, a ≠ b → ¬ c10 a b :=
    stepK c9 K9 hK9
  have hT10 : ∀ a b v w : (((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7), b + w = a + v → c10 v w → c10 a b :=
    stepT c9 hT9
  have hS10 : ∀ v ∈ S10, ∀ w ∈ S10, c10 v w :=
    stepS c9 S9 hS9
  have hK10card : K10.card = K9.card * 3 := by
    rw [Finset.card_product, hKzcard]
  have hS10card : S10.card = S9.card * 2 := by
    rw [Finset.card_product, hSzcard]
  have hT10card : Fintype.card (((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) = Fintype.card ((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) * 7 := by
    rw [Fintype.card_prod, ZMod.card]
  have hKcard : K10.card = 590490000000000000000000000000000 := by
    rw [hK10card, hK9card, hK8card, hK7card, hK6card, hK5card, hK4card, hK3card, hK2card, hK1card, hK0card]
    norm_num
  have hScard : S10.card = 73786976294838206464 := by
    rw [hS10card, hS9card, hS8card, hS7card, hS6card, hS5card, hS4card, hS3card, hS2card, hS1card, hS0card]
    norm_num
  have htotal : Fintype.card (((((((((((Fin 28 → (ZMod 7 × ZMod 7)) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) × ZMod 7) = 59768263894155949306790119265585619217025149412430681649 := by
    rw [hT10card, hT9card, hT8card, hT7card, hT6card, hT5card, hT4card, hT3card, hT2card, hT1card, hT0card]
    norm_num
  refine ⟨⟨K10, ?_, ?_⟩, ?_, by norm_num, by norm_num⟩
  · rw [hKcard]
  · intro a ha b hb hab
    exact hK10 a ha b hb hab
  · intro K hK
    have h := hupper c10 hT10 K S10 hK hS10
    rw [hScard, htotal] at h
    omega
