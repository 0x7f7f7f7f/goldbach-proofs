import Mathlib

theorem Conjectures.ZeroErrorCodes.HeptagonCubeSqueezeCompositeCertificate : (∀ K : Finset (ZMod 7), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (b = a + 1 ∨ a = b + 1)) → K.card ≤ 3) ∧ (∃ K : Finset (ZMod 7), K.card = 3 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (b = a + 1 ∨ a = b + 1)) ∧ (∃ K : Finset (ZMod 7 × ZMod 7), K.card = 10 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1 ∨ a.2 = b.2 + 1))) ∧ (∀ K : Finset (ZMod 7 × ZMod 7), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1 ∨ a.2 = b.2 + 1))) → K.card ≤ 12) ∧ (∃ K : Finset (ZMod 7 × ZMod 7 × ZMod 7), K.card = 30 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) ∧ (b.2.1 = a.2.1 ∨ b.2.1 = a.2.1 + 1 ∨ a.2.1 = b.2.1 + 1) ∧ (b.2.2 = a.2.2 ∨ b.2.2 = a.2.2 + 1 ∨ a.2.2 = b.2.2 + 1))) ∧ (∀ K : Finset (ZMod 7 × ZMod 7 × ZMod 7), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) ∧ (b.2.1 = a.2.1 ∨ b.2.1 = a.2.1 + 1 ∨ a.2.1 = b.2.1 + 1) ∧ (b.2.2 = a.2.2 ∨ b.2.2 = a.2.2 + 1 ∨ a.2.2 = b.2.2 + 1))) → K.card ≤ 42) ∧ 3 * 3 < 10 ∧ 10 ≤ 12 ∧ 3 ^ 3 < 30 ∧ 30 ≤ 42 ∧ 8 * 42 ≤ 343 ∧ 4 * 12 ≤ 49 ∧ 2 * 3 ≤ 7 := by
  have huniv7 : (Finset.univ : Finset (ZMod 7)).card = 7 := by
    rw [Finset.card_univ, ZMod.card 7]
  have huniv49 : (Finset.univ : Finset (ZMod 7 × ZMod 7)).card = 49 := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card 7]
  have huniv343 : (Finset.univ : Finset (ZMod 7 × ZMod 7 × ZMod 7)).card = 343 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card 7]
  have hcoord : ∀ (p q r s : ZMod 7), r + s = p + q →
      (s = q ∨ s = q + 1 ∨ q = s + 1) → r = p ∨ r = p + 1 ∨ p = r + 1 := by
    intro p q r s e hs
    rcases hs with h | h | h
    · left
      rw [h] at e
      linear_combination e
    · right; right
      rw [h] at e
      linear_combination -e
    · right; left
      rw [h] at e
      linear_combination e
  have hsingle : ∀ K : Finset (ZMod 7),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (b = a + 1 ∨ a = b + 1)) → K.card ≤ 3 := by
    intro K hK
    have hdisj : Disjoint K (K.image fun a : ZMod 7 => a + 1) := by
      rw [Finset.disjoint_left]
      intro x hxK hxIm
      obtain ⟨b, hbK, hbx⟩ := Finset.mem_image.mp hxIm
      by_cases hbeq : b = x
      · subst hbeq
        have h10 : (1 : ZMod 7) ≠ 0 := by decide
        apply h10
        linear_combination hbx
      · exact hK b hbK x hxK hbeq (Or.inl hbx.symm)
    have hinj : Function.Injective (fun a : ZMod 7 => a + 1) :=
      fun a b h => by linear_combination h
    have hcard : (K ∪ K.image (fun a : ZMod 7 => a + 1)).card = K.card + K.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective K hinj]
    have hle : (K ∪ K.image (fun a : ZMod 7 => a + 1)).card ≤ 7 := by
      have h := Finset.card_le_card (Finset.subset_univ (K ∪ K.image fun a : ZMod 7 => a + 1))
      rwa [huniv7] at h
    omega
  have hK10 : ∀ a ∈ ({(0, 4), (0, 6), (1, 2), (2, 4), (3, 1), (3, 6), (4, 3), (5, 0),
        (5, 5), (6, 2)} : Finset (ZMod 7 × ZMod 7)),
      ∀ b ∈ ({(0, 4), (0, 6), (1, 2), (2, 4), (3, 1), (3, 6), (4, 3), (5, 0),
        (5, 5), (6, 2)} : Finset (ZMod 7 × ZMod 7)), a ≠ b →
      ¬ ((b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) ∧
        (b.2 = a.2 ∨ b.2 = a.2 + 1 ∨ a.2 = b.2 + 1)) := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | decide
  have hsquare : ∀ K : Finset (ZMod 7 × ZMod 7),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) ∧
        (b.2 = a.2 ∨ b.2 = a.2 + 1 ∨ a.2 = b.2 + 1))) → K.card ≤ 12 := by
    intro K hK
    have hdisj : ∀ v w : ZMod 7 × ZMod 7, v ≠ w →
        (w.1 = v.1 ∨ w.1 = v.1 + 1 ∨ v.1 = w.1 + 1) →
        (w.2 = v.2 ∨ w.2 = v.2 + 1 ∨ v.2 = w.2 + 1) →
        Disjoint (K.image fun x => x + v) (K.image fun x => x + w) := by
      intro v w hvw hv1 hv2
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, hbw⟩ := Finset.mem_image.mp hy
      have hab : a ≠ b := by
        rintro rfl
        apply hvw
        have e1 : a.1 + w.1 = a.1 + v.1 := congrArg Prod.fst hbw
        have e2 : a.2 + w.2 = a.2 + v.2 := congrArg Prod.snd hbw
        exact Prod.ext (by linear_combination -e1) (by linear_combination -e2)
      have e1 : b.1 + w.1 = a.1 + v.1 := congrArg Prod.fst hbw
      have e2 : b.2 + w.2 = a.2 + v.2 := congrArg Prod.snd hbw
      exact hK a ha b hb hab ⟨hcoord a.1 v.1 b.1 w.1 e1 hv1,
        hcoord a.2 v.2 b.2 w.2 e2 hv2⟩
    have himg : ∀ v : ZMod 7 × ZMod 7, (K.image fun x => x + v).card = K.card :=
      fun v => Finset.card_image_of_injective K (fun x y h => by linear_combination h)
    have hpair : ∀ v ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} :
        Finset (ZMod 7 × ZMod 7)), ∀ w ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} :
        Finset (ZMod 7 × ZMod 7)), v ≠ w →
        Disjoint (K.image fun x => x + v) (K.image fun x => x + w) := by
      intro v hv w hw hvw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hvw |
          exact hdisj _ _ (by decide) (by decide) (by decide)
    have hunion : (({(0, 0), (1, 0), (0, 1), (1, 1)} :
        Finset (ZMod 7 × ZMod 7)).biUnion fun v => K.image fun x => x + v).card =
        4 * K.card := by
      rw [Finset.card_biUnion hpair]
      calc (∑ v ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)),
            (K.image fun x => x + v).card)
          = ∑ _v ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ZMod 7 × ZMod 7)),
            K.card :=
            Finset.sum_congr rfl fun v _ => himg v
        _ = 4 * K.card := by
            rw [Finset.sum_const, smul_eq_mul,
              show ({(0, 0), (1, 0), (0, 1), (1, 1)} :
                Finset (ZMod 7 × ZMod 7)).card = 4 from by decide]
    have hle : (({(0, 0), (1, 0), (0, 1), (1, 1)} :
        Finset (ZMod 7 × ZMod 7)).biUnion fun v => K.image fun x => x + v).card ≤ 49 := by
      have h := Finset.card_le_card (Finset.subset_univ
        (({(0, 0), (1, 0), (0, 1), (1, 1)} :
          Finset (ZMod 7 × ZMod 7)).biUnion fun v => K.image fun x => x + v))
      rwa [huniv49] at h
    omega
  have hcube : ∀ K : Finset (ZMod 7 × ZMod 7 × ZMod 7),
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((b.1 = a.1 ∨ b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) ∧
        (b.2.1 = a.2.1 ∨ b.2.1 = a.2.1 + 1 ∨ a.2.1 = b.2.1 + 1) ∧
        (b.2.2 = a.2.2 ∨ b.2.2 = a.2.2 + 1 ∨ a.2.2 = b.2.2 + 1))) → K.card ≤ 42 := by
    intro K hK
    have hdisj : ∀ v w : ZMod 7 × ZMod 7 × ZMod 7, v ≠ w →
        (w.1 = v.1 ∨ w.1 = v.1 + 1 ∨ v.1 = w.1 + 1) →
        (w.2.1 = v.2.1 ∨ w.2.1 = v.2.1 + 1 ∨ v.2.1 = w.2.1 + 1) →
        (w.2.2 = v.2.2 ∨ w.2.2 = v.2.2 + 1 ∨ v.2.2 = w.2.2 + 1) →
        Disjoint (K.image fun x => x + v) (K.image fun x => x + w) := by
      intro v w hvw hv1 hv2 hv3
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, hbw⟩ := Finset.mem_image.mp hy
      have hab : a ≠ b := by
        rintro rfl
        apply hvw
        have e1 : a.1 + w.1 = a.1 + v.1 := congrArg Prod.fst hbw
        have e2 : a.2.1 + w.2.1 = a.2.1 + v.2.1 := congrArg (fun x => x.2.1) hbw
        have e3 : a.2.2 + w.2.2 = a.2.2 + v.2.2 := congrArg (fun x => x.2.2) hbw
        exact Prod.ext (by linear_combination -e1)
          (Prod.ext (by linear_combination -e2) (by linear_combination -e3))
      have e1 : b.1 + w.1 = a.1 + v.1 := congrArg Prod.fst hbw
      have e2 : b.2.1 + w.2.1 = a.2.1 + v.2.1 := congrArg (fun x => x.2.1) hbw
      have e3 : b.2.2 + w.2.2 = a.2.2 + v.2.2 := congrArg (fun x => x.2.2) hbw
      exact hK a ha b hb hab ⟨hcoord a.1 v.1 b.1 w.1 e1 hv1,
        hcoord a.2.1 v.2.1 b.2.1 w.2.1 e2 hv2,
        hcoord a.2.2 v.2.2 b.2.2 w.2.2 e3 hv3⟩
    have himg : ∀ v : ZMod 7 × ZMod 7 × ZMod 7,
        (K.image fun x => x + v).card = K.card :=
      fun v => Finset.card_image_of_injective K (fun x y h => by linear_combination h)
    have hpair : ∀ v ∈ ({(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0),
        (1, 0, 1), (0, 1, 1), (1, 1, 1)} : Finset (ZMod 7 × ZMod 7 × ZMod 7)),
        ∀ w ∈ ({(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0),
        (1, 0, 1), (0, 1, 1), (1, 1, 1)} : Finset (ZMod 7 × ZMod 7 × ZMod 7)),
        v ≠ w → Disjoint (K.image fun x => x + v) (K.image fun x => x + w) := by
      intro v hv w hw hvw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hvw |
          exact hdisj _ _ (by decide) (by decide) (by decide) (by decide)
    have hunion : (({(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0),
        (1, 0, 1), (0, 1, 1), (1, 1, 1)} :
        Finset (ZMod 7 × ZMod 7 × ZMod 7)).biUnion
        fun v => K.image fun x => x + v).card = 8 * K.card := by
      rw [Finset.card_biUnion hpair]
      calc (∑ v ∈ ({(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0),
              (1, 0, 1), (0, 1, 1), (1, 1, 1)} :
              Finset (ZMod 7 × ZMod 7 × ZMod 7)), (K.image fun x => x + v).card)
          = ∑ _v ∈ ({(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0),
              (1, 0, 1), (0, 1, 1), (1, 1, 1)} :
              Finset (ZMod 7 × ZMod 7 × ZMod 7)), K.card :=
            Finset.sum_congr rfl fun v _ => himg v
        _ = 8 * K.card := by
            rw [Finset.sum_const, smul_eq_mul,
              show ({(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0),
                (1, 0, 1), (0, 1, 1), (1, 1, 1)} :
                Finset (ZMod 7 × ZMod 7 × ZMod 7)).card = 8 from by decide]
    have hle : (({(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0),
        (1, 0, 1), (0, 1, 1), (1, 1, 1)} :
        Finset (ZMod 7 × ZMod 7 × ZMod 7)).biUnion
        fun v => K.image fun x => x + v).card ≤ 343 := by
      have h := Finset.card_le_card (Finset.subset_univ
        (({(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0),
          (1, 0, 1), (0, 1, 1), (1, 1, 1)} :
          Finset (ZMod 7 × ZMod 7 × ZMod 7)).biUnion fun v => K.image fun x => x + v))
      rwa [huniv343] at h
    omega
  refine ⟨hsingle, ⟨{0, 2, 4}, by decide, ?_⟩,
    ⟨{(0, 4), (0, 6), (1, 2), (2, 4), (3, 1), (3, 6), (4, 3), (5, 0), (5, 5), (6, 2)},
      by decide, hK10⟩, hsquare, ?_, hcube,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | decide
  · refine ⟨(({(0, 4), (0, 6), (1, 2), (2, 4), (3, 1), (3, 6), (4, 3), (5, 0), (5, 5),
        (6, 2)} : Finset (ZMod 7 × ZMod 7)) ×ˢ ({0, 2, 4} : Finset (ZMod 7))).image
        (fun p => (p.1.1, p.1.2, p.2)), ?_, ?_⟩
    · rw [Finset.card_image_of_injective, Finset.card_product]
      · decide
      · intro p q h
        have h1 : p.1.1 = q.1.1 := congrArg (fun x : ZMod 7 × ZMod 7 × ZMod 7 => x.1) h
        have h2 : p.1.2 = q.1.2 := congrArg (fun x => x.2.1) h
        have h3 : p.2 = q.2 := congrArg (fun x => x.2.2) h
        exact Prod.ext (Prod.ext h1 h2) h3
    · intro a ha b hb hab hadj
      obtain ⟨⟨⟨a1, a2⟩, a3⟩, ha_mem, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨⟨⟨b1, b2⟩, b3⟩, hb_mem, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨ha12, ha3⟩ := Finset.mem_product.mp ha_mem
      obtain ⟨hb12, hb3⟩ := Finset.mem_product.mp hb_mem
      by_cases h12 : (a1, a2) = (b1, b2)
      · have h1 : a1 = b1 := congrArg Prod.fst h12
        have h2 : a2 = b2 := congrArg Prod.snd h12
        subst h1
        subst h2
        have h3 : a3 ≠ b3 := fun h => hab (by rw [h])
        have hadj3 : b3 = a3 ∨ b3 = a3 + 1 ∨ a3 = b3 + 1 := hadj.2.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha3 hb3
        rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl <;>
          first | exact absurd rfl h3 | exact absurd hadj3 (by decide)
      · exact hK10 (a1, a2) ha12 (b1, b2) hb12 h12 ⟨hadj.1, hadj.2.1⟩
