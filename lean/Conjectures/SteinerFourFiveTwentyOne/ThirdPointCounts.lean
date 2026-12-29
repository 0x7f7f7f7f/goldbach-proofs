import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.ThirdPointCounts : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), ∀ x : Fin 21, x ∉ Y →
      let X := insert x Y
      ∀ P : Finset (Finset (Fin 21)),
      (∀ B ∈ P, B ⊆ X ∧ B.card = 5) →
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) →
      Y.card = 18 → P.card = 684 →
      (∀ e ∈ X.powersetCard 2, (P.filter (fun B => e ⊆ B)).card = 40) →
      (∀ T ∈ X.powersetCard 3, 7 ≤ (P.filter (fun B => T ⊆ B)).card) →
      let D := P.filter (fun B => x ∉ B)
      D.card = 504 ∧ (∀ e ∈ Y.powersetCard 2, (D.filter (fun B => e ⊆ B)).card ≤ 33)) := by
  classical
  intro Y x hx X P hB _ hY hP h2 h3 D
  have hs : (∑ y ∈ Y, ∑ B ∈ P, if x ∈ B ∧ y ∈ B then 1 else 0) = (720 : ℕ) := by
    calc
      _ = ∑ _y ∈ Y, 40 := by
        apply Finset.sum_congr rfl
        intro y hy
        have hxy : x ≠ y := by intro he; exact hx (he.symm ▸ hy)
        have he : ({x, y} : Finset (Fin 21)) ∈ X.powersetCard 2 := by
          rw [Finset.mem_powersetCard]
          simp [X, hxy, hy]
        rw [Finset.sum_boole]
        simpa only [Nat.cast_id, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          using h2 _ he
      _ = _ := by simp [hY]
  rw [Finset.sum_comm] at hs
  have loads (B : Finset (Fin 21)) (hb : B ∈ P) :
      (∑ y ∈ Y, if x ∈ B ∧ y ∈ B then 1 else 0) = if x ∈ B then (4 : ℕ) else 0 := by
    by_cases h : x ∈ B
    · have he : Y.filter (fun y => y ∈ B) = B.erase x := by
        ext y
        rw [Finset.mem_filter, Finset.mem_erase]
        constructor
        · exact fun ⟨hy,hb'⟩ => ⟨fun e => hx (e ▸ hy), hb'⟩
        · rintro ⟨hne,hb'⟩
          exact ⟨(Finset.mem_insert.mp ((hB B hb).1 hb')).resolve_left hne, hb'⟩
      simp only [h, true_and, ite_true, Finset.sum_boole, he, Finset.card_erase_of_mem h,
        (hB B hb).2, Nat.cast_id]
    · simp [h]
  rw [Finset.sum_congr rfl loads, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, Nat.cast_id] at hs
  constructor
  · have hc := Finset.card_filter_add_card_filter_not (s := P) (fun B => x ∈ B)
    unfold D
    omega
  · intro e he
    obtain ⟨heY,he2⟩ := Finset.mem_powersetCard.mp he
    have hxe : x ∉ e := fun h => hx (heY h)
    have heX : e ⊆ X := heY.trans (Finset.subset_insert _ _)
    have h40 := h2 e (Finset.mem_powersetCard.mpr ⟨heX,he2⟩)
    have h7 := h3 (insert x e) (Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset (Finset.mem_insert_self _ _) heX,
        by rw [Finset.card_insert_of_notMem hxe, he2]⟩)
    have hc := Finset.card_filter_add_card_filter_not
      (s := P.filter (fun B => e ⊆ B)) (fun B => x ∈ B)
    unfold D
    simp only [Finset.filter_filter, Finset.insert_subset_iff, and_comm] at hc h7 ⊢
    omega

