import Mathlib
open Finset

set_option maxHeartbeats 400000 in
theorem Conjectures.SteinerFourFiveTwentyOne.ArbitraryUniverseDegreeMomentCertificate : (∀ (t : ℕ) (P : Finset (Finset (Fin t))),
  (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) →
  (∑ x, (P.filter fun B => x ∈ B).card) = 5 * P.card ∧
  (∀ x, 4 * (P.filter fun B => x ∈ B).card ≤ Nat.choose (t - 1) 3) ∧
  (∀ x y, x ≠ y → 3 * (P.filter fun B => x ∈ B ∧ y ∈ B).card ≤ Nat.choose (t - 2) 2) ∧
  (∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    2 * (P.filter fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B).card ≤ t - 3) ∧
  (∑ x, (P.filter fun B => x ∈ B).card ^ 2)
    = ∑ B ∈ P, ∑ C ∈ P, (B ∩ C).card ∧
  (∑ x, (P.filter fun B => x ∈ B).card ^ 2) ≤ 5 * P.card + 3 * P.card * (P.card - 1)) := by
  intro t P five pair
  have deg (x : Fin t) : (P.filter fun B => x ∈ B).card = ∑ B ∈ P, if x ∈ B then 1 else 0 := by
    simp
  have atB (B : Finset (Fin t)) : (∑ x : Fin t, if x ∈ B then 1 else 0 : ℕ) = B.card := by
    simp
  have count (S : Finset (Fin t)) (k : ℕ) (hk : S.card + k = 4)
      (T : Finset (Finset (Fin t))) (ht : T ⊆ P) (hs : ∀ B ∈ T, S ⊆ B) :
      (5-S.card).choose k * T.card ≤ (t-S.card).choose k := by
    let F := fun B : Finset (Fin t) => (B \ S).powersetCard k
    have sep : (T : Set (Finset (Fin t))).PairwiseDisjoint F := by
      intro B hb C hc ne
      apply Finset.disjoint_left.mpr
      intro X xb xc
      obtain ⟨ub,hx⟩ := mem_powersetCard.mp xb
      obtain ⟨uc,_⟩ := mem_powersetCard.mp xc
      have sub : X ∪ S ⊆ B ∩ C := by
        intro x h
        rcases mem_union.mp h with h | h
        · exact mem_inter.mpr ⟨(mem_sdiff.mp (ub h)).1,(mem_sdiff.mp (uc h)).1⟩
        · exact mem_inter.mpr ⟨hs B hb h,hs C hc h⟩
      have dis : Disjoint X S :=
        Finset.disjoint_left.mpr (fun _ hx' => (mem_sdiff.mp (ub hx')).2)
      have h := (card_le_card sub).trans (pair B (ht hb) C (ht hc) ne)
      rw [card_union_of_disjoint dis,hx] at h
      omega
    have sub : T.biUnion F ⊆ ((univ : Finset (Fin t)) \ S).powersetCard k := by
      intro X h
      obtain ⟨B,_,hx⟩ := mem_biUnion.mp h
      obtain ⟨u,v⟩ := mem_powersetCard.mp hx
      exact mem_powersetCard.mpr ⟨fun x h => mem_sdiff.mpr
        ⟨mem_univ x,(mem_sdiff.mp (u h)).2⟩,v⟩
    have h := card_le_card sub
    rw [card_biUnion sep,card_powersetCard,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin] at h
    have he : (∑ B ∈ T, (F B).card) = ∑ _B ∈ T, (5-S.card).choose k := by
      apply sum_congr rfl
      intro B hb
      unfold F
      rw [card_powersetCard,card_sdiff_of_subset (hs B hb),five B (ht hb)]
    rw [he,sum_const,smul_eq_mul,mul_comm] at h
    exact h
  have moment : (∑ x, (P.filter fun B => x ∈ B).card ^ 2) =
      ∑ B ∈ P, ∑ C ∈ P, (B ∩ C).card := by
    simp only [deg,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro B _
    rw [sum_comm]
    apply sum_congr rfl
    intro C _
    rw [← atB (B ∩ C)]
    apply sum_congr rfl
    intro x _
    by_cases h : x ∈ B <;> simp [h]
  refine ⟨?_,?_,?_,?_,moment,?_⟩
  · simp only [deg]
    rw [sum_comm]
    simp only [atB]
    calc
      _ = ∑ _B ∈ P, 5 := sum_congr rfl five
      _ = _ := by simp [mul_comm]
  · intro x
    have h := count {x} 3 (by simp) (P.filter fun B => x ∈ B) (filter_subset _ _)
      (by intro B hb; exact singleton_subset_iff.mpr (mem_filter.mp hb).2)
    rw [card_singleton] at h
    exact h
  · intro x y hxy
    have hs : ({x,y} : Finset (Fin t)).card = 2 := by simp [hxy]
    have h := count {x,y} 2 (by omega) (P.filter fun B => x ∈ B ∧ y ∈ B) (filter_subset _ _)
      (by intro B hb; simpa only [insert_subset_iff, singleton_subset_iff] using (mem_filter.mp hb).2)
    rw [hs] at h
    exact h
  · intro x y z hxy hxz hyz
    have hs : ({x,y,z} : Finset (Fin t)).card = 3 := by simp [hxy,hxz,hyz]
    have h := count {x,y,z} 1 (by omega) (P.filter fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B)
      (filter_subset _ _) (by intro B hb; simpa only [insert_subset_iff, singleton_subset_iff] using (mem_filter.mp hb).2)
    rw [hs,Nat.choose_one_right,Nat.choose_one_right] at h
    exact h
  · rw [moment]
    calc
      _ ≤ ∑ _B ∈ P, (5 + 3 * (P.card - 1)) := by
        apply sum_le_sum
        intro B hb
        rw [← add_sum_erase _ _ hb, inter_self, five B hb]
        apply Nat.add_le_add_left
        calc
          _ ≤ ∑ _C ∈ P.erase B, 3 := by
            apply sum_le_sum
            intro C hc
            exact pair B hb C (mem_erase.mp hc).2 (mem_erase.mp hc).1.symm
          _ = _ := by rw [sum_const, smul_eq_mul, card_erase_of_mem hb, mul_comm]
      _ = _ := by rw [sum_const, smul_eq_mul]; ring
