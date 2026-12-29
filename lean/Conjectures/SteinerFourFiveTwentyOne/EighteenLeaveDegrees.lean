import Mathlib



theorem Conjectures.SteinerFourFiveTwentyOne.EighteenLeaveDegrees : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), Y.card = 18 → ∀ P : Finset (Finset (Fin 21)), P.card = 504 →
      (∀ B ∈ P, B ⊆ Y ∧ B.card = 5) →
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) →
      (∀ e ∈ Y.powersetCard 2, (P.filter (fun B => e ⊆ B)).card ≤ 33) →
      let L := (Y.powersetCard 4).filter (fun Q => ∀ B ∈ P, ¬ Q ⊆ B)
      ∀ c : Finset (Fin 21) → Fin 3, (∀ Q ∈ L, ∀ W ∈ L, (Q ∩ W).card = 3 → c Q ≠ c W) →
      L.card = 540 ∧ (∀ T ∈ Y.powersetCard 3, (L.filter (fun Q => T ⊆ Q)).card ∈ ({1, 3} : Finset ℕ)) ∧
      (∀ e ∈ Y.powersetCard 2, (L.filter (fun Q => e ⊆ Q)).card ∈ ({21, 24} : Finset ℕ))) := by
  classical
  intro Y hY P hP hB hInt hPair L c hc
  have hL (Q) (hQ : Q ∈ L) : Q ⊆ Y ∧ Q.card = 4 :=
    Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1
  have count (e : Finset (Fin 21)) (he : e ⊆ Y) (he4 : e.card ≤ 4) :
      (P.filter fun B => e ⊆ B).card * Nat.choose (5 - e.card) (4 - e.card) +
       (L.filter fun Q => e ⊆ Q).card = Nat.choose (18 - e.card) (4 - e.card) := by
    let U := (Y.powersetCard 4).filter (fun Q => e ⊆ Q)
    let V := L.filter (fun Q => e ⊆ Q)
    let D := P.filter (fun B => e ⊆ B)
    let f := fun B : Finset (Fin 21) => (B.powersetCard 4).filter (fun Q => e ⊆ Q)
    have hv : V ⊆ U := by
      intro Q hQ
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hQ
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
    have hdiff : U \ V = D.biUnion f := by
      ext Q
      constructor
      · intro hQ
        obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hQ
        obtain ⟨hy,heq⟩ := Finset.mem_filter.mp hu
        have hnot : ¬ ∀ B ∈ P, ¬ Q ⊆ B :=
          fun ha => hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy,ha⟩,heq⟩)
        push Not at hnot
        obtain ⟨B,hbp,hqb⟩ := hnot
        exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hbp,heq.trans hqb⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨hqb,(Finset.mem_powersetCard.mp hy).2⟩,heq⟩⟩
      · intro hQ
        obtain ⟨B,hbd,hqf⟩ := Finset.mem_biUnion.mp hQ
        have hbp := (Finset.mem_filter.mp hbd).1
        obtain ⟨hbq,heq⟩ := Finset.mem_filter.mp hqf
        obtain ⟨hqb,hq4⟩ := Finset.mem_powersetCard.mp hbq
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨hqb.trans (hB B hbp).1,hq4⟩,heq⟩,?_⟩
        intro hqv
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hqv).1).2 B hbp hqb
    have hd : (D : Set (Finset (Fin 21))).PairwiseDisjoint f := by
      intro B hb C hc' hne
      have hi := hInt B (Finset.mem_filter.mp hb).1 C (Finset.mem_filter.mp hc').1 hne
      exact ((Finset.disjoint_powersetCard_powersetCard B C 4).mpr (by omega)).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsize : (D.biUnion f).card = D.card * Nat.choose (5 - e.card) (4 - e.card) := by
      rw [Finset.card_biUnion hd]
      calc
        _ = ∑ _B ∈ D, Nat.choose (5 - e.card) (4 - e.card) := by
          refine Finset.sum_congr rfl ?_
          intro B hb
          obtain ⟨hbp,heb⟩ := Finset.mem_filter.mp hb
          dsimp [f]
          rw [Finset.card_filter_powersetCard_subset e B 4 heb he4, (hB B hbp).2]
        _ = _ := by simp
    have hu : U.card = Nat.choose (18 - e.card) (4 - e.card) := by
      dsimp [U]
      rw [Finset.card_filter_powersetCard_subset e Y 4 he he4, hY]
    have hs := Finset.card_sdiff_add_card_eq_card hv
    rw [hdiff,hsize,hu] at hs
    exact hs
  have bound (T) (hT : T ∈ Y.powersetCard 3) :
      (L.filter fun Q => T ⊆ Q).card ≤ 3 := by
    have ht := (Finset.mem_powersetCard.mp hT).2
    let S := L.filter fun Q => T ⊆ Q
    have hinj : Set.InjOn c (S : Set (Finset (Fin 21))) := by
      intro Q hq W hw heq
      obtain ⟨hql,htq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hwl,htw⟩ := Finset.mem_filter.mp hw
      have hlow := Finset.card_le_card (Finset.subset_inter htq htw)
      have hne := mt (hc Q hql W hwl) (not_not.mpr heq)
      have hq4 := (hL Q hql).2
      have hw4 := (hL W hwl).2
      exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega :
        Q.card ≤ (Q ∩ W).card)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
    change S.card ≤ 3
    rw [← Finset.card_image_of_injOn hinj]
    simpa using Finset.card_le_univ (S.image c)
  refine ⟨?_,?_,?_⟩
  · have h := count ∅ (Finset.empty_subset _) (by simp)
    simp [hP, show Nat.choose 18 4 = 3060 by decide] at h
    omega
  · intro T hT
    obtain ⟨hty, ht3⟩ := Finset.mem_powersetCard.mp hT
    have h := count T hty (by omega)
    rw [ht3] at h
    change (P.filter fun B => T ⊆ B).card * 2 +
      (L.filter fun Q => T ⊆ Q).card = 15 at h
    have hle := bound T hT
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro e he
    obtain ⟨hey,he2⟩ := Finset.mem_powersetCard.mp he
    have h := count e hey (by omega)
    rw [he2] at h
    change (P.filter fun B => e ⊆ B).card * 3 +
      (L.filter fun Q => e ⊆ Q).card = 120 at h
    have hp := hPair e he
    let S := L.filter (fun Q => e ⊆ Q)
    let U := (Y.powersetCard 3).filter (fun T => e ⊆ T)
    have hu : U.card = 16 := by
      dsimp [U]
      rw [Finset.card_filter_powersetCard_subset e Y 3 hey (by omega), hY,he2]
      decide
    have hm : S.card * 2 ≤ U.card * 3 := by
      refine Finset.card_mul_le_card_mul (fun Q T => T ⊆ Q) ?_ ?_
      · intro Q hQ
        obtain ⟨hql,heq⟩ := Finset.mem_filter.mp hQ
        obtain ⟨hqy,hq4⟩ := hL Q hql
        have hs : ((Q.powersetCard 3).filter fun T => e ⊆ T) ⊆
            U.bipartiteAbove (fun Q T => T ⊆ Q) Q := by
          intro T hT
          obtain ⟨htq,het⟩ := Finset.mem_filter.mp hT
          obtain ⟨htq',ht3⟩ := Finset.mem_powersetCard.mp htq
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨htq'.trans hqy,ht3⟩, het⟩,htq'⟩
        have hx := Finset.card_le_card hs
        rw [Finset.card_filter_powersetCard_subset e Q 3 heq (by omega),hq4,he2] at hx
        exact hx
      · intro T hT
        refine le_trans (Finset.card_le_card ?_) (bound T (Finset.mem_filter.mp hT).1)
        intro Q hQ
        obtain ⟨hqs,htq⟩ := Finset.mem_filter.mp hQ
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqs).1,htq⟩
    rw [hu] at hm
    dsimp [S] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
