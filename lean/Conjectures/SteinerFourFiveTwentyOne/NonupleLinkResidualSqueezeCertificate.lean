import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.NonupleLinkResidualSqueezeCertificate : ∀ (P : Finset (Finset _)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → (∀ Q0 (k : ℕ), Q0.card ≤ 3 → Q0.card ≤ k → k ≤ 4 → (∑ Q ∈ (Finset.univ.powersetCard k).filter (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) = Nat.choose (5 - Q0.card) (k - Q0.card) * (P.filter fun B => Q0 ⊆ B).card ∧ ((Finset.univ.powersetCard k).filter (fun Q => Q0 ⊆ Q)).card = Nat.choose (21 - Q0.card) (k - Q0.card)) ∧ P.card ≤ 1197 ∧ (∀ Q : Finset _, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ (∀ x : Fin 21, (∑ Q ∈ (Finset.univ.powersetCard 2).filter (fun Q => {x} ⊆ Q), (P.filter fun B => Q ⊆ B).card) = 4 * (P.filter fun B => {x} ⊆ B).card ∧ (∑ Q ∈ (Finset.univ.powersetCard 3).filter (fun Q => {x} ⊆ Q), (P.filter fun B => Q ⊆ B).card) = 6 * (P.filter fun B => {x} ⊆ B).card ∧ (∑ Q ∈ (Finset.univ.powersetCard 4).filter (fun Q => {x} ⊆ Q), (P.filter fun B => Q ⊆ B).card) = 4 * (P.filter fun B => {x} ⊆ B).card ∧ (P.filter fun B => {x} ⊆ B).card ≤ 285 ∧ ((P.filter fun B => {x} ⊆ B).card = 285 → (∀ Q : Finset _, Q.card = 2 → {x} ⊆ Q → (P.filter fun B => Q ⊆ B).card = 57) ∧ (∀ Q : Finset _, Q.card = 3 → {x} ⊆ Q → (P.filter fun B => Q ⊆ B).card = 9) ∧ (∀ Q : Finset _, Q.card = 4 → {x} ⊆ Q → (P.filter fun B => Q ⊆ B).card = 1))) ∧ (∀ Q0 : Finset _, Q0.card = 2 → (∑ Q ∈ (Finset.univ.powersetCard 3).filter (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) = 3 * (P.filter fun B => Q0 ⊆ B).card ∧ (∑ Q ∈ (Finset.univ.powersetCard 4).filter (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) = 3 * (P.filter fun B => Q0 ⊆ B).card ∧ (P.filter fun B => Q0 ⊆ B).card ≤ 57 ∧ ((P.filter fun B => Q0 ⊆ B).card = 57 → (∀ Q : Finset _, Q.card = 3 → Q0 ⊆ Q → (P.filter fun B => Q ⊆ B).card = 9) ∧ (∀ Q : Finset _, Q.card = 4 → Q0 ⊆ Q → (P.filter fun B => Q ⊆ B).card = 1))) ∧ (∀ x y z w v u t s r : Fin 21, x ≠ y → x ≠ z → x ≠ w → x ≠ v → x ≠ u → x ≠ t → x ≠ s → x ≠ r → y ≠ z → y ≠ w → y ≠ v → y ≠ u → y ≠ t → y ≠ s → y ≠ r → z ≠ w → z ≠ v → z ≠ u → z ≠ t → z ≠ s → z ≠ r → w ≠ v → w ≠ u → w ≠ t → w ≠ s → w ≠ r → v ≠ u → v ≠ t → v ≠ s → v ≠ r → u ≠ t → u ≠ s → u ≠ r → t ≠ s → t ≠ r → s ≠ r → ((P.filter fun B => {x, y, z, w, v, u} ⊆ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z, w, v, u}).card = (P.filter fun B => {x, y, z, w, v, u} ⊆ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {x, y, z, w, v, u} ⊆ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z, w, v, u}), B.card = 0) ∧ (∀ B ∈ ((P.filter fun B => {x, y, z, w, v, u} ⊆ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z, w, v, u}), ∀ C ∈ ((P.filter fun B => {x, y, z, w, v, u} ⊆ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z, w, v, u}), B ≠ C → (B ∩ C).card ≤ 0) ∧ ((P.filter fun B => {x, y, z, w, v} ⊆ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z, w, v}).card = (P.filter fun B => {x, y, z, w, v} ⊆ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {x, y, z, w, v} ⊆ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z, w, v}), B.card = 0) ∧ (∀ B ∈ ((P.filter fun B => {x, y, z, w, v} ⊆ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z, w, v}), ∀ C ∈ ((P.filter fun B => {x, y, z, w, v} ⊆ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z, w, v}), B ≠ C → (B ∩ C).card ≤ 0) ∧ ((P.filter fun B => {x, y, z, w} ⊆ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z, w}).card = (P.filter fun B => {x, y, z, w} ⊆ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {x, y, z, w} ⊆ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z, w}), B.card = 1 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {x, y, z, w} ⊆ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z, w}), ∀ C ∈ ((P.filter fun B => {x, y, z, w} ⊆ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z, w}), B ≠ C → (B ∩ C).card ≤ 0) ∧ ((P.filter fun B => {x, y, z} ⊆ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z}).card = (P.filter fun B => {x, y, z} ⊆ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {x, y, z} ⊆ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z}), B.card = 2 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {x, y, z} ⊆ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z}), ∀ C ∈ ((P.filter fun B => {x, y, z} ⊆ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y, z}), B ≠ C → (B ∩ C).card ≤ 0) ∧ ((P.filter fun B => {x, y} ⊆ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y}).card = (P.filter fun B => {x, y} ⊆ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {x, y} ⊆ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y}), B.card = 3 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {x, y} ⊆ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y}), ∀ C ∈ ((P.filter fun B => {x, y} ⊆ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x, y}), B ≠ C → (B ∩ C).card ≤ 1) ∧ ((P.filter fun B => {x} ⊆ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x}).card = (P.filter fun B => {x} ⊆ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {x} ⊆ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x}), B.card = 4 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {x} ⊆ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x}), ∀ C ∈ ((P.filter fun B => {x} ⊆ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image fun B => B \ {x}), B ≠ C → (B ∩ C).card ≤ 2) ∧ (∀ B ∈ (P.filter fun B => x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B), B.card = 5) ∧ (∀ B ∈ (P.filter fun B => x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B), ∀ C ∈ (P.filter fun B => x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B), B ≠ C → (B ∩ C).card ≤ 3)) := by
  intro P hcard hinter
  have hquad : ∀ Q : Finset (Fin 21), Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1 := by
    intro Q hQ
    rw [Finset.card_le_one]
    intro B hB C hC
    obtain ⟨hBP, hQB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hCP, hQC⟩ := Finset.mem_filter.mp hC
    by_contra hBC
    have hsub : Q ⊆ B ∩ C := fun w hw => Finset.mem_inter.mpr ⟨hQB hw, hQC hw⟩
    have hle1 : Q.card ≤ (B ∩ C).card := Finset.card_le_card hsub
    rw [hQ] at hle1
    have hle2 := hinter B hBP C hCP hBC
    omega
  have hcount : ∀ (k : ℕ) (Q0 T : Finset (Fin 21)), Q0.card ≤ k → Q0 ⊆ T →
      ((Finset.powersetCard k (Finset.univ : Finset (Fin 21))).filter
        (fun Q => Q0 ⊆ Q ∧ Q ⊆ T)).card =
        Nat.choose (T.card - Q0.card) (k - Q0.card) := by
    intro k Q0 T hm hQ0T
    have hbij : ((Finset.powersetCard k (Finset.univ : Finset (Fin 21))).filter
          (fun Q => Q0 ⊆ Q ∧ Q ⊆ T)).card =
        (Finset.powersetCard (k - Q0.card) (T \ Q0)).card := by
      apply Finset.card_bij (fun Q _ => Q \ Q0)
      · intro Q hQ
        obtain ⟨hQmem, hQ0Q, hQT⟩ := Finset.mem_filter.mp hQ
        obtain ⟨-, hQcard⟩ := Finset.mem_powersetCard.mp hQmem
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff hQT (le_refl Q0),
            by rw [Finset.card_sdiff_of_subset hQ0Q, hQcard]⟩
      · intro Q hQ R hR hQR
        obtain ⟨-, hQ0Q, -⟩ := Finset.mem_filter.mp hQ
        obtain ⟨-, hQ0R, -⟩ := Finset.mem_filter.mp hR
        have hQeq : Q = Q0 ∪ (Q \ Q0) := by
          ext w
          by_cases hw : w ∈ Q0
          · simp [hw, hQ0Q hw]
          · simp [hw]
        have hReq : R = Q0 ∪ (R \ Q0) := by
          ext w
          by_cases hw : w ∈ Q0
          · simp [hw, hQ0R hw]
          · simp [hw]
        rw [hQeq, hReq, hQR]
      · intro R hR
        obtain ⟨hRsub, hRcard⟩ := Finset.mem_powersetCard.mp hR
        have hdisj : Disjoint Q0 R := by
          rw [Finset.disjoint_left]
          intro w hwQ hwR
          exact (Finset.mem_sdiff.mp (hRsub hwR)).2 hwQ
        refine ⟨Q0 ∪ R, Finset.mem_filter.mpr ⟨?_, Finset.subset_union_left, ?_⟩, ?_⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            by rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega⟩
        · exact Finset.union_subset hQ0T
            (fun w hw => (Finset.mem_sdiff.mp (hRsub hw)).1)
        · ext w
          by_cases hw : w ∈ Q0
          · have hwR : w ∉ R := fun h => (Finset.mem_sdiff.mp (hRsub h)).2 hw
            simp [hw, hwR]
          · simp [hw]
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hQ0T]
  have hgen : ∀ (Q0 : Finset (Fin 21)) (k : ℕ), Q0.card ≤ 3 → Q0.card ≤ k → k ≤ 4 →
      (∑ Q ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin 21))).filter
          (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) =
        Nat.choose (5 - Q0.card) (k - Q0.card) * (P.filter fun B => Q0 ⊆ B).card ∧
      ((Finset.powersetCard k (Finset.univ : Finset (Fin 21))).filter
          (fun Q => Q0 ⊆ Q)).card =
        Nat.choose (21 - Q0.card) (k - Q0.card) := by
    intro Q0 k _ hm _
    constructor
    · calc (∑ Q ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin 21))).filter
              (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card)
          = ∑ Q ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin 21))).filter
              (fun Q => Q0 ⊆ Q), ∑ B ∈ P, (if Q ⊆ B then 1 else 0) :=
            Finset.sum_congr rfl fun Q _ => Finset.card_filter _ _
        _ = ∑ B ∈ P, ∑ Q ∈ (Finset.powersetCard k
              (Finset.univ : Finset (Fin 21))).filter (fun Q => Q0 ⊆ Q),
              (if Q ⊆ B then 1 else 0) := Finset.sum_comm
        _ = ∑ B ∈ P, (if Q0 ⊆ B then
              Nat.choose (5 - Q0.card) (k - Q0.card) else 0) := by
            apply Finset.sum_congr rfl
            intro B hB
            by_cases hQ0B : Q0 ⊆ B
            · rw [if_pos hQ0B, ← Finset.card_filter]
              have hset : ((Finset.powersetCard k
                    (Finset.univ : Finset (Fin 21))).filter
                    (fun Q => Q0 ⊆ Q)).filter (fun Q => Q ⊆ B) =
                  (Finset.powersetCard k (Finset.univ : Finset (Fin 21))).filter
                    (fun Q => Q0 ⊆ Q ∧ Q ⊆ B) := by
                ext Q
                simp [and_assoc]
              rw [hset, hcount k Q0 B hm hQ0B, hcard B hB]
            · rw [if_neg hQ0B]
              apply Finset.sum_eq_zero
              intro Q hQ
              rw [if_neg]
              intro hQB
              exact hQ0B (Finset.Subset.trans (Finset.mem_filter.mp hQ).2 hQB)
        _ = ∑ _B ∈ P.filter (fun B => Q0 ⊆ B),
              Nat.choose (5 - Q0.card) (k - Q0.card) := by
            rw [Finset.sum_filter]
        _ = Nat.choose (5 - Q0.card) (k - Q0.card) *
              (P.filter fun B => Q0 ⊆ B).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · have hset : (Finset.powersetCard k (Finset.univ : Finset (Fin 21))).filter
            (fun Q => Q0 ⊆ Q) =
          (Finset.powersetCard k (Finset.univ : Finset (Fin 21))).filter
            (fun Q => Q0 ⊆ Q ∧ Q ⊆ Finset.univ) := by
        ext Q
        simp
      rw [hset, hcount k Q0 Finset.univ hm (Finset.subset_univ Q0),
        Finset.card_univ, Fintype.card_fin]
  have hdeg : ∀ Q0 : Finset (Fin 21), Q0.card ≤ 3 →
      Nat.choose (5 - Q0.card) (4 - Q0.card) * (P.filter fun B => Q0 ⊆ B).card ≤
        Nat.choose (21 - Q0.card) (4 - Q0.card) := by
    intro Q0 hm
    obtain ⟨hsumS, hScard⟩ := hgen Q0 4 hm (by omega) (le_refl 4)
    have hle : (∑ Q ∈ (Finset.powersetCard 4 (Finset.univ : Finset (Fin 21))).filter
            (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) ≤
          ((Finset.powersetCard 4 (Finset.univ : Finset (Fin 21))).filter
            (fun Q => Q0 ⊆ Q)).card := by
      calc (∑ Q ∈ (Finset.powersetCard 4 (Finset.univ : Finset (Fin 21))).filter
              (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card)
          ≤ ∑ _Q ∈ (Finset.powersetCard 4 (Finset.univ : Finset (Fin 21))).filter
              (fun Q => Q0 ⊆ Q), 1 :=
            Finset.sum_le_sum fun Q hQ => hquad Q
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2
        _ = ((Finset.powersetCard 4 (Finset.univ : Finset (Fin 21))).filter
              (fun Q => Q0 ⊆ Q)).card := by
            simp
    rw [hsumS, hScard] at hle
    exact hle
  have hbound : P.card ≤ 1197 := by
    have h := hdeg ∅ (by simp)
    have hdeg0 : (P.filter fun B => (∅ : Finset (Fin 21)) ⊆ B).card = P.card := by
      simp
    rw [hdeg0] at h
    simp only [Finset.card_empty] at h
    rw [show Nat.choose (5 - 0) (4 - 0) = 5 from by decide,
      show Nat.choose (21 - 0) (4 - 0) = 5985 from by decide] at h
    omega
  have hpoint : ∀ x : Fin 21,
      (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).card ≤ 285 := by
    intro x
    have h := hdeg {x} (by simp)
    rw [Finset.card_singleton, show Nat.choose (5 - 1) (4 - 1) = 4 from by decide,
      show Nat.choose (21 - 1) (4 - 1) = 1140 from by decide] at h
    omega
  have hpair : ∀ Q : Finset (Fin 21), Q.card = 2 →
      (P.filter fun B => Q ⊆ B).card ≤ 57 := by
    intro Q hQ
    have h := hdeg Q (by omega)
    rw [hQ, show Nat.choose (5 - 2) (4 - 2) = 3 from by decide,
      show Nat.choose (21 - 2) (4 - 2) = 171 from by decide] at h
    omega
  have htriple : ∀ Q : Finset (Fin 21), Q.card = 3 →
      (P.filter fun B => Q ⊆ B).card ≤ 9 := by
    intro Q hQ
    have h := hdeg Q (by omega)
    rw [hQ, show Nat.choose (5 - 3) (4 - 3) = 2 from by decide,
      show Nat.choose (21 - 3) (4 - 3) = 18 from by decide] at h
    omega
  have hrigid : ∀ (S : Finset (Finset (Fin 21))) (b : ℕ),
      (∀ Q ∈ S, (P.filter fun B => Q ⊆ B).card ≤ b) →
      (∑ Q ∈ S, (P.filter fun B => Q ⊆ B).card) = b * S.card →
      ∀ Q ∈ S, (P.filter fun B => Q ⊆ B).card = b := by
    intro S b hle hsum Q hQ
    by_contra hne
    have hlt : (P.filter fun B => Q ⊆ B).card < b := by
      have h1 := hle Q hQ
      omega
    have hsumlt : (∑ R ∈ S, (P.filter fun B => R ⊆ B).card) <
        ∑ _R ∈ S, b :=
      Finset.sum_lt_sum hle ⟨Q, hQ, hlt⟩
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsumlt
    omega
  have hinstance : ∀ (Q0 : Finset (Fin 21)) (k b D : ℕ),
      Q0.card ≤ 3 → Q0.card ≤ k → k ≤ 4 →
      (∀ Q : Finset (Fin 21), Q.card = k → (P.filter fun B => Q ⊆ B).card ≤ b) →
      (P.filter fun B => Q0 ⊆ B).card = D →
      Nat.choose (5 - Q0.card) (k - Q0.card) * D =
        b * Nat.choose (21 - Q0.card) (k - Q0.card) →
      ∀ Q : Finset (Fin 21), Q.card = k → Q0 ⊆ Q →
        (P.filter fun B => Q ⊆ B).card = b := by
    intro Q0 k b D hm3 hm hk hb hD heq Q hQ hsub
    obtain ⟨hsumS, hScard⟩ := hgen Q0 k hm3 hm hk
    apply hrigid _ b _ _ Q
      (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Q, hQ⟩, hsub⟩)
    · intro R hR
      exact hb R (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2
    · rw [hsumS, hD, heq, hScard]
  have hlink : ∀ x : Fin 21,
      ((P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).image fun B => B \ {x}).card =
        (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).card ∧
      (P.filter fun B => x ∉ B).card +
        (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).card = P.card ∧
      (∀ B ∈ (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).image fun B => B \ {x},
        B.card = 4) ∧
      (∀ B ∈ (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).image fun B => B \ {x},
        ∀ C ∈ (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).image fun B => B \ {x},
        B ≠ C → (B ∩ C).card ≤ 2) ∧
      (∀ B ∈ P.filter fun B => x ∉ B, B.card = 5) ∧
      (∀ B ∈ P.filter fun B => x ∉ B, ∀ C ∈ P.filter fun B => x ∉ B,
        B ≠ C → (B ∩ C).card ≤ 3) ∧
      (∀ B ∈ (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).image fun B => B \ {x},
        x ∉ B) := by
    intro x
    have hxmem : ∀ B ∈ P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B, x ∈ B :=
      fun B hB => (Finset.mem_filter.mp hB).2 (Finset.mem_singleton_self x)
    have hcardimage :
        ((P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).image fun B => B \ {x}).card =
          (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).card :=
      Finset.card_image_of_injOn (by
        intro B hB C hC h
        have h' : B \ {x} = C \ {x} := h
        ext w
        by_cases hw : w = x
        · subst hw
          simp [hxmem B hB, hxmem C hC]
        · have h1 : w ∈ B ↔ w ∈ B \ {x} := by simp [hw]
          have h2 : w ∈ C ↔ w ∈ C \ {x} := by simp [hw]
          rw [h1, h2, h'])
    have hpart : (P.filter fun B => x ∉ B).card +
        (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).card = P.card := by
      have h := Finset.card_filter_add_card_filter_not (s := P) (p := fun B => x ∉ B)
      have hset : P.filter (fun B => ¬ x ∉ B) =
          P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B := by
        ext B
        simp [Finset.singleton_subset_iff]
      rw [hset] at h
      exact h
    refine ⟨hcardimage, hpart, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
      rw [Finset.card_sdiff_of_subset
          (Finset.singleton_subset_iff.mpr (hxmem C hC)),
        hcard C (Finset.mem_filter.mp hC).1, Finset.card_singleton]
    · intro B hB C hC hBC
      obtain ⟨B0, hB0, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨C0, hC0, rfl⟩ := Finset.mem_image.mp hC
      have hB0C0 : B0 ≠ C0 := fun h => hBC (by rw [h])
      have hinter0 := hinter B0 (Finset.mem_filter.mp hB0).1 C0
        (Finset.mem_filter.mp hC0).1 hB0C0
      have hset : B0 ∩ C0 = insert x ((B0 \ {x}) ∩ (C0 \ {x})) := by
        ext w
        by_cases hw : w = x
        · subst hw
          simp [hxmem B0 hB0, hxmem C0 hC0]
        · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩
            exact Or.inr ⟨⟨h1, hw⟩, h2, hw⟩
          · rintro (h | ⟨⟨h1, -⟩, h2, -⟩)
            · exact absurd h hw
            · exact ⟨h1, h2⟩
      have hxnotin : x ∉ (B0 \ {x}) ∩ (C0 \ {x}) := by simp
      rw [hset, Finset.card_insert_of_notMem hxnotin] at hinter0
      omega
    · intro B hB
      exact hcard B (Finset.mem_filter.mp hB).1
    · intro B hB C hC hBC
      exact hinter B (Finset.mem_filter.mp hB).1 C (Finset.mem_filter.mp hC).1 hBC
    · intro B hB
      obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hB
      simp
  have hgenlink : ∀ (Q : Finset (Fin 21)) (r : Finset (Fin 21) → Prop)
      [DecidablePred r], Q.card ≤ 6 →
      ((P.filter fun B => Q ⊆ B ∧ r B).image fun B => B \ Q).card =
        (P.filter fun B => Q ⊆ B ∧ r B).card ∧
      (∀ B ∈ (P.filter fun B => Q ⊆ B ∧ r B).image fun B => B \ Q,
        B.card = 5 - Q.card ∧ ∀ z ∈ Q, z ∉ B) ∧
      (∀ B ∈ (P.filter fun B => Q ⊆ B ∧ r B).image fun B => B \ Q,
        ∀ C ∈ (P.filter fun B => Q ⊆ B ∧ r B).image fun B => B \ Q,
        B ≠ C → (B ∩ C).card ≤ 3 - Q.card) := by
    intro Q r _ hQ
    have hmem : ∀ B ∈ P.filter fun B => Q ⊆ B ∧ r B, Q ⊆ B ∧ B ∈ P :=
      fun B hB => ⟨(Finset.mem_filter.mp hB).2.1, (Finset.mem_filter.mp hB).1⟩
    refine ⟨Finset.card_image_of_injOn ?_, ?_, ?_⟩
    · intro B hB C hC h
      have h' : B \ Q = C \ Q := h
      ext w
      by_cases hw : w ∈ Q
      · simp [(hmem B hB).1 hw, (hmem C hC).1 hw]
      · have h1 : w ∈ B ↔ w ∈ B \ Q := by simp [hw]
        have h2 : w ∈ C ↔ w ∈ C \ Q := by simp [hw]
        rw [h1, h2, h']
    · intro B hB
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
      refine ⟨?_, fun z hz => by simp [hz]⟩
      rw [Finset.card_sdiff_of_subset (hmem C hC).1, hcard C (hmem C hC).2]
    · intro B hB C hC hBC
      obtain ⟨B0, hB0, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨C0, hC0, rfl⟩ := Finset.mem_image.mp hC
      have hB0C0 : B0 ≠ C0 := fun h => hBC (by rw [h])
      have hinter0 := hinter B0 (hmem B0 hB0).2 C0 (hmem C0 hC0).2 hB0C0
      have hset : B0 ∩ C0 = Q ∪ ((B0 \ Q) ∩ (C0 \ Q)) := by
        ext w
        by_cases hw : w ∈ Q
        · simp [hw, (hmem B0 hB0).1 hw, (hmem C0 hC0).1 hw]
        · simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨h1, h2⟩
            exact Or.inr ⟨⟨h1, hw⟩, h2, hw⟩
          · rintro (h | ⟨⟨h1, -⟩, h2, -⟩)
            · exact absurd h hw
            · exact ⟨h1, h2⟩
      have hdisj : Disjoint Q ((B0 \ Q) ∩ (C0 \ Q)) := by
        rw [Finset.disjoint_left]
        intro w hwQ hw
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).1).2 hwQ
      rw [hset, Finset.card_union_of_disjoint hdisj] at hinter0
      omega
  have hpart2 : ∀ (p q : Finset (Fin 21) → Prop) [DecidablePred p]
      [DecidablePred q],
      (P.filter fun B => p B ∧ q B).card + (P.filter fun B => p B ∧ ¬ q B).card +
        (P.filter fun B => ¬ p B ∧ q B).card +
        (P.filter fun B => ¬ p B ∧ ¬ q B).card = P.card := by
    intro p q _ _
    have h1 := Finset.card_filter_add_card_filter_not (s := P) (p := p)
    have h2 := Finset.card_filter_add_card_filter_not (s := P.filter p) (p := q)
    have h3 := Finset.card_filter_add_card_filter_not
      (s := P.filter fun B => ¬ p B) (p := q)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    rw [Finset.filter_filter, Finset.filter_filter] at h3
    omega
  have hpairlink : ∀ x y : Fin 21, x ≠ y →
      ((P.filter fun B => x ∈ B ∧ y ∈ B).image fun B => B \ {x, y}).card =
        (P.filter fun B => x ∈ B ∧ y ∈ B).card ∧
      (∀ B ∈ (P.filter fun B => x ∈ B ∧ y ∈ B).image fun B => B \ {x, y},
        B.card = 3 ∧ x ∉ B ∧ y ∉ B) ∧
      (∀ B ∈ (P.filter fun B => x ∈ B ∧ y ∈ B).image fun B => B \ {x, y},
        ∀ C ∈ (P.filter fun B => x ∈ B ∧ y ∈ B).image fun B => B \ {x, y},
        B ≠ C → (B ∩ C).card ≤ 1) ∧
      ((P.filter fun B => x ∈ B ∧ y ∉ B).image fun B => B \ {x}).card =
        (P.filter fun B => x ∈ B ∧ y ∉ B).card ∧
      (∀ B ∈ (P.filter fun B => x ∈ B ∧ y ∉ B).image fun B => B \ {x},
        B.card = 4 ∧ x ∉ B ∧ y ∉ B) ∧
      (∀ B ∈ (P.filter fun B => x ∈ B ∧ y ∉ B).image fun B => B \ {x},
        ∀ C ∈ (P.filter fun B => x ∈ B ∧ y ∉ B).image fun B => B \ {x},
        B ≠ C → (B ∩ C).card ≤ 2) ∧
      ((P.filter fun B => x ∉ B ∧ y ∈ B).image fun B => B \ {y}).card =
        (P.filter fun B => x ∉ B ∧ y ∈ B).card ∧
      (∀ B ∈ (P.filter fun B => x ∉ B ∧ y ∈ B).image fun B => B \ {y},
        B.card = 4 ∧ x ∉ B ∧ y ∉ B) ∧
      (∀ B ∈ (P.filter fun B => x ∉ B ∧ y ∈ B).image fun B => B \ {y},
        ∀ C ∈ (P.filter fun B => x ∉ B ∧ y ∈ B).image fun B => B \ {y},
        B ≠ C → (B ∩ C).card ≤ 2) ∧
      (∀ B ∈ P.filter fun B => x ∉ B ∧ y ∉ B, B.card = 5) ∧
      (∀ B ∈ P.filter fun B => x ∉ B ∧ y ∉ B,
        ∀ C ∈ P.filter fun B => x ∉ B ∧ y ∉ B, B ≠ C → (B ∩ C).card ≤ 3) ∧
      (P.filter fun B => x ∈ B ∧ y ∈ B).card +
        (P.filter fun B => x ∈ B ∧ y ∉ B).card +
        (P.filter fun B => x ∉ B ∧ y ∈ B).card +
        (P.filter fun B => x ∉ B ∧ y ∉ B).card = P.card := by
    intro x y hxy
    have hpaircard : ({x, y} : Finset (Fin 21)).card = 2 := Finset.card_pair hxy
    have hd := hgenlink {x, y} (fun _ => True) (by omega)
    have eboth : (P.filter fun B => x ∈ B ∧ y ∈ B) =
        P.filter fun B => ({x, y} : Finset (Fin 21)) ⊆ B ∧ True := by
      ext B
      simp [Finset.insert_subset_iff]
    have hx := hgenlink {x} (fun B => y ∉ B) (by simp)
    have exonly : (P.filter fun B => x ∈ B ∧ y ∉ B) =
        P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B ∧ y ∉ B := by
      ext B
      simp [Finset.singleton_subset_iff]
    have hy := hgenlink {y} (fun B => x ∉ B) (by simp)
    have eyonly : (P.filter fun B => x ∉ B ∧ y ∈ B) =
        P.filter fun B => ({y} : Finset (Fin 21)) ⊆ B ∧ x ∉ B := by
      ext B
      simp [Finset.singleton_subset_iff, and_comm]
    rw [eboth, exonly, eyonly]
    refine ⟨hd.1, ?_, ?_, hx.1, ?_, ?_, hy.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB
      have h := hd.2.1 B hB
      refine ⟨by omega, h.2 x (by simp), h.2 y (by simp)⟩
    · intro B hB C hC hBC
      have h := hd.2.2 B hB C hC hBC
      simpa [hpaircard] using h
    · intro B hB
      have h := hx.2.1 B hB
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
      refine ⟨by rw [h.1]; simp, h.2 x (by simp), ?_⟩
      simp [(Finset.mem_filter.mp hC).2.2]
    · intro B hB C hC hBC
      have h := hx.2.2 B hB C hC hBC
      simpa using h
    · intro B hB
      have h := hy.2.1 B hB
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
      refine ⟨by rw [h.1]; simp, ?_, h.2 y (by simp)⟩
      simp [(Finset.mem_filter.mp hC).2.2]
    · intro B hB C hC hBC
      have h := hy.2.2 B hB C hC hBC
      simpa using h
    · intro B hB
      exact hcard B (Finset.mem_filter.mp hB).1
    · intro B hB C hC hBC
      exact hinter B (Finset.mem_filter.mp hB).1 C (Finset.mem_filter.mp hC).1 hBC
    · have hpart := hpart2 (fun B => x ∈ B) (fun B => y ∈ B)
      rwa [eboth, exonly, eyonly] at hpart
  have hnonulink : ∀ x y z w v u t s r : Fin 21, x ≠ y → x ≠ z → x ≠ w → x ≠ v → x ≠ u → x ≠ t → x ≠ s → x ≠ r → y ≠ z → y ≠ w → y ≠ v → y ≠ u → y ≠ t → y ≠ s → y ≠ r → z ≠ w → z ≠ v → z ≠ u → z ≠ t → z ≠ s → z ≠ r → w ≠ v → w ≠ u → w ≠ t → w ≠ s → w ≠ r → v ≠ u → v ≠ t → v ≠ s → v ≠ r → u ≠ t → u ≠ s → u ≠ r → t ≠ s → t ≠ r → s ≠ r →
      ((P.filter fun B => {x, y, z, w, v, u} ⊆ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z, w, v, u}).card =
        (P.filter fun B => {x, y, z, w, v, u} ⊆ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).card ∧
      (∀ B ∈ ((P.filter fun B => {x, y, z, w, v, u} ⊆ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z, w, v, u}),
        B.card = 0) ∧
      (∀ B ∈ ((P.filter fun B => {x, y, z, w, v, u} ⊆ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z, w, v, u}),
        ∀ C ∈ ((P.filter fun B => {x, y, z, w, v, u} ⊆ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z, w, v, u}), B ≠ C → (B ∩ C).card ≤ 0) ∧
      ((P.filter fun B => {x, y, z, w, v} ⊆ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z, w, v}).card =
        (P.filter fun B => {x, y, z, w, v} ⊆ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).card ∧
      (∀ B ∈ ((P.filter fun B => {x, y, z, w, v} ⊆ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z, w, v}),
        B.card = 0) ∧
      (∀ B ∈ ((P.filter fun B => {x, y, z, w, v} ⊆ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z, w, v}),
        ∀ C ∈ ((P.filter fun B => {x, y, z, w, v} ⊆ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z, w, v}), B ≠ C → (B ∩ C).card ≤ 0) ∧
      ((P.filter fun B => {x, y, z, w} ⊆ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z, w}).card =
        (P.filter fun B => {x, y, z, w} ⊆ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).card ∧
      (∀ B ∈ ((P.filter fun B => {x, y, z, w} ⊆ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z, w}),
        B.card = 1 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) ∧
      (∀ B ∈ ((P.filter fun B => {x, y, z, w} ⊆ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z, w}),
        ∀ C ∈ ((P.filter fun B => {x, y, z, w} ⊆ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z, w}), B ≠ C → (B ∩ C).card ≤ 0) ∧
      ((P.filter fun B => {x, y, z} ⊆ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z}).card =
        (P.filter fun B => {x, y, z} ⊆ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).card ∧
      (∀ B ∈ ((P.filter fun B => {x, y, z} ⊆ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z}),
        B.card = 2 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) ∧
      (∀ B ∈ ((P.filter fun B => {x, y, z} ⊆ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z}),
        ∀ C ∈ ((P.filter fun B => {x, y, z} ⊆ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y, z}), B ≠ C → (B ∩ C).card ≤ 0) ∧
      ((P.filter fun B => {x, y} ⊆ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y}).card =
        (P.filter fun B => {x, y} ⊆ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).card ∧
      (∀ B ∈ ((P.filter fun B => {x, y} ⊆ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y}),
        B.card = 3 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) ∧
      (∀ B ∈ ((P.filter fun B => {x, y} ⊆ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y}),
        ∀ C ∈ ((P.filter fun B => {x, y} ⊆ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x, y}), B ≠ C → (B ∩ C).card ≤ 1) ∧
      ((P.filter fun B => {x} ⊆ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x}).card =
        (P.filter fun B => {x} ⊆ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).card ∧
      (∀ B ∈ ((P.filter fun B => {x} ⊆ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x}),
        B.card = 4 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) ∧
      (∀ B ∈ ((P.filter fun B => {x} ⊆ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x}),
        ∀ C ∈ ((P.filter fun B => {x} ⊆ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B).image
          fun B => B \ {x}), B ≠ C → (B ∩ C).card ≤ 2) ∧
      (∀ B ∈ P.filter fun B => x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B,
        B.card = 5) ∧
      (∀ B ∈ P.filter fun B => x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B,
        ∀ C ∈ P.filter fun B => x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B,
        B ≠ C → (B ∩ C).card ≤ 3) := by
    intro x y z w v u t s r hxy hxz hxw hxv hxu hxt hxs hxr hyz hyw hyv hyu hyt hys hyr hzw hzv hzu hzt hzs hzr hwv hwu hwt hws hwr hvu hvt hvs hvr hut hus hur hts htr hsr
    have hcard6 : ({x, y, z, w, v, u} : Finset (Fin 21)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw, hxv, hxu]),
        Finset.card_insert_of_notMem (by simp [hyz, hyw, hyv, hyu]),
        Finset.card_insert_of_notMem (by simp [hzw, hzv, hzu]),
        Finset.card_insert_of_notMem (by simp [hwv, hwu]),
        Finset.card_pair hvu]
    have hcard5 : ({x, y, z, w, v} : Finset (Fin 21)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw, hxv]),
        Finset.card_insert_of_notMem (by simp [hyz, hyw, hyv]),
        Finset.card_insert_of_notMem (by simp [hzw, hzv]),
        Finset.card_pair hwv]
    have hcard4 : ({x, y, z, w} : Finset (Fin 21)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw]),
        Finset.card_insert_of_notMem (by simp [hyz, hyw]),
        Finset.card_pair hzw]
    have hcard3 : ({x, y, z} : Finset (Fin 21)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_pair hyz]
    have hcard2 : ({x, y} : Finset (Fin 21)).card = 2 := Finset.card_pair hxy
    have hQA := hgenlink {x, y, z, w, v, u} (fun B => t ∉ B ∧ s ∉ B ∧ r ∉ B) (by omega)
    have eA : (P.filter fun B => {x, y, z, w, v, u} ⊆ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) =
        P.filter fun B => ({x, y, z, w, v, u} : Finset (Fin 21)) ⊆ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B := by
      ext B
      simp only [Finset.mem_filter, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, and_true] <;> tauto
    have hQB := hgenlink {x, y, z, w, v} (fun B => u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) (by omega)
    have eB : (P.filter fun B => {x, y, z, w, v} ⊆ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) =
        P.filter fun B => ({x, y, z, w, v} : Finset (Fin 21)) ⊆ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B := by
      ext B
      simp only [Finset.mem_filter, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, and_true] <;> tauto
    have hQC := hgenlink {x, y, z, w} (fun B => v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) (by omega)
    have eC : (P.filter fun B => {x, y, z, w} ⊆ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) =
        P.filter fun B => ({x, y, z, w} : Finset (Fin 21)) ⊆ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B := by
      ext B
      simp only [Finset.mem_filter, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, and_true] <;> tauto
    have hQD := hgenlink {x, y, z} (fun B => w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) (by omega)
    have eD : (P.filter fun B => {x, y, z} ⊆ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) =
        P.filter fun B => ({x, y, z} : Finset (Fin 21)) ⊆ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B := by
      ext B
      simp only [Finset.mem_filter, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, and_true] <;> tauto
    have hQE := hgenlink {x, y} (fun B => z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) (by omega)
    have eE : (P.filter fun B => {x, y} ⊆ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) =
        P.filter fun B => ({x, y} : Finset (Fin 21)) ⊆ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B := by
      ext B
      simp only [Finset.mem_filter, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, and_true] <;> tauto
    have hQF := hgenlink {x} (fun B => y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) (by simp)
    have eF : (P.filter fun B => {x} ⊆ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B) =
        P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ v ∉ B ∧ u ∉ B ∧ t ∉ B ∧ s ∉ B ∧ r ∉ B := by
      ext B
      simp only [Finset.mem_filter, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, and_true] <;> tauto
    rw [eA, eB, eC, eD, eE, eF]
    refine ⟨hQA.1, ?_, ?_, hQB.1, ?_, ?_, hQC.1, ?_, ?_, hQD.1, ?_, ?_, hQE.1, ?_, ?_, hQF.1, ?_, ?_, ?_, ?_⟩
    · intro B hB
      have h := hQA.2.1 B hB
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
      have hcond := (Finset.mem_filter.mp hD).2
      have h1 := h.1
      omega
    · intro B hB C hC hBC
      have h := hQA.2.2 B hB C hC hBC
      simpa [hcard6] using h
    · intro B hB
      have h := hQB.2.1 B hB
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
      have hcond := (Finset.mem_filter.mp hD).2
      have h1 := h.1
      omega
    · intro B hB C hC hBC
      have h := hQB.2.2 B hB C hC hBC
      simpa [hcard5] using h
    · intro B hB
      have h := hQC.2.1 B hB
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
      have hcond := (Finset.mem_filter.mp hD).2
      refine ⟨by omega, h.2 x (by simp), h.2 y (by simp), h.2 z (by simp), h.2 w (by simp), ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hcond]
    · intro B hB C hC hBC
      have h := hQC.2.2 B hB C hC hBC
      simpa [hcard4] using h
    · intro B hB
      have h := hQD.2.1 B hB
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
      have hcond := (Finset.mem_filter.mp hD).2
      refine ⟨by omega, h.2 x (by simp), h.2 y (by simp), h.2 z (by simp), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hcond]
    · intro B hB C hC hBC
      have h := hQD.2.2 B hB C hC hBC
      simpa [hcard3] using h
    · intro B hB
      have h := hQE.2.1 B hB
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
      have hcond := (Finset.mem_filter.mp hD).2
      refine ⟨by omega, h.2 x (by simp), h.2 y (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hcond]
    · intro B hB C hC hBC
      have h := hQE.2.2 B hB C hC hBC
      simpa [hcard2] using h
    · intro B hB
      have h := hQF.2.1 B hB
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
      have hcond := (Finset.mem_filter.mp hD).2
      refine ⟨by rw [h.1]; simp, h.2 x (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hcond]
    · intro B hB C hC hBC
      have h := hQF.2.2 B hB C hC hBC
      simpa using h
    · intro B hB
      exact hcard B (Finset.mem_filter.mp hB).1
    · intro B hB C hC hBC
      exact hinter B (Finset.mem_filter.mp hB).1 C
        (Finset.mem_filter.mp hC).1 hBC
  refine ⟨hgen, hbound, hquad, ?_, ?_, hnonulink,
⟩
  · intro x
    have hs2 := (hgen {x} 2 (by simp) (by simp) (by norm_num)).1
    rw [Finset.card_singleton, show Nat.choose (5 - 1) (2 - 1) = 4 from by decide] at hs2
    have hs3 := (hgen {x} 3 (by simp) (by simp) (by norm_num)).1
    rw [Finset.card_singleton, show Nat.choose (5 - 1) (3 - 1) = 6 from by decide] at hs3
    have hs4 := (hgen {x} 4 (by simp) (by simp) (le_refl 4)).1
    rw [Finset.card_singleton, show Nat.choose (5 - 1) (4 - 1) = 4 from by decide] at hs4
    refine ⟨hs2, hs3, hs4, hpoint x, fun hx => ⟨?_, ?_, ?_⟩⟩
    · exact hinstance {x} 2 57 285 (by simp) (by simp) (by norm_num) hpair hx
        (by rw [Finset.card_singleton]; decide)
    · exact hinstance {x} 3 9 285 (by simp) (by simp) (by norm_num) htriple hx
        (by rw [Finset.card_singleton]; decide)
    · exact hinstance {x} 4 1 285 (by simp) (by simp) (le_refl 4) hquad hx
        (by rw [Finset.card_singleton]; decide)
  · intro Q0 hQ0
    have hs3 := (hgen Q0 3 (by omega) (by omega) (by norm_num)).1
    rw [hQ0, show Nat.choose (5 - 2) (3 - 2) = 3 from by decide] at hs3
    have hs4 := (hgen Q0 4 (by omega) (by omega) (le_refl 4)).1
    rw [hQ0, show Nat.choose (5 - 2) (4 - 2) = 3 from by decide] at hs4
    refine ⟨hs3, hs4, hpair Q0 hQ0, fun hQ => ⟨?_, ?_⟩⟩
    · exact hinstance Q0 3 9 57 (by omega) (by omega) (by norm_num) htriple hQ
        (by rw [hQ0]; decide)
    · exact hinstance Q0 4 1 57 (by omega) (by omega) (le_refl 4) hquad hQ
        (by rw [hQ0]; decide)

