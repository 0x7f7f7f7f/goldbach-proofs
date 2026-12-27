import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.GlobalCountSqueezeCertificate : ∀ (P : Finset (Finset (Fin 21))), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → 5 * P.card = ∑ Q ∈ Finset.powersetCard 4 Finset.univ, (P.filter fun B => Q ⊆ B).card ∧ 10 * P.card = ∑ Q ∈ Finset.powersetCard 3 Finset.univ, (P.filter fun B => Q ⊆ B).card ∧ P.card ≤ 1197 ∧ (P.card = 1197 → (∀ Q : Finset (Fin 21), Q.card = 4 → (P.filter fun B => Q ⊆ B).card = 1) ∧ (∀ Q : Finset (Fin 21), Q.card = 3 → (P.filter fun B => Q ⊆ B).card = 9)) ∧ Nat.choose 21 4 = 5985 ∧ Nat.choose 21 3 = 1330 ∧ 5 * 1197 = 5985 ∧ 10 * 1197 = 9 * 1330 := by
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
  have htriple : ∀ Q : Finset (Fin 21), Q.card = 3 → (P.filter fun B => Q ⊆ B).card ≤ 9 := by
    intro Q hQ
    set Px := P.filter fun B => Q ⊆ B with hPx
    have hdisj : ∀ B ∈ Px, ∀ C ∈ Px, B ≠ C → Disjoint (B \ Q) (C \ Q) := by
      intro B hB C hC hBC
      obtain ⟨hBP, hQB⟩ := Finset.mem_filter.mp hB
      obtain ⟨hCP, hQC⟩ := Finset.mem_filter.mp hC
      rw [Finset.disjoint_left]
      intro w hwB hwC
      obtain ⟨hwBmem, hwQ⟩ := Finset.mem_sdiff.mp hwB
      obtain ⟨hwCmem, -⟩ := Finset.mem_sdiff.mp hwC
      have hsub : insert w Q ⊆ B ∩ C := by
        intro v hv
        rw [Finset.mem_insert] at hv
        apply Finset.mem_inter.mpr
        rcases hv with rfl | hv
        · exact ⟨hwBmem, hwCmem⟩
        · exact ⟨hQB hv, hQC hv⟩
      have hle1 : (insert w Q).card ≤ (B ∩ C).card := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hwQ, hQ] at hle1
      have hle2 := hinter B hBP C hCP hBC
      omega
    have hcardS : (Px.biUnion fun B => B \ Q).card = 2 * Px.card := by
      rw [Finset.card_biUnion hdisj]
      calc (∑ B ∈ Px, (B \ Q).card) = ∑ _B ∈ Px, 2 :=
            Finset.sum_congr rfl fun B hB => by
              obtain ⟨hBP, hQB⟩ := Finset.mem_filter.mp hB
              rw [Finset.card_sdiff_of_subset hQB, hcard B hBP, hQ]
        _ = 2 * Px.card := by rw [Finset.sum_const]; simp [mul_comm]
    have hsubS : (Px.biUnion fun B => B \ Q) ⊆ Finset.univ \ Q := by
      intro w hw
      obtain ⟨B, -, hwB⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, (Finset.mem_sdiff.mp hwB).2⟩
    have hle := Finset.card_le_card hsubS
    rw [hcardS, Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ,
      Fintype.card_fin, hQ] at hle
    omega
  have hdouble : ∀ k : ℕ,
      (∑ Q ∈ Finset.powersetCard k Finset.univ, (P.filter fun B => Q ⊆ B).card) =
        Nat.choose 5 k * P.card := by
    intro k
    calc (∑ Q ∈ Finset.powersetCard k Finset.univ, (P.filter fun B => Q ⊆ B).card)
        = ∑ Q ∈ Finset.powersetCard k Finset.univ, ∑ B ∈ P, (if Q ⊆ B then 1 else 0) :=
          Finset.sum_congr rfl fun Q _ => Finset.card_filter _ _
      _ = ∑ B ∈ P, ∑ Q ∈ Finset.powersetCard k Finset.univ, (if Q ⊆ B then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ _B ∈ P, Nat.choose 5 k := by
          apply Finset.sum_congr rfl
          intro B hB
          rw [← Finset.card_filter]
          have hset : (Finset.powersetCard k Finset.univ).filter (fun Q => Q ⊆ B) =
              Finset.powersetCard k B := by
            ext Q
            constructor
            · intro hQ
              obtain ⟨hQmem, hQB⟩ := Finset.mem_filter.mp hQ
              exact Finset.mem_powersetCard.mpr ⟨hQB, (Finset.mem_powersetCard.mp hQmem).2⟩
            · intro hQ
              obtain ⟨hQB, hQcard⟩ := Finset.mem_powersetCard.mp hQ
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Q, hQcard⟩, hQB⟩
          rw [hset, Finset.card_powersetCard, hcard B hB]
      _ = Nat.choose 5 k * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum4 : (∑ Q ∈ Finset.powersetCard 4 Finset.univ, (P.filter fun B => Q ⊆ B).card) =
      5 * P.card := by rw [hdouble 4, show Nat.choose 5 4 = 5 from by decide]
  have hsum3 : (∑ Q ∈ Finset.powersetCard 3 Finset.univ, (P.filter fun B => Q ⊆ B).card) =
      10 * P.card := by rw [hdouble 3, show Nat.choose 5 3 = 10 from by decide]
  have hbound4 : (∑ Q ∈ Finset.powersetCard 4 Finset.univ, (P.filter fun B => Q ⊆ B).card) ≤
      5985 := by
    calc (∑ Q ∈ Finset.powersetCard 4 Finset.univ, (P.filter fun B => Q ⊆ B).card)
        ≤ ∑ _Q ∈ Finset.powersetCard 4 Finset.univ, 1 :=
          Finset.sum_le_sum fun Q hQ =>
            hquad Q (Finset.mem_powersetCard.mp hQ).2
      _ = 5985 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin]; decide
  have hbound3 : (∑ Q ∈ Finset.powersetCard 3 Finset.univ, (P.filter fun B => Q ⊆ B).card) ≤
      9 * 1330 := by
    calc (∑ Q ∈ Finset.powersetCard 3 Finset.univ, (P.filter fun B => Q ⊆ B).card)
        ≤ ∑ _Q ∈ Finset.powersetCard 3 Finset.univ, 9 :=
          Finset.sum_le_sum fun Q hQ =>
            htriple Q (Finset.mem_powersetCard.mp hQ).2
      _ = 9 * 1330 := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin]; decide
  refine ⟨hsum4.symm, hsum3.symm, by omega, ?_, by decide, by decide, by norm_num,
    by norm_num⟩
  intro hP
  constructor
  · intro Q hQ
    have hle := hquad Q hQ
    by_contra hne
    have hlt : (P.filter fun B => Q ⊆ B).card < 1 := by omega
    have hsumlt : (∑ R ∈ Finset.powersetCard 4 Finset.univ, (P.filter fun B => R ⊆ B).card) <
        ∑ _R ∈ Finset.powersetCard 4 Finset.univ, 1 :=
      Finset.sum_lt_sum
        (fun R hR => hquad R (Finset.mem_powersetCard.mp hR).2)
        ⟨Q, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Q, hQ⟩, hlt⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin] at hsumlt
    rw [hsum4, hP, show Nat.choose 21 4 = 5985 from by decide] at hsumlt
    exact lt_irrefl _ hsumlt
  · intro Q hQ
    have hle := htriple Q hQ
    by_contra hne
    have hlt : (P.filter fun B => Q ⊆ B).card < 9 := by omega
    have hsumlt : (∑ R ∈ Finset.powersetCard 3 Finset.univ, (P.filter fun B => R ⊆ B).card) <
        ∑ _R ∈ Finset.powersetCard 3 Finset.univ, 9 :=
      Finset.sum_lt_sum
        (fun R hR => htriple R (Finset.mem_powersetCard.mp hR).2)
        ⟨Q, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Q, hQ⟩, hlt⟩
    rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin] at hsumlt
    rw [hsum3, hP, show Nat.choose 21 3 = 1330 from by decide] at hsumlt
    norm_num at hsumlt
