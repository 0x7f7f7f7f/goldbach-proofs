import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.AllDegreeRigiditySqueezeCertificate : ∀ (P : Finset (Finset (Fin 21))), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → (∑ Q ∈ Finset.powersetCard 1 Finset.univ, (P.filter fun B => Q ⊆ B).card) = 5 * P.card ∧ (∑ Q ∈ Finset.powersetCard 2 Finset.univ, (P.filter fun B => Q ⊆ B).card) = 10 * P.card ∧ (∑ Q ∈ Finset.powersetCard 3 Finset.univ, (P.filter fun B => Q ⊆ B).card) = 10 * P.card ∧ (∑ Q ∈ Finset.powersetCard 4 Finset.univ, (P.filter fun B => Q ⊆ B).card) = 5 * P.card ∧ (∀ x : Fin 21, (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).card ≤ 285) ∧ (∀ Q : Finset (Fin 21), Q.card = 2 → (P.filter fun B => Q ⊆ B).card ≤ 57) ∧ (∀ Q : Finset (Fin 21), Q.card = 3 → (P.filter fun B => Q ⊆ B).card ≤ 9) ∧ (∀ Q : Finset (Fin 21), Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ P.card ≤ 1197 ∧ (P.card = 1197 → (∀ x : Fin 21, (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).card = 285) ∧ (∀ Q : Finset (Fin 21), Q.card = 2 → (P.filter fun B => Q ⊆ B).card = 57) ∧ (∀ Q : Finset (Fin 21), Q.card = 3 → (P.filter fun B => Q ⊆ B).card = 9) ∧ (∀ Q : Finset (Fin 21), Q.card = 4 → (P.filter fun B => Q ⊆ B).card = 1)) ∧ Nat.choose 21 1 = 21 ∧ Nat.choose 21 2 = 210 ∧ Nat.choose 21 3 = 1330 ∧ Nat.choose 21 4 = 5985 ∧ 21 * 285 = 5 * 1197 ∧ 210 * 57 = 10 * 1197 ∧ 1330 * 9 = 10 * 1197 ∧ 5985 = 5 * 1197 := by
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
  have hcount : ∀ (Q0 T : Finset (Fin 21)), Q0.card ≤ 4 → Q0 ⊆ T →
      ((Finset.powersetCard 4 Finset.univ).filter
        (fun Q => Q0 ⊆ Q ∧ Q ⊆ T)).card =
        Nat.choose (T.card - Q0.card) (4 - Q0.card) := by
    intro Q0 T hm hQ0T
    have hbij : ((Finset.powersetCard 4 Finset.univ).filter
          (fun Q => Q0 ⊆ Q ∧ Q ⊆ T)).card =
        (Finset.powersetCard (4 - Q0.card) (T \ Q0)).card := by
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
  have hdeg : ∀ Q0 : Finset (Fin 21), Q0.card ≤ 4 →
      Nat.choose (5 - Q0.card) (4 - Q0.card) * (P.filter fun B => Q0 ⊆ B).card ≤
        Nat.choose (21 - Q0.card) (4 - Q0.card) := by
    intro Q0 hm
    have hScard : ((Finset.powersetCard 4 Finset.univ).filter
          (fun Q => Q0 ⊆ Q)).card = Nat.choose (21 - Q0.card) (4 - Q0.card) := by
      have hset : (Finset.powersetCard 4 Finset.univ).filter (fun Q => Q0 ⊆ Q) =
          (Finset.powersetCard 4 Finset.univ).filter
            (fun Q => Q0 ⊆ Q ∧ Q ⊆ Finset.univ) := by
        ext Q
        simp
      rw [hset, hcount Q0 Finset.univ hm (Finset.subset_univ Q0), Finset.card_univ,
        Fintype.card_fin]
    have hsumS : (∑ Q ∈ (Finset.powersetCard 4 Finset.univ).filter
            (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) =
          Nat.choose (5 - Q0.card) (4 - Q0.card) *
            (P.filter fun B => Q0 ⊆ B).card := by
      calc (∑ Q ∈ (Finset.powersetCard 4 Finset.univ).filter
              (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card)
          = ∑ Q ∈ (Finset.powersetCard 4 Finset.univ).filter (fun Q => Q0 ⊆ Q),
              ∑ B ∈ P, (if Q ⊆ B then 1 else 0) :=
            Finset.sum_congr rfl fun Q _ => Finset.card_filter _ _
        _ = ∑ B ∈ P, ∑ Q ∈ (Finset.powersetCard 4 Finset.univ).filter
              (fun Q => Q0 ⊆ Q), (if Q ⊆ B then 1 else 0) := Finset.sum_comm
        _ = ∑ B ∈ P, (if Q0 ⊆ B then
              Nat.choose (5 - Q0.card) (4 - Q0.card) else 0) := by
            apply Finset.sum_congr rfl
            intro B hB
            by_cases hQ0B : Q0 ⊆ B
            · rw [if_pos hQ0B, ← Finset.card_filter]
              have hset : ((Finset.powersetCard 4 Finset.univ).filter
                    (fun Q => Q0 ⊆ Q)).filter (fun Q => Q ⊆ B) =
                  (Finset.powersetCard 4 Finset.univ).filter
                    (fun Q => Q0 ⊆ Q ∧ Q ⊆ B) := by
                ext Q
                simp [and_assoc]
              rw [hset, hcount Q0 B hm hQ0B, hcard B hB]
            · rw [if_neg hQ0B]
              apply Finset.sum_eq_zero
              intro Q hQ
              rw [if_neg]
              intro hQB
              exact hQ0B (Finset.Subset.trans (Finset.mem_filter.mp hQ).2 hQB)
        _ = ∑ _B ∈ P.filter (fun B => Q0 ⊆ B),
              Nat.choose (5 - Q0.card) (4 - Q0.card) := by
            rw [Finset.sum_filter]
        _ = Nat.choose (5 - Q0.card) (4 - Q0.card) *
              (P.filter fun B => Q0 ⊆ B).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hle : (∑ Q ∈ (Finset.powersetCard 4 Finset.univ).filter
            (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) ≤
          ((Finset.powersetCard 4 Finset.univ).filter (fun Q => Q0 ⊆ Q)).card := by
      calc (∑ Q ∈ (Finset.powersetCard 4 Finset.univ).filter
              (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card)
          ≤ ∑ _Q ∈ (Finset.powersetCard 4 Finset.univ).filter (fun Q => Q0 ⊆ Q), 1 :=
            Finset.sum_le_sum fun Q hQ => hquad Q
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2
        _ = ((Finset.powersetCard 4 Finset.univ).filter (fun Q => Q0 ⊆ Q)).card := by
            simp
    rw [hsumS, hScard] at hle
    exact hle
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
  have hsum1 : (∑ Q ∈ Finset.powersetCard 1 Finset.univ,
        (P.filter fun B => Q ⊆ B).card) = 5 * P.card := by
    rw [hdouble 1, show Nat.choose 5 1 = 5 from by decide]
  have hsum2 : (∑ Q ∈ Finset.powersetCard 2 Finset.univ,
        (P.filter fun B => Q ⊆ B).card) = 10 * P.card := by
    rw [hdouble 2, show Nat.choose 5 2 = 10 from by decide]
  have hsum3 : (∑ Q ∈ Finset.powersetCard 3 Finset.univ,
        (P.filter fun B => Q ⊆ B).card) = 10 * P.card := by
    rw [hdouble 3, show Nat.choose 5 3 = 10 from by decide]
  have hsum4 : (∑ Q ∈ Finset.powersetCard 4 Finset.univ,
        (P.filter fun B => Q ⊆ B).card) = 5 * P.card := by
    rw [hdouble 4, show Nat.choose 5 4 = 5 from by decide]
  have hbound : P.card ≤ 1197 := by
    have hle : (∑ Q ∈ Finset.powersetCard 4 Finset.univ,
          (P.filter fun B => Q ⊆ B).card) ≤ 5985 := by
      calc (∑ Q ∈ Finset.powersetCard 4 Finset.univ, (P.filter fun B => Q ⊆ B).card)
          ≤ ∑ _Q ∈ Finset.powersetCard 4 Finset.univ, 1 :=
            Finset.sum_le_sum fun Q hQ =>
              hquad Q (Finset.mem_powersetCard.mp hQ).2
        _ = 5985 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin]
            decide
    omega
  have hrigid : ∀ (m b : ℕ),
      (∀ Q : Finset (Fin 21), Q.card = m → (P.filter fun B => Q ⊆ B).card ≤ b) →
      (∑ Q ∈ Finset.powersetCard m (Finset.univ : Finset (Fin 21)),
          (P.filter fun B => Q ⊆ B).card) =
        b * (Finset.powersetCard m (Finset.univ : Finset (Fin 21))).card →
      ∀ Q : Finset (Fin 21), Q.card = m → (P.filter fun B => Q ⊆ B).card = b := by
    intro m b hle hsum Q hQ
    by_contra hne
    have hlt : (P.filter fun B => Q ⊆ B).card < b := by
      have h1 := hle Q hQ
      omega
    have hsumlt : (∑ R ∈ Finset.powersetCard m (Finset.univ : Finset (Fin 21)),
          (P.filter fun B => R ⊆ B).card) <
        ∑ _R ∈ Finset.powersetCard m (Finset.univ : Finset (Fin 21)), b :=
      Finset.sum_lt_sum
        (fun R hR => hle R (Finset.mem_powersetCard.mp hR).2)
        ⟨Q, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Q, hQ⟩, hlt⟩
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsumlt
    omega
  refine ⟨hsum1, hsum2, hsum3, hsum4, hpoint, hpair, htriple, hquad, hbound, ?_,
    by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  intro hP
  have hpoint' : ∀ Q : Finset (Fin 21), Q.card = 1 →
      (P.filter fun B => Q ⊆ B).card ≤ 285 := by
    intro Q hQ
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hQ
    exact hpoint x
  have hcardpow : ∀ m : ℕ, (Finset.powersetCard m (Finset.univ : Finset (Fin 21))).card =
      Nat.choose 21 m := by
    intro m
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have h := hrigid 1 285 hpoint' (by
      rw [hsum1, hP, hcardpow 1, show Nat.choose 21 1 = 21 from by decide]) {x}
      (Finset.card_singleton x)
    exact h
  · exact hrigid 2 57 hpair (by
      rw [hsum2, hP, hcardpow 2, show Nat.choose 21 2 = 210 from by decide])
  · exact hrigid 3 9 htriple (by
      rw [hsum3, hP, hcardpow 3, show Nat.choose 21 3 = 1330 from by decide])
  · exact hrigid 4 1 hquad (by
      rw [hsum4, hP, hcardpow 4, show Nat.choose 21 4 = 5985 from by decide])
