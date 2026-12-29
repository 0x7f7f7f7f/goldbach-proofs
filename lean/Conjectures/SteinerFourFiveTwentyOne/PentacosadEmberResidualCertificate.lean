import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.PentacosadEmberResidualCertificate : ∀ (P : Finset (Finset _)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 2530 ∧ (∀ Q : Finset _, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ (∀ x y z w u v s r t q p o d c b e g f n m k j a h i : Fin 25, x ≠ y → x ≠ z → x ≠ w → x ≠ u → x ≠ v → x ≠ s → x ≠ r → x ≠ t → x ≠ q → x ≠ p → x ≠ o → x ≠ d → x ≠ c → x ≠ b → x ≠ e → x ≠ g → x ≠ f → x ≠ n → x ≠ m → x ≠ k → x ≠ j → x ≠ a → x ≠ h → x ≠ i → y ≠ z → y ≠ w → y ≠ u → y ≠ v → y ≠ s → y ≠ r → y ≠ t → y ≠ q → y ≠ p → y ≠ o → y ≠ d → y ≠ c → y ≠ b → y ≠ e → y ≠ g → y ≠ f → y ≠ n → y ≠ m → y ≠ k → y ≠ j → y ≠ a → y ≠ h → y ≠ i → z ≠ w → z ≠ u → z ≠ v → z ≠ s → z ≠ r → z ≠ t → z ≠ q → z ≠ p → z ≠ o → z ≠ d → z ≠ c → z ≠ b → z ≠ e → z ≠ g → z ≠ f → z ≠ n → z ≠ m → z ≠ k → z ≠ j → z ≠ a → z ≠ h → z ≠ i → w ≠ u → w ≠ v → w ≠ s → w ≠ r → w ≠ t → w ≠ q → w ≠ p → w ≠ o → w ≠ d → w ≠ c → w ≠ b → w ≠ e → w ≠ g → w ≠ f → w ≠ n → w ≠ m → w ≠ k → w ≠ j → w ≠ a → w ≠ h → w ≠ i → u ≠ v → u ≠ s → u ≠ r → u ≠ t → u ≠ q → u ≠ p → u ≠ o → u ≠ d → u ≠ c → u ≠ b → u ≠ e → u ≠ g → u ≠ f → u ≠ n → u ≠ m → u ≠ k → u ≠ j → u ≠ a → u ≠ h → u ≠ i → v ≠ s → v ≠ r → v ≠ t → v ≠ q → v ≠ p → v ≠ o → v ≠ d → v ≠ c → v ≠ b → v ≠ e → v ≠ g → v ≠ f → v ≠ n → v ≠ m → v ≠ k → v ≠ j → v ≠ a → v ≠ h → v ≠ i → s ≠ r → s ≠ t → s ≠ q → s ≠ p → s ≠ o → s ≠ d → s ≠ c → s ≠ b → s ≠ e → s ≠ g → s ≠ f → s ≠ n → s ≠ m → s ≠ k → s ≠ j → s ≠ a → s ≠ h → s ≠ i → r ≠ t → r ≠ q → r ≠ p → r ≠ o → r ≠ d → r ≠ c → r ≠ b → r ≠ e → r ≠ g → r ≠ f → r ≠ n → r ≠ m → r ≠ k → r ≠ j → r ≠ a → r ≠ h → r ≠ i → t ≠ q → t ≠ p → t ≠ o → t ≠ d → t ≠ c → t ≠ b → t ≠ e → t ≠ g → t ≠ f → t ≠ n → t ≠ m → t ≠ k → t ≠ j → t ≠ a → t ≠ h → t ≠ i → q ≠ p → q ≠ o → q ≠ d → q ≠ c → q ≠ b → q ≠ e → q ≠ g → q ≠ f → q ≠ n → q ≠ m → q ≠ k → q ≠ j → q ≠ a → q ≠ h → q ≠ i → p ≠ o → p ≠ d → p ≠ c → p ≠ b → p ≠ e → p ≠ g → p ≠ f → p ≠ n → p ≠ m → p ≠ k → p ≠ j → p ≠ a → p ≠ h → p ≠ i → o ≠ d → o ≠ c → o ≠ b → o ≠ e → o ≠ g → o ≠ f → o ≠ n → o ≠ m → o ≠ k → o ≠ j → o ≠ a → o ≠ h → o ≠ i → d ≠ c → d ≠ b → d ≠ e → d ≠ g → d ≠ f → d ≠ n → d ≠ m → d ≠ k → d ≠ j → d ≠ a → d ≠ h → d ≠ i → c ≠ b → c ≠ e → c ≠ g → c ≠ f → c ≠ n → c ≠ m → c ≠ k → c ≠ j → c ≠ a → c ≠ h → c ≠ i → b ≠ e → b ≠ g → b ≠ f → b ≠ n → b ≠ m → b ≠ k → b ≠ j → b ≠ a → b ≠ h → b ≠ i → e ≠ g → e ≠ f → e ≠ n → e ≠ m → e ≠ k → e ≠ j → e ≠ a → e ≠ h → e ≠ i → g ≠ f → g ≠ n → g ≠ m → g ≠ k → g ≠ j → g ≠ a → g ≠ h → g ≠ i → f ≠ n → f ≠ m → f ≠ k → f ≠ j → f ≠ a → f ≠ h → f ≠ i → n ≠ m → n ≠ k → n ≠ j → n ≠ a → n ≠ h → n ≠ i → m ≠ k → m ≠ j → m ≠ a → m ≠ h → m ≠ i → k ≠ j → k ≠ a → k ≠ h → k ≠ i → j ≠ a → j ≠ h → j ≠ i → a ≠ h → a ≠ i → h ≠ i → (((P.filter fun B => {x, j, a} ⊆ B ∧ ∀ l ∈ ({y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {x, j, a}).card = (P.filter fun B => {x, j, a} ⊆ B ∧ ∀ l ∈ ({y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, h, i} : Finset (Fin 25)), l ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {x, j, a} ⊆ B ∧ ∀ l ∈ ({y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {x, j, a}), B.card = 2 ∧ ∀ l ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {x, j, a} ⊆ B ∧ ∀ l ∈ ({y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {x, j, a}), ∀ C ∈ ((P.filter fun B => {x, j, a} ⊆ B ∧ ∀ l ∈ ({y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {x, j, a}), B ≠ C → (B ∩ C).card ≤ 0)) ∧ (((P.filter fun B => {o} ⊆ B ∧ ∀ l ∈ ({x, y, z, w, u, v, s, r, t, q, p, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {o}).card = (P.filter fun B => {o} ⊆ B ∧ ∀ l ∈ ({x, y, z, w, u, v, s, r, t, q, p, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {o} ⊆ B ∧ ∀ l ∈ ({x, y, z, w, u, v, s, r, t, q, p, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {o}), B.card = 4 ∧ ∀ l ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {o} ⊆ B ∧ ∀ l ∈ ({x, y, z, w, u, v, s, r, t, q, p, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {o}), ∀ C ∈ ((P.filter fun B => {o} ⊆ B ∧ ∀ l ∈ ({x, y, z, w, u, v, s, r, t, q, p, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {o}), B ≠ C → (B ∩ C).card ≤ 2)) ∧ (((P.filter fun B => {z, u, r, p} ⊆ B ∧ ∀ l ∈ ({x, y, w, v, s, t, q, o, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {z, u, r, p}).card = (P.filter fun B => {z, u, r, p} ⊆ B ∧ ∀ l ∈ ({x, y, w, v, s, t, q, o, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {z, u, r, p} ⊆ B ∧ ∀ l ∈ ({x, y, w, v, s, t, q, o, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {z, u, r, p}), B.card = 1 ∧ ∀ l ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {z, u, r, p} ⊆ B ∧ ∀ l ∈ ({x, y, w, v, s, t, q, o, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {z, u, r, p}), ∀ C ∈ ((P.filter fun B => {z, u, r, p} ⊆ B ∧ ∀ l ∈ ({x, y, w, v, s, t, q, o, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {z, u, r, p}), B ≠ C → (B ∩ C).card ≤ 0)) ∧ (((P.filter fun B => {v, n} ⊆ B ∧ ∀ l ∈ ({x, y, z, w, u, s, r, t, q, p, o, d, c, b, e, g, f, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {v, n}).card = (P.filter fun B => {v, n} ⊆ B ∧ ∀ l ∈ ({x, y, z, w, u, s, r, t, q, p, o, d, c, b, e, g, f, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {v, n} ⊆ B ∧ ∀ l ∈ ({x, y, z, w, u, s, r, t, q, p, o, d, c, b, e, g, f, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {v, n}), B.card = 3 ∧ ∀ l ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {v, n} ⊆ B ∧ ∀ l ∈ ({x, y, z, w, u, s, r, t, q, p, o, d, c, b, e, g, f, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {v, n}), ∀ C ∈ ((P.filter fun B => {v, n} ⊆ B ∧ ∀ l ∈ ({x, y, z, w, u, s, r, t, q, p, o, d, c, b, e, g, f, m, k, j, a, h, i} : Finset (Fin 25)), l ∉ B).image fun B => B \ {v, n}), B ≠ C → (B ∩ C).card ≤ 1))) := by
  intro P hcard hinter
  have hquad : ∀ Q : Finset (Fin 25), Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1 := by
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
  have hcount : ∀ (k : ℕ) (Q0 T : Finset (Fin 25)), Q0.card ≤ k → Q0 ⊆ T →
      ((Finset.powersetCard k (Finset.univ : Finset (Fin 25))).filter
        (fun Q => Q0 ⊆ Q ∧ Q ⊆ T)).card =
        Nat.choose (T.card - Q0.card) (k - Q0.card) := by
    intro k Q0 T hm hQ0T
    have hbij : ((Finset.powersetCard k (Finset.univ : Finset (Fin 25))).filter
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
  have hgen : ∀ (Q0 : Finset (Fin 25)) (k : ℕ), Q0.card ≤ 3 → Q0.card ≤ k → k ≤ 4 →
      (∑ Q ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin 25))).filter
          (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) =
        Nat.choose (5 - Q0.card) (k - Q0.card) * (P.filter fun B => Q0 ⊆ B).card ∧
      ((Finset.powersetCard k (Finset.univ : Finset (Fin 25))).filter
          (fun Q => Q0 ⊆ Q)).card =
        Nat.choose (25 - Q0.card) (k - Q0.card) := by
    intro Q0 k _ hm _
    constructor
    · calc (∑ Q ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin 25))).filter
              (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card)
          = ∑ Q ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin 25))).filter
              (fun Q => Q0 ⊆ Q), ∑ B ∈ P, (if Q ⊆ B then 1 else 0) :=
            Finset.sum_congr rfl fun Q _ => Finset.card_filter _ _
        _ = ∑ B ∈ P, ∑ Q ∈ (Finset.powersetCard k
              (Finset.univ : Finset (Fin 25))).filter (fun Q => Q0 ⊆ Q),
              (if Q ⊆ B then 1 else 0) := Finset.sum_comm
        _ = ∑ B ∈ P, (if Q0 ⊆ B then
              Nat.choose (5 - Q0.card) (k - Q0.card) else 0) := by
            apply Finset.sum_congr rfl
            intro B hB
            by_cases hQ0B : Q0 ⊆ B
            · rw [if_pos hQ0B, ← Finset.card_filter]
              have hset : ((Finset.powersetCard k
                    (Finset.univ : Finset (Fin 25))).filter
                    (fun Q => Q0 ⊆ Q)).filter (fun Q => Q ⊆ B) =
                  (Finset.powersetCard k (Finset.univ : Finset (Fin 25))).filter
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
    · have hset : (Finset.powersetCard k (Finset.univ : Finset (Fin 25))).filter
            (fun Q => Q0 ⊆ Q) =
          (Finset.powersetCard k (Finset.univ : Finset (Fin 25))).filter
            (fun Q => Q0 ⊆ Q ∧ Q ⊆ Finset.univ) := by
        ext Q
        simp
      rw [hset, hcount k Q0 Finset.univ hm (Finset.subset_univ Q0),
        Finset.card_univ, Fintype.card_fin]
  have hdeg : ∀ Q0 : Finset (Fin 25), Q0.card ≤ 3 →
      Nat.choose (5 - Q0.card) (4 - Q0.card) * (P.filter fun B => Q0 ⊆ B).card ≤
        Nat.choose (25 - Q0.card) (4 - Q0.card) := by
    intro Q0 hm
    obtain ⟨hsumS, hScard⟩ := hgen Q0 4 hm (by omega) (le_refl 4)
    have hle : (∑ Q ∈ (Finset.powersetCard 4 (Finset.univ : Finset (Fin 25))).filter
            (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) ≤
          ((Finset.powersetCard 4 (Finset.univ : Finset (Fin 25))).filter
            (fun Q => Q0 ⊆ Q)).card := by
      calc (∑ Q ∈ (Finset.powersetCard 4 (Finset.univ : Finset (Fin 25))).filter
              (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card)
          ≤ ∑ _Q ∈ (Finset.powersetCard 4 (Finset.univ : Finset (Fin 25))).filter
              (fun Q => Q0 ⊆ Q), 1 :=
            Finset.sum_le_sum fun Q hQ => hquad Q
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2
        _ = ((Finset.powersetCard 4 (Finset.univ : Finset (Fin 25))).filter
              (fun Q => Q0 ⊆ Q)).card := by
            simp
    rw [hsumS, hScard] at hle
    exact hle
  have hbound : P.card ≤ 2530 := by
    have h := hdeg ∅ (by simp)
    have hdeg0 : (P.filter fun B => (∅ : Finset (Fin 25)) ⊆ B).card = P.card := by
      simp
    rw [hdeg0] at h
    simp only [Finset.card_empty] at h
    rw [show Nat.choose (5 - 0) (4 - 0) = 5 from by decide,
      show Nat.choose (25 - 0) (4 - 0) = 12650 from by decide] at h
    omega
  have hgenlink : ∀ (Q : Finset (Fin 25)) (r : Finset (Fin 25) → Prop)
      [DecidablePred r], Q.card ≤ 10 →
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
  have hmode : ∀ Q T : Finset (Fin 25), Q.card ≤ 10 →
      ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card =
        (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧
      (∀ B ∈ (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q,
        B.card = 5 - Q.card ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧
      (∀ B ∈ (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q,
        ∀ C ∈ (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q,
        B ≠ C → (B ∩ C).card ≤ 3 - Q.card) := by
    intro Q T hQ
    have h := hgenlink Q (fun B => ∀ z ∈ T, z ∉ B) hQ
    refine ⟨h.1, ?_, h.2.2⟩
    intro B hB
    have hh := h.2.1 B hB
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
    have hcond := (Finset.mem_filter.mp hD).2.2
    refine ⟨hh.1, ?_⟩
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hh.2 z hz
    · exact fun hzDQ => hcond z hz (Finset.mem_sdiff.mp hzDQ).1
  refine ⟨hbound, hquad, ?_⟩
  intro x y z w u v s r t q p o d c b e g f n m k j a h i hxy hxz hxw hxu hxv hxs hxr hxt hxq hxp hxo hxd hxc hxb hxe hxg hxf hxn hxm hxk hxj hxa hxh hxi hyz hyw hyu hyv hys hyr hyt hyq hyp hyo hyd hyc hyb hye hyg hyf hyn hym hyk hyj hya hyh hyi hzw hzu hzv hzs hzr hzt hzq hzp hzo hzd hzc hzb hze hzg hzf hzn hzm hzk hzj hza hzh hzi hwu hwv hws hwr hwt hwq hwp hwo hwd hwc hwb hwe hwg hwf hwn hwm hwk hwj hwa hwh hwi huv hus hur hut huq hup huo hud huc hub hue hug huf hun hum huk huj hua huh hui hvs hvr hvt hvq hvp hvo hvd hvc hvb hve hvg hvf hvn hvm hvk hvj hva hvh hvi hsr hst hsq hsp hso hsd hsc hsb hse hsg hsf hsn hsm hsk hsj hsa hsh hsi hrt hrq hrp hro hrd hrc hrb hre hrg hrf hrn hrm hrk hrj hra hrh hri htq htp hto htd htc htb hte htg htf htn htm htk htj hta hth hti hqp hqo hqd hqc hqb hqe hqg hqf hqn hqm hqk hqj hqa hqh hqi hpo hpd hpc hpb hpe hpg hpf hpn hpm hpk hpj hpa hph hpi hod hoc hob hoe hog hof hon hom hok hoj hoa hoh hoi hdc hdb hde hdg hdf hdn hdm hdk hdj hda hdh hdi hcb hce hcg hcf hcn hcm hck hcj hca hch hci hbe hbg hbf hbn hbm hbk hbj hba hbh hbi heg hef hen hem hek hej hea heh hei hgf hgn hgm hgk hgj hga hgh hgi hfn hfm hfk hfj hfa hfh hfi hnm hnk hnj hna hnh hni hmk hmj hma hmh hmi hkj hka hkh hki hja hjh hji hah hai hhi
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hQc : ({x, j, a} : Finset (Fin 25)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hxj, hxa⟩), Finset.card_pair hja]
    have h := hmode {x, j, a} {y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, h, i} (by omega)
    clear hxy hxz hxw hxu hxv hxs hxr hxt hxq hxp hxo hxd hxc hxb hxe hxg hxf hxn hxm hxk hxj hxa hxh hxi hyz hyw hyu hyv hys hyr hyt hyq hyp hyo hyd hyc hyb hye hyg hyf hyn hym hyk hyj hya hyh hyi hzw hzu hzv hzs hzr hzt hzq hzp hzo hzd hzc hzb hze hzg hzf hzn hzm hzk hzj hza hzh hzi hwu hwv hws hwr hwt hwq hwp hwo hwd hwc hwb hwe hwg hwf hwn hwm hwk hwj hwa hwh hwi huv hus hur hut huq hup huo hud huc hub hue hug huf hun hum huk huj hua huh hui hvs hvr hvt hvq hvp hvo hvd hvc hvb hve hvg hvf hvn hvm hvk hvj hva hvh hvi hsr hst hsq hsp hso hsd hsc hsb hse hsg hsf hsn hsm hsk hsj hsa hsh hsi hrt hrq hrp hro hrd hrc hrb hre hrg hrf hrn hrm hrk hrj hra hrh hri htq htp hto htd htc htb hte htg htf htn htm htk htj hta hth hti hqp hqo hqd hqc hqb hqe hqg hqf hqn hqm hqk hqj hqa hqh hqi hpo hpd hpc hpb hpe hpg hpf hpn hpm hpk hpj hpa hph hpi hod hoc hob hoe hog hof hon hom hok hoj hoa hoh hoi hdc hdb hde hdg hdf hdn hdm hdk hdj hda hdh hdi hcb hce hcg hcf hcn hcm hck hcj hca hch hci hbe hbg hbf hbn hbm hbk hbj hba hbh hbi heg hef hen hem hek hej hea heh hei hgf hgn hgm hgk hgj hga hgh hgi hfn hfm hfk hfj hfa hfh hfi hnm hnk hnj hna hnh hni hmk hmj hma hmh hmi hkj hka hkh hki hja hjh hji hah hai hhi
    constructor
    · exact h.1
    constructor
    · intro B hB
      have hh := h.2.1 B hB
      refine ⟨by omega, ?_⟩
      intro l hz
      apply hh.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))))))))))))))))))
    · intro B hB C hC hBC
      have hh := h.2.2 B hB C hC hBC
      omega
  · have hQc : ({o} : Finset (Fin 25)).card = 1 := Finset.card_singleton _
    have h := hmode {o} {x, y, z, w, u, v, s, r, t, q, p, d, c, b, e, g, f, n, m, k, j, a, h, i} (by omega)
    clear hxy hxz hxw hxu hxv hxs hxr hxt hxq hxp hxo hxd hxc hxb hxe hxg hxf hxn hxm hxk hxj hxa hxh hxi hyz hyw hyu hyv hys hyr hyt hyq hyp hyo hyd hyc hyb hye hyg hyf hyn hym hyk hyj hya hyh hyi hzw hzu hzv hzs hzr hzt hzq hzp hzo hzd hzc hzb hze hzg hzf hzn hzm hzk hzj hza hzh hzi hwu hwv hws hwr hwt hwq hwp hwo hwd hwc hwb hwe hwg hwf hwn hwm hwk hwj hwa hwh hwi huv hus hur hut huq hup huo hud huc hub hue hug huf hun hum huk huj hua huh hui hvs hvr hvt hvq hvp hvo hvd hvc hvb hve hvg hvf hvn hvm hvk hvj hva hvh hvi hsr hst hsq hsp hso hsd hsc hsb hse hsg hsf hsn hsm hsk hsj hsa hsh hsi hrt hrq hrp hro hrd hrc hrb hre hrg hrf hrn hrm hrk hrj hra hrh hri htq htp hto htd htc htb hte htg htf htn htm htk htj hta hth hti hqp hqo hqd hqc hqb hqe hqg hqf hqn hqm hqk hqj hqa hqh hqi hpo hpd hpc hpb hpe hpg hpf hpn hpm hpk hpj hpa hph hpi hod hoc hob hoe hog hof hon hom hok hoj hoa hoh hoi hdc hdb hde hdg hdf hdn hdm hdk hdj hda hdh hdi hcb hce hcg hcf hcn hcm hck hcj hca hch hci hbe hbg hbf hbn hbm hbk hbj hba hbh hbi heg hef hen hem hek hej hea heh hei hgf hgn hgm hgk hgj hga hgh hgi hfn hfm hfk hfj hfa hfh hfi hnm hnk hnj hna hnh hni hmk hmj hma hmh hmi hkj hka hkh hki hja hjh hji hah hai hhi
    constructor
    · exact h.1
    constructor
    · intro B hB
      have hh := h.2.1 B hB
      refine ⟨by omega, ?_⟩
      intro l hz
      apply hh.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))))))))))))))))))))
    · intro B hB C hC hBC
      have hh := h.2.2 B hB C hC hBC
      omega
  · have hQc : ({z, u, r, p} : Finset (Fin 25)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hzu, hzr, hzp⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hur, hup⟩), Finset.card_pair hrp]
    have h := hmode {z, u, r, p} {x, y, w, v, s, t, q, o, d, c, b, e, g, f, n, m, k, j, a, h, i} (by omega)
    clear hxy hxz hxw hxu hxv hxs hxr hxt hxq hxp hxo hxd hxc hxb hxe hxg hxf hxn hxm hxk hxj hxa hxh hxi hyz hyw hyu hyv hys hyr hyt hyq hyp hyo hyd hyc hyb hye hyg hyf hyn hym hyk hyj hya hyh hyi hzw hzu hzv hzs hzr hzt hzq hzp hzo hzd hzc hzb hze hzg hzf hzn hzm hzk hzj hza hzh hzi hwu hwv hws hwr hwt hwq hwp hwo hwd hwc hwb hwe hwg hwf hwn hwm hwk hwj hwa hwh hwi huv hus hur hut huq hup huo hud huc hub hue hug huf hun hum huk huj hua huh hui hvs hvr hvt hvq hvp hvo hvd hvc hvb hve hvg hvf hvn hvm hvk hvj hva hvh hvi hsr hst hsq hsp hso hsd hsc hsb hse hsg hsf hsn hsm hsk hsj hsa hsh hsi hrt hrq hrp hro hrd hrc hrb hre hrg hrf hrn hrm hrk hrj hra hrh hri htq htp hto htd htc htb hte htg htf htn htm htk htj hta hth hti hqp hqo hqd hqc hqb hqe hqg hqf hqn hqm hqk hqj hqa hqh hqi hpo hpd hpc hpb hpe hpg hpf hpn hpm hpk hpj hpa hph hpi hod hoc hob hoe hog hof hon hom hok hoj hoa hoh hoi hdc hdb hde hdg hdf hdn hdm hdk hdj hda hdh hdi hcb hce hcg hcf hcn hcm hck hcj hca hch hci hbe hbg hbf hbn hbm hbk hbj hba hbh hbi heg hef hen hem hek hej hea heh hei hgf hgn hgm hgk hgj hga hgh hgi hfn hfm hfk hfj hfa hfh hfi hnm hnk hnj hna hnh hni hmk hmj hma hmh hmi hkj hka hkh hki hja hjh hji hah hai hhi
    constructor
    · exact h.1
    constructor
    · intro B hB
      have hh := h.2.1 B hB
      refine ⟨by omega, ?_⟩
      intro l hz
      apply hh.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))))))))))))))))))
    · intro B hB C hC hBC
      have hh := h.2.2 B hB C hC hBC
      omega
  · have hQc : ({v, n} : Finset (Fin 25)).card = 2 := Finset.card_pair hvn
    have h := hmode {v, n} {x, y, z, w, u, s, r, t, q, p, o, d, c, b, e, g, f, m, k, j, a, h, i} (by omega)
    clear hxy hxz hxw hxu hxv hxs hxr hxt hxq hxp hxo hxd hxc hxb hxe hxg hxf hxn hxm hxk hxj hxa hxh hxi hyz hyw hyu hyv hys hyr hyt hyq hyp hyo hyd hyc hyb hye hyg hyf hyn hym hyk hyj hya hyh hyi hzw hzu hzv hzs hzr hzt hzq hzp hzo hzd hzc hzb hze hzg hzf hzn hzm hzk hzj hza hzh hzi hwu hwv hws hwr hwt hwq hwp hwo hwd hwc hwb hwe hwg hwf hwn hwm hwk hwj hwa hwh hwi huv hus hur hut huq hup huo hud huc hub hue hug huf hun hum huk huj hua huh hui hvs hvr hvt hvq hvp hvo hvd hvc hvb hve hvg hvf hvn hvm hvk hvj hva hvh hvi hsr hst hsq hsp hso hsd hsc hsb hse hsg hsf hsn hsm hsk hsj hsa hsh hsi hrt hrq hrp hro hrd hrc hrb hre hrg hrf hrn hrm hrk hrj hra hrh hri htq htp hto htd htc htb hte htg htf htn htm htk htj hta hth hti hqp hqo hqd hqc hqb hqe hqg hqf hqn hqm hqk hqj hqa hqh hqi hpo hpd hpc hpb hpe hpg hpf hpn hpm hpk hpj hpa hph hpi hod hoc hob hoe hog hof hon hom hok hoj hoa hoh hoi hdc hdb hde hdg hdf hdn hdm hdk hdj hda hdh hdi hcb hce hcg hcf hcn hcm hck hcj hca hch hci hbe hbg hbf hbn hbm hbk hbj hba hbh hbi heg hef hen hem hek hej hea heh hei hgf hgn hgm hgk hgj hga hgh hgi hfn hfm hfk hfj hfa hfh hfi hnm hnk hnj hna hnh hni hmk hmj hma hmh hmi hkj hka hkh hki hja hjh hji hah hai hhi
    constructor
    · exact h.1
    constructor
    · intro B hB
      have hh := h.2.1 B hB
      refine ⟨by omega, ?_⟩
      intro l hz
      apply hh.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))))))))))))))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))))))))))))))))))))
    · intro B hB C hC hBC
      have hh := h.2.2 B hB C hC hBC
      omega
