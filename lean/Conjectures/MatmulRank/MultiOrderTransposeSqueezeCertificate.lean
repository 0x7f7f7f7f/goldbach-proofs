import Mathlib

theorem Conjectures.MatmulRank.MultiOrderTransposeSqueezeCertificate : (∀ (R : Type) [CommRing R], (∃ (U V W : (Fin 7 × Fin 7) → (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → R), Fintype.card (Fin 7 × Fin 7) = 49 ∧ Fintype.card (Fin 2 × Fin 2) = 4 ∧ ∀ (i i' j j' k k' : Fin 2 × Fin 2), (∑ q : Fin 7 × Fin 7, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) ∧ (∃ (U V W : (Fin 7 × (Fin 3 × Fin 3 × Fin 3)) → (Fin 2 × Fin 3) → (Fin 2 × Fin 3) → R), Fintype.card (Fin 7 × (Fin 3 × Fin 3 × Fin 3)) = 189 ∧ Fintype.card (Fin 2 × Fin 3) = 6 ∧ ∀ (i i' j j' k k' : Fin 2 × Fin 3), (∑ q : Fin 7 × (Fin 3 × Fin 3 × Fin 3), U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) ∧ (∃ (U V W : ((Fin 7 × Fin 7) × Fin 7) → ((Fin 2 × Fin 2) × Fin 2) → ((Fin 2 × Fin 2) × Fin 2) → R), Fintype.card ((Fin 7 × Fin 7) × Fin 7) = 343 ∧ Fintype.card ((Fin 2 × Fin 2) × Fin 2) = 8 ∧ ∀ (i i' j j' k k' : (Fin 2 × Fin 2) × Fin 2), (∑ q : (Fin 7 × Fin 7) × Fin 7, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) ∧ (∃ (U V W : ((Fin 7 × Fin 7) × (Fin 3 × Fin 3 × Fin 3)) → ((Fin 2 × Fin 2) × Fin 3) → ((Fin 2 × Fin 2) × Fin 3) → R), Fintype.card ((Fin 7 × Fin 7) × (Fin 3 × Fin 3 × Fin 3)) = 1323 ∧ Fintype.card ((Fin 2 × Fin 2) × Fin 3) = 12 ∧ ∀ (i i' j j' k k' : (Fin 2 × Fin 2) × Fin 3), (∑ q : (Fin 7 × Fin 7) × (Fin 3 × Fin 3 × Fin 3), U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) ∧ (∃ (U V W : (((Fin 7 × Fin 7) × Fin 7) × Fin 7) → (((Fin 2 × Fin 2) × Fin 2) × Fin 2) → (((Fin 2 × Fin 2) × Fin 2) × Fin 2) → R), Fintype.card (((Fin 7 × Fin 7) × Fin 7) × Fin 7) = 2401 ∧ Fintype.card (((Fin 2 × Fin 2) × Fin 2) × Fin 2) = 16 ∧ ∀ (i i' j j' k k' : ((Fin 2 × Fin 2) × Fin 2) × Fin 2), (∑ q : ((Fin 7 × Fin 7) × Fin 7) × Fin 7, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) ∧ 49 < 64 ∧ 189 < 216 ∧ 343 < 512 ∧ 1323 < 1728 ∧ 2401 < 4096 ∧ 16 ≤ 49 ∧ 36 ≤ 189 ∧ 64 ≤ 343 ∧ 144 ≤ 1323 ∧ 256 ≤ 2401) ∧ (∀ (𝕜 : Type) [Field 𝕜], ∀ (n r : ℕ), 0 < n → ∀ (U V W : Fin r → Fin n → Fin n → 𝕜), (∀ (i i' j j' k k' : Fin n), (∑ q : Fin r, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) → n * n ≤ r) ∧ (∀ (R : Type) [CommRing R], ∀ (n r : ℕ), (∃ (U V W : Fin r → Fin n → Fin n → R), ∀ (i i' j j' k k' : Fin n), (∑ q : Fin r, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) → ∃ (U V W : Fin r → Fin n → Fin n → R), ∀ (i i' j j' k k' : Fin n), (∑ q : Fin r, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _
    obtain ⟨U2, V2, W2, h2⟩ : ∃ (U V W : Fin 7 → Fin 2 → Fin 2 → R),
        ∀ (i i' j j' k k' : Fin 2), (∑ q : Fin 7, U q i j * V q j' k * W q i' k') =
          if i = i' ∧ j = j' ∧ k = k' then 1 else 0 :=
      ⟨fun q i j => if (q = 0 ∧ i = 0 ∧ j = 0) ∨ (q = 0 ∧ i = 1 ∧ j = 1) ∨ (q = 1 ∧ i = 1 ∧ j = 0) ∨ (q = 1 ∧ i = 1 ∧ j = 1) ∨ (q = 2 ∧ i = 0 ∧ j = 0) ∨ (q = 3 ∧ i = 1 ∧ j = 1) ∨ (q = 4 ∧ i = 0 ∧ j = 0) ∨ (q = 4 ∧ i = 0 ∧ j = 1) ∨ (q = 5 ∧ i = 1 ∧ j = 0) ∨ (q = 6 ∧ i = 0 ∧ j = 1) then 1 else if (q = 5 ∧ i = 0 ∧ j = 0) ∨ (q = 6 ∧ i = 1 ∧ j = 1) then -1 else 0, fun q i j => if (q = 0 ∧ i = 0 ∧ j = 0) ∨ (q = 0 ∧ i = 1 ∧ j = 1) ∨ (q = 1 ∧ i = 0 ∧ j = 0) ∨ (q = 2 ∧ i = 0 ∧ j = 1) ∨ (q = 3 ∧ i = 1 ∧ j = 0) ∨ (q = 4 ∧ i = 1 ∧ j = 1) ∨ (q = 5 ∧ i = 0 ∧ j = 0) ∨ (q = 5 ∧ i = 0 ∧ j = 1) ∨ (q = 6 ∧ i = 1 ∧ j = 0) ∨ (q = 6 ∧ i = 1 ∧ j = 1) then 1 else if (q = 2 ∧ i = 1 ∧ j = 1) ∨ (q = 3 ∧ i = 0 ∧ j = 0) then -1 else 0, fun q i j => if (q = 0 ∧ i = 0 ∧ j = 0) ∨ (q = 0 ∧ i = 1 ∧ j = 1) ∨ (q = 1 ∧ i = 1 ∧ j = 0) ∨ (q = 2 ∧ i = 0 ∧ j = 1) ∨ (q = 2 ∧ i = 1 ∧ j = 1) ∨ (q = 3 ∧ i = 0 ∧ j = 0) ∨ (q = 3 ∧ i = 1 ∧ j = 0) ∨ (q = 4 ∧ i = 0 ∧ j = 1) ∨ (q = 5 ∧ i = 1 ∧ j = 1) ∨ (q = 6 ∧ i = 0 ∧ j = 0) then 1 else if (q = 1 ∧ i = 1 ∧ j = 1) ∨ (q = 4 ∧ i = 0 ∧ j = 0) then -1 else 0, by
        intro i i' j j' k k'
        fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
          fin_cases k <;> fin_cases k' <;>
          simp (config := {decide := true}) [Fin.sum_univ_seven]⟩
    have hnaive : ∀ (α : Type) [Fintype α] [DecidableEq α],
        ∃ (U V W : (α × α × α) → α → α → R),
        ∀ (i i' j j' k k' : α), (∑ q : α × α × α, U q i j * V q j' k * W q i' k') =
          if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
      intro α _ _
      refine ⟨fun q i j => if q.1 = i ∧ q.2.1 = j then 1 else 0,
        fun q j k => if q.2.1 = j ∧ q.2.2 = k then 1 else 0,
        fun q i k => if q.1 = i ∧ q.2.2 = k then 1 else 0, ?_⟩
      intro i i' j j' k k'
      have hsingle : (∑ q : α × α × α,
            (if q.1 = i ∧ q.2.1 = j then (1 : R) else 0) *
            (if q.2.1 = j' ∧ q.2.2 = k then 1 else 0) *
            (if q.1 = i' ∧ q.2.2 = k' then 1 else 0)) =
          (if (i, j, k).1 = i ∧ (i, j, k).2.1 = j then (1 : R) else 0) *
          (if (i, j, k).2.1 = j' ∧ (i, j, k).2.2 = k then 1 else 0) *
          (if (i, j, k).1 = i' ∧ (i, j, k).2.2 = k' then 1 else 0) := by
        apply Finset.sum_eq_single (i, j, k)
        · intro q _ hq
          by_cases h1 : q.1 = i ∧ q.2.1 = j
          · by_cases h2' : q.2.1 = j' ∧ q.2.2 = k
            · by_cases h3 : q.1 = i' ∧ q.2.2 = k'
              · exact absurd (Prod.ext h1.1 (Prod.ext h1.2 h2'.2)) hq
              · simp [ite_eq_right h3]
            · simp [ite_eq_right h2']
          · simp [ite_eq_right h1]
        · intro hmem
          exact absurd (Finset.mem_univ (i, j, k)) hmem
      rw [hsingle]
      by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
        simp [hi, hj, hk]
    have hprod : ∀ (α β ρ σ : Type) [DecidableEq α] [DecidableEq β] [Fintype ρ] [Fintype σ]
        (U1 V1 W1 : ρ → α → α → R) (U2' V2' W2' : σ → β → β → R),
        (∀ (i i' j j' k k' : α), (∑ q : ρ, U1 q i j * V1 q j' k * W1 q i' k') =
          if i = i' ∧ j = j' ∧ k = k' then 1 else 0) →
        (∀ (i i' j j' k k' : β), (∑ q : σ, U2' q i j * V2' q j' k * W2' q i' k') =
          if i = i' ∧ j = j' ∧ k = k' then 1 else 0) →
        ∃ (U V W : (ρ × σ) → (α × β) → (α × β) → R),
        ∀ (i i' j j' k k' : α × β), (∑ q : ρ × σ, U q i j * V q j' k * W q i' k') =
          if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
      intro α β ρ σ _ _ _ _ U1 V1 W1 U2' V2' W2' h1 h2'
      refine ⟨fun q i j => U1 q.1 i.1 j.1 * U2' q.2 i.2 j.2,
        fun q j k => V1 q.1 j.1 k.1 * V2' q.2 j.2 k.2,
        fun q i k => W1 q.1 i.1 k.1 * W2' q.2 i.2 k.2, ?_⟩
      intro i i' j j' k k'
      have hfact : (∑ q : ρ × σ,
            (U1 q.1 i.1 j.1 * U2' q.2 i.2 j.2) * (V1 q.1 j'.1 k.1 * V2' q.2 j'.2 k.2) *
              (W1 q.1 i'.1 k'.1 * W2' q.2 i'.2 k'.2)) =
          (∑ q : ρ, U1 q i.1 j.1 * V1 q j'.1 k.1 * W1 q i'.1 k'.1) *
          (∑ q : σ, U2' q i.2 j.2 * V2' q j'.2 k.2 * W2' q i'.2 k'.2) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro q1 _
        apply Finset.sum_congr rfl
        intro q2 _
        ring
      rw [hfact, h1 i.1 i'.1 j.1 j'.1 k.1 k'.1, h2' i.2 i'.2 j.2 j'.2 k.2 k'.2]
      by_cases ha : i.1 = i'.1 ∧ j.1 = j'.1 ∧ k.1 = k'.1 <;>
        by_cases hb : i.2 = i'.2 ∧ j.2 = j'.2 ∧ k.2 = k'.2 <;>
        simp [ha, hb, Prod.ext_iff, and_assoc, and_left_comm, and_comm]
    obtain ⟨U3, V3, W3, h3⟩ := hnaive (Fin 3)
    obtain ⟨U4, V4, W4, h4⟩ := hprod (Fin 2) (Fin 2) (Fin 7) (Fin 7)
      U2 V2 W2 U2 V2 W2 h2 h2
    obtain ⟨U6, V6, W6, h6⟩ := hprod (Fin 2) (Fin 3) (Fin 7) (Fin 3 × Fin 3 × Fin 3)
      U2 V2 W2 U3 V3 W3 h2 h3
    obtain ⟨U8, V8, W8, h8⟩ := hprod (Fin 2 × Fin 2) (Fin 2) (Fin 7 × Fin 7) (Fin 7)
      U4 V4 W4 U2 V2 W2 h4 h2
    obtain ⟨U12, V12, W12, h12⟩ := hprod (Fin 2 × Fin 2) (Fin 3) (Fin 7 × Fin 7)
      (Fin 3 × Fin 3 × Fin 3) U4 V4 W4 U3 V3 W3 h4 h3
    obtain ⟨U16, V16, W16, h16⟩ := hprod ((Fin 2 × Fin 2) × Fin 2) (Fin 2)
      ((Fin 7 × Fin 7) × Fin 7) (Fin 7) U8 V8 W8 U2 V2 W2 h8 h2
    exact ⟨⟨U4, V4, W4, by simp, by simp, h4⟩, ⟨U6, V6, W6, by simp, by simp, h6⟩,
      ⟨U8, V8, W8, by simp, by simp, h8⟩, ⟨U12, V12, W12, by simp, by simp, h12⟩,
      ⟨U16, V16, W16, by simp, by simp, h16⟩, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩
  · intro 𝕜 _ n r hn U V W hident
    set z : Fin n := ⟨0, hn⟩ with hz
    have hli : LinearIndependent 𝕜 (fun p : Fin n × Fin n => fun q : Fin r => W q p.1 p.2) := by
      rw [linearIndependent_iff']
      intro s c hsum p hp
      have hpoint : ∀ t : Fin r, (∑ q ∈ s, c q * W t q.1 q.2) = 0 := by
        intro t
        have ht := congrFun hsum t
        simpa [Finset.sum_apply, smul_eq_mul] using ht
      have hpair : (∑ t : Fin r, (U t p.1 z * V t z p.2) *
          (∑ q ∈ s, c q * W t q.1 q.2)) = 0 := by simp [hpoint]
      have hcalc : (∑ t : Fin r, (U t p.1 z * V t z p.2) *
            (∑ q ∈ s, c q * W t q.1 q.2)) = c p := by
        calc (∑ t : Fin r, (U t p.1 z * V t z p.2) * (∑ q ∈ s, c q * W t q.1 q.2))
            = ∑ t : Fin r, ∑ q ∈ s, (U t p.1 z * V t z p.2) * (c q * W t q.1 q.2) := by
              apply Finset.sum_congr rfl
              intro t _
              rw [Finset.mul_sum]
          _ = ∑ q ∈ s, ∑ t : Fin r, (U t p.1 z * V t z p.2) * (c q * W t q.1 q.2) :=
              Finset.sum_comm
          _ = ∑ q ∈ s, c q * (∑ t : Fin r, U t p.1 z * V t z p.2 * W t q.1 q.2) := by
              apply Finset.sum_congr rfl
              intro q _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro t _
              ring
          _ = ∑ q ∈ s, c q * (if p.1 = q.1 ∧ z = z ∧ p.2 = q.2 then (1 : 𝕜) else 0) := by
              apply Finset.sum_congr rfl
              intro q _
              rw [hident p.1 q.1 z z p.2 q.2]
          _ = c p * (if p.1 = p.1 ∧ z = z ∧ p.2 = p.2 then (1 : 𝕜) else 0) := by
              apply Finset.sum_eq_single p
              · intro q _ hqp
                have hcond : ¬ (p.1 = q.1 ∧ z = z ∧ p.2 = q.2) := by
                  intro hcond
                  apply hqp
                  exact Prod.ext hcond.1.symm hcond.2.2.symm
                rw [if_neg hcond, mul_zero]
              · intro hmem
                exact absurd hp hmem
          _ = c p := by simp
      rw [hcalc] at hpair
      exact hpair
    have hle := hli.fintype_card_le_finrank
    simp [Module.finrank_fintype_fun_eq_card] at hle
    exact hle
  · intro R _ n r h
    obtain ⟨U, V, W, hident⟩ := h
    refine ⟨fun q i j => V q j i, fun q j k => U q k j, fun q i k => W q k i, ?_⟩
    intro i i' j j' k k'
    have hsum : (∑ q : Fin r, V q j i * U q k j' * W q k' i') =
        ∑ q : Fin r, U q k j' * V q j i * W q k' i' :=
      Finset.sum_congr rfl fun q _ => by ring
    rw [hsum, hident k k' j' j i i']
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
      simp [hi, hj, hk, eq_comm]
