import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.NineModeComplementResidualCertificate : (∀ (P : Finset (Finset _)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 1197 ∧ (∀ Q : Finset _, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ (∀ Q T : Finset (Fin 21), Q.card = 0 → T.card = 12 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 5 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 3) ∧ (Q ∪ T).card = 12) ∧ (∀ Q T : Finset (Fin 21), Q.card = 1 → T.card = 12 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 4 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 2) ∧ (Q ∪ T).card = 13) ∧ (∀ Q T : Finset (Fin 21), Q.card = 2 → T.card = 12 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 3 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 1) ∧ (Q ∪ T).card = 14) ∧ (∀ Q T : Finset (Fin 21), Q.card = 3 → T.card = 12 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 2 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 0) ∧ (Q ∪ T).card = 15) ∧ (∀ Q T : Finset (Fin 21), Q.card = 4 → T.card = 12 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 1 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 0) ∧ (Q ∪ T).card = 16) ∧ (∀ Q T : Finset (Fin 21), Q.card = 5 → T.card = 12 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 0 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 0) ∧ (Q ∪ T).card = 17) ∧ (∀ Q T : Finset (Fin 21), Q.card = 6 → T.card = 12 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 0 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 0) ∧ (Q ∪ T).card = 18) ∧ (∀ Q T : Finset (Fin 21), Q.card = 7 → T.card = 12 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 0 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 0) ∧ (Q ∪ T).card = 19) ∧ (∀ Q T : Finset (Fin 21), Q.card = 8 → T.card = 12 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 0 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 0) ∧ (Q ∪ T).card = 20)) := by
  intro P hs hi
  have single : ∀ Q : Finset (Fin 21), Q.card = 4 →
      (P.filter fun B => Q ⊆ B).card ≤ 1 := by
    intro Q hQ
    apply Finset.card_le_one.mpr
    intro B hb C hc
    obtain ⟨hb,hu⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc,hv⟩ := Finset.mem_filter.mp hc
    by_contra hn
    have h := Finset.card_le_card (Finset.subset_inter hu hv)
    have := hi B hb C hc hn
    omega
  have total : P.card ≤ 1197 := by
    let F := (Finset.univ : Finset (Fin 21)).powersetCard 4
    have h : P.card * 5 ≤ F.card := by
      calc
        _ = ∑ B ∈ P, ∑ Q ∈ F, if Q ⊆ B then 1 else 0 := by
          rw [← smul_eq_mul,←Finset.sum_const]
          refine Finset.sum_congr rfl fun B hb => ?_
          have he : F.filter (fun Q => Q ⊆ B) = B.powersetCard 4 := by
            ext Q
            simp [F,Finset.mem_powersetCard,and_comm]
          rw [←Finset.sum_filter,he,Finset.sum_const,smul_eq_mul,mul_one,
            Finset.card_powersetCard,hs B hb]
          decide
        _ ≤ ∑ _Q ∈ F, 1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun Q hQ => ?_
          rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
          exact single Q (Finset.mem_powersetCard.mp hQ).2
        _ = _ := by simp
    have hf : F.card = 5985 := by
      rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
      decide
    omega
  have unit : ∀ (d : ℕ) (Q T : Finset (Fin 21)), Q.card = d → T.card = 12 → Disjoint Q T →
      let G := P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B
      let S := G.image fun B => B \ Q
      S.card = G.card ∧ (∀ B ∈ S, B.card = 5-d ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧
      (∀ B ∈ S, ∀ C ∈ S, B ≠ C → (B ∩ C).card ≤ 3-d) ∧ (Q ∪ T).card = d+12 := by
    intro d Q T hq ht hd G S
    refine ⟨Finset.card_image_of_injOn ?_,?_,?_,by rw [Finset.card_union_of_disjoint hd,hq,ht]⟩
    · intro B hb C hc he
      have hu := (Finset.mem_filter.mp hb).2.1
      have hv := (Finset.mem_filter.mp hc).2.1
      have h : B \ Q = C \ Q := he
      rw [←Finset.sdiff_union_of_subset hu,←Finset.sdiff_union_of_subset hv,h]
    · intro B hb
      obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hx,hu,hv⟩ := Finset.mem_filter.mp hX
      refine ⟨by rw [Finset.card_sdiff_of_subset hu,hs X hx,hq],?_⟩
      intro z hz hz'
      obtain ⟨hx',hy'⟩ := Finset.mem_sdiff.mp hz'
      exact (Finset.mem_union.mp hz).elim hy' (fun h => hv z h hx')
    · intro B hb C hc hn
      obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hx,hu,_⟩ := Finset.mem_filter.mp hX
      obtain ⟨hy,hv,_⟩ := Finset.mem_filter.mp hY
      have hl := hi X hx Y hy (fun h => hn (by rw [h]))
      have he : X \ Q ∩ (Y \ Q) = (X ∩ Y) \ Q := by
        ext z
        simp only [Finset.mem_inter,Finset.mem_sdiff]
        tauto
      rw [he,Finset.card_sdiff_of_subset (Finset.subset_inter hu hv),hq]
      omega
  exact ⟨total,single,unit 0,unit 1,unit 2,unit 3,unit 4,unit 5,unit 6,unit 7,unit 8⟩
