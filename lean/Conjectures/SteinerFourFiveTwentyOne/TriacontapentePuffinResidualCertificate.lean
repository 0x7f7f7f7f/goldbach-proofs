import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.TriacontapentePuffinResidualCertificate : (∀ P : Finset (Finset (Fin 35)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 10472 ∧ (∀ Q, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ ∀ x y z w u v s r t q p o d c b e g f n m k j a h i A D E F G H I J K L : Fin 35, List.Nodup [x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K,L] → (((P.filter fun B => {u,J} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,K,L} : Finset (Fin 35)), l ∉ B).image fun B => B \ {u,J}).card = (P.filter fun B => {u,J} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,K,L} : Finset (Fin 35)), l ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {u,J} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,K,L} : Finset (Fin 35)), l ∉ B).image fun B => B \ {u,J}), B.card = 3 ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K,L} : Finset (Fin 35)), l ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {u,J} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,K,L} : Finset (Fin 35)), l ∉ B).image fun B => B \ {u,J}), ∀ C ∈ ((P.filter fun B => {u,J} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,K,L} : Finset (Fin 35)), l ∉ B).image fun B => B \ {u,J}), B ≠ C → (B ∩ C).card ≤ 1)) ∧ (((P.filter fun B => {p} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K,L} : Finset (Fin 35)), l ∉ B).image fun B => B \ {p}).card = (P.filter fun B => {p} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K,L} : Finset (Fin 35)), l ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {p} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K,L} : Finset (Fin 35)), l ∉ B).image fun B => B \ {p}), B.card = 4 ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K,L} : Finset (Fin 35)), l ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {p} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K,L} : Finset (Fin 35)), l ∉ B).image fun B => B \ {p}), ∀ C ∈ ((P.filter fun B => {p} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K,L} : Finset (Fin 35)), l ∉ B).image fun B => B \ {p}), B ≠ C → (B ∩ C).card ≤ 2)) ∧ (((P.filter fun B => {f,k,L} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,n,m,j,a,h,i,A,D,E,F,G,H,I,J,K} : Finset (Fin 35)), l ∉ B).image fun B => B \ {f,k,L}).card = (P.filter fun B => {f,k,L} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,n,m,j,a,h,i,A,D,E,F,G,H,I,J,K} : Finset (Fin 35)), l ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {f,k,L} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,n,m,j,a,h,i,A,D,E,F,G,H,I,J,K} : Finset (Fin 35)), l ∉ B).image fun B => B \ {f,k,L}), B.card = 2 ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K,L} : Finset (Fin 35)), l ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {f,k,L} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,n,m,j,a,h,i,A,D,E,F,G,H,I,J,K} : Finset (Fin 35)), l ∉ B).image fun B => B \ {f,k,L}), ∀ C ∈ ((P.filter fun B => {f,k,L} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,n,m,j,a,h,i,A,D,E,F,G,H,I,J,K} : Finset (Fin 35)), l ∉ B).image fun B => B \ {f,k,L}), B ≠ C → (B ∩ C).card ≤ 0))) := by
  -- Counting as in my arbitrary-universe residual certificate.
  intro P size sep
  have unique (Q : Finset (Fin 35)) (hq : Q.card = 4)
      (B : Finset (Fin 35)) (hb : B ∈ P) (C : Finset (Fin 35)) (hc : C ∈ P)
      (hs : Q ⊆ B) (hs' : Q ⊆ C) : B = C := by
    by_contra h
    have := Finset.card_le_card (Finset.subset_inter hs hs')
    have := sep B hb C hc h
    omega
  refine ⟨?_, ?_, ?_⟩
  · change P.card ≤ Nat.choose 35 4 / 5
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
    have hd : (P : Set (Finset (Fin 35))).PairwiseDisjoint (fun B => B.powersetCard 4) := by
      intro B hb C hc h
      apply Finset.disjoint_left.mpr
      intro Q hQ hQ'
      exact h (unique Q (Finset.mem_powersetCard.mp hQ).2 B hb C hc
        (Finset.mem_powersetCard.mp hQ).1 (Finset.mem_powersetCard.mp hQ').1)
    have hs : P.biUnion (fun B => B.powersetCard 4) ⊆
        (Finset.univ : Finset (Fin 35)).powersetCard 4 := by
      intro Q hQ
      obtain ⟨B, _, hb⟩ := Finset.mem_biUnion.mp hQ
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hb).2⟩
    have hsum : (∑ B ∈ P, (B.powersetCard 4).card) = ∑ _B ∈ P, 5 := by
      apply Finset.sum_congr rfl
      intro B hb
      rw [Finset.card_powersetCard, size B hb]
      decide
    have h := Finset.card_le_card hs
    rw [Finset.card_biUnion hd, hsum, Finset.card_powersetCard] at h
    simpa using h
  · intro Q hq
    apply Finset.card_le_one.mpr
    intro B hb C hc
    rw [Finset.mem_filter] at hb hc
    exact unique Q hq B hb.1 C hc.1 hb.2 hc.2
  · intro x y z w u v s r t q p o d c b e g f n m k j a h i A D E F G H I J K L hnodup
    have full : ([x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K,L] : List (Fin 35)).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnodup, Fintype.card_fin]
      rfl
    have vanish (R D' : Finset (Fin 35)) (hR : R.card < 5)
        (hc : R ∪ D' = Finset.univ) :
        (P.filter fun B => R ⊆ B ∧ ∀ l ∈ D', l ∉ B) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hb
      obtain ⟨hB, _, hd⟩ := Finset.mem_filter.mp hb
      have hs : B ⊆ R := by
        intro z' hz
        have hz' : z' ∈ R ∪ D' := hc.symm ▸ Finset.mem_univ _
        exact (Finset.mem_union.mp hz').resolve_right fun hn => hd _ hn hz
      exact hR.not_ge ((size B hB) ▸ Finset.card_le_card hs)
    have null0 := vanish {u,J} {x,y,z,w,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,K,L}
      (by
        have cc := List.toFinset_card_le ([u,J] : List (Fin 35))
        simp at cc
        exact lt_of_le_of_lt cc (by norm_num))
      (by
        rw [← full]
        ext z'
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
        apply Iff.of_eq
        ac_rfl)
    have null1 := vanish {p} {x,y,z,w,u,v,s,r,t,q,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K,L}
      (by simp)
      (by
        rw [← full]
        ext z'
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
        apply Iff.of_eq
        ac_rfl)
    have null2 := vanish {f,k,L} {x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,n,m,j,a,h,i,A,D,E,F,G,H,I,J,K}
      (by
        have cc := List.toFinset_card_le ([f,k,L] : List (Fin 35))
        simp at cc
        exact lt_of_le_of_lt cc (by norm_num))
      (by
        rw [← full]
        ext z'
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
        apply Iff.of_eq
        ac_rfl)
    simp only [null0, null1, null2, Finset.image_empty, Finset.notMem_empty, false_implies, forall_const, and_true, eq_self]
