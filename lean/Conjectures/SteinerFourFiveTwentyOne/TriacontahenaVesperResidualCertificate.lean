import Mathlib

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
theorem Conjectures.SteinerFourFiveTwentyOne.TriacontahenaVesperResidualCertificate : (∀ P : Finset (Finset (Fin 31)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 6293 ∧ (∀ Q, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ ∀ x y z w u v s r t q p o d c b e g f n m k j a h i A D E F G H : Fin 31, List.Nodup [x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H] → (((P.filter fun B => {z,E} ⊆ B ∧ ∀ l ∈ ({x,y,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,F,G,H} : Finset (Fin 31)), l ∉ B).image fun B => B \ {z,E}).card = (P.filter fun B => {z,E} ⊆ B ∧ ∀ l ∈ ({x,y,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,F,G,H} : Finset (Fin 31)), l ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {z,E} ⊆ B ∧ ∀ l ∈ ({x,y,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,F,G,H} : Finset (Fin 31)), l ∉ B).image fun B => B \ {z,E}), B.card = 3 ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H} : Finset (Fin 31)), l ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {z,E} ⊆ B ∧ ∀ l ∈ ({x,y,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,F,G,H} : Finset (Fin 31)), l ∉ B).image fun B => B \ {z,E}), ∀ C ∈ ((P.filter fun B => {z,E} ⊆ B ∧ ∀ l ∈ ({x,y,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,F,G,H} : Finset (Fin 31)), l ∉ B).image fun B => B \ {z,E}), B ≠ C → (B ∩ C).card ≤ 1)) ∧ (((P.filter fun B => {p} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H} : Finset (Fin 31)), l ∉ B).image fun B => B \ {p}).card = (P.filter fun B => {p} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H} : Finset (Fin 31)), l ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {p} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H} : Finset (Fin 31)), l ∉ B).image fun B => B \ {p}), B.card = 4 ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H} : Finset (Fin 31)), l ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {p} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H} : Finset (Fin 31)), l ∉ B).image fun B => B \ {p}), ∀ C ∈ ((P.filter fun B => {p} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H} : Finset (Fin 31)), l ∉ B).image fun B => B \ {p}), B ≠ C → (B ∩ C).card ≤ 2)) ∧ (((P.filter fun B => {c,n,H} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,b,e,g,f,m,k,j,a,h,i,A,D,E,F,G} : Finset (Fin 31)), l ∉ B).image fun B => B \ {c,n,H}).card = (P.filter fun B => {c,n,H} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,b,e,g,f,m,k,j,a,h,i,A,D,E,F,G} : Finset (Fin 31)), l ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {c,n,H} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,b,e,g,f,m,k,j,a,h,i,A,D,E,F,G} : Finset (Fin 31)), l ∉ B).image fun B => B \ {c,n,H}), B.card = 2 ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H} : Finset (Fin 31)), l ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {c,n,H} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,b,e,g,f,m,k,j,a,h,i,A,D,E,F,G} : Finset (Fin 31)), l ∉ B).image fun B => B \ {c,n,H}), ∀ C ∈ ((P.filter fun B => {c,n,H} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,b,e,g,f,m,k,j,a,h,i,A,D,E,F,G} : Finset (Fin 31)), l ∉ B).image fun B => B \ {c,n,H}), B ≠ C → (B ∩ C).card ≤ 0))) := by
  intro P hcard hinter
  have hquad : ∀ Q : Finset (Fin 31), Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1 := by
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
  have hcount : ∀ (k : ℕ) (Q0 T : Finset (Fin 31)), Q0.card ≤ k → Q0 ⊆ T →
      ((Finset.powersetCard k (Finset.univ : Finset (Fin 31))).filter
        (fun Q => Q0 ⊆ Q ∧ Q ⊆ T)).card =
        Nat.choose (T.card - Q0.card) (k - Q0.card) := by
    intro k Q0 T hm hQ0T
    have hbij : ((Finset.powersetCard k (Finset.univ : Finset (Fin 31))).filter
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
  have hgen : ∀ (Q0 : Finset (Fin 31)) (k : ℕ), Q0.card ≤ 3 → Q0.card ≤ k → k ≤ 4 →
      (∑ Q ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin 31))).filter
          (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) =
        Nat.choose (5 - Q0.card) (k - Q0.card) * (P.filter fun B => Q0 ⊆ B).card ∧
      ((Finset.powersetCard k (Finset.univ : Finset (Fin 31))).filter
          (fun Q => Q0 ⊆ Q)).card =
        Nat.choose (31 - Q0.card) (k - Q0.card) := by
    intro Q0 k _ hm _
    constructor
    · calc (∑ Q ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin 31))).filter
              (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card)
          = ∑ Q ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin 31))).filter
              (fun Q => Q0 ⊆ Q), ∑ B ∈ P, (if Q ⊆ B then 1 else 0) :=
            Finset.sum_congr rfl fun Q _ => Finset.card_filter _ _
        _ = ∑ B ∈ P, ∑ Q ∈ (Finset.powersetCard k
              (Finset.univ : Finset (Fin 31))).filter (fun Q => Q0 ⊆ Q),
              (if Q ⊆ B then 1 else 0) := Finset.sum_comm
        _ = ∑ B ∈ P, (if Q0 ⊆ B then
              Nat.choose (5 - Q0.card) (k - Q0.card) else 0) := by
            apply Finset.sum_congr rfl
            intro B hB
            by_cases hQ0B : Q0 ⊆ B
            · rw [if_pos hQ0B, ← Finset.card_filter]
              have hset : ((Finset.powersetCard k
                    (Finset.univ : Finset (Fin 31))).filter
                    (fun Q => Q0 ⊆ Q)).filter (fun Q => Q ⊆ B) =
                  (Finset.powersetCard k (Finset.univ : Finset (Fin 31))).filter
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
    · have hset : (Finset.powersetCard k (Finset.univ : Finset (Fin 31))).filter
            (fun Q => Q0 ⊆ Q) =
          (Finset.powersetCard k (Finset.univ : Finset (Fin 31))).filter
            (fun Q => Q0 ⊆ Q ∧ Q ⊆ Finset.univ) := by
        ext Q
        simp
      rw [hset, hcount k Q0 Finset.univ hm (Finset.subset_univ Q0),
        Finset.card_univ, Fintype.card_fin]
  have hdeg : ∀ Q0 : Finset (Fin 31), Q0.card ≤ 3 →
      Nat.choose (5 - Q0.card) (4 - Q0.card) * (P.filter fun B => Q0 ⊆ B).card ≤
        Nat.choose (31 - Q0.card) (4 - Q0.card) := by
    intro Q0 hm
    obtain ⟨hsumS, hScard⟩ := hgen Q0 4 hm (by omega) (le_refl 4)
    have hle : (∑ Q ∈ (Finset.powersetCard 4 (Finset.univ : Finset (Fin 31))).filter
            (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) ≤
          ((Finset.powersetCard 4 (Finset.univ : Finset (Fin 31))).filter
            (fun Q => Q0 ⊆ Q)).card := by
      calc (∑ Q ∈ (Finset.powersetCard 4 (Finset.univ : Finset (Fin 31))).filter
              (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card)
          ≤ ∑ _Q ∈ (Finset.powersetCard 4 (Finset.univ : Finset (Fin 31))).filter
              (fun Q => Q0 ⊆ Q), 1 :=
            Finset.sum_le_sum fun Q hQ => hquad Q
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2
        _ = ((Finset.powersetCard 4 (Finset.univ : Finset (Fin 31))).filter
              (fun Q => Q0 ⊆ Q)).card := by
            simp
    rw [hsumS, hScard] at hle
    exact hle
  have hbound : P.card ≤ 6293 := by
    have h := hdeg ∅ (by simp)
    have hdeg0 : (P.filter fun B => (∅ : Finset (Fin 31)) ⊆ B).card = P.card := by
      simp
    rw [hdeg0] at h
    simp only [Finset.card_empty] at h
    rw [show Nat.choose (5 - 0) (4 - 0) = 5 from by decide,
      show Nat.choose (31 - 0) (4 - 0) = 31465 from by decide +kernel] at h
    omega
  have hgenlink : ∀ (Q : Finset (Fin 31)) (r : Finset (Fin 31) → Prop)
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
  refine ⟨hbound, hquad, ?_⟩
  intro x y z w u v s r t q p o d c b e g f n m k j a h i A D E F G H nd0
  have nd1 := (List.nodup_cons.mp nd0).2
  have nd2 := (List.nodup_cons.mp nd1).2
  have hzE : z ≠ E := by
    intro he
    apply (List.nodup_cons.mp nd2).1
    simp [he]
  have nd3 := (List.nodup_cons.mp nd2).2
  have nd4 := (List.nodup_cons.mp nd3).2
  have nd5 := (List.nodup_cons.mp nd4).2
  have nd6 := (List.nodup_cons.mp nd5).2
  have nd7 := (List.nodup_cons.mp nd6).2
  have nd8 := (List.nodup_cons.mp nd7).2
  have nd9 := (List.nodup_cons.mp nd8).2
  have nd10 := (List.nodup_cons.mp nd9).2
  have nd11 := (List.nodup_cons.mp nd10).2
  have nd12 := (List.nodup_cons.mp nd11).2
  have nd13 := (List.nodup_cons.mp nd12).2
  have hcn : c ≠ n := by
    intro he
    apply (List.nodup_cons.mp nd13).1
    simp [he]
  have hcH : c ≠ H := by
    intro he
    apply (List.nodup_cons.mp nd13).1
    simp [he]
  have nd14 := (List.nodup_cons.mp nd13).2
  have nd15 := (List.nodup_cons.mp nd14).2
  have nd16 := (List.nodup_cons.mp nd15).2
  have nd17 := (List.nodup_cons.mp nd16).2
  have nd18 := (List.nodup_cons.mp nd17).2
  have hnH : n ≠ H := by
    intro he
    apply (List.nodup_cons.mp nd18).1
    simp [he]
  refine ⟨?_,?_,?_⟩
  · have hQc : ({z,E} : Finset (Fin 31)).card = 2 := by
      simp [hzE, Finset.card_insert_of_notMem]
    have linkResult := hgenlink {z,E} (fun B => ∀ vertex ∈ ({x, y, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, a, h, i, A, D, F, G, H} : Finset (Fin 31)), vertex ∉ B) (by omega)
    refine ⟨linkResult.1, ?_, ?_⟩
    · intro B hB
      have hh := linkResult.2.1 B hB
      obtain ⟨orig, hD, rfl⟩ := Finset.mem_image.mp hB
      have havoid := (Finset.mem_filter.mp hD).2.2
      refine ⟨by omega, ?_⟩
      intro vertex ha hp
      have hm := Finset.mem_sdiff.mp hp
      refine havoid vertex ?_ hm.1
      have hnot := hm.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hnot ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (solve | simp) | (solve | simp at hnot)
    · intro B hB C hC hBC
      have hh := linkResult.2.2 B hB C hC hBC
      omega

  · have hQc : ({p} : Finset (Fin 31)).card = 1 := by
      simp [Finset.card_insert_of_notMem]
    have linkResult := hgenlink {p} (fun B => ∀ vertex ∈ ({x, y, z, w, u, v, s, r, t, q, o, d, c, b, e, g, f, n, m, k, j, a, h, i, A, D, E, F, G, H} : Finset (Fin 31)), vertex ∉ B) (by omega)
    refine ⟨linkResult.1, ?_, ?_⟩
    · intro B hB
      have hh := linkResult.2.1 B hB
      obtain ⟨orig, hD, rfl⟩ := Finset.mem_image.mp hB
      have havoid := (Finset.mem_filter.mp hD).2.2
      refine ⟨by omega, ?_⟩
      intro vertex ha hp
      have hm := Finset.mem_sdiff.mp hp
      refine havoid vertex ?_ hm.1
      have hnot := hm.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hnot ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (solve | simp) | (solve | simp at hnot)
    · intro B hB C hC hBC
      have hh := linkResult.2.2 B hB C hC hBC
      omega

  · have hQc : ({c,n,H} : Finset (Fin 31)).card = 3 := by
      simp [hcn, hcH, hnH, Finset.card_insert_of_notMem]
    have linkResult := hgenlink {c,n,H} (fun B => ∀ vertex ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, b, e, g, f, m, k, j, a, h, i, A, D, E, F, G} : Finset (Fin 31)), vertex ∉ B) (by omega)
    refine ⟨linkResult.1, ?_, ?_⟩
    · intro B hB
      have hh := linkResult.2.1 B hB
      obtain ⟨orig, hD, rfl⟩ := Finset.mem_image.mp hB
      have havoid := (Finset.mem_filter.mp hD).2.2
      refine ⟨by omega, ?_⟩
      intro vertex ha hp
      have hm := Finset.mem_sdiff.mp hp
      refine havoid vertex ?_ hm.1
      have hnot := hm.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hnot ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (solve | simp) | (solve | simp at hnot)
    · intro B hB C hC hBC
      have hh := linkResult.2.2 B hB C hC hBC
      omega


