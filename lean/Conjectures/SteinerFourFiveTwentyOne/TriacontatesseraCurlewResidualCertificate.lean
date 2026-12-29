import Mathlib

namespace ResidualPacking

open Finset

/-- The families of t-subsets contributed by distinct blocks are disjoint. -/
theorem shadow_bound {α : Type*} [Fintype α] [DecidableEq α]
    {P : Finset (Finset α)} {k t : ℕ}
    (size : ∀ B ∈ P, B.card = k)
    (small : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card < t) :
    P.card * k.choose t ≤ (Fintype.card α).choose t ∧
      ∀ Q : Finset α, Q.card = t → (P.filter fun B => Q ⊆ B).card ≤ 1 := by
  have unique {Q B C : Finset α} (hQ : Q.card = t)
      (hb : B ∈ P) (hc : C ∈ P) (hqb : Q ⊆ B) (hqc : Q ⊆ C) : B = C := by
    by_contra h
    have le := card_le_card (subset_inter hqb hqc)
    exact (small B hb C hc h).not_ge (hQ ▸ le)
  have hd : (P : Set (Finset α)).PairwiseDisjoint (powersetCard t) := by
    intro B hb C hc hne
    refine disjoint_left.mpr fun Q hqb hqc => hne ?_
    exact unique (mem_powersetCard.mp hqb).2 hb hc
      (mem_powersetCard.mp hqb).1 (mem_powersetCard.mp hqc).1
  have hs : P.biUnion (powersetCard t) ⊆ powersetCard t univ := by
    intro Q hQ
    obtain ⟨B, _, hb⟩ := mem_biUnion.mp hQ
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hb).2⟩
  constructor
  · calc
      P.card * k.choose t = ∑ _B ∈ P, k.choose t := by rw [sum_const, smul_eq_mul]
      _ = (P.biUnion (powersetCard t)).card := by
        rw [card_biUnion hd]
        exact sum_congr rfl fun B hb => by rw [card_powersetCard, size B hb]
      _ ≤ (powersetCard t (univ : Finset α)).card := card_le_card hs
      _ = _ := by rw [card_powersetCard, card_univ]
  · intro Q hQ
    refine card_le_one.mpr fun B hb C hc => ?_
    exact unique hQ (mem_filter.mp hb).1 (mem_filter.mp hc).1
      (mem_filter.mp hb).2 (mem_filter.mp hc).2

/-- A forbidden set leaving fewer positions than a block needs makes the
residual family empty, independently of the prescribed subset. -/
theorem residual {P : Finset (Finset (Fin 34))} (size : ∀ B ∈ P, B.card = 5)
    {T X Y : Finset (Fin 34)} {d e : ℕ} (hX : 30 ≤ X.card) :
    let F := P.filter fun B => T ⊆ B ∧ ∀ l ∈ X, l ∉ B
    let R := F.image fun B => B \ T
    R.card = F.card ∧
    (∀ B ∈ R, B.card = d ∧ ∀ l ∈ Y, l ∉ B) ∧
    (∀ B ∈ R, ∀ C ∈ R, B ≠ C → (B ∩ C).card ≤ e) := by
  intro F R
  have empty : F = ∅ := by
    apply eq_empty_of_forall_notMem
    intro B hb
    obtain ⟨hb, _, avoid⟩ := mem_filter.mp hb
    have hd : Disjoint X B := disjoint_left.mpr fun l hl => avoid l hl
    have le := card_le_univ (X ∪ B)
    rw [card_union_of_disjoint hd, size B hb, Fintype.card_fin] at le
    omega
  simp [R, empty]

end ResidualPacking

theorem Conjectures.SteinerFourFiveTwentyOne.TriacontatesseraCurlewResidualCertificate : (∀ P : Finset (Finset (Fin 34)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 9275 ∧ (∀ Q, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ ∀ x y z w u v s r t q p o d c b e g f n m k j a h i A D E F G H I J K : Fin 34, List.Nodup [x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K] → (((P.filter fun B => {w,I} ⊆ B ∧ ∀ l ∈ ({x,y,z,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,J,K} : Finset (Fin 34)), l ∉ B).image fun B => B \ {w,I}).card = (P.filter fun B => {w,I} ⊆ B ∧ ∀ l ∈ ({x,y,z,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,J,K} : Finset (Fin 34)), l ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {w,I} ⊆ B ∧ ∀ l ∈ ({x,y,z,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,J,K} : Finset (Fin 34)), l ∉ B).image fun B => B \ {w,I}), B.card = 3 ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K} : Finset (Fin 34)), l ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {w,I} ⊆ B ∧ ∀ l ∈ ({x,y,z,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,J,K} : Finset (Fin 34)), l ∉ B).image fun B => B \ {w,I}), ∀ C ∈ ((P.filter fun B => {w,I} ⊆ B ∧ ∀ l ∈ ({x,y,z,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,J,K} : Finset (Fin 34)), l ∉ B).image fun B => B \ {w,I}), B ≠ C → (B ∩ C).card ≤ 1)) ∧ (((P.filter fun B => {q} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K} : Finset (Fin 34)), l ∉ B).image fun B => B \ {q}).card = (P.filter fun B => {q} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K} : Finset (Fin 34)), l ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {q} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K} : Finset (Fin 34)), l ∉ B).image fun B => B \ {q}), B.card = 4 ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K} : Finset (Fin 34)), l ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {q} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K} : Finset (Fin 34)), l ∉ B).image fun B => B \ {q}), ∀ C ∈ ((P.filter fun B => {q} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K} : Finset (Fin 34)), l ∉ B).image fun B => B \ {q}), B ≠ C → (B ∩ C).card ≤ 2)) ∧ (((P.filter fun B => {g,m,K} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,f,n,k,j,a,h,i,A,D,E,F,G,H,I,J} : Finset (Fin 34)), l ∉ B).image fun B => B \ {g,m,K}).card = (P.filter fun B => {g,m,K} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,f,n,k,j,a,h,i,A,D,E,F,G,H,I,J} : Finset (Fin 34)), l ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {g,m,K} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,f,n,k,j,a,h,i,A,D,E,F,G,H,I,J} : Finset (Fin 34)), l ∉ B).image fun B => B \ {g,m,K}), B.card = 2 ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K} : Finset (Fin 34)), l ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {g,m,K} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,f,n,k,j,a,h,i,A,D,E,F,G,H,I,J} : Finset (Fin 34)), l ∉ B).image fun B => B \ {g,m,K}), ∀ C ∈ ((P.filter fun B => {g,m,K} ⊆ B ∧ ∀ l ∈ ({x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,f,n,k,j,a,h,i,A,D,E,F,G,H,I,J} : Finset (Fin 34)), l ∉ B).image fun B => B \ {g,m,K}), B ≠ C → (B ∩ C).card ≤ 0))) := by
  intro P size small
  obtain ⟨bound, unique⟩ := ResidualPacking.shadow_bound (t := 4) size
    (fun B hb C hc hne => Nat.lt_succ_of_le (small B hb C hc hne))
  rw [Fintype.card_fin, Nat.choose_eq_descFactorial_div_factorial,
    Nat.choose_eq_descFactorial_div_factorial] at bound
  change P.card * 5 ≤ 46376 at bound
  refine ⟨by omega, unique, ?_⟩
  intro x y z w u v s r t q p o d c b e g f n m k j a h i A D E F G H I J K nd
  have enough (L : List (Fin 34))
      (sub : L.Sublist [x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K])
      (len : 30 ≤ L.length) : 30 ≤ L.toFinset.card := by
    rw [List.toFinset_card_of_nodup (nd.sublist sub)]
    exact len
  refine ⟨ResidualPacking.residual size ?_, ResidualPacking.residual size ?_,
    ResidualPacking.residual size ?_⟩
  · have h₁ := enough [x,y,z,u,v,s,r,t,q,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,J,K]
      (by repeat' first | exact List.Sublist.refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons)
      (show 30 ≤ 32 by decide)
    simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using h₁
  · have h₂ := enough [x,y,z,w,u,v,s,r,t,p,o,d,c,b,e,g,f,n,m,k,j,a,h,i,A,D,E,F,G,H,I,J,K]
      (by repeat' first | exact List.Sublist.refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons)
      (show 30 ≤ 33 by decide)
    simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using h₂
  · have h₃ := enough [x,y,z,w,u,v,s,r,t,q,p,o,d,c,b,e,f,n,k,j,a,h,i,A,D,E,F,G,H,I,J]
      (by repeat' first | exact List.Sublist.refl _ | apply List.Sublist.cons_cons | apply List.Sublist.cons)
      (show 30 ≤ 31 by decide)
    simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using h₃
