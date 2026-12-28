import Mathlib

set_option maxHeartbeats 2400000 in
theorem Conjectures.SteinerFourFiveTwentyOne.QuintupleTripleMembershipLinkCertificate : (∀ (P : Finset (Finset _)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 1197 ∧ (∀ Q : Finset _, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ (∀ x y z w v : Fin 21, x ≠ y → x ≠ z → x ≠ w → x ≠ v → y ≠ z → y ≠ w → y ≠ v → z ≠ w → z ≠ v → w ≠ v → ((P.filter fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B ∧ w ∉ B ∧ v ∉ B).image fun B => B \ {x, y, z}).card = (P.filter fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B ∧ w ∉ B ∧ v ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B ∧ w ∉ B ∧ v ∉ B).image fun B => B \ {x, y, z}), B.card = 2 ∧ w ∉ B ∧ v ∉ B) ∧ (∀ B ∈ ((P.filter fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B ∧ w ∉ B ∧ v ∉ B).image fun B => B \ {x, y, z}), ∀ C ∈ ((P.filter fun B => x ∈ B ∧ y ∈ B ∧ z ∈ B ∧ w ∉ B ∧ v ∉ B).image fun B => B \ {x, y, z}), B ≠ C → (B ∩ C).card ≤ 0) ∧ (∀ B ∈ (P.filter fun B => Disjoint B {x, y, z, w, v}), B.card = 5) ∧ (∀ B ∈ (P.filter fun B => Disjoint B {x, y, z, w, v}), ∀ C ∈ (P.filter fun B => Disjoint B {x, y, z, w, v}), B ≠ C → (B ∩ C).card ≤ 3))) := by
  classical
  intro P h d
  let f := fun Q : Finset (Fin 21) => (P.filter fun B => Q ⊆ B).card
  let S := fun (A : Finset (Fin 21)) (k : ℕ) => ((Finset.univ : Finset (Fin 21)).powersetCard k).filter fun Q => A ⊆ Q
  have count (A B : Finset (Fin 21)) (k : ℕ) (a : A ⊆ B) (l : A.card ≤ k) :
      ((B.powersetCard k).filter fun Q => A ⊆ Q).card = (B.card-A.card).choose (k-A.card) := by
    rw [← Finset.card_sdiff_of_subset a, ← Finset.card_powersetCard]
    apply Finset.card_bij (fun Q _ => Q \ A)
    · intro Q q
      obtain ⟨m,y⟩ := Finset.mem_filter.mp q
      obtain ⟨u,v⟩ := Finset.mem_powersetCard.mp m
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff u (Finset.Subset.refl _),by rw [Finset.card_sdiff_of_subset y,v]⟩
    · intro Q q R r e
      have y := (Finset.mem_filter.mp q).2
      have z := (Finset.mem_filter.mp r).2
      exact (Finset.sdiff_union_of_subset y).symm.trans ((congrArg (· ∪ A) e).trans (Finset.sdiff_union_of_subset z))
    · intro T t
      obtain ⟨u,v⟩ := Finset.mem_powersetCard.mp t
      have z : Disjoint T A := Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (u hx)).2
      refine ⟨T ∪ A,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset (u.trans Finset.sdiff_subset) a,by rw [Finset.card_union_of_disjoint z,v];omega⟩,Finset.subset_union_right⟩,?_⟩
      ext x; simp; have t1 : x ∈ T → x ∉ A := fun hx => Finset.disjoint_left.mp z hx;tauto
  have main (A : Finset (Fin 21)) (k : ℕ) (_ : A.card ≤ 3) (l : A.card ≤ k) (_ : k ≤ 4) :
      (∑ Q ∈ S A k,f Q) = (5-A.card).choose (k-A.card)*f A ∧ (S A k).card = (21-A.card).choose (k-A.card) := by
    refine ⟨?_,by simpa [S] using count A Finset.univ k (Finset.subset_univ _) l⟩
    unfold f
    simp only [Finset.card_filter,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro B b
    rw [← Finset.card_filter]
    by_cases t : A ⊆ B
    · rw [if_pos t,mul_one,← h B b,← count A B k t l]
      congr 1
      ext; simp [S,and_comm,and_assoc,and_left_comm]
    · rw [if_neg t,mul_zero,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
      intro Q q
      obtain ⟨r,v⟩ := Finset.mem_filter.mp q
      exact t ((Finset.mem_filter.mp r).2.trans v)
  have u (Q : Finset (Fin 21)) (hq : Q.card = 4) : f Q ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro B b C c
    obtain ⟨b,v⟩ := Finset.mem_filter.mp b
    obtain ⟨c,w⟩ := Finset.mem_filter.mp c
    by_contra n
    have z := (Finset.card_le_card (Finset.subset_inter v w)).trans (d B b C c n)
    omega
  have bound (A : Finset (Fin 21)) (q : A.card ≤ 3) : (5-A.card).choose (4-A.card)*f A ≤ (21-A.card).choose (4-A.card) := by
    obtain ⟨v,w⟩ := main A 4 q (by omega) le_rfl
    rw [← v,← w]
    simpa using Finset.sum_le_sum (s:=S A 4) (f:=f) (g:=fun _ => 1) (fun Q m => u Q (Finset.mem_powersetCard.mp (Finset.mem_filter.mp m).1).2)
  refine ⟨?_,u,?_⟩
  · have w := bound ∅ (by simp)
    rw [Finset.card_empty] at w
    change 5*f ∅ ≤ 5985 at w
    rw [show f ∅ = P.card by simp [f]] at w
    omega
  · intro x y z w v n nx _ _ ny
    intros
    have e (B : Finset (Fin 21)) : (x ∈ B ∧ y ∈ B ∧ z ∈ B ∧ w ∉ B ∧ v ∉ B) ↔ ({x,y,z} ⊆ B ∧ Disjoint B {w,v}) := by simp [Finset.disjoint_insert_right,Finset.insert_subset_iff]; tauto
    simp only [e]
    let A : Finset (Fin 21) := {x,y,z}
    have a : A.card = 3 := by simp [A,n,nx,ny]
    refine ⟨Finset.card_image_iff.mpr ?_,?_,?_,fun B m => h B (Finset.mem_filter.mp m).1,fun B b C c => d B (Finset.mem_filter.mp b).1 C (Finset.mem_filter.mp c).1⟩
    · intro B b C c e
      exact (Finset.sdiff_union_of_subset (Finset.mem_filter.mp b).2.1).symm.trans ((congrArg (· ∪ A) e).trans (Finset.sdiff_union_of_subset (Finset.mem_filter.mp c).2.1))
    · intro D m
      obtain ⟨B,b,rfl⟩ := Finset.mem_image.mp m
      obtain ⟨r,t,l⟩ := Finset.mem_filter.mp b
      refine ⟨by rw [Finset.card_sdiff_of_subset t,h B r,a],?_⟩
      repeat' apply And.intro
      all_goals exact fun q => Finset.disjoint_left.mp l (Finset.mem_sdiff.mp q).1 (by simp)
    · intro D m E j r
      obtain ⟨B,b,rfl⟩ := Finset.mem_image.mp m
      obtain ⟨C,c,rfl⟩ := Finset.mem_image.mp j
      obtain ⟨l,t,_⟩ := Finset.mem_filter.mp b
      obtain ⟨p,q,_⟩ := Finset.mem_filter.mp c
      rw [show (B \ A) ∩ (C \ A) = (B ∩ C) \ A by ext;simp;tauto,Finset.card_sdiff_of_subset (Finset.subset_inter t q),a]
      exact Nat.sub_le_sub_right (d B l C p (fun g => r (g ▸ rfl))) 3
