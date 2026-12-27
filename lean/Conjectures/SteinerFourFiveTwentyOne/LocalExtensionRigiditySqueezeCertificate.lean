import Mathlib

set_option maxHeartbeats 2400000 in
theorem Conjectures.SteinerFourFiveTwentyOne.LocalExtensionRigiditySqueezeCertificate : (∀ (P : Finset (Finset (Fin 21))), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → (∀ (Q0 : Finset (Fin 21)) (k : ℕ), Q0.card ≤ 3 → Q0.card ≤ k → k ≤ 4 → (∑ Q ∈ (Finset.powersetCard k Finset.univ).filter (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) = Nat.choose (5 - Q0.card) (k - Q0.card) * (P.filter fun B => Q0 ⊆ B).card ∧ ((Finset.powersetCard k Finset.univ).filter (fun Q => Q0 ⊆ Q)).card = Nat.choose (21 - Q0.card) (k - Q0.card)) ∧ P.card ≤ 1197 ∧ (∀ Q : Finset (Fin 21), Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ (∀ x : Fin 21, (∑ Q ∈ (Finset.powersetCard 2 Finset.univ).filter (fun Q => ({x} : Finset (Fin 21)) ⊆ Q), (P.filter fun B => Q ⊆ B).card) = 4 * (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).card ∧ (∑ Q ∈ (Finset.powersetCard 3 Finset.univ).filter (fun Q => ({x} : Finset (Fin 21)) ⊆ Q), (P.filter fun B => Q ⊆ B).card) = 6 * (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).card ∧ (∑ Q ∈ (Finset.powersetCard 4 Finset.univ).filter (fun Q => ({x} : Finset (Fin 21)) ⊆ Q), (P.filter fun B => Q ⊆ B).card) = 4 * (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).card ∧ (P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).card ≤ 285 ∧ ((P.filter fun B => ({x} : Finset (Fin 21)) ⊆ B).card = 285 → (∀ Q : Finset (Fin 21), Q.card = 2 → ({x} : Finset (Fin 21)) ⊆ Q → (P.filter fun B => Q ⊆ B).card = 57) ∧ (∀ Q : Finset (Fin 21), Q.card = 3 → ({x} : Finset (Fin 21)) ⊆ Q → (P.filter fun B => Q ⊆ B).card = 9) ∧ (∀ Q : Finset (Fin 21), Q.card = 4 → ({x} : Finset (Fin 21)) ⊆ Q → (P.filter fun B => Q ⊆ B).card = 1))) ∧ (∀ Q0 : Finset (Fin 21), Q0.card = 2 → (∑ Q ∈ (Finset.powersetCard 3 Finset.univ).filter (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) = 3 * (P.filter fun B => Q0 ⊆ B).card ∧ (∑ Q ∈ (Finset.powersetCard 4 Finset.univ).filter (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) = 3 * (P.filter fun B => Q0 ⊆ B).card ∧ (P.filter fun B => Q0 ⊆ B).card ≤ 57 ∧ ((P.filter fun B => Q0 ⊆ B).card = 57 → (∀ Q : Finset (Fin 21), Q.card = 3 → Q0 ⊆ Q → (P.filter fun B => Q ⊆ B).card = 9) ∧ (∀ Q : Finset (Fin 21), Q.card = 4 → Q0 ⊆ Q → (P.filter fun B => Q ⊆ B).card = 1))) ∧ (∀ Q0 : Finset (Fin 21), Q0.card = 3 → (∑ Q ∈ (Finset.powersetCard 4 Finset.univ).filter (fun Q => Q0 ⊆ Q), (P.filter fun B => Q ⊆ B).card) = 2 * (P.filter fun B => Q0 ⊆ B).card ∧ (P.filter fun B => Q0 ⊆ B).card ≤ 9 ∧ ((P.filter fun B => Q0 ⊆ B).card = 9 → ∀ Q : Finset (Fin 21), Q.card = 4 → Q0 ⊆ Q → (P.filter fun B => Q ⊆ B).card = 1)) ∧ Nat.choose 20 1 = 20 ∧ Nat.choose 20 2 = 190 ∧ Nat.choose 20 3 = 1140 ∧ Nat.choose 19 1 = 19 ∧ Nat.choose 19 2 = 171 ∧ 20 * 57 = 4 * 285 ∧ 190 * 9 = 6 * 285 ∧ 19 * 9 = 3 * 57 ∧ 18 = 2 * 9) := by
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
  have b2 (Q : Finset (Fin 21)) (e : Q.card = 2) : f Q ≤ 57 := by
    have a := bound Q (by omega)
    rw [e] at a
    change 3*f Q ≤ 171 at a
    omega
  have b3 (Q : Finset (Fin 21)) (e : Q.card = 3) : f Q ≤ 9 := by
    have a := bound Q (by omega)
    rw [e] at a
    change 2*f Q ≤ 18 at a
    omega
  have rigid (A : Finset (Fin 21)) (k m : ℕ) (q : A.card ≤ 3) (l : A.card ≤ k) (v : k ≤ 4)
      (r : ∀ Q, Q.card = k → f Q ≤ m)
      (z : (5-A.card).choose (k-A.card)*f A = (21-A.card).choose (k-A.card)*m) :
      ∀ Q, Q.card = k → A ⊆ Q → f Q = m := by
    intro Q e a
    obtain ⟨x,y⟩ := main A k q l v
    have w : (∑ T ∈ S A k,f T) = ∑ _T ∈ S A k,m := by rw [x,z,Finset.sum_const,smul_eq_mul,y]
    exact (Finset.sum_eq_sum_iff_of_le (fun T (t : T ∈ S A k) => r T (Finset.mem_powersetCard.mp (Finset.mem_filter.mp t).1).2)).mp w Q (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,e⟩,a⟩)
  refine ⟨main,?_,u,?_,?_,?_,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · have w := bound ∅ (by simp)
    rw [Finset.card_empty] at w
    change 5*f ∅ ≤ 5985 at w
    rw [show f ∅ = P.card by simp [f]] at w
    omega
  · intro x
    have w := bound {x} (by simp)
    rw [Finset.card_singleton] at w
    change 4*f {x} ≤ 1140 at w
    refine ⟨(main {x} 2 (by simp) (by simp) (by decide)).1,(main {x} 3 (by simp) (by simp) (by decide)).1,(main {x} 4 (by simp) (by simp) (by decide)).1,show f {x} ≤ 285 by omega,?_⟩
    intro e
    change f {x} = 285 at e
    exact ⟨rigid {x} 2 57 (by simp) (by simp) (by decide) b2 (by rw [e,Finset.card_singleton];decide),rigid {x} 3 9 (by simp) (by simp) (by decide) b3 (by rw [e,Finset.card_singleton];decide),rigid {x} 4 1 (by simp) (by simp) (by decide) u (by rw [e,Finset.card_singleton];decide)⟩
  · intro Q q
    refine ⟨?_,?_,b2 Q q,?_⟩
    · have z := (main Q 3 (by omega) (by omega) (by decide)).1;rw [q] at z;exact z
    · have z := (main Q 4 (by omega) (by omega) (by decide)).1;rw [q] at z;exact z
    · intro e
      change f Q = 57 at e
      exact ⟨rigid Q 3 9 (by omega) (by omega) (by decide) b3 (by rw [q,e];decide),rigid Q 4 1 (by omega) (by omega) (by decide) u (by rw [q,e];decide)⟩
  · intro Q q
    refine ⟨?_,b3 Q q,?_⟩
    · have z := (main Q 4 (by omega) (by omega) (by decide)).1;rw [q] at z;exact z
    · intro e
      change f Q = 9 at e
      exact rigid Q 4 1 (by omega) (by omega) (by decide) u (by rw [q,e];decide)
