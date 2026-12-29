import Mathlib

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.SteinerFourFiveTwentyOne.EighteenLiftBlocks : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), Y.card = 18 → ∀ P : Finset (Finset (Fin 21)), P.card = 504 →
      (∀ B ∈ P, B ⊆ Y ∧ B.card = 5) →
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) →
      ∀ A : Finset (Finset (Fin 21)), A ⊆ (Y.powersetCard 4).filter (fun Q => ∀ B ∈ P, ¬ Q ⊆ B) → A.card = 180 →
      (∀ Q ∈ A, ∀ W ∈ A, Q ≠ W → (Q ∩ W).card ≤ 2) →
      ∀ x : Fin 21, x ∉ Y →
      let D := P ∪ A.image (fun Q => insert x Q)
      D.card = 684 ∧ (∀ B ∈ D, B ⊆ insert x Y ∧ B.card = 5) ∧
      (∀ B ∈ D, ∀ C ∈ D, B ≠ C → (B ∩ C).card ≤ 3)) := by
  classical
  intro Y _ P p h d A a n r x hx D
  have info (Q) (q : Q ∈ A) := Finset.mem_filter.mp (a q)
  have good (Q) (q : Q ∈ A) := Finset.mem_powersetCard.mp (info Q q).1
  have out (Q) (q : Q ∈ A) : x ∉ Q := fun m => hx ((good Q q).1 m)
  have away (B) (b : B ∈ P) : x ∉ B := fun m => hx ((h B b).1 m)
  have cross (B) (b : B ∈ P) (Q) (q : Q ∈ A) : (B ∩ insert x Q).card ≤ 3 := by
    have sub : B ∩ insert x Q ⊆ Q := by
      intro z m
      obtain ⟨l,g⟩ := Finset.mem_inter.mp m
      rcases Finset.mem_insert.mp g with e|e
      · exact False.elim (away B b (e ▸ l))
      · exact e
    have ne : B ∩ insert x Q ≠ Q := fun e => (info Q q).2 B b (by rw [← e]; exact Finset.inter_subset_left)
    have t := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
    rw [(good Q q).2] at t
    omega
  unfold D
  refine ⟨?_,?_,?_⟩
  · have dis : Disjoint P (A.image (fun Q => insert x Q)) := by
      refine Finset.disjoint_left.mpr ?_
      intro B b m
      obtain ⟨Q,q,rfl⟩ := Finset.mem_image.mp m
      exact away _ b (Finset.mem_insert_self _ _)
    have inj : Set.InjOn (fun Q : Finset (Fin 21) => insert x Q) (↑A : Set _) := by
      intro Q q R w e
      have t := congrArg (fun S : Finset (Fin 21) => S.erase x) e
      simpa [out Q q,out R w] using t
    rw [Finset.card_union_of_disjoint dis, Finset.card_image_iff.mpr inj,p,n] <;> rfl
  · intro B b
    rcases Finset.mem_union.mp b with m|m
    · exact ⟨(h B m).1.trans (Finset.subset_insert _ _),(h B m).2⟩
    obtain ⟨Q,q,rfl⟩ := Finset.mem_image.mp m
    exact ⟨Finset.insert_subset_insert x (good Q q).1,by rw [Finset.card_insert_of_notMem (out Q q),(good Q q).2] <;> rfl⟩
  · intro B b C c ne
    rcases Finset.mem_union.mp b with z|z <;> rcases Finset.mem_union.mp c with v|v
    · exact d B z C v ne
    · obtain ⟨Q,q,rfl⟩ := Finset.mem_image.mp v
      exact cross B z Q q
    · obtain ⟨Q,q,rfl⟩ := Finset.mem_image.mp z
      rw [Finset.inter_comm]
      exact cross C v Q q
    · obtain ⟨Q,q,rfl⟩ := Finset.mem_image.mp z
      obtain ⟨R,w,rfl⟩ := Finset.mem_image.mp v
      have g := r Q q R w (fun e => ne (e ▸ rfl))
      have s : insert x Q ∩ insert x R = insert x (Q ∩ R) := by ext; simp; tauto
      rw [s,Finset.card_insert_of_notMem (fun m => out Q q (Finset.mem_inter.mp m).1)]
      omega
