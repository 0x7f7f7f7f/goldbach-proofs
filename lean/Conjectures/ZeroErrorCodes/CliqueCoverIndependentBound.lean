import Mathlib

theorem Conjectures.ZeroErrorCodes.CliqueCoverIndependentBound : (∀ (α : Type) [DecidableEq α] [Fintype α] (R : α → α → Prop) (P : Finset (Finset α)) (I : Finset α), (∀ Q ∈ P, ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → R a b) → (∀ Q ∈ P, ∀ Q' ∈ P, Q ≠ Q' → Disjoint Q Q') → P.biUnion id = Finset.univ → (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ R a b) → I.card ≤ P.card ∧ (∑ Q ∈ P, (I ∩ Q).card) = I.card ∧ ∀ Q ∈ P, (I ∩ Q).card ≤ 1) := by
  intro α _ _ R P I cl dsp cov ind
  have h (Q) (hq : Q ∈ P) : (I ∩ Q).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨u,v⟩ := Finset.mem_inter.mp ha
    obtain ⟨w,z⟩ := Finset.mem_inter.mp hb
    exact Classical.byContradiction fun ne => ind _ u _ w ne (cl Q hq _ v _ z ne)
  have eq : P.biUnion (fun Q => I ∩ Q) = I := by
    ext a
    have ex : a ∈ P.biUnion id := cov.symm ▸ Finset.mem_univ a
    obtain ⟨Q,hq,ha⟩ := Finset.mem_biUnion.mp ex
    exact ⟨fun m => by obtain ⟨_,_,h'⟩ := Finset.mem_biUnion.mp m; exact (Finset.mem_inter.mp h').1,
      fun m => Finset.mem_biUnion.mpr ⟨Q,hq,Finset.mem_inter.mpr ⟨m,ha⟩⟩⟩
  have pd : (P : Set (Finset α)).PairwiseDisjoint (fun Q => I ∩ Q) :=
    fun a ha b hb e => (dsp a ha b hb e).mono Finset.inter_subset_right Finset.inter_subset_right
  have s := (Finset.card_biUnion pd).symm.trans (congrArg Finset.card eq)
  exact ⟨s.ge.trans ((Finset.sum_le_sum h).trans (by simp)),s,h⟩
