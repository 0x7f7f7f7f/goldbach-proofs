import Mathlib

theorem Conjectures.PaperProblems.MarkelQuotientClassCardDvd : (∀ (G : Type) [Group G] [Fintype G] (N : Subgroup G) [N.Normal] (g : G), Nat.card {y : G ⧸ N // IsConj (QuotientGroup.mk' N g) y} ∣ Nat.card {u : G // IsConj g u}) := by
  intro G _ _ N _ g
  classical
  have hclass : ∀ (H : Type) [Group H] [Fintype H] (x : H),
      Nat.card {u : H // IsConj x u} = (Subgroup.centralizer {x}).index := by
    intro H _ _ x
    rw [Subgroup.index_centralizer_eq_ncard]
    exact Nat.card_coe_set_eq (conjugatesOf x)
  rw [hclass, hclass]
  set Cq := Subgroup.centralizer ({QuotientGroup.mk' N g} : Set (G ⧸ N)) with hCq
  set H := Cq.comap (QuotientGroup.mk' N) with hH
  have hHindex : H.index = Cq.index :=
    Cq.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
  have hle : Subgroup.centralizer {g} ≤ H := by
    intro x hx
    rw [Subgroup.mem_centralizer_singleton_iff] at hx
    show QuotientGroup.mk' N x ∈ Cq
    rw [hCq, Subgroup.mem_centralizer_singleton_iff]
    exact hx.map (QuotientGroup.mk' N)
  refine ⟨(Subgroup.centralizer {g}).relIndex H, ?_⟩
  rw [← hHindex, mul_comm]
  exact ((Subgroup.centralizer {g}).relIndex_mul_index hle).symm
