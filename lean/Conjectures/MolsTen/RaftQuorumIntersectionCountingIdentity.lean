import Mathlib

theorem Conjectures.MolsTen.RaftQuorumIntersectionCountingIdentity : ∀ (n : ℕ) (a b : Finset (Fin n)), n < 2 * a.card → n < 2 * b.card → (a ∩ b).Nonempty ∧ a.card + b.card ≤ n + (a ∩ b).card ∧ (a ∪ b).card ≤ n ∧ a.card + b.card = (a ∪ b).card + (a ∩ b).card := by
  intro n a b ha hb
  have hunion : (a ∪ b).card ≤ n := by
    have h := Finset.card_le_card (Finset.subset_univ (a ∪ b))
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hcount : a.card + b.card = (a ∪ b).card + (a ∩ b).card :=
    (Finset.card_union_add_card_inter a b).symm
  have hinter : 0 < (a ∩ b).card := by omega
  exact ⟨Finset.card_pos.mp hinter, by omega, hunion, hcount⟩
