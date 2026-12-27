import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundPGroupPrimeLe : (∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Fintype G] [Nontrivial G], IsPGroup p G → p ≤ Nat.card (ConjClasses G)) := by
  intro p _ G _ _ _ h
  letI := h.center_nontrivial
  obtain ⟨n,z⟩ := (h.to_subgroup (Subgroup.center G)).exists_card_eq
  have b : 1 < Nat.card (Subgroup.center G) := by letI := Fintype.ofFinite (Subgroup.center G); rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have c : p ≤ Nat.card (Subgroup.center G) := by
    rw [z] at b ⊢
    cases n with
    | zero => simp at b
    | succ n => exact Nat.le_self_pow (by omega) _
  apply c.trans
  apply Nat.card_le_card_of_injective (fun x : Subgroup.center G => ConjClasses.mk (x : G))
  intro x y e
  obtain ⟨u,t⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp e
  exact Subtype.ext (mul_right_cancel (((Subgroup.mem_center_iff.mp x.property) u.val).symm.trans t))
