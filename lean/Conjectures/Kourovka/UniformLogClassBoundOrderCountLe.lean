import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundOrderCountLe : (∀ (G : Type) [Group G] [Fintype G], (Finset.univ.image (orderOf : G → ℕ)).card ≤ Nat.card (ConjClasses G)) := by
  intro G _ _
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  let w (c : ConjClasses G) := orderOf (ConjClasses.exists_rep c).choose
  have h : Finset.univ.image (orderOf : G → ℕ) ⊆ Finset.univ.image w := by
    intro n hn
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hn
    let c := ConjClasses.mk x
    refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
    obtain ⟨a,ha⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.exists_rep c).choose_spec
    exact SemiconjBy.orderOf_eq _ ha
  exact (Finset.card_le_card h).trans
    (Finset.card_image_le.trans (by rw [Finset.card_univ,Nat.card_eq_fintype_card]))
