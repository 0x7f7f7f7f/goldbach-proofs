import Mathlib

theorem Conjectures.PaperProblems.MarkelNonidentityClassSizeGtOne : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ x : G, x ≠ 1 → 1 < Nat.card (ConjClasses.mk x).carrier) := by
  intro G _ _ hdist x hx
  have hcarrier1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
    ext y
    constructor
    · intro hy
      have hmk : ConjClasses.mk y = ConjClasses.mk (1 : G) :=
        ConjClasses.mem_carrier_iff_mk_eq.mp hy
      have hconj : IsConj y 1 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
      obtain ⟨c, hc⟩ := hconj
      have heq : (c : G) * y = (c : G) * 1 := by
        rw [hc.eq]
        simp
      exact Set.mem_singleton_iff.mpr (mul_left_cancel heq)
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr rfl
  have hcard1 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
    rw [hcarrier1]
    classical
    simp [Nat.card_eq_fintype_card]
  have hpos : 0 < Nat.card (ConjClasses.mk x).carrier := by
    haveI : Nonempty (ConjClasses.mk x).carrier :=
      ⟨⟨x, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩⟩
    haveI : Finite (ConjClasses.mk x).carrier :=
      Finite.of_injective (fun y : (ConjClasses.mk x).carrier => (y : G))
        Subtype.val_injective
    exact Nat.card_pos
  by_contra hle
  push_neg at hle
  have hcardx : Nat.card (ConjClasses.mk x).carrier = 1 := by omega
  have hmk : ConjClasses.mk x = ConjClasses.mk (1 : G) :=
    hdist _ _ (by rw [hcardx, hcard1])
  have hconj : IsConj x 1 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  obtain ⟨c, hc⟩ := hconj
  have heq : (c : G) * x = (c : G) * 1 := by
    rw [hc.eq]
    simp
  exact hx (mul_left_cancel heq)
