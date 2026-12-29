import Mathlib

theorem Conjectures.Liuxiv.WeightedOrbitMass : (∀ (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
  (S : Finset X) (w : X → ℚ),
  (∀ x, ∃! y, y ∈ S ∧ x ∈ MulAction.orbit G y) →
  (∀ (g : G) x, w (g • x) = w x) →
  (∑ y ∈ S, w y / (Nat.card (MulAction.stabilizer G y) : ℚ)) =
    (∑ x, w x) / (Fintype.card G : ℚ)) := by
  classical
  intro G X _ _ _ _ S w hs hw
  let O := fun y : X => (MulAction.orbit G y).toFinset
  have mem (x y : X) : x ∈ O y ↔ x ∈ MulAction.orbit G y := Set.mem_toFinset
  have disj : Set.PairwiseDisjoint (↑S) O := by
    intro y hy z hz hne
    apply Finset.disjoint_left.mpr
    intro x hxy hxz
    exact hne ((hs x).unique ⟨hy, (mem x y).mp hxy⟩ ⟨hz, (mem x z).mp hxz⟩)
  have cover : (Finset.univ : Finset X) = S.biUnion O := by
    apply Finset.ext
    intro x
    obtain ⟨y, ⟨hy, hxy⟩, _⟩ := hs x
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_biUnion.mpr ⟨y, hy, (mem x y).mpr hxy⟩)
  symm
  rw [cover, Finset.sum_biUnion disj, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have mass : (∑ x ∈ O y, w x) = (Fintype.card (MulAction.orbit G y) : ℚ) * w y := by
    calc
      _ = ∑ _x ∈ O y, w y := by
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp ((mem x y).mp hx)
        exact hw g y
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, show (O y).card = _ from
        Set.toFinset_card (MulAction.orbit G y)]
  have ho : 0 < Fintype.card (MulAction.orbit G y) :=
    Fintype.card_pos_iff.mpr ⟨⟨y, MulAction.mem_orbit_self y⟩⟩
  have ht : 0 < Fintype.card (MulAction.stabilizer G y) := Fintype.card_pos
  rw [mass, Nat.card_eq_fintype_card, ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group G y,
    Nat.cast_mul]
  field_simp
