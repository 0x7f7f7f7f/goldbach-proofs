import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Defs

noncomputable section
open Finset
open scoped Classical
namespace FourD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r T H K : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}

private theorem packing_cross {X Y Z W : Finset V} {x : V}
    (hx : row D x ⊆ X ∪ Y) (hz : row D x ⊆ Z ∪ W)
    (hyz : (Y ∩ Z).card ≤ 2*H) (hwx : (W ∩ X).card ≤ 2*H)
    (hd : q ≤ (row D x).card) :
    q - 4*H ≤ (row D x ∩ ((X ∩ Z) ∪ (Y ∩ W))).card := by
  let R := (X ∩ Z) ∪ (Y ∩ W)
  have sub : row D x \ R ⊆ (Y ∩ Z) ∪ (W ∩ X) := by
    intro y hy
    obtain ⟨h, hn⟩ := mem_sdiff.mp hy
    rcases mem_union.mp (hx h) with a | a <;> rcases mem_union.mp (hz h) with b | b
    · exact (hn (mem_union.mpr (.inl (mem_inter.mpr ⟨a, b⟩)))).elim
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨b, a⟩))
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨a, b⟩))
    · exact (hn (mem_union.mpr (.inr (mem_inter.mpr ⟨a, b⟩)))).elim
  have hle := (card_le_card sub).trans (card_union_le _ _)
  have heq := card_sdiff_add_card_inter (row D x) R
  change q - 4*H ≤ (row D x ∩ R).card
  omega

private theorem packing_adj {X Y Z : Finset V}
    (deg : ∀ x, r ≤ (row D x).card)
    (order : ∀ U : Finset V, U.Nonempty → ∀ d : ℕ, 1 ≤ d → d ≤ q+1 →
      (∀ x ∈ U, d ≤ (row D x ∩ U).card) → q*d+1 ≤ U.card)
    (hx : ∀ x ∈ X, row D x ⊆ X ∪ Y ∧ (row D x \ X).card < r)
    (hy : ∀ x ∈ Y, row D x ⊆ Y ∪ Z ∧ (row D x \ Y).card < r)
    (hd : Disjoint X Z) (hs : (X ∩ Y).card ≤ q) : Disjoint X Y := by
  refine disjoint_left.mpr ?_
  intro x ax ay
  have big := order (X ∩ Y) ⟨x, mem_inter.mpr ⟨ax, ay⟩⟩ 1 le_rfl (by omega) (by
    intro v hv
    obtain ⟨vx, vy⟩ := mem_inter.mp hv
    have hlt := (hx v vx).2.trans_le (deg v)
    have heq := card_sdiff_add_card_inter (row D v) X
    have hp : 0 < (row D v ∩ X).card := by omega
    obtain ⟨z, hz⟩ := card_pos.mp hp
    obtain ⟨hzv, hzx⟩ := mem_inter.mp hz
    have hzy := (mem_union.mp ((hy v vy).1 hzv)).resolve_right (disjoint_left.mp hd hzx)
    exact card_pos.mpr ⟨z, mem_inter.mpr ⟨hzv, mem_inter.mpr ⟨hzx, hzy⟩⟩⟩)
  omega

theorem packing (hr : 1 ≤ r)
    (deg : ∀ x, r ≤ (row D x).card)
    (order : ∀ U : Finset V, U.Nonempty → ∀ d : ℕ, 1 ≤ d → d ≤ q+1 →
      (∀ x ∈ U, d ≤ (row D x ∩ U).card) → q*d+1 ≤ U.card)
    (hq : 4*H < q) (hrq : q ≤ r)
    (U₁ U₂ U₃ U₄ : Finset V)
    (h₁ : ∀ x ∈ U₁, row D x ⊆ U₁ ∪ U₂ ∧ (row D x \ U₁).card < r)
    (h₂ : ∀ x ∈ U₂, row D x ⊆ U₂ ∪ U₃ ∧ (row D x \ U₂).card < r)
    (h₃ : ∀ x ∈ U₃, row D x ⊆ U₃ ∪ U₄ ∧ (row D x \ U₃).card < r)
    (h₄ : ∀ x ∈ U₄, row D x ⊆ U₄ ∪ U₁ ∧ (row D x \ U₄).card < r)
    (i₁ : (U₁ ∩ U₂).card ≤ 2*H) (i₂ : (U₂ ∩ U₃).card ≤ 2*H)
    (i₃ : (U₃ ∩ U₄).card ≤ 2*H) (i₄ : (U₄ ∩ U₁).card ≤ 2*H)
    (hc : U₁.card+U₂.card+U₃.card+U₄.card ≤ 2*(q*(q-4*H))) :
    U₁.card+U₂.card+U₃.card+U₄.card ≤ Fintype.card V := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  let R := (U₁ ∩ U₃) ∪ (U₂ ∩ U₄)
  have empty : ¬R.Nonempty := by
    intro hn
    have big := order R hn (q-4*H) (by omega) (by omega) (by
      intro x hx
      have hd := hrq.trans (deg x)
      rcases mem_union.mp hx with a | a
      · obtain ⟨a₁, a₃⟩ := mem_inter.mp a
        exact packing_cross (h₁ x a₁).1 (h₃ x a₃).1 i₂ i₄ hd
      · obtain ⟨a₂, a₄⟩ := mem_inter.mp a
        unfold R
        rw [union_comm, inter_comm U₁ U₃]
        exact packing_cross (h₂ x a₂).1 (h₄ x a₄).1 i₃ i₁ hd)
    have bound : R.card ≤ (U₁ ∩ U₃).card + (U₂ ∩ U₄).card := card_union_le _ _
    have a : (U₁ ∩ U₃).card ≤ U₁.card := card_le_card inter_subset_left
    have b : (U₁ ∩ U₃).card ≤ U₃.card := card_le_card inter_subset_right
    have c : (U₂ ∩ U₄).card ≤ U₂.card := card_le_card inter_subset_left
    have d : (U₂ ∩ U₄).card ≤ U₄.card := card_le_card inter_subset_right
    omega
  have d₁₃ : Disjoint U₁ U₃ := disjoint_left.mpr fun x ha hb =>
    empty ⟨x, mem_union.mpr (.inl (mem_inter.mpr ⟨ha, hb⟩))⟩
  have d₂₄ : Disjoint U₂ U₄ := disjoint_left.mpr fun x ha hb =>
    empty ⟨x, mem_union.mpr (.inr (mem_inter.mpr ⟨ha, hb⟩))⟩
  have d₁₂ := packing_adj deg order h₁ h₂ d₁₃ (by omega)
  have d₂₃ := packing_adj deg order h₂ h₃ d₂₄ (by omega)
  have d₃₄ := packing_adj deg order h₃ h₄ d₁₃.symm (by omega)
  have d₄₁ := packing_adj deg order h₄ h₁ d₂₄.symm (by omega)
  have d₁₂₃ := disjoint_union_left.mpr ⟨d₁₃, d₂₃⟩
  have d₁₂₃₄ := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d₄₁.symm, d₂₄⟩, d₃₄⟩
  rw [← card_union_of_disjoint d₁₂, ← card_union_of_disjoint d₁₂₃,
    ← card_union_of_disjoint d₁₂₃₄]
  exact card_le_univ _
end FourD
