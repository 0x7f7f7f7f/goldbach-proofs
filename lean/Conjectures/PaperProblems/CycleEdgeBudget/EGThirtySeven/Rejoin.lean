import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Groups

namespace CyclePartitionProof

/-! Restore all nonrouted edges after replacing a boundary partition
by its lift. Every path edge is accounted for on its own induced type. -/

namespace EGThirtySeven.Fold
open EGReview (Box boxOrder pieceOrder covered_parts partCost cost_parts sum_rate Parts)
open EGScale (Child PieceRule)
open SimpleGraph Finset
open PrefixSelection.Routing PrefixSelection.Routing.Growth
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {j : ℕ}
  {c : Child V} {J : SimpleGraph V} {B : List (Box V)}

/-- A piece without the spare edges promised to its descendants. -/
abbrev available (c : Child V) (P : Finset V) :=
  c.original.2.induce (P : Set V) \ c.rest.induce (P : Set V)

theorem Selected.range (h : Selected j c J B) {P : Finset V} (hp : P ∈ c.pieces) :
    expansion j ≤ size (P : Set V) ∧ size (P : Set V) ≤ order j := by
  rw [size, show Fintype.card (P : Set V) = P.card from Fintype.card_coe _]
  exact ⟨h.plan.large P hp, (Nat.cast_le.mpr (card_le_card (h.plan.inside P hp))).trans h.small⟩

theorem Selected.expands (h : Selected j c J B) {P : Finset V} (hp : P ∈ c.pieces) :
    Expands (available c P) (expansion j / 2) := by
  have he : Expands (c.original.2.induce (P : Set V)) (expansion j) :=
    (h.plan.expands P hp).induced
  exact after_spares he _ (h.spares P hp)

theorem Selected.apart (h : Selected j c J B) :
    Pairwise fun s t => Disjoint (c.pieces.get s) (c.pieces.get t) :=
  pairwise_get h.plan.disjoint (fun _ _ hd => hd.symm)

abbrev Routes (c : Child V) :=
  ∀ t : Fin c.pieces.length, Finset (Sym2 ↥(c.pieces.get t))

/-- Edge sets and bounds retained from a single call to joint lifting. -/
structure Lifted (j : ℕ) (c : Child V) (J K : SimpleGraph V) (F : Routes c) : Prop where
  sub : ∀ t e, e ∈ F t → e ∈ (available c (c.pieces.get t)).edgeSet
  degree : ∀ t v, 4 * (adjacentIn (F t) v).card ≤ capacity j + 8 + 4 * endpoints j
  edges : ∀ e, e ∈ K.edgeSet ↔ e ∈ J.edgeSet ∨ ∃ t, e ∈ (F t).image (Sym2.map Subtype.val)

variable {K : SimpleGraph V} {F : Routes c}

theorem Lifted.subgraph (hl : Lifted j c J K F) (h : Selected j c J B) : K ≤ core c J := by
  apply edgeSet_subset_edgeSet.mp
  intro e he
  rw [core, edgeSet_sdiff, edgeSet_sdiff]
  rcases (hl.edges e).mp he with hj | ⟨t, hmem⟩
  · exact ⟨edgeSet_mono (h.sub.trans h.smaller) hj, fun hn => hn.2 hj⟩
  obtain ⟨e, hF, rfl⟩ := mem_image.mp hmem
  have hw := hl.sub t e hF
  induction e using Sym2.ind with
  | _ x y => exact ⟨hw.1, fun hn => hw.2 hn.1⟩

omit [Fintype V] in
theorem Lifted.leftover (hl : Lifted j c J K F) (x y : V) :
    (core c J \ K).Adj x y ↔
      c.original.2.Adj x y ∧ ¬ c.rest.Adj x y ∧ ¬ K.Adj x y := by
  have hsub : J.Adj x y → K.Adj x y := fun h => (hl.edges s(x, y)).mpr (.inl h)
  simp only [core, sdiff_adj]
  tauto

omit [Fintype V] [DecidableEq V] in
private theorem mapped_left {P : Finset V} {x y : V} {e : Sym2 ↥P}
    (he : Sym2.map Subtype.val e = s(x, y)) : x ∈ P := by
  induction e using Sym2.ind with
  | _ u v =>
    change s(u.val, v.val) = s(x, y) at he
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h, _⟩ | ⟨_, h⟩
    · exact h ▸ u.property
    · exact h ▸ v.property

theorem Lifted.restriction (hl : Lifted j c J K F) (h : Selected j c J B)
    (t : Fin c.pieces.length) :
    (core c J \ K).induce (c.pieces.get t : Set V) =
      (available c (c.pieces.get t)).deleteEdges (F t) := by
  ext x y
  rw [induce_adj, hl.leftover]
  constructor
  · rintro ⟨horig, hrest, hk⟩
    refine ⟨⟨horig, hrest⟩, fun hn => hk ?_⟩
    exact (hl.edges _).mpr (.inr ⟨t, mem_image.mpr ⟨s(x,y), hn.1, rfl⟩⟩)
  · intro hed
    have hw := hed.1
    refine ⟨hw.1, hw.2, fun hk => ?_⟩
    rcases (hl.edges s(x.val, y.val)).mp hk with hj | ⟨a, ha⟩
    · exact hw.2 (h.sub (show J.Adj x.val y.val from hj))
    obtain ⟨e, he, heq⟩ := mem_image.mp ha
    have hat : a = t := by
      by_contra hne
      exact disjoint_left.mp (h.apart hne) (mapped_left heq) x.property
    subst a
    have he' : e = s(x,y) := Sym2.map.injective Subtype.val_injective heq
    subst e
    exact hed.2 ⟨he, hw.1.ne⟩

theorem Lifted.unused_cost (hl : Lifted j c J K F) (h : Selected j c J B)
    (ih : PieceRule.{u} (Fintype.card V)) :
    (partCost (core c J \ K) : ℝ) ≤ 2.03 * pieceOrder c.pieces := by
  let R := core c J \ K
  let f (P : Finset V) := partCost (R.induce (P : Set V))
  have hc (x y : V) (hxy : R.Adj x y) : ∃ P ∈ c.pieces, x ∈ P ∧ y ∈ P := by
    obtain ⟨hx, hn, _⟩ := (hl.leftover x y).mp hxy
    by_contra he
    push Not at he
    exact hn (h.cross x y hx he)
  have hb (P : Finset V) (hp : P ∈ c.pieces) : (f P : ℝ) ≤ 2.03 * P.card := by
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hp
    obtain ⟨hmin, hmax⟩ := h.range hp
    have heq : Fintype.card (c.pieces.get t : Set V) = (c.pieces.get t).card := Fintype.card_coe _
    have hv : Fintype.card (c.pieces.get t : Set V) ≤ Fintype.card V := by
      rw [heq]
      exact card_le_univ _
    have hh := after_routes (h.expands hp) hmin hmax ih hv (F t) (hl.degree t)
    rw [size, heq] at hh
    unfold f R
    rw [hl.restriction h]
    exact hh
  have hp := covered_parts R h.plan.disjoint hc f (fun _ _ => cost_parts _)
  exact (Nat.cast_le.mpr hp.cost_le).trans (sum_rate _ _ _ hb)

theorem Lifted.finish [DecidableRel J.Adj] (hl : Lifted j c J K F) (h : Selected j c J B)
    (ih : PieceRule.{u} (Fintype.card V)) {X} (hx : Groups j c J B X)
    {n : ℕ} (hp : Parts K n)
    (hn : (n : ℝ) ≤ 37 * boxOrder B -
      (37 * 0.936 - 35 / 32) * (∑ i, ∑ t, ((X i t).card : ℝ))) :
    (partCost (core c J) : ℝ) ≤ 37 * boxOrder B - 31.5 * pieceOrder c.pieces +
      0.35 * (1 / 2 : ℝ) ^ j * c.original.1.card := by
  have hg := (cost_parts (core c J \ K)).sup hp disjoint_sdiff_self_left
  rw [sdiff_sup_cancel (hl.subgraph h)] at hg
  have hc := Nat.cast_le (α := ℝ) |>.mpr hg.cost_le
  rw [Nat.cast_add] at hc
  linarith only [hc, hn, hl.unused_cost h ih, hx.volume,
    (Nat.cast_nonneg (α := ℝ) (pieceOrder c.pieces)),
    show 0 ≤ (1 / 2 : ℝ) ^ j * c.original.1.card by positivity]

end EGThirtySeven.Fold

end CyclePartitionProof
