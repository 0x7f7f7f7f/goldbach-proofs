import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Iterate
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Batching

namespace CyclePartitionProof

/-! A hierarchy segment with a variable cost for each piece. -/

namespace EGScale
open EGReview SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

variable {s : Scale V} {d : ℝ} {L : List (Child V)} {k : ℕ}
  {B : List (Box V)}

theorem fresh_union (hv : ∀ c ∈ L, c.Valid s d) :
    boxUnion (L.map Child.next) ≤ boxUnion (L.map Child.original) := by
  induction L with
  | nil => exact le_rfl
  | cons c L ih =>
    rw [List.map_cons, List.map_cons, union_cons, union_cons]
    exact sup_le_sup (hv c (by simp)).smaller (ih (fun a ha => hv _ (List.mem_cons_of_mem _ ha)))

theorem fresh_cost (hv : ∀ c ∈ L, c.Valid s d)
    (hd : (L.map Child.original).Pairwise fun a b => Disjoint a.2 b.2) :
    (partCost (boxUnion (L.map Child.original) \ boxUnion (L.map Child.next)) : ℝ)
      ≤ s.rate * layerMass L := by
  induction L with
  | nil =>
    have hz : partCost (⊥ : SimpleGraph V) = 0 := Nat.eq_zero_of_le_zero Parts.empty.cost_le
    simp [boxUnion, hz, layerMass]
  | cons c L ih =>
    have hh := hv c (by simp)
    have ht : ∀ a ∈ L, a.Valid s d := fun a ha => hv _ (List.mem_cons_of_mem _ ha)
    rw [List.map_cons, List.pairwise_cons] at hd
    have hsum : layerMass (c :: L) = pieceOrder c.pieces + layerMass L := rfl
    rw [List.map_cons, List.map_cons, union_cons, union_cons, hsum, Nat.cast_add, mul_add]
    exact (cost_parallel hh.smaller (fresh_union ht) (disjoint_tail hd.1)).trans
      (add_le_add hh.fresh (ih ht hd.2))

theorem Layer.subgraph (h : Layer s d B L k) : boxUnion (L.map Child.next) ≤ boxUnion B := by
  induction h with
  | nil => exact le_rfl
  | cons a _ ih =>
    rw [List.map_append, union_append, union_cons]
    exact sup_le_sup ((fresh_union a.processed).trans a.sub) ih

/-- Price of all edges stripped or assigned to nonspare pieces on one step. -/
theorem Layer.removed (h : Layer s d B L k)
    (hd : B.Pairwise fun a b => Disjoint a.2 b.2) :
    (partCost (boxUnion B \ boxUnion (L.map Child.next)) : ℝ)
      ≤ k + s.rate * layerMass L := by
  induction h with
  | nil =>
    have hz : partCost (⊥ : SimpleGraph V) = 0 := Nat.eq_zero_of_le_zero Parts.empty.cost_le
    simp [boxUnion, hz, layerMass]
  | @cons b B L M k l a tail ih =>
    obtain ⟨hb, hB⟩ := List.pairwise_cons.mp hd
    have hsub := fresh_union a.processed
    have ha := cost_chain a.sub hsub
    have hc := Nat.cast_le (α := ℝ) |>.mpr a.stripped.cost_le
    have hp := fresh_cost a.processed a.boxes.disjoint
    have hm : layerMass (L ++ M) = layerMass L + layerMass M := by simp [layerMass]
    rw [union_cons, List.map_append, union_append, hm, Nat.cast_add, Nat.cast_add]
    apply le_trans (cost_parallel (hsub.trans a.sub) tail.subgraph (disjoint_tail hb))
    linarith only [ha, hc, hp, ih hB]

theorem Layer.separate {A C : List (Box V)} (h : Layer s d (A ++ C) L k) :
    ∃ P Q a b, L = P ++ Q ∧ k = a + b ∧ Layer s d A P a ∧ Layer s d C Q b := by
  induction A generalizing L k with
  | nil => exact ⟨[], L, 0, k, rfl, (zero_add _).symm, .nil, h⟩
  | cons x A ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ _ P Q p q hx ht =>
      obtain ⟨U, W, i, j, rfl, rfl, hu, hw⟩ := ih ht
      exact ⟨P ++ U, W, p + i, j, (List.append_assoc ..).symm,
        (Nat.add_assoc ..).symm, .cons hx hu, hw⟩

theorem Layer.cover (h : Layer s d B L k) {v : V} {b : Box V} (hb : b ∈ B)
    (hv : v ∈ b.1) : ∃ a ∈ L.map Child.next, v ∈ a.1 := by
  induction h with
  | nil => simp at hb
  | cons h _ ih =>
    rw [List.map_append]
    rcases List.mem_cons.mp hb with rfl | htail
    · obtain ⟨a, ha, hmem⟩ := h.boxes.cover v hv
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      exact ⟨c.next, List.mem_append_left _ (List.mem_map_of_mem hc), hmem⟩
    · obtain ⟨a, ha, hmem⟩ := ih htail
      exact ⟨a, List.mem_append_right _ ha, hmem⟩

theorem Layer.small (h : Layer s d B L k) {c : Child V} (hc : c ∈ L) :
    c.original.1.card ≤ ⌊s.limit⌋₊ := by
  induction h with
  | nil => simp at hc
  | cons h _ ih =>
    exact (List.mem_append.mp hc).elim
      (fun ha => h.boxes.small _ (List.mem_map_of_mem (f := Child.original) ha)) ih

inductive Segment (s : ℕ → Scale V) (i : ℕ) (B : List (Box V)) :
    ℕ → List (Box V) → ℝ → Prop where
  | refl : Segment s i B i B 0
  | step {j A L k p} (init : Segment s i B j A p)
      (last : Layer (s j) (s (j + 1)).D A L k) :
      Segment s i B (j + 1) (L.map Child.next) (p + k + (s j).rate * layerMass L)

namespace Segment

variable {s : ℕ → Scale V} {i t : ℕ} {E : List (Box V)} {p : ℝ}

theorem le (h : Segment s i B t E p) : i ≤ t := by
  induction h with
  | refl => exact le_rfl
  | step _ _ ih => exact ih.step

theorem subgraph (h : Segment s i B t E p) : boxUnion E ≤ boxUnion B := by
  induction h with
  | refl => exact le_rfl
  | step _ last ih => exact last.subgraph.trans ih

theorem disjoint (h : Segment s i B t E p)
    (hd : B.Pairwise fun a b => Disjoint a.2 b.2) : E.Pairwise fun a b => Disjoint a.2 b.2 := by
  induction h with
  | refl => exact hd
  | step _ last ih => exact last.next_disjoint ih

theorem removed (h : Segment s i B t E p)
    (hd : B.Pairwise fun a b => Disjoint a.2 b.2) :
    (partCost (boxUnion B \ boxUnion E) : ℝ) ≤ p := by
  induction h with
  | refl =>
    rw [sdiff_self]
    exact_mod_cast (Parts.empty (V := V)).cost_le
  | step init last ih =>
    apply le_trans (cost_chain init.subgraph last.subgraph)
    rw [add_assoc]
    exact add_le_add ih (last.removed (init.disjoint hd))

/-- Restrict to either initial sublist. Prices and terminal occurrences split exactly. -/
theorem separate {A C : List (Box V)} (h : Segment s i (A ++ C) t E p) :
    ∃ P Q a b, E = P ++ Q ∧ p = a + b ∧ Segment s i A t P a ∧ Segment s i C t Q b := by
  induction h with
  | refl => exact ⟨A, C, 0, 0, rfl, (zero_add _).symm, .refl, .refl⟩
  | step _ last ih =>
    obtain ⟨P, Q, a, b, rfl, rfl, hp, hq⟩ := ih
    obtain ⟨L, M, k, l, rfl, rfl, hl, hm⟩ := last.separate
    refine ⟨_, _, _, _, List.map_append, ?_, hp.step hl, hq.step hm⟩
    have hsum : layerMass (L ++ M) = layerMass L + layerMass M := by simp [layerMass]
    rw [hsum, Nat.cast_add, Nat.cast_add]
    ring

end Segment

end EGScale

end CyclePartitionProof
