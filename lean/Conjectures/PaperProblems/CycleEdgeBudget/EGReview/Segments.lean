import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Iteration

namespace CyclePartitionProof

/-!
A segment of the hierarchy retains its start and end lists with all
multiplicities. Its price covers the exact difference of the two graphs,
so the final retained graph may be folded using edges from an earlier level.
-/

namespace EGReview
open SimpleGraph Finset

variable {V : Type*}

@[simp] theorem union_cons (b : Box V) (B : List (Box V)) :
    boxUnion (b :: B) = b.2 ⊔ boxUnion B := rfl

@[simp] theorem union_append (A B : List (Box V)) :
    boxUnion (A ++ B) = boxUnion A ⊔ boxUnion B := by
  induction A with
  | nil => simp [boxUnion]
  | cons a A ih => rw [List.cons_append, union_cons, ih, union_cons, sup_assoc]

@[simp] theorem union_single (b : Box V) : boxUnion [b] = b.2 := sup_bot_eq _

theorem disjoint_tail {b : Box V} {B : List (Box V)}
    (h : ∀ a ∈ B, Disjoint b.2 a.2) : Disjoint b.2 (boxUnion B) := by
  apply disjoint_edgeSet.mp
  apply Set.disjoint_left.mpr
  intro e he hu
  obtain ⟨a, ha, hea⟩ := (boxUnion_mem _ _).mp hu
  exact Set.disjoint_left.mp (disjoint_edgeSet.mpr (h _ ha)) he hea

variable [Fintype V] [DecidableEq V]

theorem cost_sup {G K : SimpleGraph V} (h : Disjoint G K) :
    (partCost (G ⊔ K) : ℝ) ≤ partCost G + partCost K := by
  exact_mod_cast ((cost_parts _).sup (cost_parts _) h).cost_le

theorem cost_chain {G K J : SimpleGraph V} (hK : K ≤ G) (hJ : J ≤ K) :
    (partCost (G \ J) : ℝ) ≤ partCost (G \ K) + partCost (K \ J) := by
  have heq : G \ J = (G \ K) ⊔ (K \ J) := by
    ext u v
    simp only [sdiff_adj, sup_adj]
    exact ⟨fun h => (em (K.Adj u v)).elim (fun h' => .inr ⟨h', h.2⟩)
      (fun h' => .inl ⟨h.1, h'⟩),
      fun h => h.elim (fun h' => ⟨h'.1, fun h'' => h'.2 (hJ h'')⟩)
      (fun h' => ⟨hK h'.1, h'.2⟩)⟩
  rw [heq]
  exact cost_sup (disjoint_sdiff_self_left.mono_right sdiff_le)

theorem cost_parallel {G K J M : SimpleGraph V} (hG : J ≤ G) (hK : M ≤ K)
    (hd : Disjoint G K) :
    (partCost ((G ⊔ K) \ (J ⊔ M)) : ℝ) ≤ partCost (G \ J) + partCost (K \ M) := by
  have heq : (G ⊔ K) \ (J ⊔ M) = (G \ J) ⊔ (K \ M) := by
    ext u v
    have hsep : G.Adj u v → K.Adj u v → False :=
      fun x y => Set.disjoint_left.mp (disjoint_edgeSet.mpr hd) (show s(u,v) ∈ G.edgeSet from x) y
    simp only [sdiff_adj, sup_adj]
    have h₁ : J.Adj u v → G.Adj u v := fun h => hG h
    have h₂ : M.Adj u v → K.Adj u v := fun h => hK h
    tauto
  rw [heq]
  exact cost_sup (hd.mono sdiff_le sdiff_le)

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
      ≤ 1.06 * layerMass L := by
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
      ≤ k + 1.06 * layerMass L := by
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
      Segment s i B (j + 1) (L.map Child.next) (p + k + 1.06 * layerMass L)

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
end EGReview

end CyclePartitionProof
