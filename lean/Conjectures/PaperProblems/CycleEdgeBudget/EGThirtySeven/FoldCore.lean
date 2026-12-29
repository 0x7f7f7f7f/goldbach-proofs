import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Routes
import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Closing

namespace CyclePartitionProof

/-! Local input for folding a single selected box. The boundary graph J
contains just its descendants' retained edges. Batches may share vertices. -/

namespace EGThirtySeven.Fold
open EGReview (Box boxOrder Boxes boxUnion CutPlan pieceOrder partCost union_cons union_single
  cost_sup familyCost cost_parts)
open EGScale (Run Child Segment layerMass Admitted PieceRule)
open Finset SimpleGraph
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {n i j : ℕ}

structure Selected (j : ℕ) (c : Child V) (J : SimpleGraph V) (B : List (Box V)) : Prop where
  small : (c.original.1.card : ℝ) ≤ order j
  plan : CutPlan c.original.2 c.original.1 (expansion j) c.pieces
  smaller : c.rest ≤ c.original.2
  spares : ∀ A ∈ c.pieces, ∀ v, (((c.rest.induce (A : Set V)).neighborSet v).ncard : ℝ) ≤
    expansion j / 4
  cross : ∀ x y, c.original.2.Adj x y →
    (∀ A ∈ c.pieces, x ∈ A → y ∉ A) → c.rest.Adj x y
  sub : J ≤ c.rest
  boxes : Boxes J c.original.1 (batch j) B
  count : batch j * B.length ≤ batch j + 4 * c.original.1.card
  average : 2 * (J.edgeSet.ncard : ℝ) ≤ 1.016 * degree j * c.original.1.card

/-- The graph left for local lifting after removing all payments between
the selected level and the boundary. -/
def core (c : Child V) (J : SimpleGraph V) := c.original.2 \ (c.rest \ J)

def LocalEstimate (V : Type u) [Fintype V] [DecidableEq V] (j : ℕ) : Prop :=
  ∀ (c : Child V) (J : SimpleGraph V) (B : List (Box V)), Selected j c J B →
    (partCost (core c J) : ℝ) ≤ 37 * boxOrder B - 31.5 * pieceOrder c.pieces +
      0.35 * (1 / 2 : ℝ) ^ j * c.original.1.card

omit [Fintype V] [DecidableEq V] in
private theorem average_union {E : List (Box V)} {d : ℝ}
    (he : ∀ b ∈ E, Admitted d b) :
    2 * ((boxUnion E).edgeSet.ncard : ℝ) ≤ d * boxOrder E := by
  induction E with
  | nil => simp [boxUnion, boxOrder]
  | cons b E ih =>
    have h := (he b (by simp)).2
    have ht := ih (fun a ha => he a (List.mem_cons_of_mem _ ha))
    have hc := Set.ncard_union_le b.2.edgeSet (boxUnion E).edgeSet
    have hh := Nat.cast_le (α := ℝ) |>.mpr hc
    rw [Nat.cast_add] at hh
    rw [union_cons, edgeSet_sup, show boxOrder (b :: E) = b.1.card + boxOrder E from rfl,
      Nat.cast_add]
    linarith only [h, ht, hh]

/-- Extract the batches for one selected ancestor without changing the
boundary price. The bound for their number includes the final batch. -/
theorem localize (hi : i + j + 8 = depth n)
    (hs : Plan (standard n V) (depth n))
    {c : Child V} (hc : c.Valid (standard n V i) (standard n V (i + 1)).D)
    (hsmall : c.original.1.card ≤ ⌊(standard n V i).limit⌋₊)
    {E : List (Box V)} {p : ℝ}
    (h : Segment (standard n V) (i + 1) [c.next] (i + 8) E p) :
    ∃ B, Selected j c (boxUnion E) B ∧ boxOrder B ≤ boxOrder E := by
  have hsize : (boxOrder E : ℝ) ≤ 1.016 * c.original.1.card := by
    simpa [boxOrder, Child.next] using descendant_order h hs (by omega)
  have hh := hs.ready i (by omega)
  obtain ⟨hmax, hex, ht, _, hd⟩ := selected V hi
  have hy := (Nat.cast_le (α := ℝ) |>.mpr hsmall).trans
    (Nat.floor_le (hh.expansion.le.trans hh.size))
  have hlast := h.boxes (by omega)
  have hcap : 2 * ⌊(standard n V (i + 8 - 1)).limit⌋₊ ≤ batch j := by
    rw [show i + 8 - 1 = i + 7 by omega]
    have ha := hs.ready (i + 7) (by omega)
    have hl := (Nat.floor_le (ha.expansion.le.trans ha.size)).trans ht
    exact (Nat.mul_le_mul_left 2 (by exact_mod_cast hl : ⌊(standard n V (i + 7)).limit⌋₊
      ≤ 2 ^ sizeExp j)).trans (descendant j)
  obtain ⟨B, hb, ho, hcnt⟩ := hlast.batch hcap
  refine ⟨B, ⟨hy.trans hmax, hex ▸ hc.plan, hc.smaller, ?_, hc.cross, ?_, hb, ?_, ?_⟩, ho⟩
  · intro A hA
    rw [← hex]
    exact (hc.spares A hA).1
  · simpa only [union_single, Child.next] using h.subgraph
  · have hreal : 2 * (boxOrder E : ℝ) ≤ 4 * c.original.1.card :=
      by linarith only [hsize, Nat.cast_nonneg (α := ℝ) c.original.1.card]
    exact hcnt.trans (Nat.add_le_add_left (by exact_mod_cast hreal) _)
  · have ha := average_union (E := E) (fun b hb => (h.final_boxes (by omega) b hb).1)
    rw [hd] at ha
    have hp : 0 ≤ degree j := by unfold degree; positivity
    linarith only [ha, mul_le_mul_of_nonneg_left hsize hp]

/-- Fold all selected children, restricting the segment to one child
at a time. No uniqueness of a child's assigned vertex set is needed. -/
theorem local_to_family (hi : i + j + 8 = depth n)
    (hs : Plan (standard n V) (depth n)) (hlocal : LocalEstimate V j)
    {L : List (Child V)}
    (hv : ∀ c ∈ L, c.Valid (standard n V i) (standard n V (i + 1)).D)
    (hsmall : ∀ c ∈ L, c.original.1.card ≤ ⌊(standard n V i).limit⌋₊)
    {E : List (Box V)} {p : ℝ}
    (h : Segment (standard n V) (i + 1) (L.map Child.next) (i + 8) E p) :
    (familyCost (L.map Child.original) : ℝ) ≤ 37 * boxOrder E - 31.5 * layerMass L +
      0.35 * (1 / 2 : ℝ) ^ j * boxOrder (L.map Child.next) + p := by
  induction L generalizing E p with
  | nil =>
    have hp := h.removed (by simp)
    have hp' : 0 ≤ p := le_trans (by positivity) hp
    simp only [List.map_nil, familyCost, layerMass, boxOrder, List.sum_nil, Nat.cast_zero,
      mul_zero, sub_zero, add_zero]
    positivity
  | cons c L ih =>
    rw [List.map_cons, show c.next :: L.map Child.next = [c.next] ++ L.map Child.next from rfl] at h
    obtain ⟨P, Q, a, b, rfl, rfl, hP, hQ⟩ := h.separate
    have hc := hv c (by simp)
    obtain ⟨D, hd, hm⟩ := localize hi hs hc (hsmall c (by simp)) hP
    have hp := hlocal c _ D hd
    have hrem : (partCost (c.rest \ boxUnion P) : ℝ) ≤ a := by
      simpa only [union_single, Child.next] using hP.removed (by simp)
    have hsub : c.rest \ boxUnion P ≤ c.original.2 := sdiff_le.trans hc.smaller
    have ha : (partCost c.original.2 : ℝ) ≤ partCost (core c (boxUnion P)) +
        partCost (c.rest \ boxUnion P) := by
      have hh := cost_sup (disjoint_sdiff_self_left : Disjoint (core c (boxUnion P)) (c.rest \ boxUnion P))
      rw [sdiff_sup_cancel hsub] at hh
      exact hh
    have ht := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      (fun x hx => hsmall x (List.mem_cons_of_mem _ hx)) hQ
    have hcost : familyCost ((c :: L).map Child.original) =
        partCost c.original.2 + familyCost (L.map Child.original) := rfl
    have hmass : layerMass (c :: L) = pieceOrder c.pieces + layerMass L := rfl
    have horder : boxOrder ((c :: L).map Child.next) =
        c.original.1.card + boxOrder (L.map Child.next) := rfl
    have hsplit : boxOrder (P ++ Q) = boxOrder P + boxOrder Q := by simp [boxOrder]
    rw [hcost, hmass, horder, hsplit]
    push_cast
    linarith only [ha, hrem, hp, ht, Nat.cast_le (α := ℝ) |>.mpr hm]

/-- Replace one selected piece level with quotient paths and restore
every other edge at the exact previously charged price. -/
theorem folded (piece : PieceRule.{u} (Fintype.card V))
    (hl : ∀ j : ℕ, batch j < Fintype.card V → LocalEstimate V j)
    (G : SimpleGraph V) (r : Run V)
    (hr : r.Valid G (standard (Fintype.card V) V) (depth (Fintype.card V))) :
    Folding r G (standard (Fintype.card V) V) (depth (Fintype.card V)) := by
  intro i hi
  let n := Fintype.card V
  let j := depth n - (i + 8)
  have heq : i + j + 8 = depth n := by unfold j n; omega
  have hs : Plan (standard n V) (depth n) := schedule piece
  have hseg := hr.segment (by omega : i + 1 ≤ i + 8) hi
  rw [hr.next i (by omega)] at hseg
  have h := hr.layer i (by omega)
  have hcost := local_to_family heq hs (hl j (batch_small heq)) h.valid (fun _ => h.small) hseg
  rw [← hr.next i (by omega)] at hcost
  have hfirst := hr.cost i (by omega)
  have hraw := Nat.cast_le (α := ℝ) |>.mpr h.raw_cost
  rw [Nat.cast_add] at hraw
  have hinit := (caps hr hs i (by omega)).2.1
  have hbound : r.size (i + 1) ≤ 1.016 * n :=
    hinit.trans (mul_le_mul_of_nonneg_right
      (by linarith only [(hs.ready i (by omega)).unit]) (by positivity))
  obtain ⟨_, hend, hcycle⟩ := caps hr hs (i + 7) hi
  have he := (selected V heq).2.2.2.1
  rw [he] at hend hcycle
  have hc : r.charge (i + 1) = r.charge i + r.cycles i := sum_range_succ _ _
  have hm : r.spent (standard n V) (i + 1) = r.spent (standard n V) i +
      (standard n V i).rate * r.mass i := sum_range_succ _ _
  have hpaid : r.mass i ≤ (standard n V i).rate * r.mass i := by
    apply le_mul_of_one_le_left (by unfold Run.mass; positivity)
    rw [hs.paid i (by omega), price, show depth n - (i + 1) = j + 7 by omega, sample_tail]
    exact le_add_of_nonneg_right (by positivity)
  rw [hc, hm] at hcost
  have hw := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (1 / 2 : ℝ) ^ j)
  refine ⟨partCost G, cost_parts G, ?_⟩
  change (partCost G : ℝ) ≤ 37 * n - 32.5 * r.mass i + r.spent (standard n V) (i + 8) +
    1.5 * (1 / 2 : ℝ) ^ j * n
  change r.size (i + 8) ≤ (1 + 0.016 * (1 / 2 : ℝ) ^ j) * n at hend
  change r.charge (i + 8) ≤ 0.51 * (1 / 2 : ℝ) ^ j * n at hcycle
  unfold Run.mass Run.size at *
  linarith only [hcost, hfirst, hraw, hend, hcycle, hw, hpaid,
    show 0 ≤ (1 / 2 : ℝ) ^ j * n by positivity]

end EGThirtySeven.Fold

end CyclePartitionProof
