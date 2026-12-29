import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Hierarchy

namespace CyclePartitionProof

/-! One graph-level transition. Each child stores its original graph,
the list of expanding pieces and the graph reserved for later levels. -/

namespace EGReview
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem cost_exists (G : SimpleGraph V) : ∃ n, Parts G n :=
  ⟨_, Parts.singletons G⟩

/-- Minimum number of parts, on the ambient vertex type. -/
noncomputable def partCost (G : SimpleGraph V) : ℕ := Nat.find (cost_exists G)

theorem cost_parts (G : SimpleGraph V) : Parts G (partCost G) :=
  Nat.find_spec (cost_exists G)

theorem Parts.cost_le {G : SimpleGraph V} {n : ℕ} (h : Parts G n) : partCost G ≤ n :=
  Nat.find_min' (cost_exists G) h

/-- Cost of treating boxes separately, even if their vertex sets overlap. -/
noncomputable def familyCost (B : List (Box V)) : ℕ :=
  (B.map fun b => partCost b.2).sum

theorem union_cost {B : List (Box V)} (hd : B.Pairwise fun a b => Disjoint a.2 b.2) :
    partCost (boxUnion B) ≤ familyCost B := by
  induction B with
  | nil => exact Parts.empty.cost_le
  | cons b B ih =>
    obtain ⟨hb, hB⟩ := List.pairwise_cons.mp hd
    have hsep : Disjoint b.2 (boxUnion B) := by
      apply disjoint_edgeSet.mp
      apply Set.disjoint_left.mpr
      intro e he hu
      obtain ⟨a, ha, hea⟩ := (boxUnion_mem _ _).mp hu
      exact Set.disjoint_left.mp (disjoint_edgeSet.mpr (hb _ ha)) he hea
    exact ((cost_parts b.2).sup ((cost_parts (boxUnion B)).mono (ih hB)) hsep).cost_le

/-- A scale can require any additional property of the reserved edges,
such as a degree cap needed when a level is subsequently folded. -/
structure Scale (V : Type*) where
  D : ℝ
  e : ℝ
  h : ℝ
  reserve : ∀ A : Finset V, SimpleGraph (A : Set V) → Prop := fun _ _ => True

noncomputable def Scale.limit (s : Scale V) := 1024 * s.D / s.e ^ 2

/-- Numerical hypotheses and the sole local graph input for one scale. -/
structure Scale.Ready (s : Scale V) (d : ℝ) : Prop where
  pos : 0 < s.D
  small : 0 < s.e
  unit : s.e ≤ 1
  long : 46 ≤ 2 * s.D / s.e
  expansion : 0 < s.h
  size : s.h ≤ s.limit
  budget : s.h * (2 + Real.logb 2 (s.limit / s.h)) + 2 ≤ d
  piece : ∀ (G : SimpleGraph V) (A : Finset V), (A.card : ℝ) ≤ s.limit → s.h ≤ A.card →
    ExpandingOn G A s.h → ∃ E : SimpleGraph (A : Set V),
      E ≤ G.induce (A : Set V) ∧ E.edgeSet.ncard ≤ A.card ∧ s.reserve A E ∧
      ∃ k : ℕ, Parts (G.induce (A : Set V) \ E) k ∧ (k : ℝ) ≤ 1.06 * A.card

def Admitted (d : ℝ) (b : Box V) : Prop :=
  b.2.support ⊆ (b.1 : Set V) ∧ 2 * (b.2.edgeSet.ncard : ℝ) ≤ d * b.1.card

structure Child (V : Type*) where
  original : Box V
  pieces : List (Finset V)
  rest : SimpleGraph V

def Child.next (c : Child V) : Box V := (c.original.1, c.rest)

def layerMass (L : List (Child V)) := (L.map fun c => pieceOrder c.pieces).sum

/-- The selected piece graphs stay identifiable for later reassembly. -/
structure Child.Valid (s : Scale V) (d : ℝ) (c : Child V) : Prop where
  plan : CutPlan c.original.2 c.original.1 s.h c.pieces
  smaller : c.rest ≤ c.original.2
  next_ok : Admitted d c.next
  spares : ∀ A ∈ c.pieces, s.reserve A (c.rest.induce (A : Set V)) ∧
    (c.rest.induce (A : Set V)).edgeSet.ncard ≤ A.card
  cross : ∀ u v, c.original.2.Adj u v →
    (∀ A ∈ c.pieces, u ∈ A → v ∉ A) → c.rest.Adj u v
  fresh : (partCost (c.original.2 \ c.rest) : ℝ) ≤ 1.06 * pieceOrder c.pieces

variable {s : Scale V} {d : ℝ}

theorem Child.Valid.pay {c : Child V} (h : c.Valid s d) :
    (partCost c.original.2 : ℝ) ≤ partCost c.rest + 1.06 * pieceOrder c.pieces := by
  have hp := (cost_parts (c.original.2 \ c.rest)).sup (cost_parts c.rest) disjoint_sdiff_self_left
  rw [sdiff_sup_cancel h.smaller] at hp
  have hc := Nat.cast_le (α := ℝ) |>.mpr hp.cost_le
  rw [Nat.cast_add] at hc
  linarith only [hc, h.fresh]

theorem sum_rate {α : Type*} (L : List α) (f w : α → ℕ) {r : ℝ}
    (h : ∀ a ∈ L, (f a : ℝ) ≤ r * w a) :
    ((L.map f).sum : ℝ) ≤ r * (L.map w).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add (h _ (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem process (hs : s.Ready d) (b : Box V)
    (hb : b.2.support ⊆ (b.1 : Set V)) (hc : (b.1.card : ℝ) ≤ s.limit) :
    ∃ c : Child V, c.original = b ∧ c.Valid s d := by
  obtain ⟨P, hp⟩ := cut_plan b.2 b.1 hs.expansion
  have pick (A : Finset V) : ∃ E : SimpleGraph (A : Set V), A ∈ P →
      E ≤ b.2.induce (A : Set V) ∧ E.edgeSet.ncard ≤ A.card ∧ s.reserve A E ∧
      ∃ k : ℕ, Parts (b.2.induce (A : Set V) \ E) k ∧ (k : ℝ) ≤ 1.06 * A.card := by
    by_cases ha : A ∈ P
    · have hsize : (A.card : ℝ) ≤ s.limit :=
        (Nat.cast_le.mpr (card_le_card (hp.inside A ha))).trans hc
      obtain ⟨E, hE⟩ := hs.piece b.2 A hsize (hp.large A ha) (hp.expands A ha)
      exact ⟨E, fun _ => hE⟩
    · exact ⟨⊥, fun h => (ha h).elim⟩
  choose E hE using pick
  obtain ⟨R, hr, hsub, hres, hcross, havg, _⟩ :=
    hp.pass hb hs.expansion hs.size hc hs.budget E (fun A h => (hE A h).1)
      (fun A h => (hE A h).2.1)
  refine ⟨⟨b, P, R⟩, rfl, hp, hr, ⟨hsub, havg⟩, ?_, hcross, ?_⟩
  · intro A ha
    change s.reserve A (R.induce (A : Set V)) ∧ (R.induce (A : Set V)).edgeSet.ncard ≤ A.card
    rw [hres A ha]
    exact ⟨(hE A ha).2.2.1, (hE A ha).2.1⟩
  · let f (A : Finset V) := partCost (b.2.induce (A : Set V) \ E A)
    have hbound (A : Finset V) (ha : A ∈ P) : (f A : ℝ) ≤ 1.06 * A.card := by
      obtain ⟨k, hk, hk'⟩ := (hE A ha).2.2.2
      exact (Nat.cast_le.mpr hk.cost_le).trans hk'
    have hinside (u v : V) (h : (b.2 \ R).Adj u v) : ∃ A ∈ P, u ∈ A ∧ v ∈ A := by
      by_contra hn
      push Not at hn
      exact h.2 (hcross u v h.1 hn)
    have hcost : Parts (b.2 \ R) (P.map f).sum := by
      apply covered_parts _ hp.disjoint hinside
      intro A ha
      change Parts (b.2.induce (A : Set V) \ R.induce (A : Set V)) _
      rw [hres A ha]
      exact cost_parts _
    exact (Nat.cast_le.mpr hcost.cost_le).trans (sum_rate P f Finset.card hbound)

/-- The retained pieces of a single parent, with the cost of the initial
long cycles kept separate. -/
structure Branch (s : Scale V) (d : ℝ) (b : Box V) (L : List (Child V)) (k : ℕ) : Prop where
  boxes : Boxes (boxUnion (L.map Child.original)) b.1 ⌊s.limit⌋₊ (L.map Child.original)
  sub : boxUnion (L.map Child.original) ≤ b.2
  processed : ∀ c ∈ L, c.Valid s d
  extra : (boxOrder (L.map Child.original) : ℝ) ≤ (1 + 0.004 * s.e) * b.1.card
  cycles : (k : ℝ) ≤ b.1.card * s.e / 4
  stripped : Parts (b.2 \ boxUnion (L.map Child.original)) k

theorem Branch.lift {b : Box V} {L : List (Child V)} {k : ℕ} (h : Branch s d b L k)
    (n : ℕ) (hp : Parts (boxUnion (L.map Child.original)) n) : Parts b.2 (n + k) := by
  have hparts := h.stripped.sup hp disjoint_sdiff_self_left
  rwa [sdiff_sup_cancel h.sub, Nat.add_comm] at hparts

theorem branch_exists (hs : s.Ready d) (b : Box V) (hb : Admitted s.D b) :
    ∃ L k, Branch s d b L k := by
  have havg : 2 * (b.2.edgeFinset.card : ℝ) ≤ s.D * b.1.card := by
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
    exact hb.2
  obtain ⟨H, k, B, hle, hk, hB, hsum, hpaid, _⟩ :=
    scale_boxes_realized b.2 b.1 hb.1 hs.pos hs.small hs.unit hs.long havg
  have hproc (a : Box V) : ∃ c : Child V, a ∈ B → c.original = a ∧ c.Valid s d := by
    by_cases ha : a ∈ B
    · have hc : (a.1.card : ℝ) ≤ s.limit :=
        (Nat.cast_le.mpr (hB.small a ha)).trans (Nat.floor_le (hs.expansion.le.trans hs.size))
      obtain ⟨c, hv⟩ := process hs a (hB.supported _ ha) hc
      exact ⟨c, fun _ => hv⟩
    · exact ⟨⟨a, [], ⊥⟩, fun h => (ha h).elim⟩
  choose f hf using hproc
  have horig : (B.map f).map Child.original = B := by
    rw [List.map_map]
    exact List.map_congr_left (g := id) (fun a ha => (hf a ha).1) |>.trans (List.map_id _)
  refine ⟨B.map f, k, ?_, ?_, ?_, ?_, hk, ?_⟩
  · rwa [horig, hB.union_eq]
  · rwa [horig, hB.union_eq]
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact (hf a ha).2
  · rw [horig]
    exact hsum
  · rwa [horig, hB.union_eq]

/-- Children stay consecutive by parent, preserving every occurrence
of repeated vertex sets. The last parameter counts stripped cycles. -/
inductive Layer (s : Scale V) (d : ℝ) : List (Box V) → List (Child V) → ℕ → Prop where
  | nil : Layer s d [] [] 0
  | cons {b B L M k l} (a : Branch s d b L k) (tail : Layer s d B M l) :
      Layer s d (b :: B) (L ++ M) (k + l)

variable {B : List (Box V)} {L : List (Child V)} {k : ℕ}

theorem layer_exists (hs : s.Ready d) (B : List (Box V)) (hb : ∀ b ∈ B, Admitted s.D b) :
    ∃ L k, Layer s d B L k := by
  induction B with
  | nil => exact ⟨_, _, .nil⟩
  | cons b B ih =>
    obtain ⟨L, k, hL⟩ := branch_exists hs b (hb _ (by simp))
    obtain ⟨M, l, hM⟩ := ih (fun a ha => hb a (List.mem_cons_of_mem _ ha))
    exact ⟨_, _, .cons hL hM⟩

theorem Layer.valid (h : Layer s d B L k) : ∀ c ∈ L, c.Valid s d := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    intro c hc
    exact (List.mem_append.mp hc).elim (a.processed c) (ih c)

theorem Layer.admitted (h : Layer s d B L k) : ∀ b ∈ L.map Child.next, Admitted d b := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  exact (h.valid c hc).next_ok

theorem Layer.origin (h : Layer s d B L k) {c : Child V} (hc : c ∈ L) :
    ∃ b ∈ B, c.original.1 ⊆ b.1 ∧ c.original.2 ≤ b.2 := by
  induction h with
  | nil => simp at hc
  | cons a _ ih =>
    rcases List.mem_append.mp hc with ha | hb
    · have hmem := List.mem_map_of_mem (f := Child.original) ha
      exact ⟨_, List.mem_cons.mpr (.inl rfl), a.boxes.inside _ hmem,
        (a.boxes.graph_le hmem).trans a.sub⟩
    obtain ⟨b, hm, hsub⟩ := ih hb
    exact ⟨b, List.mem_cons_of_mem _ hm, hsub⟩

theorem Layer.disjoint (h : Layer s d B L k)
    (hd : B.Pairwise fun a b => Disjoint a.2 b.2) :
    L.Pairwise fun a b => Disjoint a.original.2 b.original.2 := by
  induction h with
  | nil => exact .nil
  | cons a tail ih =>
    obtain ⟨hb, hB⟩ := List.pairwise_cons.mp hd
    have hpair := a.boxes.disjoint
    rw [List.pairwise_map] at hpair
    refine List.pairwise_append.mpr ⟨hpair, ih hB, ?_⟩
    intro x hx y hy
    obtain ⟨b, hmem, _, hle⟩ := tail.origin hy
    exact (hb b hmem).mono
      ((a.boxes.graph_le (List.mem_map_of_mem (f := Child.original) hx)).trans a.sub) hle

theorem Layer.next_disjoint (h : Layer s d B L k)
    (hd : B.Pairwise fun a b => Disjoint a.2 b.2) :
    (L.map Child.next).Pairwise fun a b => Disjoint a.2 b.2 := by
  rw [List.pairwise_map]
  exact (h.disjoint hd).imp_of_mem fun ha hb hd' =>
    hd'.mono (h.valid _ ha).smaller (h.valid _ hb).smaller

theorem Layer.order (h : Layer s d B L k) :
    boxOrder B ≤ boxOrder (L.map Child.next) ∧
    (boxOrder (L.map Child.next) : ℝ) ≤ (1 + 0.004 * s.e) * boxOrder B ∧
    (k : ℝ) ≤ boxOrder B * s.e / 4 := by
  induction h with
  | nil => simp [boxOrder]
  | @cons b B L M k l a _ ih =>
    have he : boxOrder ((L ++ M).map Child.next) =
        boxOrder (L.map Child.original) + boxOrder (M.map Child.next) := by
      simp [boxOrder, Child.next, Function.comp_def]
    have hB : boxOrder (b :: B) = b.1.card + boxOrder B := rfl
    rw [he, hB, Nat.cast_add, Nat.cast_add, Nat.cast_add]
    exact ⟨Nat.add_le_add a.boxes.order_le ih.1, by linarith only [a.extra, ih.2.1],
      by linarith only [a.cycles, ih.2.2]⟩

theorem Layer.raw_cost (h : Layer s d B L k) :
    familyCost B ≤ k + familyCost (L.map Child.original) := by
  induction h with
  | nil => exact le_rfl
  | @cons b B L M k l a _ ih =>
    have hb : partCost b.2 ≤ familyCost (L.map Child.original) + k :=
      (a.lift _ ((cost_parts _).mono (union_cost a.boxes.disjoint))).cost_le
    have hsum : familyCost ((L ++ M).map Child.original) =
        familyCost (L.map Child.original) + familyCost (M.map Child.original) := by
      simp [familyCost]
    rw [hsum]
    change partCost b.2 + familyCost B ≤ _
    omega

private theorem processed_cost (h : ∀ c ∈ L, c.Valid s d) :
    layerMass L ≤ boxOrder (L.map Child.next) ∧
    (familyCost (L.map Child.original) : ℝ) ≤ familyCost (L.map Child.next) + 1.06 * layerMass L := by
  induction L with
  | nil => simp [layerMass, familyCost, boxOrder]
  | cons c L ih =>
    have hv := h c (by simp)
    obtain ⟨ho, hp⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨Nat.add_le_add hv.plan.counts.2 ho, ?_⟩
    change ((partCost c.original.2 + familyCost (L.map Child.original) : ℕ) : ℝ) ≤
      ((partCost c.rest + familyCost (L.map Child.next) : ℕ) : ℝ) +
      1.06 * ((pieceOrder c.pieces + layerMass L : ℕ) : ℝ)
    push_cast
    linarith only [hv.pay, hp]

theorem Layer.cost (h : Layer s d B L k) :
    layerMass L ≤ boxOrder (L.map Child.next) ∧
    (familyCost B : ℝ) ≤ familyCost (L.map Child.next) + k + 1.06 * layerMass L := by
  obtain ⟨ho, hp⟩ := processed_cost h.valid
  refine ⟨ho, ?_⟩
  have hr := Nat.cast_le (α := ℝ) |>.mpr (h.raw_cost)
  rw [Nat.cast_add] at hr
  linarith only [hp, hr]

theorem family_terminal (B : List (Box V)) (hd : d ≤ 2 ^ 144)
    (h : ∀ b ∈ B, Admitted d b) : (familyCost B : ℝ) ≤ 50.6 * boxOrder B := by
  apply sum_rate B (fun b => partCost b.2) (fun b => b.1.card)
  intro b hb
  have he : Boxes b.2 b.1 b.1.card [b] := by
    constructor
    · intro v hv
      exact ⟨b, by simp, hv⟩
    · simp
    · simp
    · simpa only [List.forall_mem_singleton] using (h b hb).1
    · simp
    · simp [boxUnion]
  have hs : 2 * (b.2.edgeSet.ncard : ℝ) ≤ 2 ^ 144 * b.1.card :=
    (h b hb).2.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  obtain ⟨n, hn, hn'⟩ := he.terminal (by simpa only [List.forall_mem_singleton] using hs)
  simp only [boxOrder, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hn'
  exact (Nat.cast_le.mpr hn.cost_le).trans hn'

end EGReview

end CyclePartitionProof
