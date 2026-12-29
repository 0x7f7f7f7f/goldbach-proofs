import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Separation
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Transport

namespace CyclePartitionProof

/-!
Assign every edge to exactly one small box. An assigned vertex may occur
in several boxes. Box order counts assigned vertices, including isolates.
-/

namespace EGReview
open SimpleGraph Finset

abbrev Box (V : Type*) := Finset V × SimpleGraph V

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {B : List (Box V)} {L T Y : ℕ}

/-- Vertex count with multiplicity. -/
def boxOrder (B : List (Box V)) : ℕ := (B.map (fun b => b.1.card)).sum

/-- Union of all edge sets on the original carrier. -/
def boxUnion (B : List (Box V)) : SimpleGraph V := B.foldr (fun b H => b.2 ⊔ H) ⊥

theorem boxUnion_mem (B : List (Box V)) (e : Sym2 V) :
    e ∈ (boxUnion B).edgeSet ↔ ∃ b ∈ B, e ∈ b.2.edgeSet := by
  induction B with
  | nil => simp [boxUnion]
  | cons b B ih =>
    change e ∈ (b.2 ⊔ boxUnion B).edgeSet ↔ _
    rw [edgeSet_sup, Set.mem_union, ih]
    simp

theorem box_le_of_mem {b : Box V} (hb : b ∈ B) : b.2 ≤ boxUnion B :=
  edgeSet_subset_edgeSet.mp fun e he => (boxUnion_mem B e).mpr ⟨b, hb, he⟩

/-- A family covers its prescribed vertices and partitions its edges into
graphs supported on the respective boxes. -/
structure Boxes (G : SimpleGraph V) (S : Finset V) (Y : ℕ) (B : List (Box V)) : Prop where
  cover : ∀ v ∈ S, ∃ b ∈ B, v ∈ b.1
  inside : ∀ b ∈ B, b.1 ⊆ S
  small : ∀ b ∈ B, b.1.card ≤ Y
  supported : ∀ b ∈ B, b.2.support ⊆ (b.1 : Set V)
  disjoint : B.Pairwise fun a b => Disjoint a.2 b.2
  union_eq : boxUnion B = G

theorem Boxes.graph_le (h : Boxes G S Y B) {b : Box V} (hb : b ∈ B) : b.2 ≤ G :=
  (box_le_of_mem hb).trans h.union_eq.le

theorem Boxes.edges (h : Boxes G S Y B) (e : Sym2 V) :
    e ∈ G.edgeSet ↔ ∃ b ∈ B, e ∈ b.2.edgeSet :=
  h.union_eq ▸ boxUnion_mem B e

variable [DecidableEq V]

/-- Combine partitions obtained on the individual, smaller vertex types. -/
theorem Boxes.parts (h : Boxes G S Y B) (f : Box V → ℕ)
    (hp : ∀ b ∈ B, Parts (b.2.induce (b.1 : Set V)) (f b)) :
    Parts G (B.map f).sum := by
  rw [← h.union_eq]
  have hd := h.disjoint
  have hs := h.supported
  clear h
  induction B with
  | nil => exact Parts.empty
  | cons a B ih =>
    obtain ⟨hdis, hrest⟩ := List.pairwise_cons.mp hd
    have ha : Parts a.2 (f a) :=
      (hp a (by simp)).of_induce (hs a (by simp))
    have hB := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)) hrest
      (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    have hsep : Disjoint a.2 (boxUnion B) := by
      apply disjoint_edgeSet.mp
      apply Set.disjoint_left.mpr
      intro e he hmem
      obtain ⟨b, hb, heb⟩ := (boxUnion_mem B e).mp hmem
      exact Set.disjoint_left.mp (disjoint_edgeSet.mpr (hdis b hb)) he heb
    exact ha.sup hB hsep

private abbrev region (G : SimpleGraph V) (S : Finset V) :=
  (G.induce (S : Set V)).spanningCoe

omit [DecidableEq V] in
private theorem region_adj {u v : V} :
    (region G S).Adj u v ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  constructor
  · rintro ⟨_, a, b, he, rfl, rfl⟩
    exact ⟨he, a.property, b.property⟩
  · rintro ⟨he, hu, hv⟩
    exact ⟨he.ne, ⟨u, hu⟩, ⟨v, hv⟩, he, rfl, rfl⟩

private theorem removed_support {W X : Finset V} (hW : W ⊆ X)
    (hsep : ∀ u ∈ W, ∀ v ∈ S, G.Adj u v → v ∈ X) :
    (region G S \ region G (S \ W)).support ⊆ (X : Set V) := by
  rintro u ⟨v, h⟩
  obtain ⟨huv, hn⟩ := (sdiff_adj _ _ _ _).mp h
  obtain ⟨he, hu, hv⟩ := region_adj.mp huv
  by_cases ha : u ∈ W
  · exact hW ha
  by_cases hb : v ∈ W
  · exact hsep v hb u hu he.symm
  exact (hn (region_adj.mpr ⟨he, mem_sdiff.mpr ⟨hu, ha⟩, mem_sdiff.mpr ⟨hv, hb⟩⟩)).elim

private theorem prepend_box {W X : Finset V} (hW : W ⊆ X) (hX : X ⊆ S) (hy : X.card ≤ Y)
    (hsep : ∀ u ∈ W, ∀ v ∈ S, G.Adj u v → v ∈ X)
    (hB : Boxes (region G (S \ W)) (S \ W) Y B) :
    Boxes (region G S) S Y ((X, region G S \ region G (S \ W)) :: B) := by
  have hle : region G (S \ W) ≤ region G S := by
    intro u v he
    obtain ⟨e, hu, hv⟩ := region_adj.mp he
    exact region_adj.mpr ⟨e, (mem_sdiff.mp hu).1, (mem_sdiff.mp hv).1⟩
  constructor
  · intro v hv
    by_cases hw : v ∈ W
    · exact ⟨_, by exact List.mem_cons.mpr (.inl rfl), hW hw⟩
    obtain ⟨b, hb, hmem⟩ := hB.cover v (mem_sdiff.mpr ⟨hv, hw⟩)
    exact ⟨b, List.mem_cons_of_mem _ hb, hmem⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hX
    · exact (hB.inside b hb).trans sdiff_subset
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hy
    · exact hB.small b hb
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact removed_support hW hsep
    · exact hB.supported b hb
  · refine List.pairwise_cons.mpr ⟨?_, hB.disjoint⟩
    exact fun _ hb => disjoint_sdiff_self_left.mono_right (hB.graph_le hb)
  · change region G S \ region G (S \ W) ⊔ boxUnion B = _
    rw [hB.union_eq, sdiff_sup_cancel hle]

private theorem boxes_aux (G : SimpleGraph V) (hT : 2 ≤ T) (hL : 0 < L)
    (hY : 2 * L + T ≤ Y + 1) (hcy : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ T)
    (S : Finset V) : ∃ B, Boxes (region G S) S Y B ∧ L * boxOrder B ≤ S.card * (L + T) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.card ≤ Y
    · refine ⟨[(S, region G S)], ?_, ?_⟩
      · constructor
        · intro v hv
          exact ⟨_, List.mem_singleton_self _, hv⟩
        · simpa only [List.forall_mem_singleton] using (Subset.refl S)
        · simpa only [List.forall_mem_singleton] using hs
        · simp only [List.forall_mem_singleton]
          rintro u ⟨v, e⟩
          exact (region_adj.mp e).2.1
        · simp
        · simp [boxUnion]
      · simp only [boxOrder, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [Nat.mul_comm L]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    obtain ⟨W, X, hw, hx, hlo, hhi, hsize, hsep⟩ :=
      dfs_separator G hT hL hcy S (by omega)
    have hwS := hw.trans hx
    have hlt : S \ W ⊂ S := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      obtain ⟨v, hv⟩ := card_pos.mp (hL.trans_le hlo)
      exact (mem_sdiff.mp (h (hwS hv))).2 hv
    obtain ⟨B, hb, hc⟩ := ih _ hlt
    refine ⟨_, prepend_box hw hx (by omega) hsep hb, ?_⟩
    have hcost : L * X.card ≤ W.card * (L + T) := by
      calc
        _ ≤ L * (W.card + T) := Nat.mul_le_mul_left _ hsize
        _ = W.card * L + L * T := by ring
        _ ≤ _ := by
          rw [Nat.mul_add]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlo) _
    change L * (X.card + boxOrder B) ≤ _
    rw [Nat.mul_add]
    refine (Nat.add_le_add hcost hc).trans ?_
    rw [← Nat.add_mul, Nat.add_comm, card_sdiff_add_card_eq_card hwS]

/-- Bounded circumference gives a partition into small boxes with
multiplicative overhead at most T / L. -/
theorem dfs_boxes (G : SimpleGraph V) (hT : 2 ≤ T) (hL : 0 < L)
    (hY : 2 * L + T ≤ Y + 1) (hcy : ∀ z (c : G.Walk z z), c.IsCycle → c.length ≤ T)
    (S : Finset V) (hs : G.support ⊆ (S : Set V)) :
    ∃ B, Boxes G S Y B ∧ L * boxOrder B ≤ S.card * (L + T) := by
  have h := boxes_aux G hT hL hY hcy S
  rwa [show region G S = G from spanningCoe_induce_eq_self.mpr hs] at h

end EGReview

end CyclePartitionProof
