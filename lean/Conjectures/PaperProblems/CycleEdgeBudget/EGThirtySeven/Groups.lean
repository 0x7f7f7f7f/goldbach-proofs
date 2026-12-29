import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.FoldCore

namespace CyclePartitionProof

/-! Assign each eligible vertex to exactly one batch. Entire small groups
are skipped. The loss estimate counts a high-degree vertex at most once. -/

namespace EGThirtySeven.Fold
open EGReview (Box boxOrder pieceOrder)
open EGScale (Child)
open Finset SimpleGraph
open scoped Classical

variable {V I T : Type*} [DecidableEq V] [Fintype I] [Fintype T]

/-- Select a batch per vertex before forming the active groups. The Option
type admits empty lists of batches without requiring an arbitrary fallback. -/
private theorem assign (Y : I → Finset V) (P : T → Finset V)
    (hd : Pairwise fun t u => Disjoint (P t) (P u))
    (hc : ∀ t, ∀ v ∈ P t, ∃ i, v ∈ Y i) (bad : Finset V) (m : ℕ) :
    ∃ X : I → T → Finset V,
      (∀ i t, X i t ⊆ Y i) ∧ (∀ i t, X i t ⊆ P t) ∧
      (∀ i t, X i t = ∅ ∨ m ≤ (X i t).card) ∧
      (∀ i t, Disjoint (X i t) bad) ∧
      (∀ t, Pairwise fun i l => Disjoint (X i t) (X l t)) ∧
      (∑ t, (P t).card) ≤ (∑ i, ∑ t, (X i t).card) +
        Fintype.card I * Fintype.card T * m + bad.card := by
  classical
  have choose (v : V) : ∃ o : Option I, (∀ i, o = some i → v ∈ Y i) ∧
      (∀ t, v ∈ P t → ∃ i, o = some i) := by
    by_cases h : ∃ t, v ∈ P t
    · obtain ⟨t, ht⟩ := h
      obtain ⟨i, hi⟩ := hc _ _ ht
      refine ⟨some i, ?_, fun _ _ => ⟨i, rfl⟩⟩
      rintro j h
      exact Option.some.inj h ▸ hi
    · exact ⟨none, by simp, fun t ht => (h ⟨t, ht⟩).elim⟩
  choose f hf using choose
  let D (i : I) (t : T) := (P t \ bad).filter (fun v => f v = some i)
  let X (i : I) (t : T) := if m ≤ (D i t).card then D i t else ∅
  have member (i : I) (t : T) (v : V) (h : v ∈ X i t) :
      (v ∈ P t ∧ v ∉ bad) ∧ f v = some i := by
    have hv : v ∈ D i t := by
      unfold X at h
      split at h
      · exact h
      · simp at h
    exact ⟨mem_sdiff.mp (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
  refine ⟨X, fun i t v h => (hf v).1 _ (member i t v h).2,
    fun i t v h => (member i t v h).1.1, ?_, ?_, ?_, ?_⟩
  · intro i t
    unfold X
    split
    · exact .inr ‹_›
    · exact .inl rfl
  · exact fun i t => disjoint_left.mpr fun v hv => (member i t v hv).1.2
  · intro t i l hil
    exact disjoint_left.mpr fun v hv hw =>
      hil (Option.some.inj ((member _ _ _ hv).2.symm.trans (member _ _ _ hw).2))
  have hbad : (∑ t, (P t ∩ bad).card) ≤ bad.card := by
    have hdis : (↑(univ : Finset T) : Set T).PairwiseDisjoint (fun t => P t ∩ bad) :=
      fun _ _ _ _ h => (hd h).mono inter_subset_left inter_subset_left
    rw [← card_biUnion hdis]
    exact card_le_card fun _ h => by
      obtain ⟨_, _, h⟩ := mem_biUnion.mp h
      exact (mem_inter.mp h).2
  have heach (t : T) :
      (P t).card ≤ (∑ i, ((X i t).card + m)) + (P t ∩ bad).card := by
    have hsub : P t \ bad ⊆ univ.biUnion (fun i => D i t) := by
      intro v hv
      obtain ⟨i, hi⟩ := (hf v).2 t (mem_sdiff.mp hv).1
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hv, hi⟩⟩
    have hbound : (P t \ bad).card ≤ ∑ i, ((X i t).card + m) := by
      refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum ?_))
      intro i _
      unfold X
      split <;> omega
    have hsplit := card_sdiff_add_card_inter (P t) bad
    omega
  have hall := sum_le_sum (s := univ) (fun t _ => heach t)
  rw [sum_add_distrib, sum_comm] at hall
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_assoc] at hall
  exact hall.trans (Nat.add_le_add_left hbad _)

omit [DecidableEq V] in
theorem piece_total (P : List (Finset V)) :
    (∑ t, (P.get t).card) = pieceOrder P := by
  have h := congrArg (fun L : List (Finset V) => (L.map Finset.card).sum) (List.ofFn_get P)
  simpa only [pieceOrder, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h

omit [DecidableEq V] in
theorem batch_total (B : List (Box V)) :
    (∑ i, (B.get i).1.card) = boxOrder B := by
  have h := congrArg (fun L : List (Box V) => (L.map fun b => b.1.card).sum) (List.ofFn_get B)
  simpa only [boxOrder, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h

theorem pairwise_get {α : Type*} {L : List α} {r : α → α → Prop}
    (h : L.Pairwise r) (hs : ∀ x y, r x y → r y x) :
    Pairwise fun i j => r (L.get i) (L.get j) := by
  rw [← List.ofFn_get L, List.pairwise_ofFn] at h
  intro i j hij
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact h h'
  · exact hs _ _ (h h')

variable [Fintype V] {J : SimpleGraph V} [DecidableRel J.Adj] {j : ℕ}
  {c : Child V} {B : List (Box V)}

private def high (J : SimpleGraph V) [DecidableRel J.Adj] (j : ℕ) : Finset V :=
  univ.filter fun v => endpoints j < J.degree v

private theorem high_count (h : Selected j c J B) :
    ((high J j).card : ℝ) ≤ 1.016 * degree j / endpoints j * c.original.1.card := by
  have hp : (0 : ℝ) < endpoints j := by exact_mod_cast endpoint_pos j
  have hh : endpoints j * (high J j).card ≤ 2 * J.edgeFinset.card := by
    rw [← J.sum_degrees_eq_twice_card_edges, mul_comm, ← smul_eq_mul, ← sum_const]
    exact (sum_le_sum (fun v hv => (mem_filter.mp hv).2.le)).trans
      (sum_le_sum_of_subset (subset_univ _))
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
  exact le_trans (by exact_mod_cast hh) h.average

private theorem skipped (h : Selected j c J B) :
    ((B.length * c.pieces.length * minimum j + (high J j).card : ℕ) : ℝ) ≤
      0.01 * (1 / 2 : ℝ) ^ j * c.original.1.card := by
  have hb : (0 : ℝ) < batch j := by unfold batch; positivity
  have he := expansion_pos j
  have hcnt : (B.length : ℝ) ≤ 1 + 4 * c.original.1.card / batch j := by
    have hh : (batch j : ℝ) * B.length ≤ batch j + 4 * c.original.1.card :=
      by exact_mod_cast h.count
    rw [← sub_le_iff_le_add', le_div_iff₀ hb]
    linarith only [hh]
  have hp : (c.pieces.length : ℝ) ≤ c.original.1.card / expansion j := by
    rw [le_div_iff₀ he, mul_comm]
    exact h.plan.counts.1.trans (Nat.cast_le.mpr h.plan.counts.2)
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul hcnt hp (by positivity) (by positivity)) (Nat.cast_nonneg (α := ℝ) (minimum j))
  push_cast
  apply le_trans (add_le_add ht (high_count h))
  apply le_trans _ (mul_le_mul_of_nonneg_right (loss h.small) (by positivity))
  exact le_of_eq (by ring)

/-- The groups are indexed by batch first and then by piece. -/
structure Groups (j : ℕ) (c : Child V) (J : SimpleGraph V) [DecidableRel J.Adj]
    (B : List (Box V)) (X : Fin B.length → Fin c.pieces.length → Finset V) : Prop where
  batch : ∀ i t, X i t ⊆ (B.get i).1
  piece : ∀ i t, X i t ⊆ c.pieces.get t
  wide : ∀ i t, X i t = ∅ ∨ 16384000 * endpoints j ^ 2 ≤ (X i t).card
  cap : ∀ i t, ∀ v ∈ X i t, J.degree v ≤ endpoints j
  unique : ∀ t, Pairwise fun i l => Disjoint (X i t) (X l t)
  volume : (pieceOrder c.pieces : ℝ) ≤ (∑ i, ∑ t, ((X i t).card : ℝ)) +
    0.01 * (1 / 2 : ℝ) ^ j * c.original.1.card

theorem Selected.groups (h : Selected j c J B) :
    ∃ X, Groups j c J B X := by
  have hc (t : Fin c.pieces.length) (v : V) (hv : v ∈ c.pieces.get t) :
      ∃ i, v ∈ (B.get i).1 := by
    obtain ⟨b, hb, hmem⟩ := h.boxes.cover v (h.plan.inside _ (List.get_mem _ _) hv)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
    exact ⟨i, hmem⟩
  obtain ⟨X, hx, hp, hw, hh, hu, htot⟩ :=
    assign (fun i => (B.get i).1) c.pieces.get
      (pairwise_get h.plan.disjoint (fun _ _ hd => hd.symm)) hc (high J j) (minimum j)
  refine ⟨X, hx, hp, fun i t => (hw i t).imp_right ((class_size j).trans ·), ?_, hu, ?_⟩
  · intro i t v hv
    exact le_of_not_gt fun hbad =>
      disjoint_left.mp (hh i t) hv (mem_filter.mpr ⟨mem_univ _, hbad⟩)
  · rw [piece_total, Fintype.card_fin, Fintype.card_fin, add_assoc] at htot
    have ht := Nat.cast_le (α := ℝ) |>.mpr htot
    rw [Nat.cast_add, Nat.cast_sum] at ht
    simp only [Nat.cast_sum] at ht
    exact ht.trans (add_le_add_right (skipped h) _)

end EGThirtySeven.Fold

end CyclePartitionProof
