import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Rejoin
import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Folding
import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Pieces

namespace CyclePartitionProof

/-!
The 37-times-order cycle and singleton partition under the three-sample
lemma alone. No hypotheses on the graph beyond finite and simple remain.
-/

namespace EGThirtySeven
open EGReview (Box boxOrder Parts)
open EGScale (Child PieceRule SamplingRule piece_rule)
open Finset SimpleGraph
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

namespace Fold
open PrefixSelection.Routing EGScale.Routing

variable {j : ℕ} {c : Child V} {J : SimpleGraph V} {B : List (Box V)}

noncomputable def Selected.zone (h : Selected j c J B) (t : Fin c.pieces.length) :
    Zone c.original.2 (endpoints j) (2 * batch j) (batch j) := by
  let P := c.pieces.get t
  have hp : P ∈ c.pieces := List.get_mem _ _
  have hl := (h.range hp).1
  have hu := (h.range hp).2
  have hc : Fintype.card (P : Set V) = P.card := Fintype.card_coe _
  have hr : P.card ≤ 2 ^ R j := by
    rw [Growth.size, hc, order] at hu
    exact_mod_cast hu
  exact {
    pts := P
    graph := available c P
    dec := inferInstance
    embeds := fun hxy => hxy.1
    d := capacity j
    L := length j
    expansion := by rw [capacity_eq]; exact h.expands hp
    two := by
      rw [Growth.size, hc] at hl
      exact_mod_cast (show (2:ℝ) ≤ P.card by linarith only [hl, expansion_large j])
    length := path_length (j := j) (r := P.card) (by
      simpa only [Growth.size, hc] using (h.range hp).2)
    minimum := by
      exact_mod_cast (show (144:ℝ) ≤ capacity j by linarith only [capacity_eq j, expansion_large j])
    width := width j
    area := area hr
  }

theorem Selected.fresh (h : Selected j c J B) (t : Fin c.pieces.length)
    (e : Sym2 ↥(h.zone t).pts) (he : e ∈ (h.zone t).graph.edgeSet) :
    Sym2.map Subtype.val e ∉ J.edgeSet := by
  induction e using Sym2.ind with
  | _ x y =>
    change (available c (c.pieces.get t)).Adj x y at he
    exact fun hJ => he.2 (h.sub (show J.Adj x.val y.val from hJ))

private theorem small_support {n : ℕ} (ih : Smaller.{u} n) (hb : batch j < n) :
    EGScale.Deferred.Small.{u} 37 (batch j) := by
  intro W fin dec G D hs hd
  have hc : Fintype.card (D : Set W) = D.card := Fintype.card_coe _
  have hh : Parts (G.induce (D : Set W)) (37 * D.card) := by
    simpa only [hc] using ih _ (hc.trans_le hd |>.trans_lt hb) (G.induce (D : Set W))
  exact hh.of_induce hs

/-- Replacing the boundary partition, then paying the unused edges of
the selected pieces, achieves the local saving for every selected child. -/
theorem local_estimate (piece : PieceRule.{u} (Fintype.card V))
    (ih : Smaller.{u} (Fintype.card V)) (hb : batch j < Fintype.card V) :
    LocalEstimate V j := by
  intro c J B h
  obtain ⟨X, hx⟩ := h.groups
  let Y (i : Fin B.length) := (B.get i).1
  let H (i : Fin B.length) := (B.get i).2
  have hapart : Pairwise fun i l => Disjoint (H i) (H l) :=
    pairwise_get h.boxes.disjoint (fun _ _ h => h.symm)
  have hall (e : Sym2 V) : e ∈ J.edgeSet ↔ ∃ i, e ∈ (H i).edgeSet := by
    rw [h.boxes.edges]
    constructor
    · rintro ⟨b, hin, he⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hin
      exact ⟨i, he⟩
    · rintro ⟨i, hi⟩
      exact ⟨B.get i, List.get_mem _ _, hi⟩
  obtain ⟨F, K, n, hsub, hdeg, hedge, hp, hn⟩ :=
    EGScale.Deferred.joint J (h.sub.trans h.smaller) (endpoint_pos j)
      (small_support ih hb) Y H (fun i => h.boxes.small _ (List.get_mem _ i))
      (fun i => h.boxes.supported _ (List.get_mem _ i)) hapart hall h.zone
      h.apart h.fresh X hx.batch hx.piece hx.cap hx.wide
  have hl : Lifted j c J K F := ⟨hsub, hdeg, hedge⟩
  apply hl.finish h piece hx hp
  unfold Y at hn
  rw [← Nat.cast_sum, batch_total] at hn
  simpa only [Nat.cast_ofNat] using hn

end Fold

/-- All local and global induction steps with a single sampling input. -/
theorem partition_of_samples (choose : SamplingRule.{u}) (G : SimpleGraph V) :
    Parts G (37 * Fintype.card V) := by
  suffices goal : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W = n →
      ∀ H : SimpleGraph W, Parts H (37 * Fintype.card W) from goal _ V rfl G
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W fin dec he H
    have hrec : Smaller.{u} (Fintype.card W) := by
      intro X inst deq hx
      exact ih _ (hx.trans_eq he) X rfl
    have relaxed : EGScale.Smaller.{u} (Fintype.card W) := by
      intro X inst deq hx J
      exact (hrec X hx J).mono (Nat.mul_le_mul_right _ (by decide))
    have piece := piece_rule choose relaxed
    have hs := schedule (V := W) piece
    obtain ⟨r, hr⟩ := hs.run H
    exact conclude hr hs (Fold.folded piece (fun _ => Fold.local_estimate piece hrec) H r hr)

end EGThirtySeven

end CyclePartitionProof
