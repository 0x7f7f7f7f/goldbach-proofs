import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Segments

namespace CyclePartitionProof

/-! Combine small descendant boxes without losing an edge, counting
both isolated vertices and repeated occurrences of boxes correctly. -/

namespace EGReview
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V]

private def region (L : List (Box V)) :=
  L.foldr (fun b T => b.1 ∪ T) (∅ : Finset V)

private theorem region_mem (L : List (Box V)) (v : V) :
    v ∈ region L ↔ ∃ b ∈ L, v ∈ b.1 := by
  induction L with
  | nil => simp [region]
  | cons b L ih =>
    change v ∈ b.1 ∪ region L ↔ _
    rw [mem_union, ih]
    simp

private def frontWeight (d : ℕ) : List (Box V) → ℕ
  | [] => 0
  | a :: L => 2 * a.1.card + d * L.length

private structure Packing (L D : List (Box V)) (d : ℕ) : Prop where
  vertices : region D = region L
  edges : boxUnion D = boxUnion L
  fits : ∀ b ∈ D, b.1.card ≤ d
  supported : ∀ b ∈ D, b.2.support ⊆ (b.1 : Set V)
  disjoint : D.Pairwise fun a b => Disjoint a.2 b.2
  order : boxOrder D ≤ boxOrder L
  price : frontWeight d D ≤ 2 * boxOrder L

private theorem pack (d : ℕ) (L : List (Box V))
    (hs : ∀ b ∈ L, 2 * b.1.card ≤ d)
    (hu : ∀ b ∈ L, b.2.support ⊆ (b.1 : Set V))
    (hd : L.Pairwise fun a b => Disjoint a.2 b.2) :
    ∃ D, Packing L D d := by
  induction L with
  | nil => exact ⟨[], rfl, rfl, by simp, by simp, .nil, le_rfl, Nat.zero_le _⟩
  | cons a L ih =>
    have hca := hs a (by simp)
    have hua := hu a (by simp)
    obtain ⟨ha, hL⟩ := List.pairwise_cons.mp hd
    obtain ⟨D, hp⟩ := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
      (fun b hb => hu b (List.mem_cons_of_mem _ hb)) hL
    have hsep : ∀ b ∈ D, Disjoint a.2 b.2 := by
      intro b hb
      have h : Disjoint a.2 (boxUnion D) := hp.edges.symm ▸ disjoint_tail ha
      exact h.mono_right (box_le_of_mem hb)
    have hreg : region (a :: D) = region (a :: L) :=
      congrArg (fun R => a.1 ∪ R) hp.vertices
    have heq : boxUnion (a :: D) = boxUnion (a :: L) :=
      congrArg (fun R => a.2 ⊔ R) hp.edges
    have hadd : boxOrder (a :: D) ≤ boxOrder (a :: L) := Nat.add_le_add_left hp.order _
    have hnew : frontWeight d (a :: D) ≤ 2 * boxOrder (a :: L) → ∃ T, Packing (a :: L) T d := by
      intro h
      refine ⟨a :: D, hreg, heq, ?_, ?_, List.pairwise_cons.mpr ⟨hsep, hp.disjoint⟩, hadd, h⟩
      · rw [List.forall_mem_cons]
        exact ⟨by omega, hp.fits⟩
      · rw [List.forall_mem_cons]
        exact ⟨hua, hp.supported⟩
    have hold := hp.price
    have hsum : boxOrder (a :: L) = a.1.card + boxOrder L := rfl
    cases D with
    | nil =>
      apply hnew
      simp only [frontWeight, List.length_nil, mul_zero, hsum]
      omega
    | cons b D =>
      by_cases hfit : a.1.card + b.1.card ≤ d
      · let c : Box V := (a.1 ∪ b.1, a.2 ⊔ b.2)
        have hc : c.1.card ≤ a.1.card + b.1.card := card_union_le _ _
        refine ⟨c :: D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · apply Eq.trans _ hreg
          exact union_assoc a.1 b.1 (region D)
        · apply Eq.trans _ heq
          exact sup_assoc a.2 b.2 (boxUnion D)
        · rw [List.forall_mem_cons]
          exact ⟨hc.trans hfit, fun x hx => hp.fits x (List.mem_cons_of_mem _ hx)⟩
        · rw [List.forall_mem_cons]
          refine ⟨?_, fun x hx => hp.supported x (List.mem_cons_of_mem _ hx)⟩
          rintro v ⟨w, h⟩
          rcases (sup_adj _ _ _ _).mp h with h | h
          · exact mem_union_left _ (hua h.mem_support_left)
          · exact mem_union_right _ (hp.supported b (by simp) h.mem_support_left)
        · obtain ⟨hb, hD⟩ := List.pairwise_cons.mp hp.disjoint
          refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hD⟩
          exact disjoint_sup_left.mpr ⟨hsep _ (List.mem_cons_of_mem _ hx), hb x hx⟩
        · apply le_trans _ hadd
          change c.1.card + boxOrder D ≤ a.1.card + (b.1.card + boxOrder D)
          omega
        · rw [frontWeight, hsum]
          rw [frontWeight] at hold
          omega
      · apply hnew
        rw [frontWeight, List.length_cons, mul_add, mul_one, hsum]
        rw [frontWeight] at hold
        omega

/-- At most 1 + twice the total initial order divided by the capacity
many batches. A batch uses only the union of its assigned vertices. -/
theorem Boxes.batch {G : SimpleGraph V} {S : Finset V} {Y d : ℕ} {L : List (Box V)}
    (h : Boxes G S Y L) (hY : 2 * Y ≤ d) :
    ∃ D, Boxes G S d D ∧ boxOrder D ≤ boxOrder L ∧
      d * D.length ≤ d + 2 * boxOrder L := by
  obtain ⟨D, hp⟩ := pack d L (fun b hb => (Nat.mul_le_mul_left _ (h.small b hb)).trans hY)
    h.supported h.disjoint
  refine ⟨D, ⟨?_, ?_, hp.fits, hp.supported, hp.disjoint, hp.edges.trans h.union_eq⟩, hp.order, ?_⟩
  · intro v hv
    rw [← region_mem, hp.vertices, region_mem]
    exact h.cover v hv
  · intro b hb v hv
    have hh := (region_mem D v).mpr ⟨b, hb, hv⟩
    rw [hp.vertices, region_mem] at hh
    obtain ⟨c, hc, hmem⟩ := hh
    exact h.inside _ hc hmem
  · have hprice := hp.price
    cases D with
    | nil => simp
    | cons b D =>
      rw [frontWeight] at hprice
      rw [List.length_cons, mul_add, mul_one]
      omega

end EGReview

end CyclePartitionProof
