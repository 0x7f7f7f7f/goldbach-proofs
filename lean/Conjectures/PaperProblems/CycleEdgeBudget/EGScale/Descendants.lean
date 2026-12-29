import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Segments

namespace CyclePartitionProof

/-! Bounds and exact start-to-finish accounting for the descendants of a
single box or a consecutive block of boxes in the hierarchy. -/

namespace EGScale
open EGReview
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {s : ℕ → Scale V}
  {m i t : ℕ} {B E : List (Box V)} {p : ℝ}

namespace Segment

theorem cover (h : Segment s i B t E p) {b : Box V} (hb : b ∈ B)
    {v : V} (hv : v ∈ b.1) : ∃ a ∈ E, v ∈ a.1 := by
  induction h with
  | refl => exact ⟨b, hb, hv⟩
  | step _ last ih =>
    obtain ⟨a, ha, hmem⟩ := ih
    exact last.cover ha hmem

theorem inside (h : Segment s i B t E p) {a : Box V} (ha : a ∈ E) :
    ∃ b ∈ B, a.1 ⊆ b.1 := by
  induction h generalizing a with
  | refl => exact ⟨a, ha, Subset.refl _⟩
  | step _ last ih =>
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨a, ha, hsub, _⟩ := last.origin hc
    obtain ⟨b, hb, hsub'⟩ := ih ha
    exact ⟨b, hb, hsub.trans hsub'⟩

theorem final_boxes (h : Segment s i B t E p) (hi : i < t) (b : Box V) (hb : b ∈ E) :
    Admitted (s t).D b ∧ b.1.card ≤ ⌊(s (t - 1)).limit⌋₊ := by
  cases h with
  | refl => omega
  | step _ last =>
    refine ⟨last.admitted b hb, ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact last.small hc

/-- Bound the multiplicity at a fixed later level. -/
theorem order (h : Segment s i B t E p) (hs : Schedule s m) (ht : t ≤ m) :
    (boxOrder E : ℝ) ≤ 1.016 * boxOrder B := by
  suffices aux : (boxOrder E = boxOrder B) ∨
      ∃ j, t = j + 1 ∧ (boxOrder E : ℝ) ≤ (1 + 0.016 * (s j).e) * boxOrder B by
    rcases aux with he | ⟨j, rfl, he⟩
    · rw [he]
      linarith only [Nat.cast_nonneg (α := ℝ) (boxOrder B)]
    · exact he.trans (mul_le_mul_of_nonneg_right
        (by linarith only [(hs.ready j ht).unit]) (by positivity))
  induction h with
  | refl => exact .inl rfl
  | @step j A L k p _ last ih =>
    refine .inr ⟨j, rfl, last.order.2.1.trans ?_⟩
    have he := (hs.ready j ht).small
    have he' := (hs.ready j ht).unit
    have hp : (boxOrder A : ℝ) ≤ (1 + 0.016 * (1 / 2 * (s j).e)) * boxOrder B := by
      rcases ih (by omega) with heq | ⟨l, rfl, hle⟩
      · rw [heq]
        exact le_mul_of_one_le_left (by positivity) (by linarith only [he])
      · exact hle.trans (mul_le_mul_of_nonneg_right
          (by linarith only [hs.ratio l ht]) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left hp (by positivity))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [he, mul_nonneg he.le (sub_nonneg.mpr he')]) (by positivity)

theorem boxes {b : Box V} (h : Segment s i [b] t E p) (hi : i < t) :
    Boxes (boxUnion E) b.1 ⌊(s (t - 1)).limit⌋₊ E := by
  refine ⟨fun _ hv => h.cover (by simp : b ∈ [b]) hv, ?_,
    fun a ha => (h.final_boxes hi a ha).2, fun a ha => (h.final_boxes hi a ha).1.1,
    h.disjoint (by simp), rfl⟩
  intro a ha
  obtain ⟨x, hx, hsub⟩ := h.inside ha
  rw [List.mem_singleton.mp hx] at hsub
  exact hsub

end Segment

/-- Price assigned to the descendants after the selected pieces and
through the chosen boundary. -/
theorem Run.Valid.segment {r : Run V} {G : SimpleGraph V} (hr : r.Valid G s m)
    (hit : i ≤ t) (ht : t ≤ m) :
    Segment s i (r.boxes i) t (r.boxes t)
      (r.charge t - r.charge i + (r.spent s t - r.spent s i)) := by
  induction t, hit using Nat.le_induction with
  | base => simpa using (Segment.refl (s := s) (i := i) (B := r.boxes i))
  | succ t _ ih =>
    have h := (ih (by omega)).step (hr.layer t ht)
    have hc : r.charge (t + 1) = r.charge t + (r.cycles t : ℝ) := sum_range_succ _ _
    have hm : r.spent s (t + 1) = r.spent s t + (s t).rate * layerMass (r.children t) := sum_range_succ _ _
    rw [hr.next t ht, hc, hm]
    convert h using 1
    ring

end EGScale

end CyclePartitionProof
