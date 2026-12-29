import Conjectures.TriangleLogSaving.Rt05.Shared

open Finset RQTenData RTFiveNo
open scoped Classical
namespace RTFive

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma singles : ∀ j ∈ range 17, ∃ i ∈ cols, pick (2^j) = {i} := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem limit (f : ℕ → ℕ) (hf : turn fzero f) : Cnt f ≤ 16 := by
  have count : cols.card = 17 := by decide +kernel
  by_contra h
  unfold Cnt at h
  have eq : (cols.filter fun i => Ext f {i}) = cols :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have start : Joint f 0 := by
    intro j hj
    obtain ⟨i,hi,he⟩ := singles j (mem_range.mpr hj)
    have hmem : i ∈ cols.filter fun i => Ext f {i} := by rw [eq]; exact hi
    have good := (mem_filter.mp hmem).2
    rw [← he] at good
    obtain ⟨σ,ha,hb⟩ := lower_ext f (2^j) hf good
    exact ⟨σ,ha,hb,fun k _ => by simp⟩
  exact impossible start certificate sealed

end RTFive
