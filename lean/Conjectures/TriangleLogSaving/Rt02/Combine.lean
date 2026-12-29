import Conjectures.TriangleLogSaving.Rt02.Family
import Conjectures.TriangleLogSaving.Rt02.Neg

namespace RTTwoSets
open Finset
open RQTenData (pick denied10)
open RTTwoPos (Relax rows safe extra)

/- Both exclusions are made on the very same witness list. The first
   projection excludes all the other base rows. The second singles out
   three of the 51 masks using a touching row in each case. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma masks_checked : ∀ p ∈ RTTwoNeg.failures, p.2 ∈ denied10 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma rows_checked : ∀ i ∈ baseRows, i ∉ rows →
    ∃ p ∈ RTTwoNeg.failures, p.1 = i := by
  unfold baseRows
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
lemma exceptions : ∀ m ∈ white, m ∉ safe →
    ∃ p ∈ RTTwoNeg.failures, p.1 ∈ special ∧ p.2 = m := by
  decide +kernel

section
open scoped Classical
variable {W : Finset (Finset ℕ)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma row_eq (full : ∀ i ∈ rows, ∀ k ∈ denied10, Relax i (pick k))
    (hw : ∀ J, J ∈ W ↔ ∃ m ∈ denied10, J = pick m) :
    (baseRows.filter fun i => ∀ J ∈ W, Relax i J) = rows := by
  ext i
  rw [mem_filter]
  constructor
  · rintro ⟨hi,h⟩
    by_contra hn
    obtain ⟨p,hp,rfl⟩ := rows_checked i hi hn
    exact RTTwoNeg.denied p hp (h _ ((hw _).mpr ⟨_,masks_checked p hp,rfl⟩))
  · intro hi
    refine ⟨contained hi,?_⟩
    intro J hj
    obtain ⟨m,hm,rfl⟩ := (hw J).mp hj
    exact full i hi m hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma survivors (full : ∀ i ∈ rows, ∀ k ∈ denied10, Relax i (pick k))
    (more : ∀ i ∈ extra, ∀ k ∈ safe, Relax i (pick k)) :
    ((images white).filter fun J => ∀ i ∈ special, Relax i J) = images safe := by
  ext J
  rw [mem_filter,in_images,in_images]
  constructor
  · rintro ⟨⟨m,hm,rfl⟩,pass⟩
    refine ⟨m,?_,rfl⟩
    by_contra hn
    obtain ⟨p,hp,hi,rfl⟩ := exceptions m hm hn
    exact RTTwoNeg.denied p hp (pass p.1 hi)
  · rintro ⟨m,hm,rfl⟩
    have hw := nested_lists.1 m hm
    refine ⟨⟨m,hw,rfl⟩,?_⟩
    intro i hi
    rcases split_special i hi with h|h
    · exact full i h m (nested_lists.2 m hw)
    exact more i h m hm

end
end RTTwoSets
