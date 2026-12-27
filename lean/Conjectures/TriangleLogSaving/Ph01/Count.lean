import Conjectures.TriangleLogSaving.Ph01.CountBase
import Conjectures.TriangleLogSaving.Pb06.Examples

namespace F.PH1
open Finset Cup Cup.PB06 Switch

/- Nine columns are forced by singleton probes. Four more probes require
   one member from each of four pairs. Thus there are only ten optional
   columns from which to choose the remaining six. -/
private def must : Finset ℕ := {630,43,441,4117,849,1856,4226,3090,2297}
private def eitherRows : Finset (Finset ℕ) :=
  {{4690,4692},{4690,11},{2672,408},{2672,2639}}

private def rest := ((allIds \ must).powersetCard 6).filter fun T =>
  ∀ P ∈ eitherRows, ∃ i ∈ must ∪ T, i ∈ P

private def targets := goodSets ∪ badSets

private def passed := (allIds.powersetCard 15).filter fun S => misses S = ∅

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem mustCert : ∀ i ∈ must,
    ∃ t ∈ ({2,4,35,37,45,50,538,639,725} : Finset ℕ),
    t < 784 ∧ ∀ j ∈ allIds, mt t j = true → j = i := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
private theorem pairsCert : ∀ P ∈ eitherRows,
    ∃ t ∈ ({0,33,51,718} : Finset ℕ),
    t < 784 ∧ ∀ j ∈ allIds, mt t j = true → j ∈ P := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem upper : passed ⊆ rest.image (fun T => must ∪ T) := by
  intro S hs
  obtain ⟨hs, hm⟩ := mem_filter.mp hs
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hs
  have hit (t : ℕ) (ht : t < 784) : ∃ j ∈ S, mt t j = true := by
    have le : (if t = 6 then 2 else 1) ≤ (S.filter fun j => mt t j).card :=
      le_of_not_gt fun h => (eq_empty_iff_forall_notMem.mp hm t)
        (mem_filter.mpr ⟨mem_range.mpr ht,h⟩)
    have pos : 0 < (S.filter fun j => mt t j).card :=
      lt_of_lt_of_le (by split <;> decide) le
    obtain ⟨j,hj⟩ := card_pos.mp pos
    exact ⟨j,mem_filter.mp hj⟩
  have incl : must ⊆ S := by
    intro i hi
    obtain ⟨t,_,ht,h⟩ := mustCert i hi
    obtain ⟨j,hj,hmj⟩ := hit t ht
    exact h j (sub hj) hmj ▸ hj
  refine mem_image.mpr ⟨S \ must, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩,
    union_sdiff_of_subset incl⟩
  · intro i hi
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  · rw [card_sdiff_of_subset incl,size]
    decide +kernel
  · rw [union_sdiff_of_subset incl]
    intro P hP
    obtain ⟨t,_,ht,h⟩ := pairsCert P hP
    obtain ⟨j,hj,hmj⟩ := hit t ht
    exact ⟨j,hj,h j (sub hj) hmj⟩

/- The four minimal covers suffice for all 784 probes, including the
   double requirement at probe six. -/
private def bases : Finset (Finset ℕ) :=
  {must ∪ {4690,2672}, must ∪ {4690,408,2639},
   must ∪ {11,4692,2672}, must ∪ {11,4692,408,2639}}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem covered : ∀ C ∈ bases, misses C = ∅ := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem listedRows : ∀ S ∈ targets,
    (S ⊆ allIds ∧ S.card = 15) ∧ ∃ C ∈ bases, C ⊆ S := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem bound : rest.card ≤ targets.card := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem classified : targets = passed := by
  apply eq_of_subset_of_card_le
  · intro S hs
    obtain ⟨h,C,hc,sub⟩ := listedRows S hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr h,
      subset_empty.mp ((covered C hc) ▸ misses_anti sub)⟩
  · exact (card_le_card upper).trans (card_image_le.trans bound)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem probeResults (h : add allIds ⊆ E) :
    ∀ S ∈ allIds.powersetCard 15, sep (B ∪ add S) ↔ S ∈ goodSets ∨ S ∈ badSets := by
  intro S hs
  have sub := (mem_powersetCard.mp hs).1
  have letters : S ⊆ alphabet := sub.trans (by decide +kernel : allIds ⊆ alphabet)
  have he : add S ⊆ E := (image_mono normRow sub).trans h
  obtain ⟨z,hz,ez⟩ := encode_image (distinct.mono letters) (fun _ hi => ax (letters hi))
  rw [Switch.sep_iff he hz, show (add S).image z = S from ez, ← mem_union,
    ← show targets = goodSets ∪ badSets from rfl, classified, passed, mem_filter]
  exact ⟨fun hm => ⟨hs,hm⟩, fun hm => hm.2⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
theorem summary : goodSets ⊆ allIds.powersetCard 15 ∧ goodSets.card = 64 ∧
    (goodSets.filter fun S => (nz S).card = 7).card = 33 ∧
    (goodSets.filter fun S => (nz S).card = 8).card = 26 ∧
    (goodSets.filter fun S => (nz S).card = 9).card = 5 := by
  refine ⟨fun S hs => mem_powersetCard.mpr ((listedRows S (mem_union.mpr (.inl hs))).1),?_⟩
  decide +kernel

end F.PH1
