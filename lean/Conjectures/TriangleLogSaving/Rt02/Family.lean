import Conjectures.TriangleLogSaving.Rq10.Yes
import Conjectures.TriangleLogSaving.Rq10.No
import Conjectures.TriangleLogSaving.Rt02.PosSafe

/- RT02. The existing checked RQ10 catalogue determines W before any
   of the base rows is relaxed. We test the disjointness condition on
   its 210 denied masks and normalize the resulting family. -/
open Finset RQTenData
namespace RTTwoSets
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma sizes : ∀ m ∈ denied10, (pick m).card = 4 := by decide +kernel

/- Transfer the verified yes/no tests to an explicit description of the
   whole family. This uses every four-row test, including those for which
   the catalogue supplies a positive witness. -/
open scoped Classical in
lemma family (can : Finset ℕ → Prop)
    (yes : ∀ i ∈ range 553, ∀ J ⊆ pick (width10.get i), can J)
    (no : ∀ m ∈ denied10, ¬can (pick m)) :
    ∀ J, J ∈ (cols.powerset.filter fun S => S.card = 4 ∧ ¬can S) ↔
      ∃ m ∈ denied10, J = pick m := by
  have total : cols.card.choose 4 = 2380 := by decide +kernel
  have checked := (indexed_spec cat10_4OK total can yes no).1
  intro J
  constructor
  · intro hj
    obtain ⟨hs,h4,hno⟩ := mem_filter.mp hj
    have row4 : J ∈ powersetCard 4 cols := mem_powersetCard.mpr ⟨mem_powerset.mp hs,h4⟩
    have hf : J ∈ failures cat10_4 2380 :=
      Classical.byContradiction fun hn => hno ((checked J row4).mpr hn)
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hf
    obtain ⟨hr,hbig⟩ := mem_filter.mp hj'
    have step := (cat10_4OK j hr).2.2.2
    rw [ite_eq_right (Nat.not_lt.mpr hbig)] at step
    exact ⟨keyAt cat10_4 j,step,rfl⟩
  · rintro ⟨m,hm,rfl⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr (pick_subset m),sizes m hm,no m hm⟩

def moved : Finset ℕ := {22,24,29,83,87,93}
def baseRows := RQTenPub.bSet \ RQTenPub.eSet
def touching := baseRows.filter fun i => (RQTenPub.tab i ∩ moved).Nonempty
def special : Finset ℕ := {125,141,143,172,173}

def white : List ℕ := [92, 108, 120, 332, 1292, 2100, 2132, 2136, 2324, 2328, 2384, 3344, 16468, 18452, 18576, 18592, 19488, 33092, 34836, 34840, 34864, 34896, 34912, 34952, 35076, 35080, 35088, 35200, 35344, 35848, 51204, 51208, 65580, 65860, 65864, 66880, 67604, 67608, 67620, 67656, 67680, 67720, 67848, 67904, 81992, 84224, 98328, 100360, 100368, 114696, 114944]
def images (ms : List ℕ) : Finset (Finset ℕ) := (ms.map pick).toFinset

lemma in_images {J : Finset ℕ} {ms : List ℕ} :
    J ∈ images ms ↔ ∃ m ∈ ms, J = pick m := by
  rw [images,List.mem_toFinset,List.mem_map]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
lemma touching_eq : touching = special := by
  unfold touching baseRows
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma contained : RTTwoPos.rows ⊆ baseRows := by
  unfold baseRows
  decide +kernel

lemma split_special : ∀ i ∈ special, i ∈ RTTwoPos.rows ∨ i ∈ RTTwoPos.extra := by
  decide +kernel

lemma only_one : RTTwoPos.rows ∩ special = {125} := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
lemma unaffected : ∀ m ∈ denied10,
    (∀ i ∈ pick m, RQTenPub.tab i ∩ moved = ∅) ↔ m ∈ white := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma nested_lists : (∀ m ∈ RTTwoPos.safe, m ∈ white) ∧
    (∀ m ∈ white, m ∈ denied10) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma counts : (images white).card = 51 ∧ (images RTTwoPos.safe).card = 48 := by
  decide +kernel

open scoped Classical in
lemma keep_white {W : Finset (Finset ℕ)}
    (hw : ∀ J, J ∈ W ↔ ∃ m ∈ denied10, J = pick m) :
    (W.filter fun J => ∀ i ∈ J, RQTenPub.tab i ∩ moved = ∅) = images white := by
  ext J
  rw [mem_filter,hw,in_images]
  constructor
  · rintro ⟨⟨m,hm,rfl⟩,h⟩
    exact ⟨m,(unaffected m hm).mp h,rfl⟩
  · rintro ⟨m,hm,rfl⟩
    have hd := nested_lists.2 m hm
    exact ⟨⟨m,hd,rfl⟩,(unaffected m hd).mpr hm⟩

end RTTwoSets
