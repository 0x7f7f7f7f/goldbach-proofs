import Conjectures.TriangleLogSaving.Rq10.Yes
import Conjectures.TriangleLogSaving.Rq10.No

/- The 210-member family is exactly the rejection list for the
   switched test on all four-element subsets of the 17 rows. -/
open Finset RQTenData
namespace RTThreeSets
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

end RTThreeSets
