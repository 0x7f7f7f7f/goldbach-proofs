import Conjectures.TriangleLogSaving.Rq10.Yes
import Conjectures.TriangleLogSaving.Rq10.No

section
open Finset
namespace RQTenData

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma nThree : cols.card.choose 3 = 680 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma nFour : cols.card.choose 4 = 2380 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma forbidden_card : ∀ J ∈ forbidden, J ⊆ cols ∧ J.card = 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma upto_three (s : Bool) (h : ∀ K ∈ powersetCard 3 cols, Can s K) :
    ∀ J ∈ cols.powerset, J.card ≤ 3 → Can s J := by
  intro J hj hn
  obtain ⟨K,hk,hk',he⟩ := exists_subsuperset_card_eq (mem_powerset.mp hj) hn
    (by decide : 3 ≤ cols.card)
  exact smaller hk (h _ (mem_powersetCard.mpr ⟨hk',he⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma old_three : ∀ J ∈ cols.powerset, J.card ≤ 3 → Can false J := by
  apply upto_three
  intro J hj
  apply ((indexed_spec cat0_3OK nThree (Can false) positive0 negative0).1 J hj).mpr
  rw [triple0]
  exact notMem_empty _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma new_three : ∀ J ∈ cols.powerset, J.card ≤ 3 → Can true J := by
  apply upto_three
  intro J hj
  apply ((indexed_spec cat10_3OK nThree (Can true) positive10 negative10).1 J hj).mpr
  rw [triple10]
  exact notMem_empty _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma old_four (J : Finset ℕ) (hj : J ∈ cols.powerset) (h : J.card ≤ 4) :
    Can false J ↔ J ∉ forbidden := by
  rcases Nat.eq_or_lt_of_le h with he|lt
  · rw [← original]
    exact (indexed_spec cat0_4OK nFour (Can false) positive0 negative0).1 J
      (mem_powersetCard.mpr ⟨mem_powerset.mp hj,he⟩)
  exact ⟨fun _ hb => lt.ne (forbidden_card J hb).2,
    fun _ => old_three J hj (Nat.le_of_lt_succ lt)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma new_four : ∀ J ∈ forbidden, Can true J := by
  intro J hj
  have f := (indexed_spec cat10_4OK nFour (Can true) positive10 negative10).1 J
    (mem_powersetCard.mpr (forbidden_card J hj))
  exact f.mpr (switched_ok J hj)

open scoped Classical in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma count_four :
    (cols.powerset.filter fun J => J.card = 4 ∧ ¬Can true J).card = 210 := by
  obtain ⟨cert,sub⟩ := indexed_spec cat10_4OK nFour (Can true) positive10 negative10
  have same : (cols.powerset.filter fun J => J.card = 4 ∧ ¬Can true J) =
      failures cat10_4 2380 := by
    ext J
    constructor
    · intro hj
      obtain ⟨hJ,he,hno⟩ := mem_filter.mp hj
      have hd : J ∈ powersetCard 4 cols := mem_powersetCard.mpr ⟨mem_powerset.mp hJ,he⟩
      exact Classical.byContradiction fun hn => hno ((cert J hd).mpr hn)
    intro hj
    obtain ⟨hs,he⟩ := mem_powersetCard.mp (sub hj)
    exact mem_filter.mpr ⟨mem_powerset.mpr hs,he,fun h => (cert J (sub hj)).mp h hj⟩
  rw [same,indexed_count cat10_4OK,switched_count]

open scoped Classical in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma both :
    (∀ J ∈ cols.powerset, J.card ≤ 4 → (Can false J ↔ J ∉ forbidden)) ∧
    (∀ J ∈ forbidden, Can true J) ∧
    (∀ J ∈ cols.powerset, J.card ≤ 3 → Can true J) ∧
    (cols.powerset.filter fun J => J.card = 4 ∧ ¬Can true J).card = 210 :=
  ⟨old_four,new_four,new_three,count_four⟩

end RQTenData
end
