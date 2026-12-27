import Conjectures.TriangleLogSaving.Ph01.Positive
import Conjectures.TriangleLogSaving.Ph01.Negative
import Conjectures.TriangleLogSaving.Ph01.Count

namespace F.PH1
open Finset Cup Cup.PB06 Switch
open scoped Classical

def light : List ℕ := [630,43,441,4690,4117,2672,849,1856,4226,3090,2297,4,2,8,9,11,4692,408,2639]
def graph := ((List.range 169).map (fun i => code (idx i))) ++ light.map side

set_option maxRecDepth 16384 in
set_option maxHeartbeats 300000000 in
theorem noK4 : TQuad.four graph = false := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem included : allIds ⊆ alphabet := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem freeWhole : free (B ∪ add allIds) := by
  apply TQuad.safe _ noK4
  intro U hu
  rcases mem_union.mp hu with hb | hs
  · rw [B,← Twin.deck] at hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨i,List.mem_range.mpr (mem_range.mp hi),rfl⟩)),rfl⟩
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
  have e : light.toFinset = allIds := by decide +kernel
  have h : k ∈ light := List.mem_toFinset.mp (e.symm ▸ hk)
  exact ⟨side k,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨k,h,rfl⟩)),normalized_side k⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem eligiblePool : add allIds ⊆ E := by
  intro U hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  have ha : i ∈ alphabet := included hi
  obtain ⟨sm,ok⟩ := Switch.validLetter (j := i) ha
  have sub : insert (normRow i) B ⊆ B ∪ add allIds :=
    insert_subset (mem_union_right _ (mem_image_of_mem _ hi)) subset_union_left
  exact mem_filter.mpr ⟨mem_powerset.mpr sm.1,sm,ok,free_dec sub freeWhole⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem cards {S : Finset ℕ} (hs : S ⊆ allIds) : (add S).card = S.card :=
  card_image_of_injOn (distinct.mono (hs.trans included))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem activeCount {S : Finset ℕ} (hs : S ⊆ allIds) :
    (Nine.act (add S)).card = (nz S).card := by
  have e : Nine.act (add S) = add (nz S) := by
    ext C
    constructor
    · intro h
      obtain ⟨hu,hl⟩ := mem_filter.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      have ha : i ∈ alphabet := included (hs hi)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(Switch.act_iff (i := i) ha).mp hl⟩,rfl⟩
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hm,ht⟩ := mem_filter.mp hi
    have ha : i ∈ alphabet := included (hs hm)
    exact mem_filter.mpr ⟨mem_image_of_mem normRow hm,(Switch.act_iff (i := i) ha).mpr ht⟩
  rw [e]
  exact cards ((filter_subset _ _).trans hs)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem uniqueGood : Set.InjOn add (↑goodSets : Set (Finset ℕ)) := by
  have sub {S : Finset ℕ} (hs : S ∈ goodSets) : S ⊆ alphabet :=
    (mem_powersetCard.mp (summary.1 hs)).1.trans included
  have one {S T : Finset ℕ} (hs : S ∈ goodSets) (ht : T ∈ goodSets) (e : add S = add T) :
      S ⊆ T := by
    intro i hi
    have he : normRow i ∈ add T := e ▸ (show normRow i ∈ add S from mem_image_of_mem _ hi)
    obtain ⟨j,hj,h⟩ := mem_image.mp he
    have hjA : j ∈ alphabet := sub ht hj
    have hiA : i ∈ alphabet := sub hs hi
    have hji : j = i := Switch.distinct hjA hiA h
    exact hji ▸ hj
  intro S hs T ht e
  exact Subset.antisymm (one hs ht e) (one ht hs e.symm)

noncomputable def family : Finset (Finset (Finset ℕ)) :=
  ((E.powersetCard 15).filter Nine.admiss).filter (fun H => H ⊆ add allIds)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem family_eq : family = goodSets.image add := by
  ext H
  constructor
  · intro h
    obtain ⟨hopt,hsub⟩ := mem_filter.mp h
    obtain ⟨hc,ha⟩ := mem_filter.mp hopt
    obtain ⟨_,hc15⟩ := mem_powersetCard.mp hc
    let S := allIds.filter fun i => normRow i ∈ H
    have hs : S ⊆ allIds := filter_subset _ _
    have he : add S = H := by
      ext U
      constructor
      · intro hu
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
        exact (mem_filter.mp hi).2
      intro hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hsub hu)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hu⟩,rfl⟩
    have k : S ∈ allIds.powersetCard 15 :=
      mem_powersetCard.mpr ⟨hs,by rw [← cards hs,he,hc15]⟩
    have q : Nine.admiss (add S) := by rw [he]; exact ha
    have hg := (probeResults eligiblePool S k).mp q.2.2.1
    exact mem_image.mpr ⟨S,hg.resolve_right (fun b => negative S b q.2.2.2),he⟩
  intro h
  obtain ⟨S,hg,rfl⟩ := mem_image.mp h
  have hk := summary.1 hg
  obtain ⟨hs,h15⟩ := mem_powersetCard.mp hk
  have sub : add S ⊆ add allIds := image_mono normRow hs
  have he := sub.trans eligiblePool
  have fr := free_dec (union_subset_union (Subset.refl B) sub) freeWhole
  have sp := (probeResults eligiblePool S hk).mpr (.inl hg)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨he,(cards hs).trans h15⟩,
    he,fr,sp,positive S hg⟩,sub⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem counted (a : ℕ) : (family.filter fun H => (Nine.act H).card = a).card =
    (goodSets.filter fun S => (nz S).card = a).card := by
  have ee : (family.filter fun H => (Nine.act H).card = a) =
      (goodSets.filter fun S => (nz S).card = a).image add := by
    rw [family_eq]
    ext H
    constructor
    · intro h
      obtain ⟨hm,ha⟩ := mem_filter.mp h
      obtain ⟨S,hs,rfl⟩ := mem_image.mp hm
      rw [activeCount (mem_powersetCard.mp (summary.1 hs)).1] at ha
      exact mem_image.mpr ⟨S,mem_filter.mpr ⟨hs,ha⟩,rfl⟩
    intro h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨hg,hm⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_image_of_mem _ hg,
      (activeCount (mem_powersetCard.mp (summary.1 hg)).1).trans hm⟩
  rw [ee]
  exact card_image_of_injOn (uniqueGood.mono (filter_subset _ _))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem total : family.card = 64 ∧
    (family.filter fun H => (Nine.act H).card = 7).card = 33 ∧
    (family.filter fun H => (Nine.act H).card = 8).card = 26 ∧
    (family.filter fun H => (Nine.act H).card = 9).card = 5 := by
  rw [counted 7,counted 8,counted 9,family_eq,card_image_of_injOn uniqueGood]
  exact summary.2

def parts : Finset (Finset ℕ) := {{30,63},{0,17,135,141},{46,131},{121,164}}

set_option maxRecDepth 32768 in
set_option maxHeartbeats 50000000 in
theorem poolEq : (inserted ∪ fixedThree) ∪ parts = add allIds := by
  have i : allIds = masterIx ∪ {11,4692,408,2639} := by decide +kernel
  have e : parts = ({11,4692,408,2639} : Finset ℕ).image normRow := by
    decide +kernel
  rw [← master_rows,e,add,i,image_union]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem poolWith (R : Finset (Finset ℕ)) :
    (inserted ∪ fixedThree) ∪ (((inserted ∪ fixedThree) \ R) ∪ parts) = add allIds := by
  rw [← poolEq]
  ext C
  simp only [mem_union,mem_sdiff]
  tauto

end F.PH1
