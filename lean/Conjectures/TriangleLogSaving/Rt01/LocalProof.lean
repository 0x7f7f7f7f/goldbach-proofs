import Conjectures.TriangleLogSaving.Rt01.Necessary
import Conjectures.TriangleLogSaving.Rt01.LocalTest
import Conjectures.TriangleLogSaving.Rt01.Consistency

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT01 from congge114's Rq10 in goldbach-proofs,
   revision c6624f7bc668728ce800d2a1e6837c8083b12056.
   Modified for the exchange of paths centered at 49 and 116 and a
   single obstruction involving five rows. The case split and the
   incidence of local solutions used here were computed anew. -/

noncomputable section
namespace RTTrace
open Finset JG11 RQTenRefine
open RQTenData (Law Cover Legal xlist yindex xindex readChoice part fixed scope number
  nested third baseline dose lost Ticket Tail Clear chosen deck deck_cost arranged
  tag_congr tag_append keep retained)
variable {σ : ℕ → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma tag_next (hl : Law σ) (i x : ℕ) (xs : List ℕ) (t : ℕ) (a : ℕ) (ha : a < 971)
    (hc : chosen σ a) (he : xindex.get a = x) :
    t ^^^ Tail (shiftRank ∘ σ) i (x::xs) =
    (t ^^^ RQTenNeed.valTag (shiftRank ∘ readChoice a) (part i x)) ^^^ Tail (shiftRank ∘ σ) i xs := by
  have hm : RQTenNeed.valTag (shiftRank ∘ σ) (part i x) = RQTenNeed.valTag (shiftRank ∘ readChoice a) (part i x) := by
    apply tag_congr
    intro y hy
    exact congrArg (shiftRank) (hl.image a ha hc y (he.symm ▸ (List.mem_filter.mp hy).1))
  simp only [Tail,List.flatMap_cons,tag_append,hm,Nat.xor_assoc]
def Output (σ : ℕ → ℕ) (mask : ℕ) (xs : List ℕ) : Prop :=
  ∃ i, mask.testBit i = true ∧
    ∀ x ∈ xs, ∃ a ∈ xlist x, chosen σ a ∧ (atoms.get a).testBit i = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma trial_ok (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    (i j k : ℕ) (xs : List ℕ) (nd : xs.Nodup) (bd : ∀ x ∈ xs, x < 91)
    (t u v mask seen : ℕ) (hs : Clear σ seen xs)
    (h : trial i j k xs (issue i j k xs) t u v mask seen = true)
    (ht : dose (t ^^^ Tail (shiftRank ∘ σ) i xs) = true) (hu : dose (u ^^^ Tail (shiftRank ∘ σ) j xs) = true)
    (hv : dose (v ^^^ Tail (shiftRank ∘ σ) k xs) = true) :
    Output σ mask xs := by
  induction xs generalizing t u v mask seen with
  | nil =>
    simp only [Tail,List.flatMap_nil,RQTenNeed.valTag,List.foldr_nil,Nat.xor_zero] at ht hu hv
    have hmask : mask ≠ 0 := by
      simpa only [issue,List.map_nil,trial,ht,hu,hv,Bool.not_true,Bool.and_false,
        Bool.or_false,bne_iff_ne] using h
    have live : ∃ k, mask.testBit k = true := by
      by_contra hn
      apply hmask
      apply Nat.eq_of_testBit_eq
      intro k
      have h0 : mask.testBit k = false := Bool.eq_false_iff.mpr fun hh => hn ⟨k,hh⟩
      simp [h0]
    obtain ⟨k,hk⟩ := live
    exact ⟨k,hk,by simp⟩
  | cons x xs ih =>
    obtain ⟨hx,hnd⟩ := List.nodup_cons.mp nd
    have hb := bd x List.mem_cons_self
    obtain ⟨a,ha,ca⟩ := hc x hb
    obtain ⟨hb',he,_⟩ := (gro testX hb).2 a ha
    obtain ⟨hz,hs'⟩ := keep hp hs hx hb' ca he
    have ok1 := retained hu
    have ok2 := retained hv
    rw [tag_next hl k x xs v a hb' ca he] at hv
    rw [tag_next hl i x xs t a hb' ca he] at ht
    rw [tag_next hl j x xs u a hb' ca he] at hu
    rw [issue,List.map_cons,trial] at h
    simp only [ok1,ok2,Bool.and_false,Bool.or_false,Bool.false_or] at h
    have h' := List.all_eq_true.mp h (showCard i j k x a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    simp only [showCard,hz,show ((0 : ℕ) != 0) = false from rfl,Bool.false_or] at h'
    obtain ⟨k,hk,hpick⟩ := ih hnd (fun y hy => bd y (List.mem_cons_of_mem _ hy))
      _ _ _ _ _ hs' h' ht hu hv
    rw [Nat.testBit_and,Bool.and_eq_true] at hk
    refine ⟨k,hk.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with hxy|hy
    · subst y; exact ⟨a,ha,ca,hk.2⟩
    exact hpick y hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma dose_ok (hl : Law σ) (r : ℕ) (hr : r < 73) (i : ℕ)
    (hi : i ∈ [number.get r,nested.get r,third.get r]) (hp : RQTenNeed.price (shiftRank ∘ σ) i ≤ 73) :
    dose (RQTenNeed.valTag (shiftRank ∘ baseline.get) (fixed i) ^^^ Tail (shiftRank ∘ σ) i (scope r)) = true := by
  have h : RQTenNeed.valTag (shiftRank ∘ σ) (fixed i) = RQTenNeed.valTag (shiftRank ∘ baseline.get) (fixed i) :=
    tag_congr fun x hx => congrArg (shiftRank) (hl.fixed x (List.mem_filter.mp hx).1)
  have he := deck_cost (shiftRank ∘ σ) r hr i hi
  unfold RQTenData.deck at he
  rw [tag_append,h] at he
  rw [Tail,he]
  have hw : RQTenLite.weight = RQTenPub.weight := rfl
  have hk : RQTenLite.ker = JG11.ker := rfl
  simpa only [dose,hw,hk,Bool.or_eq_true,decide_eq_true_eq,RQTenNeed.price,RQTenPub.weight_eq,min_le_iff] using hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma woven_of (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    {r : ℕ} (hr : r < 73) (h : exam r = true)
    (cost : ∀ i ∈ [number.get r,nested.get r,third.get r], RQTenNeed.price (shiftRank ∘ σ) i ≤ 73) : Woven σ r := by
  obtain ⟨nd,bd,_⟩ := arranged r (mem_range.mpr hr)
  have zero : Clear σ 0 (scope r) := by intro k hk; simp at hk
  exact trial_ok hp hc hl (number.get r) (nested.get r) (third.get r) (scope r) nd bd
    (RQTenNeed.valTag (shiftRank ∘ baseline.get) (fixed (number.get r)))
    (RQTenNeed.valTag (shiftRank ∘ baseline.get) (fixed (nested.get r)))
    (RQTenNeed.valTag (shiftRank ∘ baseline.get) (fixed (third.get r))) (rows.get r) 0 zero h
    (dose_ok hl r hr _ (by simp) (cost _ (by simp)))
    (dose_ok hl r hr _ (by simp) (cost _ (by simp)))
    (dose_ok hl r hr _ (by simp) (cost _ (by simp)))

end RTTrace
end
