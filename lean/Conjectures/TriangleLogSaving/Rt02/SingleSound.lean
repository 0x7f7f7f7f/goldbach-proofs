import Conjectures.TriangleLogSaving.Rt02.SingleTrial
import Conjectures.TriangleLogSaving.Rt02.SingleShape
import Conjectures.TriangleLogSaving.Rt02.PosBase

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT02 from Goldbach-Proofs Rq10/Pages.lean
   (revision 0b3fb913953ef7b011928fd4d7e8e32cea2a0465).
   This proof checks the requirements after omitting a base row. -/

open Finset JG11 RQTenRefine
open RQTenData (part fixed dose Law Legal Cover Tail Clear keep xlist chosen
  tag_next tag_append tag_congr rotate baseline issue retained showCard)
noncomputable section
namespace RTTwoSingle
variable {σ : ℕ → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma deck_cost (σ : ℕ → ℕ) (r : ℕ) (hr : r < 50) (i : ℕ)
    (hi : i ∈ [number.get r,nested.get r,third.get r]) :
    RQTenNeed.valTag σ (deck r i) = RQTenNeed.valTag σ (RQTenNeed.cells i) := by
  obtain ⟨hn,he⟩ := (arranged r (mem_range.mpr hr)).2.2 i hi
  change (deck r i).toFinset = (RQTenNeed.cells i).toFinset at he
  apply Nat.eq_of_testBit_eq
  intro j
  have hs := RQTenNeed.valTag_eq σ j (deck r i) hn
  rw [he,← RQTenNeed.valTag_eq σ j (RQTenNeed.cells i) (List.nodup_range.filter _)] at hs
  simp only [dig] at hs
  cases h : (RQTenNeed.valTag σ (deck r i)).testBit j <;>
    cases hk : (RQTenNeed.valTag σ (RQTenNeed.cells i)).testBit j <;> simp [h,hk] at hs ⊢

def Output (σ : ℕ → ℕ) (mask : ℕ) (xs : List ℕ) : Prop :=
  ∃ i, mask.testBit i = true ∧
    ∀ x ∈ xs, ∃ a ∈ xlist x, chosen σ a ∧ (atoms.get a).testBit i = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma trial_ok (s : Bool) (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    (i j k : ℕ) (xs : List ℕ) (nd : xs.Nodup) (bd : ∀ x ∈ xs, x < 91)
    (t u v mask seen : ℕ) (hs : Clear σ seen xs)
    (h : trial i j k xs (issue s i j k xs) t u v mask seen = true)
    (ht : dose (t ^^^ Tail (rotate s ∘ σ) i xs) = true) (hu : dose (u ^^^ Tail (rotate s ∘ σ) j xs) = true)
    (hv : dose (v ^^^ Tail (rotate s ∘ σ) k xs) = true) :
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
    rw [tag_next s hl k x xs v a hb' ca he] at hv
    rw [tag_next s hl i x xs t a hb' ca he] at ht
    rw [tag_next s hl j x xs u a hb' ca he] at hu
    rw [issue,List.map_cons,trial] at h
    simp only [ok1,ok2,Bool.and_false,Bool.or_false,Bool.false_or] at h
    have h' := List.all_eq_true.mp h (showCard s i j k x a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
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
lemma dose_ok (s : Bool) (hl : Law σ) (r : ℕ) (hr : r < 50) (i : ℕ)
    (hi : i ∈ [number.get r,nested.get r,third.get r]) (hp : RQTenNeed.price (rotate s ∘ σ) i ≤ 73) :
    dose (RQTenNeed.valTag (rotate s ∘ baseline.get) (fixed i) ^^^ Tail (rotate s ∘ σ) i (scope r)) = true := by
  have h : RQTenNeed.valTag (rotate s ∘ σ) (fixed i) = RQTenNeed.valTag (rotate s ∘ baseline.get) (fixed i) :=
    tag_congr fun x hx => congrArg (rotate s) (hl.fixed x (List.mem_filter.mp hx).1)
  have he := deck_cost (rotate s ∘ σ) r hr i hi
  rw [deck,tag_append,h] at he
  rw [Tail,he]
  have hw : RQTenLite.weight = RQTenPub.weight := rfl
  have hk : RQTenLite.ker = JG11.ker := rfl
  simpa only [dose,hw,hk,Bool.or_eq_true,decide_eq_true_eq,RQTenNeed.price,RQTenPub.weight_eq,min_le_iff] using hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma woven_of (s : Bool) (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    {r : ℕ} (hr : r < 50) (h : exam s r = true)
    (cost : ∀ i ∈ [number.get r,nested.get r,third.get r], RQTenNeed.price (rotate s ∘ σ) i ≤ 73) : Woven σ r := by
  obtain ⟨nd,bd,_⟩ := arranged r (mem_range.mpr hr)
  have zero : Clear σ 0 (scope r) := by intro k hk; simp at hk
  exact trial_ok s hp hc hl (number.get r) (nested.get r) (third.get r) (scope r) nd bd
    (RQTenNeed.valTag (rotate s ∘ baseline.get) (fixed (number.get r)))
    (RQTenNeed.valTag (rotate s ∘ baseline.get) (fixed (nested.get r)))
    (RQTenNeed.valTag (rotate s ∘ baseline.get) (fixed (third.get r))) (rows.get r) 0 zero h
    (dose_ok s hl r hr _ (by simp) (cost _ (by simp)))
    (dose_ok s hl r hr _ (by simp) (cost _ (by simp)))
    (dose_ok s hl r hr _ (by simp) (cost _ (by simp)))


set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma required : ∀ r ∈ range 50,
    ∀ i ∈ [number.get r,nested.get r,third.get r],
      i ∈ RQTenPub.bSet.erase 132 ∪ RQTenData.pick 9221 ∧ i < 175 := by
  decide +kernel

end RTTwoSingle
end
