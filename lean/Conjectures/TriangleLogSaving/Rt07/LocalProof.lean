import Conjectures.TriangleLogSaving.Rq10.Pages
import Conjectures.TriangleLogSaving.Rt07.LocalTest
import Conjectures.TriangleLogSaving.Rt07.Consistency

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT01 from congge114's Rq10 in goldbach-proofs,
   revision c6624f7bc668728ce800d2a1e6837c8083b12056.
   RT07 uses one incidence relation for all single exchanges and
   checks each local table for the relevant changes of ranks. -/

/- Adapted for multiple exchanges from Rt01.LocalProof. -/
noncomputable section
namespace Crossing
open Finset JG11 RQTenRefine
open RQTenData (Law Cover Legal xlist yindex xindex readChoice part fixed scope number
  nested third baseline dose lost Ticket Tail Clear chosen deck deck_cost arranged
  tag_congr tag_append keep retained)
variable {σ : ℕ → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma tag_next (z : ℕ) (hl : Law σ) (i x : ℕ) (xs : List ℕ) (t : ℕ) (a : ℕ) (ha : a < 971)
    (hc : chosen σ a) (he : xindex.get a = x) :
    t ^^^ Tail (move z ∘ σ) i (x::xs) =
    (t ^^^ RQTenNeed.valTag (move z ∘ readChoice a) (part i x)) ^^^ Tail (move z ∘ σ) i xs := by
  have hm : RQTenNeed.valTag (move z ∘ σ) (part i x) = RQTenNeed.valTag (move z ∘ readChoice a) (part i x) := by
    apply tag_congr
    intro y hy
    exact congrArg (move z) (hl.image a ha hc y (he.symm ▸ (List.mem_filter.mp hy).1))
  simp only [Tail,List.flatMap_cons,tag_append,hm,Nat.xor_assoc]
def Output (σ : ℕ → ℕ) (off mask : ℕ) (xs : List ℕ) : Prop :=
  ∃ i, mask.testBit i = true ∧
    ∀ x ∈ xs, ∃ a ∈ xlist x, chosen σ a ∧ (atoms.get a >>> off).testBit i = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma trial_ok (z off : ℕ) (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    (i j k : ℕ) (xs : List ℕ) (nd : xs.Nodup) (bd : ∀ x ∈ xs, x < 91)
    (t u v mask seen : ℕ) (hs : Clear σ seen xs)
    (h : trial off i j k xs (issue z i j k xs) t u v mask seen = true)
    (ht : dose (t ^^^ Tail (move z ∘ σ) i xs) = true) (hu : dose (u ^^^ Tail (move z ∘ σ) j xs) = true)
    (hv : dose (v ^^^ Tail (move z ∘ σ) k xs) = true) :
    Output σ off mask xs := by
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
    rw [tag_next z hl k x xs v a hb' ca he] at hv
    rw [tag_next z hl i x xs t a hb' ca he] at ht
    rw [tag_next z hl j x xs u a hb' ca he] at hu
    rw [issue,List.map_cons,trial] at h
    simp only [ok1,ok2,Bool.and_false,Bool.or_false,Bool.false_or] at h
    have h' := List.all_eq_true.mp h (showCard z i j k x a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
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
lemma dose_ok (z : ℕ) (hl : Law σ) (r : ℕ) (hr : r < 73) (i : ℕ)
    (hi : i ∈ [number.get r,nested.get r,third.get r]) (hp : RQTenNeed.price (move z ∘ σ) i ≤ 73) :
    dose (RQTenNeed.valTag (move z ∘ baseline.get) (fixed i) ^^^ Tail (move z ∘ σ) i (scope r)) = true := by
  have h : RQTenNeed.valTag (move z ∘ σ) (fixed i) = RQTenNeed.valTag (move z ∘ baseline.get) (fixed i) :=
    tag_congr fun x hx => congrArg (move z) (hl.fixed x (List.mem_filter.mp hx).1)
  have he := deck_cost (move z ∘ σ) r hr i hi
  unfold RQTenData.deck at he
  rw [tag_append,h] at he
  rw [Tail,he]
  have hw : RQTenLite.weight = RQTenPub.weight := rfl
  have hk : RQTenLite.ker = JG11.ker := rfl
  simpa only [dose,hw,hk,Bool.or_eq_true,decide_eq_true_eq,RQTenNeed.price,RQTenPub.weight_eq,min_le_iff] using hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma woven_of (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    {e : ℕ} (hr : nums.get e < 73) (h : exam e = true)
    (cost : ∀ i ∈ [number.get (nums.get e),nested.get (nums.get e),third.get (nums.get e)],
      RQTenNeed.price (move (modes.get e) ∘ σ) i ≤ 73) : Woven σ e := by
  let r := nums.get e
  let z := modes.get e
  obtain ⟨nd,bd,_⟩ := arranged r (mem_range.mpr hr)
  have zero : Clear σ 0 (scope r) := by intro k hk; simp at hk
  simp only [exam, Bool.and_eq_true] at h
  obtain ⟨hs,ht⟩ := h
  obtain ⟨i,hi,sel⟩ := trial_ok z (starts.get e) hp hc hl
    (number.get r) (nested.get r) (third.get r) (scope r) nd bd
    (RQTenNeed.valTag (move z ∘ baseline.get) (fixed (number.get r)))
    (RQTenNeed.valTag (move z ∘ baseline.get) (fixed (nested.get r)))
    (RQTenNeed.valTag (move z ∘ baseline.get) (fixed (third.get r))) (raw.get e) 0 zero ht
    (dose_ok z hl r hr _ (by simp) (cost _ (by simp [r])))
    (dose_ok z hl r hr _ (by simp) (cost _ (by simp [r])))
    (dose_ok z hl r hr _ (by simp) (cost _ (by simp [r])))
  have hw : (region e).testBit (starts.get e+i) = true := by
    simp [region,Nat.testBit_shiftLeft,hi]
  have hand : region e &&& area.get r = region e := eq_of_beq hs
  have hh := congrArg (fun m : ℕ => m.testBit (starts.get e+i)) hand
  simp only [Nat.testBit_and,hw,Bool.true_and] at hh
  refine ⟨_,hw,hh,?_⟩
  intro x hx
  obtain ⟨a,ha,ca,hit⟩ := sel x hx
  exact ⟨a,ha,ca,by simpa only [Nat.testBit_shiftRight] using hit⟩

end Crossing
end
