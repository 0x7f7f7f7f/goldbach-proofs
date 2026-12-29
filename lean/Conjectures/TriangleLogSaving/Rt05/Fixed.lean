import Conjectures.TriangleLogSaving.Rt05.FixedShape
import Conjectures.TriangleLogSaving.Rt05.FixedLower
import Conjectures.TriangleLogSaving.Rt05.FixedTests
import Conjectures.TriangleLogSaving.Rq10.Index

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach-Proofs Rq10/Pages.lean
   (revision 0b3fb913953ef7b011928fd4d7e8e32cea2a0465).
   Here the 120 fixed vertices contribute a constant to each row. -/

open Finset JR11Code JG11 RQTenRefine
open RQTenData (part dose Law Legal Cover Tail Clear keep xlist chosen rowNo
  tag_next tag_append tag_congr rotate issue showCard)
noncomputable section
namespace RTFiveFixed


set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem deck_cost (raw : ℕ → ℕ) (r : ℕ) (hr : r < 64) :
    RQTenNeed.valTag raw (deck r (number.get r)) =
    RQTenNeed.valTag raw (RQTenNeed.cells (number.get r)) := by
  obtain ⟨hn,he⟩ := (arranged r (mem_range.mpr hr)).2.2.2.2
  change (deck r (number.get r)).toFinset = (RQTenNeed.cells (number.get r)).toFinset at he
  apply Nat.eq_of_testBit_eq
  intro j
  have hs := RQTenNeed.valTag_eq raw j (deck r (number.get r)) hn
  rw [he,← RQTenNeed.valTag_eq raw j (RQTenNeed.cells (number.get r))
    (List.nodup_range.filter _)] at hs
  simp only [dig] at hs
  cases h : (RQTenNeed.valTag raw (deck r (number.get r))).testBit j <;>
    cases hk : (RQTenNeed.valTag raw (RQTenNeed.cells (number.get r))).testBit j <;>
    simp [h,hk] at hs ⊢

def Output (σ : ℕ → ℕ) (mask : ℕ) (xs : List ℕ) : Prop :=
  ∃ i, mask.testBit i = true ∧
    ∀ x ∈ xs, ∃ a ∈ xlist x, chosen σ a ∧ (atoms.get a).testBit i = true


set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem trial_ok {σ : ℕ → ℕ} (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    (i : ℕ) (xs : List ℕ) (nd : xs.Nodup) (bd : ∀ x ∈ xs, x < 51)
    (t mask seen : ℕ) (hs : Clear σ seen xs)
    (h : trial (issue false i i i xs) t mask seen = true)
    (ht : dose (t ^^^ Tail (rotate false ∘ σ) i xs) = true) :
    Output σ mask xs := by
  induction xs generalizing t mask seen with
  | nil =>
    simp only [Tail,List.flatMap_nil,RQTenNeed.valTag,List.foldr_nil,Nat.xor_zero] at ht
    have hmask : mask ≠ 0 := by
      simpa only [issue,List.map_nil,trial,ht,Bool.not_true,Bool.or_false,bne_iff_ne] using h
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

    have hb : x < 91 := Nat.lt_trans (bd x List.mem_cons_self) (by decide)
    obtain ⟨a,ha,ca⟩ := hc x hb
    obtain ⟨hb',he,_⟩ := (gro testX hb).2 a ha
    obtain ⟨hz,hs'⟩ := keep hp hs hx hb' ca he
    rw [tag_next false hl i x xs t a hb' ca he] at ht
    rw [issue,List.map_cons,trial] at h
    have h' := List.all_eq_true.mp h (showCard false i i i x a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    simp only [showCard,hz,show ((0 : ℕ) != 0) = false from rfl,Bool.false_or] at h'
    obtain ⟨k,hk,hpick⟩ := ih hnd (fun y hy => bd y (List.mem_cons_of_mem _ hy))
      _ _ _ hs' h' ht
    rw [Nat.testBit_and,Bool.and_eq_true] at hk
    refine ⟨k,hk.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with hxy|hy
    · subst y; exact ⟨a,ha,ca,hk.2⟩
    exact hpick y hy


set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
private theorem woven_of {raw σ : ℕ → ℕ}
    (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    (hf : ∀ x ∈ RQTenPub.uSet, raw x = pinned x)
    (hs : ∀ x, x ∉ RQTenPub.uSet → raw x = σ x)
    {r : ℕ} (hr : r < 64) (cost : RQTenNeed.price raw (number.get r) ≤ 73) :
    Woven σ r := by
  obtain ⟨nd,bd,freePart,_⟩ := arranged r (mem_range.mpr hr)
  have eqF : RQTenNeed.valTag raw (fixed (number.get r)) =
      RQTenNeed.valTag pinned (fixed (number.get r)) := by
    apply tag_congr
    intro x hx
    apply hf
    rw [← fixed_list, List.mem_toFinset]
    exact (List.mem_filter.mp hx).1
  have eqT : RQTenNeed.valTag raw ((scope r).flatMap (part (number.get r))) =
      RQTenNeed.valTag σ ((scope r).flatMap (part (number.get r))) := by
    apply tag_congr
    intro x hx
    apply hs
    rw [← fixed_list, List.mem_toFinset]
    exact freePart x hx
  have he := deck_cost raw r hr
  rw [deck, tag_append, eqF, eqT] at he
  have zero : Clear σ 0 (scope r) := by intro k hk; simp at hk
  refine trial_ok hp hc hl (number.get r) (scope r) nd bd
    (RQTenNeed.valTag pinned (fixed (number.get r))) (rows.get r) 0 zero (all_checked r hr) ?_
  change dose (RQTenNeed.valTag pinned (fixed (number.get r)) ^^^
    RQTenNeed.valTag σ ((scope r).flatMap (part (number.get r)))) = true
  rw [he]
  have hw : RQTenLite.weight = RQTenPub.weight := rfl
  have hk : RQTenLite.ker = JG11.ker := rfl
  simpa only [dose,hw,hk,Bool.or_eq_true,decide_eq_true_eq,RQTenNeed.price,
    RQTenPub.weight_eq,min_le_iff] using cost

/- A checked contradiction for any 49 required rows excludes an extension
    which agrees with the chosen labelling on every path vertex. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem obstruction (z m : ℕ)
    (sel : ∀ r ∈ range 49, rowNo z r < 64 ∧
      number.get (rowNo z r) ∈ RQTenPub.bSet ∪ RQTenData.pick m)
    (no : Cleared (frame z) 0) :
    ¬ ∃ g : ℕ → ℕ, (∀ x ∈ RQTenPub.uSet, g x = (q ∘ RQTenPub.unpack v) x) ∧
      RQTenPub.short g (RQTenPub.bSet ∪ RQTenData.pick m) := by
  rintro ⟨g,ht,hg⟩
  obtain ⟨raw,σ,hp,hc,hl,hf,hs,cost⟩ := lower ht hg
  refine RQTenRefine.root no (consistent hp hc z ?_)
  intro r hr
  obtain ⟨ha,hb⟩ := sel r (mem_range.mpr hr)
  exact ⟨ha,woven_of hp hc hl hf hs ha (cost _ hb (arranged _ (mem_range.mpr ha)).2.2.2.1)⟩

end RTFiveFixed
end
