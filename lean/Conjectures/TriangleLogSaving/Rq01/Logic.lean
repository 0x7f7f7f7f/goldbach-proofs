import Conjectures.TriangleLogSaving.Rq01.Tree

noncomputable section
open Finset PhaseRows JR11Code JG11
open scoped Classical
namespace Mend

private def held (C : Finset ℕ) (m : ℕ) : Prop :=
  ∀ i : ℕ, m.testBit i → i ∈ C

private lemma held_or {C : Finset ℕ} {u v : ℕ} (h : held C u) (k : held C v) :
    held C (u ||| v) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (h i) (k i)

private lemma small_iff (n : ℕ) :
    small n = true ↔ (decode n).card ≤ 73 ∨ (decode (n ^^^ ker)).card ≤ 73 := by
  simp only [small, Bool.or_eq_true, decide_eq_true_eq, RQ.weight_eq]

private def zz := (List.range 171).filter fun j => RGTwo.code j == 0

private lemma zz_mem {i : ℕ} (h : i ∈ zeros) : i ∈ zz := by
  have hi := mem_filter.mp h
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hi.1), beq_iff_eq.mpr hi.2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private lemma adj :
    ∀ i ∈ zz, i ≤ 169 ∧ ∀ j ∈ zz, i ≠ j →
      small (RQ.packedTag i ^^^ RQ.packedTag j) = true → (near i).testBit j = true := by
  decide +kernel

private lemma adj_bit {C : Finset ℕ} {m i j : ℕ} (hc : regular C) (hm : held C m)
    (hi : i ∈ C) (hj : j ∈ zeros \ C) (e : edgeCost i j) :
    (near i ^^^ (near i &&& m)).testBit j = true := by
  have h := mem_sdiff.mp hj
  have hne : i ≠ j := fun eq => h.2 (eq ▸ hi)
  have small' : small (RQ.packedTag i ^^^ RQ.packedTag j) = true := by
    rw [← RQ.tag_eq,small_iff]
    exact e
  have hj' := (adj i (zz_mem (hc.1 hi))).2 j (zz_mem h.1) hne small'
  have e0 : m.testBit j = false := Bool.eq_false_iff.mpr (fun he => h.2 (hm j he))
  simp [Nat.testBit_xor,Nat.testBit_and,hj',e0]

private lemma double {j k v : ℕ} (hjk : j ≠ k) (hj : j ≤ 169) (hk : k ≤ 169)
    (bj : v.testBit j) (bk : v.testBit k) : thin v = false := by
  have mem {i : ℕ} (hi : i < 169) (e : v.testBit i) : i ∈ decode v :=
    mem_filter.mpr ⟨mem_range.mpr hi,e⟩
  simp only [thin, ← RQ.weight_eq,decide_eq_false_iff_not, not_lt]
  by_cases h1 : j = 169
  · have u := Finset.card_pos.mpr (show (decode v).Nonempty from ⟨k,mem (by omega) bk⟩)
    rw [h1] at bj
    rw [ite_eq_left bj]
    omega
  by_cases h2 : k = 169
  · have u := Finset.card_pos.mpr (show (decode v).Nonempty from ⟨j,mem (by omega) bj⟩)
    rw [h2] at bk
    rw [ite_eq_left bk]
    omega
  have hh : 1 < (decode v).card := one_lt_card.mpr
    ⟨j,mem (by omega) bj,k,mem (by omega) bk,hjk⟩
  omega

set_option maxRecDepth 8192 in
private lemma safe {C : Finset ℕ} {m : ℕ} (hc : regular C) (hm : held C m) (w : ℕ) :
    prune m w = false := by
  unfold prune
  split
  · rfl
  split
  · have hs : decode m ⊆ C := fun i hi => hm i (mem_filter.mp hi).2
    have h := (card_le_card hs).trans hc.2.1
    simpa only [← RQ.weight_eq,decide_eq_false_iff_not,not_lt] using h
  simp only
  cases e : m.testBit (w-2) with
  | false => rfl
  | true =>
    have hi := hm _ e
    obtain ⟨j,hj,k,hk,hne,ej,ek⟩ := hc.2.2 _ hi
    rw [Bool.true_and]
    exact double hne (adj _ (zz_mem (mem_sdiff.mp hj).1)).1
      (adj _ (zz_mem (mem_sdiff.mp hk).1)).1 (adj_bit hc hm hi hj ej) (adj_bit hc hm hi hk ek)

private lemma trim_eq {C : Finset ℕ} (hc : regular C) {m : ℕ} (hm : held C m)
    (g : ℕ → Bool) (hg : ∀ u, g u → held C u)
    (l : List ℕ) (w : ℕ) : (trim m l w).filter g = l.filter g := by
  induction l generalizing w with
  | nil => rfl
  | cons u l ih =>
    rw [trim]
    by_cases h : prune (m ||| u) (w % 256) = true
    · have hu : g u = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        have eq := safe hc (held_or hm (hg u e)) (w % 256)
        rw [eq] at h
        contradiction
      rw [ite_eq_left h, List.filter_cons,hu]
      exact ih _
    · rw [ite_eq_right h, List.filter_cons, List.filter_cons, ih]

private lemma test_bound {C : Finset ℕ} (hc : regular C) (g : ℕ → Bool)
    (hg : ∀ u, g u → held C u) {p : Plan} {m r : ℕ} {l : List ℕ} (hm : held C m)
    (h : test p m r l = true) : (l.filter g).length < r := by
  induction p generalizing m r l with
  | tip =>
    rw [test,decide_eq_true_eq] at h
    exact lt_of_le_of_lt (List.length_filter_le _ _) h
  | node w no yes ih ik =>
    cases l with
    | nil => simp [test] at h
    | cons u l =>
      rw [test, Bool.and_eq_true] at h
      rw [List.filter_cons]
      split
      next hu =>
        have eq := held_or hm (hg u hu)
        have b := ik eq h.2
        rw [trim_eq hc eq g hg] at b
        rw [List.length_cons]
        omega
      next => exact ih hm h.1

private lemma marks_bit (l : List ℕ) (i : ℕ) : (marks l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [marks]
  | cons a l ih =>
    rw [marks, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto

private lemma link_held {x : ℕ} {C Y : Finset ℕ}
    (h : ¬ ∃ a ∈ zeros \ C, ∃ b ∈ Y, inexpensive x a b) {e : ℕ × List ℕ}
    (ey : e.1 ∈ Y) (el : link x e) : held C (entryMask e) := by
  intro a ha
  have ea := (marks_bit e.2 a).mp ha
  rw [link,List.all_eq_true] at el
  have he := el a ea
  simp only [Bool.and_eq_true, decide_eq_true_eq,beq_iff_eq, ← RQ.tag_eq, small_iff] at he
  by_contra hab
  exact h ⟨a,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr he.1.1,he.1.2⟩,hab⟩,e.1,ey,he.2⟩

private lemma mapped (g : ℕ → Bool) (l : List (ℕ × List ℕ)) :
    ((l.map entryMask).filter g).length = (l.filter (fun e => g (entryMask e))).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.filter_cons]
    split <;> simp only [List.length_cons,ih]

theorem result_of {x : ℕ} (e : ∃ d w p, confirm x d w p = true) : Result x := by
  intro C Y hc hy
  by_contra h
  obtain ⟨data,w,p,he⟩ := e
  simp only [confirm,Bool.and_eq_true,beq_iff_eq, List.all_eq_true] at he
  let g := fun u => decide (held C u)
  have hg : ∀ u, g u → held C u := fun u hu => of_decide_eq_true hu
  have hm : held C 0 := by intro i hi; simp at hi
  have hlen := test_bound hc g hg hm he.2
  rw [trim_eq hc hm g hg, mapped] at hlen
  let L := data.filter fun e => g (entryMask e)
  have hsub : Y ⊆ (L.map Prod.fst).toFinset := by
    intro b hb
    obtain ⟨hbD,hc',hne,h10⟩ := hy.2.2.2 b hb
    have needb : (need (RGTwo.code x)).testBit b = true := by
      apply (marks_bit _ _).mpr
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hbD), by simp [h10,hc']⟩
    have heq := congrArg (fun (v : ℕ) => v.testBit b) he.1.1
    simp only [Nat.testBit_and, needb, Bool.true_and, marks_bit, List.mem_cons, hne, false_or] at heq
    obtain ⟨z,hz,hb'⟩ := List.mem_map.mp heq
    have hyz : z.1 ∈ Y := hb'.symm ▸ hb
    have zz : g (entryMask z) := decide_eq_true (link_held h hyz (he.1.2 z hz))
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,zz⟩,hb'⟩)
  have bound := (card_le_card hsub).trans (List.toFinset_card_le _)
  rw [hy.2.2.1,List.length_map] at bound
  exact (not_lt_of_ge bound) hlen

end Mend
