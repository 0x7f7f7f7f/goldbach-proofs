import Mathlib
import Conjectures.SampleCompression.UnprotectedProbeVotes.GemProbeGFGMCoverTrigger
import Conjectures.SampleCompression.UnprotectedProbeVotes.GemProbeGFGMCoverFrequent
import Conjectures.SampleCompression.UnprotectedProbeVotes.GemProbeGFGMExtract

namespace GemProbe

open Finset
open scoped Classical

theorem changes {P J : Type} [LinearOrder P] (S U Y : Finset P)
    (F : Finset J) (w : J → ℝ) (g d : J → P → Bool) (W : P → Finset P)
    (m : ℕ) (hm : 0 < m) (Hit : J → Prop) [DecidablePred Hit]
    (hw : ∀ x ∈ F, 0 ≤ w x) (ht : (∑ x ∈ F,w x)=1)
    (he : ∀ p ∈ S,(∑ x ∈ F,if g x p = true then 0 else w x) ≤ 1/8)
    (hu : U ⊆ S) (hwy : ∀ q ∈ U, W q ⊆ Y)
    (hc : ∀ q ∈ U, ∀ p ∈ S, miss F w g (W q) q p ≤ 1/32)
    (hh : ∀ x ∈ F, Hit x → d x = g x)
    (hd : ∀ x ∈ F, ∀ q ∈ U, ∀ r ∈ W q, g x r = true → d x r = true)
    (ha : ∀ p ∈ U, (∑ x ∈ F, if d x p = true then 0 else w x) ≤ 1/8)
    (hp : GV.Pairs.Many (U ∪ S.filter (fun p => 3/16 < ∑ x ∈ F,
      if d x p = true then 0 else w x)) (fun p => decide (p ∈ U)) (64*m)) :
    ∃ Z ⊆ S, Z.card ≤ 2*(64*m) ∧
      1/64 ≤ ∑ x ∈ F, if ¬ Hit x ∧ GV.Pairs.Many
        ((Y ∪ Z).filter (fun p => g x p = true)) (d x) m then w x else 0 := by
  obtain ⟨l,u,hpair,hsep⟩ := hp
  let Z := univ.image l ∪ univ.image u
  have hz : Z ⊆ S := by
    apply union_subset
    · exact image_subset_iff.mpr fun i _ =>
        (union_subset hu (filter_subset _ _)) (hpair i).1
    · exact image_subset_iff.mpr fun i _ =>
        (union_subset hu (filter_subset _ _)) (hpair i).2.1
  have hz' : Z.card ≤ 2*(64*m) := by
    refine (card_union_le _ _).trans ?_
    rw [two_mul]
    exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
  refine ⟨Z,hz,hz',?_⟩
  let B (x : J) := (Y ∪ Z).filter (fun p => g x p = true)
  let test (x : J) (i : Fin (64*m)) := ¬Hit x ∧
    ∃ a ∈ B x, ∃ b ∈ B x, l i ≤ a ∧ a < b ∧ b ≤ u i ∧ d x a ≠ d x b
  have htest (i : Fin (64*m)) : 1/32 ≤ ∑ x ∈ F, if test x i then w x else 0 := by
    obtain ⟨hl,hr,hlt,hne⟩ := hpair i
    have haux (q p : P) (hq : q ∈ U) (hp : p ∈ Z)
        (he' : 3/16 < ∑ x ∈ F, if d x p = true then 0 else w x)
        (hmin : min q p = l i) (hmax : max q p = u i) :
        1/32 ≤ ∑ x ∈ F, if test x i then w x else 0 := by
      apply trigger F w g d (W q) q p Hit (fun x => test x i) hw (he _ (hz hp))
        he' (hc _ hq _ (hz hp)) hh (fun x hx => hd x hx q hq)
      intro x _ hn hgp r hr' hlow hhigh hgr hdiff
      have hpb : p ∈ B x := mem_filter.mpr ⟨mem_union_right _ hp,hgp⟩
      have hrb : r ∈ B x := mem_filter.mpr ⟨mem_union_left _ (hwy q hq hr'),hgr⟩
      have hp₁ : l i ≤ p := hmin ▸ min_le_right q p
      have hp₂ : p ≤ u i := hmax ▸ le_max_right q p
      rw [hmin] at hlow
      rw [hmax] at hhigh
      refine ⟨hn,?_⟩
      rcases lt_trichotomy p r with h|h|h
      · exact ⟨p,hpb,r,hrb,hp₁,h,hhigh,hdiff⟩
      · exact (hdiff (congrArg (d x) h)).elim
      · exact ⟨r,hrb,p,hpb,hlow,h,hp₂,hdiff.symm⟩
    rcases mem_union.mp hl with hl'|hl'
    · have hn : u i ∉ U := by
        intro h
        apply hne
        simp [hl',h]
      exact haux _ _ hl' (mem_union_right _ (mem_image_of_mem u (mem_univ i)))
        (mem_filter.mp ((mem_union.mp hr).resolve_left hn)).2
        (min_eq_left hlt.le) (max_eq_right hlt.le)
    · have he' := (mem_filter.mp hl').2
      have hn : l i ∉ U := fun h => by linarith only [he',ha _ h]
      have hm' : u i ∈ U := by
        by_contra h
        apply hne
        simp [hn,h]
      exact haux _ _ hm' (mem_union_left _ (mem_image_of_mem l (mem_univ i)))
        he' (min_eq_right hlt.le) (max_eq_left hlt.le)
  have hf := frequent F w hw ht m hm (fun x => ¬Hit x) test (fun _ _ _ h => h.1) htest
  rw [sum_filter] at hf
  apply hf.trans
  apply sum_le_sum
  intro x hx
  split
  · next h =>
      have hmany : GV.Pairs.Many (B x) (d x) m :=
        extract hsep (test x) (fun _ h => h.2) h.2
      rw [ite_eq_left (And.intro h.1 hmany)]
  · split
    · exact hw _ hx
    · exact le_rfl

end GemProbe
