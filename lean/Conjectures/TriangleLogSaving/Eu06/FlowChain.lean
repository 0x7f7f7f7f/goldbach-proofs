import Conjectures.TriangleLogSaving.Eu06.Common
import Mathlib.Tactic.Linarith

open Finset
open scoped Classical
noncomputable section

namespace EU6.DFlow

variable {α : Type} {d : ℕ}

def signValue (v : Color d) (f : Fin d → α → ℝ) (j : Fin d) (x : α) : ℝ :=
  if v j then f j x else - f j x

private inductive Reach (D : Finset α) (p : α → α) : α → α → Prop
  | refl (x) : Reach D p x x
  | step {x z y} : Reach D p x z → z ∈ D → p z = y → Reach D p x y

private lemma compare {D : Finset α} {p : α → α} (hi : Set.InjOn p D)
    {x y z : α} (hx : Reach D p x z) (hy : Reach D p y z) :
    Reach D p x y ∨ Reach D p y x := by
  induction hx generalizing y with
  | refl => exact Or.inr hy
  | @step u t hu hmem he ih =>
    cases hy with
    | refl => exact Or.inl (.step hu hmem he)
    | @step w _ hw hwmem hew =>
      have eq : u = w := hi hmem hwmem (he.trans hew.symm)
      subst w
      exact ih hw

private lemma along {v : Color d} {f : Fin d → α → ℝ}
    {D : Finset α} {p : α → α}
    (h : ∀ x ∈ D, ∀ j, signValue v f j x < signValue v f j (p x))
    {x y : α} (hx : Reach D p x y) (hne : x ≠ y) : orient v f x y := by
  have a : x = y ∨ ∀ j, signValue v f j x < signValue v f j y := by
    clear hne
    induction hx with
    | refl => exact Or.inl rfl
    | @step z y _ hm e ih =>
      subst y
      rcases ih with rfl | hi
      · exact Or.inr (h _ hm)
      · exact Or.inr fun j => lt_trans (hi j) (h _ hm j)
  intro j
  have b := a.resolve_left hne j
  cases e : v j <;> simpa [signValue,e] using b

/-- Strict increase excludes cycles. Fibres of a terminal point are chains. -/
private lemma strictCover (hd : 0 < d) (v : Color d) (f : Fin d → α → ℝ)
    (S D : Finset α) (p : α → α) (hD : D ⊆ S)
    (hp : ∀ x ∈ D, p x ∈ S) (hi : Set.InjOn p D)
    (h : ∀ x ∈ D, ∀ j, signValue v f j x < signValue v f j (p x)) :
    ∃ W : Finset (Finset α), W.card ≤ S.card - D.card ∧
      (∀ t ∈ W, t ⊆ S ∧ Chain v f t) ∧ S ⊆ W.biUnion id := by
  let B (z) := S.filter fun x => Reach D p x z
  refine ⟨(S \ D).image B, ?_, ?_, ?_⟩
  · exact (card_image_le).trans (le_of_eq (card_sdiff_of_subset hD))
  · intro t ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    refine ⟨filter_subset _ _, ?_⟩
    intro x hx y hy hn
    rcases compare hi (mem_filter.mp hx).2 (mem_filter.mp hy).2 with a | a
    · exact Or.inl (along h a hn)
    · exact Or.inr (along h a hn.symm)
  · intro x hx
    let A := S.filter fun z => Reach D p x z
    let j : Fin d := ⟨0, hd⟩
    obtain ⟨z,hz,hm⟩ := exists_max_image A (signValue v f j)
      ⟨x,mem_filter.mpr ⟨hx,.refl _⟩⟩
    obtain ⟨hs,hr⟩ := mem_filter.mp hz
    have hn : z ∉ D := by
      intro hz'
      have hA : p z ∈ A := mem_filter.mpr ⟨hp z hz',.step hr hz' rfl⟩
      exact (h z hz' j).not_ge (hm _ hA)
    exact mem_biUnion.mpr ⟨B z,mem_image_of_mem B (mem_sdiff.mpr ⟨hs,hn⟩),
      mem_filter.mpr ⟨hx,hr⟩⟩

/- Contract a point with debt at least one into its predecessor, if present.
The number of endpoints stays fixed and total debt falls by at least one. -/
set_option maxHeartbeats 700000 in
lemma chainCover (hd : 0 < d) (v : Color d) (f : Fin d → α → ℝ)
    (S D : Finset α) (p : α → α) (c : α → ℝ) (hD : D ⊆ S)
    (hp : ∀ x ∈ D, p x ∈ S) (hi : Set.InjOn p D)
    (hn : ∀ x ∈ D, 0 ≤ c x)
    (h : ∀ x ∈ D, ∀ j, signValue v f j x + 1 ≤ signValue v f j (p x) + c x) :
    ∃ W : Finset (Finset α), W.card ≤ S.card - D.card ∧
      (∀ t ∈ W, t ⊆ S ∧ Chain v f t) ∧
      ((S \ W.biUnion id).card : ℝ) ≤ ∑ x ∈ D, c x := by
  induction D using Finset.strongInductionOn generalizing S p c with
  | _ D ih =>
    by_cases bad : ∃ x ∈ D, 1 ≤ c x
    · obtain ⟨x,hx,hcx⟩ := bad
      let p' (z) := if p z = x then p x else p z
      let c' (z) := c z + if p z = x then c x - 1 else 0
      have hp' : ∀ z ∈ D.erase x, p' z ∈ S.erase x := by
        intro z hz
        obtain ⟨hzx,hzD⟩ := mem_erase.mp hz
        by_cases e : p z = x
        · have hxx : p x ≠ x := fun he => hzx (hi hzD hx (e.trans he.symm))
          simpa only [p', ite_eq_left e] using mem_erase.mpr ⟨hxx,hp x hx⟩
        · simpa only [p', ite_eq_right e] using mem_erase.mpr ⟨e,hp z hzD⟩
      have hi' : Set.InjOn p' ↑(D.erase x) := by
        intro a ha b hb hab
        obtain ⟨haX,haD⟩ := mem_erase.mp ha
        obtain ⟨hbX,hbD⟩ := mem_erase.mp hb
        unfold p' at hab
        split at hab <;> split at hab
        · rename_i ea eb
          exact hi haD hbD (ea.trans eb.symm)
        · exact (hbX (hi hbD hx hab.symm)).elim
        · exact (haX (hi haD hx hab)).elim
        · exact hi haD hbD hab
      have hn' : ∀ z ∈ D.erase x, 0 ≤ c' z := by
        intro z hz
        exact add_nonneg (hn z (mem_erase.mp hz).2)
          (ite_nonneg (sub_nonneg.mpr hcx) le_rfl)
      have h' : ∀ z ∈ D.erase x, ∀ j,
          signValue v f j z + 1 ≤ signValue v f j (p' z) + c' z := by
        intro z hz j
        have H := h z (mem_erase.mp hz).2 j
        by_cases e : p z = x
        · rw [e] at H
          simp only [p', c', ite_eq_left e]
          linarith only [H,h x hx j]
        · simpa only [p', c', ite_eq_right e, add_zero] using H
      obtain ⟨W,hW,hCW,hcost⟩ := ih (D.erase x) (erase_ssubset hx)
        (S.erase x) p' c' (erase_subset_erase _ hD) hp' hi' hn' h'
      refine ⟨W, ?_, fun t ht => ⟨Subset.trans (hCW t ht).1 (erase_subset _ _),
        (hCW t ht).2⟩, ?_⟩
      · rw [card_erase_of_mem (hD hx),card_erase_of_mem hx] at hW
        have := card_pos.mpr (show D.Nonempty from ⟨_,hx⟩)
        omega
      · have h1 : ((D.erase x).filter fun z => p z = x).card ≤ 1 := by
          refine card_le_one.mpr fun a ha b hb => ?_
          obtain ⟨ha',ea⟩ := mem_filter.mp ha
          obtain ⟨hb',eb⟩ := mem_filter.mp hb
          exact hi (mem_erase.mp ha').2 (mem_erase.mp hb').2 (ea.trans eb.symm)
        have h2 : (∑ z ∈ D.erase x, c' z) ≤ (∑ z ∈ D, c z) - 1 := by
          simp only [c',sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul]
          have hmul := mul_le_mul_of_nonneg_right
            (show (((D.erase x).filter fun z => p z = x).card : ℝ) ≤ 1 by exact_mod_cast h1)
            (sub_nonneg.mpr hcx)
          linarith only [hmul, sum_erase_add D c hx]
        have hs : S \ W.biUnion id ⊆ insert x ((S.erase x) \ W.biUnion id) := by
          intro z hz
          by_cases e : z = x
          · exact mem_insert.mpr (Or.inl e)
          · obtain ⟨hzs,hzw⟩ := mem_sdiff.mp hz
            exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨e,hzs⟩,hzw⟩)
        have hs' : ((S \ W.biUnion id).card : ℝ) ≤
            (((S.erase x) \ W.biUnion id).card : ℝ) + 1 := by
          exact_mod_cast ((card_le_card hs).trans (card_insert_le _ _))
        linarith only [hs',hcost,h2]
    · have hlt : ∀ x ∈ D, ∀ j, signValue v f j x < signValue v f j (p x) := by
        intro x hx j
        have hb : c x < 1 := lt_of_not_ge fun e => bad ⟨x,hx,e⟩
        linarith only [hb,h x hx j]
      obtain ⟨W,a,b,g⟩ := strictCover hd v f S D p hD hp hi hlt
      exact ⟨W,a,b,by rw [sdiff_eq_empty_iff_subset.mpr g,card_empty,Nat.cast_zero]
                      exact sum_nonneg hn⟩

end EU6.DFlow
