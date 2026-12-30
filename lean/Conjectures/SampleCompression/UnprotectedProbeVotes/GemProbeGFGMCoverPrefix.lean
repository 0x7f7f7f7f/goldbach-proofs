import Mathlib

namespace GemProbe

open Finset

lemma prefixCover {P J A : Type} [LinearOrder A] (T : Finset P) (φ : P → A)
    (w : J → ℝ) (g : J → P → Bool) (n : ℕ)
    (F : Finset J) (hw : ∀ x ∈ F, 0 ≤ w x) (ht : (∑ x ∈ F, w x) ≤ (n : ℝ)/32) :
    ∃ W ⊆ T, W.card ≤ n ∧ ∀ p ∈ T, (∑ x ∈ F, if g x p = true ∧
      ¬ ∃ r ∈ W, φ r ≤ φ p ∧ g x r = true then w x else 0) ≤ 1/32 := by
  classical
  induction n generalizing F with
  | zero =>
    refine ⟨∅,empty_subset _,le_rfl,?_⟩
    intro p _
    apply le_trans _ (show (∑ x ∈ F, w x) ≤ 1/32 by simp at ht; linarith)
    apply sum_le_sum
    intro x hx
    split
    · exact le_rfl
    · exact hw x hx
  | succ n ih =>
    let mass (p : P) := ∑ x ∈ F, if g x p = true then w x else 0
    let B := T.filter (fun p => 1/32 < mass p)
    by_cases hn : B.Nonempty
    · obtain ⟨z,hz,hmin⟩ := exists_min_image B φ hn
      obtain ⟨hzT,hz'⟩ := mem_filter.mp hz
      let G := F.filter (fun x => g x z ≠ true)
      have hsum : (∑ x ∈ G, w x) + mass z = ∑ x ∈ F, w x := by
        unfold G mass
        rw [sum_filter,← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        by_cases h : g x z = true <;> simp [h]
      have ht' : (∑ x ∈ G, w x) ≤ (n:ℝ)/32 := by
        push_cast at ht
        linarith
      obtain ⟨W,hW,hcard,hmiss⟩ := ih G (fun x hx => hw x (mem_filter.mp hx).1) ht'
      refine ⟨insert z W,insert_subset hzT hW,(card_insert_le _ _).trans (Nat.succ_le_succ hcard),?_⟩
      intro p hp
      by_cases hb : p ∈ B
      · have hzp := hmin p hb
        have h := hmiss p hp
        unfold G at h
        rw [sum_filter] at h
        apply le_trans _ h
        apply sum_le_sum
        intro x hx
        split
        · next h =>
            have he : g x z ≠ true := fun hg => h.2 ⟨z,mem_insert_self _ _,hzp,hg⟩
            have he' : ¬∃ r ∈ W, φ r ≤ φ p ∧ g x r = true := by
              rintro ⟨r,hr,ha⟩
              exact h.2 ⟨r,mem_insert_of_mem hr,ha⟩
            rw [ite_eq_left he,ite_eq_left (And.intro h.1 he')]
        · split
          · split
            · exact hw x hx
            · exact le_rfl
          · exact le_rfl
      · have hmp : mass p ≤ 1/32 :=
          le_of_not_gt fun h => hb (mem_filter.mpr ⟨hp,h⟩)
        apply le_trans _ hmp
        apply sum_le_sum
        intro x hx
        split
        · next h => rw [ite_eq_left h.1]
        · split
          · exact hw x hx
          · exact le_rfl
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      intro p hp
      have hmp : mass p ≤ 1/32 :=
        le_of_not_gt fun h => hn ⟨p,mem_filter.mpr ⟨hp,h⟩⟩
      simpa [mass] using hmp

end GemProbe
