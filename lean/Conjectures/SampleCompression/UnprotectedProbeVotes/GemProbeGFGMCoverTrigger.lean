import Mathlib
import Conjectures.SampleCompression.UnprotectedProbeVotes.GemProbeGFGMCoverBoth

namespace GemProbe

open Finset

lemma trigger {P J : Type} [LinearOrder P]
    (F : Finset J) (w : J → ℝ) (g d : J → P → Bool)
    (W : Finset P) (q p : P) (Hit test : J → Prop) [DecidablePred test]
    (hw : ∀ x ∈ F, 0 ≤ w x)
    (hgood : (∑ x ∈ F, if g x p = true then 0 else w x) ≤ 1/8)
    (hbad : 3/16 < ∑ x ∈ F, if d x p = true then 0 else w x)
    (hm : miss F w g W q p ≤ 1/32)
    (hhit : ∀ x ∈ F, Hit x → d x = g x)
    (hfit : ∀ x ∈ F, ∀ r ∈ W, g x r = true → d x r = true)
    (htrigger : ∀ x ∈ F, ¬ Hit x → g x p = true → ∀ r ∈ W, min q p ≤ r →
      r ≤ max q p → g x r = true → d x p ≠ d x r → test x) :
    1/32 ≤ ∑ x ∈ F, if test x then w x else 0 := by
  classical
  have hle :
      (∑ x ∈ F, if d x p = true then 0 else w x) ≤
      (∑ x ∈ F, if g x p = true then 0 else w x) + miss F w g W q p +
      (∑ x ∈ F, if test x then w x else 0) := by
    unfold miss
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have h0 := hw x hx
    have h1 : 0 ≤ (if test x then w x else 0) := ite_nonneg h0 le_rfl
    by_cases hd : d x p = true
    · rw [ite_eq_left hd]
      exact add_nonneg (add_nonneg (ite_nonneg le_rfl h0) (ite_nonneg h0 le_rfl)) h1
    rw [ite_eq_right hd]
    by_cases hg : g x p = true
    · rw [ite_eq_left hg, zero_add]
      by_cases he : ∃ r ∈ W, min q p ≤ r ∧ r ≤ max q p ∧ g x r = true
      · have htest : test x := by
          obtain ⟨r,hr,hl,hu,he'⟩ := he
          apply htrigger x hx (fun h => hd (by rw [hhit x hx h]; exact hg)) hg r hr hl hu he'
          exact fun h => hd (h.trans (hfit x hx r hr he'))
        rw [ite_eq_left htest]
        exact le_add_of_nonneg_left (ite_nonneg h0 le_rfl)
      · rw [ite_eq_left (And.intro hg he)]
        exact le_add_of_nonneg_right h1
    · rw [ite_eq_right hg]
      exact (le_add_of_nonneg_right (ite_nonneg h0 le_rfl)).trans (le_add_of_nonneg_right h1)
  linarith only [hgood,hbad,hm,hle]

end GemProbe
