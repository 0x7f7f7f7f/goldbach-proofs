import Mathlib

namespace GemProbe

open Finset

lemma saturate {P J : Type} (S : Finset P) (F : Finset J) (w : J → ℝ)
    (hw : ∀ x ∈ F, 0 ≤ w x) (ht : (∑ x ∈ F, w x) = 1)
    (b : ℕ) (hit : Finset P → J → Prop) [∀ U x, Decidable (hit U x)]
    (hmono : ∀ U V, U ⊆ V → ∀ x, hit U x → hit V x) :
    ∃ K ⊆ S, K.card ≤ 64*b ∧ ∀ Y ⊆ S, Y.card ≤ b →
      (∑ x ∈ F, if ¬hit K x ∧ hit Y x then w x else 0) < 1/64 := by
  classical
  let mass (K : Finset P) := ∑ x ∈ F, if hit K x then w x else 0
  by_contra! h
  have step (n : ℕ) (hn : n ≤ 65) : ∃ K ⊆ S, K.card ≤ n*b ∧ (n:ℝ)/64 ≤ mass K := by
    induction n with
    | zero =>
      refine ⟨∅,empty_subset _,by simp,?_⟩
      rw [Nat.cast_zero,zero_div]
      apply sum_nonneg
      intro x hx
      split
      · exact hw _ hx
      · exact le_rfl
    | succ n ih =>
      obtain ⟨K,hK,hc,hM⟩ := ih (by omega)
      obtain ⟨Y,hY,hy,hm⟩ := h K hK (hc.trans (Nat.mul_le_mul_right b (by omega)))
      refine ⟨K ∪ Y,union_subset hK hY,?_,?_⟩
      · rw [Nat.succ_mul]
        exact (card_union_le K Y).trans (Nat.add_le_add hc hy)
      · have hinc : mass K + (∑ x ∈ F, if ¬hit K x ∧ hit Y x then w x else 0) ≤ mass (K ∪ Y) := by
          unfold mass
          rw [← sum_add_distrib]
          apply sum_le_sum
          intro x hx
          by_cases hk : hit K x
          · have hk' := hmono K (K ∪ Y) subset_union_left x hk
            simp [hk,hk']
          by_cases hy' : hit Y x
          · have hy'' := hmono Y (K ∪ Y) subset_union_right x hy'
            simp [hk,hy',hy'']
          simp only [hk,hy',not_false_eq_true,and_false,ite_false,zero_add]
          split
          · exact hw _ hx
          · exact le_rfl
        push_cast
        linarith
  obtain ⟨K,_,_,hm⟩ := step 65 le_rfl
  have hu : mass K ≤ 1 := by
    rw [← ht]
    apply sum_le_sum
    intro x hx
    split
    · exact le_rfl
    · exact hw _ hx
  norm_num at hm
  linarith

end GemProbe
