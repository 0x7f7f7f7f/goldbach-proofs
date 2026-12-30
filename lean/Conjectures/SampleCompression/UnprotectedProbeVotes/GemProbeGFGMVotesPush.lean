import Mathlib

namespace GemProbeVotes

open Finset

variable {X J : Type}

lemma push (L : Finset (X × Bool) → X → Bool)
    (S K : Finset (X × Bool)) (D : J → X → Bool)
    (F : Finset J) (w : J → ℝ)
    (hw : ∀ x ∈ F, 0 ≤ w x) (ht : (∑ x ∈ F, w x) = 1)
    (herr : ∀ p ∈ S, (∑ x ∈ F, if D x p.1 = p.2 then 0 else w x) ≤ 1/4)
    (hdec : ∀ x ∈ F, ∃ U ⊆ K, L U = D x) :
    ∃ v : Finset (X × Bool) → ℝ,
      (∀ U ∈ K.powerset, 0 ≤ v U) ∧ (∑ U ∈ K.powerset, v U) = 1 ∧
      ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset,
        if decide (L U p.1 = p.2) = true then v U else 0 := by
  classical
  have hex (x : J) : ∃ U, x ∈ F → U ⊆ K ∧ L U = D x := by
    by_cases h : x ∈ F
    · obtain ⟨U,hU,hL⟩ := hdec x h
      exact ⟨U,fun _ => ⟨hU,hL⟩⟩
    · exact ⟨∅, fun hx => (h hx).elim⟩
  choose f hf using hex
  let v (U : Finset (X × Bool)) := ∑ x ∈ F, if f x = U then w x else 0
  refine ⟨v, ?_, ?_, ?_⟩
  · intro U _
    apply sum_nonneg
    intro x hx
    split
    · exact hw x hx
    · exact le_rfl
  · unfold v
    rw [sum_comm, ← ht]
    apply sum_congr rfl
    intro x hx
    simp [mem_powerset.mpr (hf x hx).1]
  · intro p hp
    have hsum :
        (∑ U ∈ K.powerset, if decide (L U p.1 = p.2) = true then v U else 0) =
        ∑ x ∈ F, if D x p.1 = p.2 then w x else 0 := by
      unfold v
      have hexpand (U : Finset (X × Bool)) :
          (if decide (L U p.1 = p.2) = true then
             ∑ x ∈ F, if f x = U then w x else 0 else 0) =
          ∑ x ∈ F, if f x = U then (if L U p.1 = p.2 then w x else 0) else 0 := by
        by_cases h : L U p.1 = p.2 <;> simp [h]
      simp_rw [hexpand]
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [sum_ite_eq,ite_eq_left (mem_powerset.mpr (hf x hx).1),(hf x hx).2]
    rw [hsum]
    have htotal :
        (∑ x ∈ F, if D x p.1 = p.2 then w x else 0) +
          (∑ x ∈ F, if D x p.1 = p.2 then 0 else w x) = 1 := by
      rw [← sum_add_distrib, ← ht]
      apply sum_congr rfl
      intro x _
      split <;> simp
    linarith [herr p hp]

end GemProbeVotes
