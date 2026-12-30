import Mathlib
import Conjectures.SampleCompression.UnprotectedProbeVotes.GemProbeGFGMVotesPush

namespace GemProbeVotes

open Finset

variable {X J : Type}

open scoped Classical

lemma liftMix [DecidableEq (X × Bool)] (L : Finset (X × Bool) → X → Bool)
    (S K C : Finset (X × Bool)) (F : Finset J) (w : J → ℝ)
    (a : Finset (X × Bool) → ℝ)
    (M : Finset (X × Bool) → J → Finset (X × Bool))
    (hw : ∀ x ∈ F, 0 ≤ w x) (ht : (∑ x ∈ F, w x) = 1)
    (ha : ∀ U ∈ K.powerset, 0 ≤ a U) (ha1 : (∑ U ∈ K.powerset, a U) = 1)
    (hsub : ∀ U ∈ K.powerset, ∀ x ∈ F, M U x ⊆ K ∪ C)
    (herr : ∀ p ∈ S, (∑ U ∈ K.powerset, a U *
      ∑ x ∈ F, if L (M U x) p.1 = p.2 then 0 else w x) ≤ 1/4) :
    ∃ v : Finset (X × Bool) → ℝ,
      (∀ U ∈ (K ∪ C).powerset, 0 ≤ v U) ∧ (∑ U ∈ (K ∪ C).powerset, v U) = 1 ∧
      ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ (K ∪ C).powerset,
        if decide (L U p.1 = p.2) = true then v U else 0 := by
  apply push L S (K ∪ C) (fun z => L (M z.1 z.2)) (K.powerset ×ˢ F)
    (fun z => a z.1 * w z.2)
  · intro z hz
    obtain ⟨hu,hx⟩ := mem_product.mp hz
    exact mul_nonneg (ha _ hu) (hw _ hx)
  · rw [sum_product]
    simp_rw [← mul_sum, ht, mul_one, ha1]
  · intro p hp
    rw [sum_product]
    apply le_trans _ (herr p hp)
    apply sum_le_sum
    intro U _
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    split <;> simp
  · intro z hz
    obtain ⟨hu,hx⟩ := mem_product.mp hz
    exact ⟨M z.1 z.2, hsub _ hu _ hx, rfl⟩

end GemProbeVotes
