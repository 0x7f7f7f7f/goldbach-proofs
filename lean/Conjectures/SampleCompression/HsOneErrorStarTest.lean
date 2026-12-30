import Mathlib
open Finset
namespace HS2ListProof
variable {X : Type}
theorem rawList {S W : Finset (X × Bool)} {h : X → Bool}
    (unique : ∀ p ∈ S, ∀ q ∈ S, h p.1 ≠ p.2 → h q.1 ≠ q.2 → p = q)
    (sub : W ⊆ S) (large : 1 < W.card) : ∃ p ∈ W, h p.1 = p.2 := by
  by_contra! nope
  obtain ⟨p,hp,q,hq,diff⟩ := one_lt_card.mp large
  exact diff (unique p (sub hp) q (sub hq) (nope p hp) (nope q hq))

end HS2ListProof

theorem Conjectures.SampleCompression.HsOneErrorStarTest : (∀ (X : Type) (S : Finset (X × Bool)) (h : X → Bool),
  (∀ p ∈ S, ∀ q ∈ S, h p.1 ≠ p.2 → h q.1 ≠ q.2 → p = q) →
  ∀ W ⊆ S, 1 < W.card → ∃ p ∈ W, h p.1 = p.2) := by
  intro X S h single W sub large
  exact HS2ListProof.rawList single sub large
