import Mathlib
import Conjectures.SampleCompression.UnprotectedProbeVotes.GemProbeGFGMCoverPrefix

namespace GemProbe

open Finset

variable {P J : Type} [LinearOrder P]

noncomputable def miss (F : Finset J) (w : J → ℝ) (g : J → P → Bool)
    (W : Finset P) (q p : P) : ℝ := by
  classical
  exact ∑ x ∈ F, if g x p = true ∧
    ¬ ∃ r ∈ W, min q p ≤ r ∧ r ≤ max q p ∧ g x r = true then w x else 0

theorem cover (S : Finset P) (F : Finset J) (w : J → ℝ) (g : J → P → Bool)
    (hw : ∀ x ∈ F, 0 ≤ w x) (ht : (∑ x ∈ F,w x) = 1) :
    ∃ W : P → Finset P, ∀ q ∈ S, W q ⊆ S ∧ (W q).card ≤ 64 ∧
      ∀ p ∈ S, miss F w g (W q) q p ≤ 1/32 := by
  classical
  have ht' : (∑ x ∈ F,w x) ≤ ((32:ℕ):ℝ)/32 := by rw [ht]; norm_num
  have hpoint (q : P) :
      ∃ W ⊆ S, W.card ≤ 64 ∧ ∀ p ∈ S, miss F w g W q p ≤ 1/32 := by
    obtain ⟨L,hL,hc,hleft⟩ :=
      prefixCover (S.filter (fun r => r ≤ q)) OrderDual.toDual w g 32 F hw ht'
    obtain ⟨R,hR,hd,hright⟩ :=
      prefixCover (S.filter (fun r => q ≤ r)) id w g 32 F hw ht'
    refine ⟨L ∪ R,union_subset (hL.trans (filter_subset _ _)) (hR.trans (filter_subset _ _)),
      (card_union_le _ _).trans (by omega),?_⟩
    intro p hp
    unfold miss
    rcases le_total p q with h|h
    · apply le_trans _ (hleft p (mem_filter.mpr ⟨hp,h⟩))
      apply sum_le_sum
      intro x hx
      split
      · next hh =>
          have he : ¬ ∃ r ∈ L, OrderDual.toDual r ≤ OrderDual.toDual p ∧ g x r = true := by
            rintro ⟨r,hr,hrp,hg⟩
            exact hh.2 ⟨r,mem_union_left _ hr, le_trans (min_le_right _ _) hrp,
              le_trans (mem_filter.mp (hL hr)).2 (le_max_left _ _),hg⟩
          rw [ite_eq_left (And.intro hh.1 he)]
      · split
        · exact hw x hx
        · exact le_rfl
    · apply le_trans _ (hright p (mem_filter.mpr ⟨hp,h⟩))
      apply sum_le_sum
      intro x hx
      split
      · next hh =>
          have he : ¬ ∃ r ∈ R, id r ≤ id p ∧ g x r = true := by
            rintro ⟨r,hr,hrp,hg⟩
            exact hh.2 ⟨r,mem_union_right _ hr, le_trans (min_le_left _ _) (mem_filter.mp (hR hr)).2,
              le_trans hrp (le_max_right _ _),hg⟩
          rw [ite_eq_left (And.intro hh.1 he)]
      · split
        · exact hw x hx
        · exact le_rfl
  choose W hW hc he using hpoint
  exact ⟨W,fun q _ => ⟨hW q,hc q,he q⟩⟩

end GemProbe
