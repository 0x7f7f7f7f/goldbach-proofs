import Mathlib
import Conjectures.SampleCompression.UnprotectedProbeVotes.GemProbeGFGMCoverChanges

namespace GemProbe

open Finset
open scoped Classical

lemma agree {P J : Type} (S U : Finset P) (F : Finset J) (w : J → ℝ)
    (g d : J → P → Bool) (hw : ∀ x ∈ F, 0 ≤ w x)
    (he : ∀ p ∈ S, (∑ x ∈ F, if g x p = true then 0 else w x) ≤ 1/8)
    (hu : U ⊆ S) (hagree : ∀ x ∈ F, ∀ p ∈ U, g x p = true → d x p = true) :
    ∀ p ∈ U, (∑ x ∈ F, if d x p = true then 0 else w x) ≤ 1/8 := by
  intro p hp
  apply le_trans _ (he p (hu hp))
  apply sum_le_sum
  intro x hx
  by_cases hg : g x p = true
  · rw [ite_eq_left hg, ite_eq_left (hagree x hx p hp hg)]
  rw [ite_eq_right hg]
  split
  · exact hw x hx
  · exact le_rfl

theorem calm {P J : Type} [LinearOrder P] (S U Y : Finset P)
    (F : Finset J) (w : J → ℝ) (g d : J → P → Bool) (W : P → Finset P)
    (m : ℕ) (hm : 0 < m) (K : Finset P) (hit : Finset P → J → Prop)
    [∀ V x, Decidable (hit V x)]
    (hw : ∀ x ∈ F, 0 ≤ w x) (ht : (∑ x ∈ F,w x)=1)
    (he : ∀ p ∈ S,(∑ x ∈ F,if g x p = true then 0 else w x) ≤ 1/8)
    (hu : U ⊆ S) (hwy : ∀ q ∈ U, W q ⊆ Y)
    (hc : ∀ q ∈ U, ∀ p ∈ S, miss F w g (W q) q p ≤ 1/32)
    (hh : ∀ x ∈ F, hit K x → d x = g x)
    (hd : ∀ x ∈ F, ∀ q ∈ U, ∀ r ∈ W q, g x r = true → d x r = true)
    (hagree : ∀ x ∈ F, ∀ p ∈ U, g x p = true → d x p = true)
    (hs : ∀ Z ⊆ S, Z.card ≤ 2*(64*m) →
      (∑ x ∈ F, if ¬hit K x ∧ hit (Y ∪ Z) x then w x else 0) < 1/64)
    (hdecode : ∀ Z ⊆ S, ∀ x ∈ F, ¬hit K x → GV.Pairs.Many
      ((Y ∪ Z).filter (fun p => g x p = true)) (d x) m → hit (Y ∪ Z) x) :
    ¬ GV.Pairs.Many (U ∪ S.filter (fun p => 3/16 < ∑ x ∈ F,
      if d x p = true then 0 else w x)) (fun p => decide (p ∈ U)) (64*m) := by
  intro hp
  have ha := agree S U F w g d hw he hu hagree
  obtain ⟨Z,hz,hcard,hbig⟩ :=
    changes S U Y F w g d W m hm (hit K) hw ht he hu hwy hc hh hd ha hp
  apply (hs Z hz hcard).not_ge
  apply hbig.trans
  apply sum_le_sum
  intro x hx
  split
  · next h =>
      rw [ite_eq_left (And.intro h.1 (hdecode Z hz x hx h.1 h.2))]
  · split
    · exact hw _ hx
    · exact le_rfl

end GemProbe
