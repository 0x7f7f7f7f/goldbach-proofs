import Mathlib
import Conjectures.SampleCompression.UnprotectedProbeVotes.GemProbeGFComplete
import Conjectures.SampleCompression.UnprotectedProbeVotes.GemProbeGMHighSelect

namespace GemProbe

/-- One consistent learner that can decode every legal row in any region
where some input row has sufficiently many separated changes. -/
theorem encode {X I : Type} [Fintype I] [Nonempty I] [LinearOrder (X × Bool)]
    {k : ℕ} (hk : 1 ≤ k) (hI : Fintype.card I ≤ 2^(2*k))
    (H : Set (X → Bool)) (D : I → Finset (X × Bool) → X → Bool) :
    ∃ L : Finset (X × Bool) → X → Bool,
      (∀ U, (∃ f ∈ H, ∀ p ∈ U, f p.1 = p.2) → L U ∈ H ∧ ∀ p ∈ U, L U p.1 = p.2) ∧
      (∀ U, (∃ y, eligible H D k U y) →
        ∃ y, eligible H D k U y ∧ L U = D y.1 y.2) ∧
      ∀ (Z : Finset (X × Bool)) (x y : I × Finset (X × Bool)),
        eligible H D k Z x → y.2 ⊆ Z → y.2.card ≤ k →
        GV.Pairs.Many Z (fun p => decide (D y.1 y.2 p.1 = p.2)) (High.big k) →
          ∃ U ⊆ Z, L U = D x.1 x.2 := by
  classical
  let d (i : I) (R : Finset (X × Bool)) (p : X × Bool) := decide (D i R p.1 = p.2)
  obtain ⟨t,ht⟩ := High.select hk hI d
  obtain ⟨L,hL,he,hkeep⟩ := complete H D k t
  refine ⟨L,hL,he,?_⟩
  intro Z x y hx hy hc hm
  obtain ⟨U,hU,_,hxU,htU⟩ := ht Z x.2 y.2 x.1 y.1
    (GV.Pairs.many_card hm) hx.1 hy hx.2.1 hc
    (hm.restrict (Finset.Subset.refl Z) (by unfold High.big; omega))
  have hkey : t U = x := htU
  have hg : eligible H D k U (t U) := by
    rw [hkey]
    exact ⟨hxU,hx.2.1,hx.2.2.1,fun p hp => hx.2.2.2 p (hU hp)⟩
  refine ⟨U,hU,?_⟩
  rw [hkeep U hg,hkey]

end GemProbe
