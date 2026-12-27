import Conjectures.TriangleLogSaving.Ph04.Master
import Conjectures.TriangleLogSaving.Pb06.Filter

/-!
We adapt the choice argument in PB06.Filter (zsyty) and the probe transfer
in OW05.Choose (lausegeorge). Here separation is the only covering assumption.
-/
namespace F.FourEdits
open Finset Cup Cup.PB06
open scoped Classical

theorem preferredEncoding {G : Finset (Finset ℕ)} (sub : G ⊆ E) :
    ∃ a, Encodes G a ∧ (∀ C ∈ G, C ∈ inserted ∪ fixedThree → a C ∈ masterIx) := by
  have getCode (C : Finset ℕ) (hc : C ∈ G) :
      ∃ i, Axis C i ∧ (C ∈ inserted ∪ fixedThree → i ∈ masterIx) := by
    by_cases m : C ∈ inserted ∪ fixedThree
    · obtain ⟨i,hi,h⟩ := masterCodes C m
      exact ⟨i,h,fun _ => hi⟩
    obtain ⟨i,h⟩ := F.listed C (sub hc)
    exact ⟨i,h,fun x => (m x).elim⟩
  choose! a ha using getCode
  refine ⟨a, ⟨?_,fun C hc => (ha C hc).1⟩, fun C hc => (ha C hc).2⟩
  intro C hc U hu e
  exact axis_unique (sub hc) (sub hu) (ha _ hc).1 (e.symm ▸ (ha _ hu).1)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cover {G : Finset (Finset ℕ)} {a : Finset ℕ → ℕ} (ha : Encodes G a)
    (hs : sep (B ∪ G)) : Cup.ready (G.image a) := by
  refine ⟨fun i hi => (inside ha hi).1, ?_⟩
  intro t ht
  have hg : probe t ∈ gaps :=
    (Separation.Petal.listed (mem_range.mpr (boundedXi t (List.mem_range.mpr ht)))).1
  obtain ⟨C,hC,hc⟩ := gap_hit hs hg
  exact ⟨a C, mem_image_of_mem _ hC, to_mt (ha.2 _ hC) (mem_filter.mp hg).1 hc⟩

theorem rowBound {G : Finset (Finset ℕ)} (sub : G ⊆ E)
    (size : G.card = 15) (hs : sep (B ∪ G))
    (h : ∀ a, Encodes G a → 9 ≤ (nz (G.image a)).card) :
    4 ≤ ((inserted ∪ fixedThree) \ G).card := by
  obtain ⟨a,ha,hp⟩ := preferredEncoding sub
  have r := cover ha hs
  exact edits size hp (outside r ((card_image_of_injOn ha.1).trans size)
    (h a ha) (fun i hi => rule (r.1 i hi)))

end F.FourEdits
