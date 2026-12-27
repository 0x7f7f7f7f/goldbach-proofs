import Conjectures.TriangleLogSaving.Ph04.Rows
import Conjectures.Cuts.Refute0b6ff85ad7650ab5ed4b378d

/-!
The accepted PB01 refutation (chorispora) supplies the nine-active example.
Its zero-label argument from Nine.ceiling also applies to arbitrary separated
families here. We do not assume safety or freeness of the union for the bound.
-/
namespace F.FourEdits
open Finset Nine
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem distance : ((inserted ∪ fixedThree) \ Nine.H).card = 4 := by
  decide +kernel

theorem attain : ∃ G ∈ (E.powersetCard 15).filter admiss, (act G).card = 9 ∧
    ((inserted ∪ fixedThree) \ G).card = 4 := by
  exact ⟨Nine.H, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨feasible.1,Nine.size15⟩,
    feasible⟩, sharp, distance⟩

theorem lower : ∀ G ∈ E.powersetCard 15, sep (B ∪ G) → (act G).card = 9 →
    4 ≤ ((inserted ∪ fixedThree) \ G).card := by
  intro G hG hs hsiz
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hG
  apply rowBound sub size hs
  intro a ha
  have incl : (act G).image a ⊆ Cup.nz (G.image a) := by
    intro i hi
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hi
    obtain ⟨hc,w,hw,hn⟩ := mem_filter.mp hC
    refine mem_filter.mpr ⟨mem_image_of_mem _ hc,?_⟩
    intro hz
    obtain ⟨bound,eq⟩ := ha.2 C hc
    have eq0 := vanish w hw _ (quietAll bound hz)
    apply hn
    rcases eq with h1 | h2
    · rw [h1]
      exact eq0
    rw [h2]
    exact TQuad.rev eq0
  have inj := ha.1.mono (show (↑(act G) : Set (Finset ℕ)) ⊆ ↑G from filter_subset _ _)
  have le := card_le_card incl
  rwa [card_image_of_injOn inj,hsiz] at le

end F.FourEdits
