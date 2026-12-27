import Conjectures.TriangleLogSaving.Ph04.Counts

namespace F.FourEdits
open Finset Cup Cup.PB06

set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
/-- For the old rows we can choose their indices inside the PB06 master.
    No uniqueness of the catalogue index for an arbitrary row is needed. -/
theorem masterCodes : ∀ C ∈ inserted ∪ fixedThree, ∃ i ∈ masterIx, Axis C i := by
  unfold Axis
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem masterCount : (inserted ∪ fixedThree).card = 15 := by
  decide +kernel

theorem edits {G : Finset (Finset ℕ)} {a : Finset ℕ → ℕ}
    (size : G.card = 15)
    (preferred : ∀ C ∈ G, C ∈ inserted ∪ fixedThree → a C ∈ masterIx)
    (ex : 4 ≤ (G.image a \ masterIx).card) :
    4 ≤ ((inserted ∪ fixedThree) \ G).card := by
  have sub : G.image a \ masterIx ⊆ (G \ (inserted ∪ fixedThree)).image a := by
    intro i hi
    obtain ⟨h,m⟩ := mem_sdiff.mp hi
    obtain ⟨C,hC,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hC, fun hc => m (preferred C hC hc)⟩)
  have low : 4 ≤ (G \ (inserted ∪ fixedThree)).card :=
    ex.trans ((card_le_card sub).trans card_image_le)
  have e1 := card_sdiff_add_card_inter G (inserted ∪ fixedThree)
  have e2 := card_sdiff_add_card_inter (inserted ∪ fixedThree) G
  rw [inter_comm,masterCount] at e2
  omega

end F.FourEdits
