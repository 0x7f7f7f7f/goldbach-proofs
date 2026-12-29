import Conjectures.TriangleLogSaving.Rt01.Witness0
import Conjectures.TriangleLogSaving.Rt01.Witness1
import Conjectures.TriangleLogSaving.Rt01.Witness2
import Conjectures.TriangleLogSaving.Rt01.Witness3

noncomputable section
namespace RtGrid
open Finset RQTenData RQTenRefine

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
theorem all_witnesses : ∀ j ∈ range 182, covers widths j :=
  (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block (next_block perm0_covers perm6_covers) perm12_covers) perm18_covers) perm24_covers) perm30_covers) perm36_covers) perm42_covers) perm48_covers) perm54_covers) perm60_covers) perm66_covers) perm72_covers) perm78_covers) perm84_covers) perm90_covers) perm96_covers) perm102_covers) perm108_covers) perm114_covers) perm120_covers) perm126_covers) perm132_covers) perm138_covers) perm144_covers) perm150_covers) perm156_covers) perm162_covers) perm168_covers) perm174_covers) perm180_covers)

-- The index lists 2380 different four-element sets, in increasing order.
-- Extend a smaller request to four, then shrink the same cap guarantee.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem positive : ∀ J ∈ cols.powerset, J.card ≤ 4 → can J := by
  intro J hj size
  obtain ⟨K,jk,ks,kn⟩ := exists_subsuperset_card_eq (mem_powerset.mp hj) size
    (by decide : 4 ≤ cols.card)
  have mem : K ∈ powersetCard 4 cols := mem_powersetCard.mpr ⟨ks,kn⟩
  rw [← indexed_image catalog_ok nfour] at mem
  obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
  have slotOK := (catalog_ok j hj).2.2.2
  split at slotOK
  · exact all_witnesses _ (mem_range.mpr slotOK.1) J (jk.trans (pick_mono slotOK.2))
  · exact (List.not_mem_nil slotOK).elim

end RtGrid
end
