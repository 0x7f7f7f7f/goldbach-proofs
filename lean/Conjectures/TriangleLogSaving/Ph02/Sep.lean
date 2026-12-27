import Conjectures.TriangleLogSaving.Ph02.Base
import Conjectures.TriangleLogSaving.Pb04.SwClean
import Conjectures.TriangleLogSaving.Pb06.Examples

namespace PH2
open Finset F F.Cup F.Cup.PB06

/- Both tables retain the eleven essential rows. Each of the two new
   rows belongs to a verified single replacement of row 4, which also
   certifies that every retained row belongs to E. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem sepTable (H : Finset (Finset ℕ)) (S : Finset ℕ) (a b : ℕ)
    (h : S.image normRow = H ∧ S.card = 15 ∧ S ⊆ F.Switch.alphabet ∧
      essential ⊆ S ∧ (4,a) ∈ F.Switch.winners ∧ (4,b) ∈ F.Switch.winners ∧
      S ⊆ F.Switch.pick (4,a) ∪ F.Switch.pick (4,b)) :
    H.card = 15 ∧ H ⊆ E ∧ sep (B ∪ H) := by
  obtain ⟨eqH, size, letters, retains, ha, hb, sub⟩ := h
  rw [← eqH]
  have hj : Set.InjOn normRow (↑S : Set ℕ) := F.Switch.distinct.mono letters
  have he : S.image normRow ⊆ E := by
    intro C hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    rcases mem_union.mp (sub hi) with hia | hib
    · exact F.Switch.eligible ha (mem_image_of_mem normRow hia)
    · exact F.Switch.eligible hb (mem_image_of_mem normRow hib)
  refine ⟨(card_image_of_injOn hj).trans size, he, ?_⟩
  obtain ⟨z,hz,ez⟩ := encode_image hj (fun _ hi => F.Switch.ax (letters hi))
  rw [F.Switch.sep_iff he hz, ez]
  exact subset_empty.mp (essential_misses ▸ misses_anti retains)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 25000000 in
theorem sepX : X.card = 15 ∧ X ⊆ E ∧ sep (B ∪ X) := by
  apply sepTable X {630,43,441,4690,4117,2672,849,1856,4226,3090,2297,8,9,11,4692} 11 4692
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 25000000 in
theorem sepY : Y.card = 15 ∧ Y ⊆ E ∧ sep (B ∪ Y) := by
  apply sepTable Y {630,43,441,4690,4117,2672,849,1856,4226,3090,2297,8,9,408,2639} 408 2639
  decide +kernel

end PH2
