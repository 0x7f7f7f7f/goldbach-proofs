import Conjectures.TriangleLogSaving.Ph02.PositiveX0
import Conjectures.TriangleLogSaving.Ph02.PositiveX1
import Conjectures.TriangleLogSaving.Ph02.PositiveX2
import Conjectures.TriangleLogSaving.Ph02.PositiveX3

import Conjectures.TriangleLogSaving.Ph02.PositiveY0
import Conjectures.TriangleLogSaving.Ph02.PositiveY1
import Conjectures.TriangleLogSaving.Ph02.PositiveY2
import Conjectures.TriangleLogSaving.Ph02.PositiveY3

namespace PH2
open F Finset Plus PBGuard

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
theorem lowerX : ∀ e < 184, badX.testBit e = true →
    ¬ F.inj F.pos ((table tX).erase (ouRow tX e)) := by
  intro e he hb
  have hr := mem_range.mpr he
  by_cases h0 : e < 61
  · exact deny sparseX (checksX0 e hr (by omega) h0 hb)
  by_cases h1 : e < 95
  · exact deny sparseX (checksX1 e hr (by omega) h1 hb)
  by_cases h2 : e < 127
  · exact deny sparseX (checksX2 e hr (by omega) h2 hb)
  exact deny sparseX (checksX3 e hr (by omega) he hb)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
theorem lowerY : ∀ e < 184, badY.testBit e = true →
    ¬ F.inj F.pos ((table tY).erase (ouRow tY e)) := by
  intro e he hb
  have hr := mem_range.mpr he
  by_cases h0 : e < 61
  · exact deny sparseY (checksY0 e hr (by omega) h0 hb)
  by_cases h1 : e < 95
  · exact deny sparseY (checksY1 e hr (by omega) h1 hb)
  by_cases h2 : e < 127
  · exact deny sparseY (checksY2 e hr (by omega) h2 hb)
  exact deny sparseY (checksY3 e hr (by omega) he hb)

def specialCert := certY1 71

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem twoSigns :
    (∀ i ∈ range 184, i ≠ 71 →
      (¬zeroTest specialCert.d specialCert.dt (rowsY i) ↔ i = 115 ∨ i = 146)) ∧
    ouRow tY 115 ≠ ouRow tY 71 ∧ ouRow tY 146 ≠ ouRow tY 71 := by
  decide +kernel

set_option maxHeartbeats 3500000 in
theorem special : collision ((table tY).erase (ouRow tY 71)) {ouRow tY 115,ouRow tY 146} := by
  have hc : Checks rowsY 71 specialCert :=
    checksY1 71 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨x,y,hx,hy,hne,hs,hflip⟩ := Plus.build sparseY hc
  refine ⟨x,y,hx,hy,hne,hs,?_⟩
  obtain ⟨ht,h₁,h₂⟩ := twoSigns
  ext C
  rw [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hC,hv⟩
    obtain ⟨hneq,hmem⟩ := mem_erase.mp hC
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    have hi' : i ≠ 71 := fun h => hneq (congrArg (ouRow tY) h)
    rcases (ht i hi hi').mp ((hflip i hi).mp hv) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · refine ⟨mem_erase.mpr ⟨h₁, mem_image_of_mem _ (show 115 ∈ range 184 by decide)⟩, ?_⟩
      exact (hflip 115 (by decide)).mpr ((ht 115 (by decide) (by decide)).mpr (.inl rfl))
    · refine ⟨mem_erase.mpr ⟨h₂, mem_image_of_mem _ (show 146 ∈ range 184 by decide)⟩, ?_⟩
      exact (hflip 146 (by decide)).mpr ((ht 146 (by decide) (by decide)).mpr (.inr rfl))

end PH2
