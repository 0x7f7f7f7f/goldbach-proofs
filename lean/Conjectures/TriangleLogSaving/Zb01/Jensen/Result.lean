import Conjectures.TriangleLogSaving.Zb01.Basic
import Conjectures.TriangleLogSaving.Zb01.Jensen.Counting
import Conjectures.TriangleLogSaving.Zb01.Jensen.Direction
import Conjectures.TriangleLogSaving.Zb01.Jensen.Divisor

noncomputable section
open Real
open scoped Real

namespace ZeroWindow

/-- A successful probability window must have enough width for the entire
transform to vanish to the prescribed orders at both reflected sets of zeros. -/
theorem narrow_impossible {S : Finset ℝ} {A T : ℝ} (hd : Data S A T) (hl : Large A T) :
    ¬ works T (Real.log T - 8) := by
  rintro ⟨f, hf, hk⟩
  have hw : 0 ≤ log T - 8 := by linarith [hl.log_ge]
  have hkill : ∀ y ∈ S, kill f y := by
    intro y hy
    obtain ⟨h, hle⟩ := (hd.spec y).mp hy
    exact hk y h hle
  have hmean := (Jensen.mean_lower hd hl.tpos hf hkill).trans
    (Jensen.mean_upper hf hw hl.tpos)
  have hup := (le_div_iff₀ pi_pos).mp hmean
  linarith only [hup, Jensen.mass_lower hd hl]

end ZeroWindow
