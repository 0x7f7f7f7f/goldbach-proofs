import Conjectures.TriangleLogSaving.Ig04.Strip

/-!
The signed generating series has Mellin factor 1 + seedM.  In a strip
whose width is proportional to T⁻³ the only zeros are a simple pair.
This width leaves room for the unsigned majorant at a slightly larger
abscissa than β.
-/

noncomputable section
namespace Ig04Core
open Filter Set Metric
open scoped Topology Real ComplexConjugate

theorem spectrum : ∀ᶠ T : ℝ in atTop, ∃ (a c : ℝ) (z : ℂ), Spectrum T a c z := by
  obtain ⟨r,M,h⟩ := chamber_exists
  filter_upwards [h.far] with T f
  obtain ⟨z,hz,ez⟩ := h.fixed f
  obtain ⟨he,ht,_⟩ := h.root f hz ez
  have hx := h.deep f hz ez
  rw [mul_div_assoc] at hx
  have hp := f.pos
  have hk := div_pos kappa_pos (pow_pos hp 3)
  have hs := root_left hp he
  have hl : β - 5 * κ / T^3 ≤ z.re := by rw [mul_div_assoc]; linarith
  have hall {w : ℂ} (hw : β - 5 * κ / T^3 ≤ w.re)
      (he' : 1 + seedM T w = 0) (hwi : 0 ≤ w.im) : w = z :=
    h.unique f (h.in_ball f hw he') hz (h.upper_branch f hw he' hwi) ez
  have hbar {w : ℂ} (hw : 0 < w.re) (he' : 1 + seedM T w = 0) :
      1 + seedM T (conj w) = 0 := by
    rw [seedM_conj hw]
    simpa using congrArg (starRingEnd ℂ) he'
  refine ⟨β + (κ / T^3)/2,β - 5 * κ / T^3,z,
    f.floor.trans_le hl,hs.trans beta_lt.le,ht,
    (le_abs_self z.im).trans (h.basic hz).2,f.floor,by linarith,
    by rw [mul_div_assoc]; linarith,by linarith,seedM_small hp (by simp only [Complex.ofReal_re];linarith),?_,?_⟩
  · intro w hw
    constructor
    · intro he'
      rcases le_total 0 w.im with hi|hi
      · exact Or.inl (hall hw he' hi)
      · have hc := hall (w := conj w) (by simpa using hw)
          (hbar (by linarith [f.floor]) he') (by simpa using hi)
        exact Or.inr (by rw [← hc]; simp)
    rintro (rfl|rfl)
    · exact he
    · exact hbar (h.basic hz).1 he
  · intro w hw he'
    exact h.simple f (h.in_ball f hw he')

end Ig04Core
