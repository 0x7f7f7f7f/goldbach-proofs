import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic

open MeasureTheory
noncomputable section
namespace Annulus

structure Probe where
  g : ℕ → ℝ → ℂ
  w : ℕ → ℝ → ℝ
  cost : ℝ
  cost_pos : 0 < cost
  continuous_g : ∀ j, Continuous (g j)
  continuous_w : ∀ j, Continuous (w j)
  decay : ∀ j s, ‖g j s‖ ≤ cost / (1 + s^2)
  bound : ∀ j z, |w j z| ≤ cost
  supp : ∀ j, Function.support (w j) ⊆ subband
  lower : ∀ j z, z ∈ innerBand → 1 ≤ w j z
  transform : ∀ j z, (∫ s : ℝ, g j s * e (s*z)) = (w j z : ℂ)

def bandLimited (F : ℝ → ℂ) : Prop :=
  ∃ A : ℝ → ℂ, IntegrableOn A (Set.Icc (-1 : ℝ) 1) ∧
    ∀ s, F s = ∫ z in Set.Icc (-1 : ℝ) 1, A z * e (s*z)

end Annulus
