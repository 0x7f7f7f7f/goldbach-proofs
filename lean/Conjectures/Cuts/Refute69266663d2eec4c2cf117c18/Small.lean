import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Probe

open MeasureTheory
noncomputable section
namespace Annulus

def Rare (E : Set ℝ) (m scale : ℝ) (X : ℝ → ℂ) : Prop :=
  ∃ r : ℝ → ℝ, IntegrableOn r E ∧
    (∀ t ∈ E, 0 ≤ r t ∧ (1 < scale * ‖X t‖ → 1 ≤ r t)) ∧ (∫ t in E, r t) ≤ m

def shiftedWave (T h : ℝ) (X : ℝ → ℂ) (t s : ℝ) : ℂ :=
  e (s/h) * X (t+s/(h*Real.log T))

def output (P : Probe) (j : ℕ) (T h : ℝ) (X : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, P.g j s * shiftedWave T h X t s

end Annulus
