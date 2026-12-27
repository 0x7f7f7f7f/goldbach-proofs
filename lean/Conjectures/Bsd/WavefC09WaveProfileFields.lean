import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09WaveProfileFields :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} (w : Conjectures.Bsd.LowerWaveFV1.Wave) (z : Conjectures.Bsd.SeedC07.Z G), (Conjectures.Bsd.LowerWaveFV1.Wave.profile G w) z = (Conjectures.Bsd.SeedC07.Z.t ⁻¹' w.I).indicator w.density z ∧ 0 ≤ (Conjectures.Bsd.LowerWaveFV1.Wave.profile G w) z ∧ Measurable ⇑(Conjectures.Bsd.LowerWaveFV1.Wave.profile G w) ∧ BddAbove (Set.range ⇑(Conjectures.Bsd.LowerWaveFV1.Wave.profile G w)) ∧ HasCompactSupport ⇑(Conjectures.Bsd.LowerWaveFV1.Wave.profile G w)) := by
  intro G w z
  exact ⟨rfl, (Wave.profile G w).nonneg z, (Wave.profile G w).measurable,
    (Wave.profile G w).bddAbove, (Wave.profile G w).hasCompactSupport⟩
