import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Caps
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Core

namespace PotentialRange

theorem smooth_general {d : ℕ} {s l u : ℝ}
    (hd : 2 ≤ d) (hs : -2 < s) (hsd : s < (d : ℝ))
    (hl : 0 < l) (hu : 0 < u) : Smooth d s l u :=
  smooth_of_centered hd hs hsd (centered_of_global (global_general hd hs hsd hl hu))

theorem published_goal_of_recovery
    (recovery : ∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, -2 < s → s < (d : ℝ) →
      ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ Recovery d s l u) :
    PublishedGoal := by
  apply published_goal_of_analytic
  intro d hd s hs hsd
  obtain ⟨l, u, hl, hu, hrec⟩ := recovery d hd s hs hsd
  exact ⟨l, u, hl, hu.le, hrec, smooth_general hd hs hsd hl hu⟩

end PotentialRange
