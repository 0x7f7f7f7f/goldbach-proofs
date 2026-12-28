import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Closing2
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Seed.Finalized
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Theory3

theorem Conjectures.Mathoverflow.HarmonicRectanglesPacking : (by
  classical
  exact
    let Q : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}
    ∃ z : ℕ → ℝ × ℝ, ∃ θ : ℕ → Real.Angle,
      let R := fun n : ℕ =>
        (fun p : ℝ × ℝ =>
          ( (z n).1 + p.1*(θ n).cos - p.2*(θ n).sin,
            (z n).2 + p.1*(θ n).sin + p.2*(θ n).cos )) ''
        ((fun p : ℝ × ℝ => ((1/((n:ℝ)+1))*p.1,(1/((n:ℝ)+2))*p.2)) '' Q)
      (∀ n : ℕ, R n ⊆ Q) ∧ Pairwise (fun m n : ℕ => interior (R m) ∩ interior (R n) = ∅)) := by
  obtain ⟨H,h⟩ := ReciprocalStrips.Tail.algorithm
  exact HarmonicLimit.rotation_of_prefixes
    (ReciprocalStrips.Tail.Physical.prefix_all ReciprocalSeed.Bridge.seed_ready h)
