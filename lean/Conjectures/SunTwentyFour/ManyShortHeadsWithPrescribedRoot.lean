import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Capture
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Parameters

theorem Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot : (by
  classical
  let a (n : ℕ) : ℕ := if n % 4 = 1 ∨ n % 16 = 8 then 2 else 1
  let y (n t : ℕ) : ℕ := t * (a n + 6 * t)
  let heads (D n : ℕ) : Finset ℕ :=
    (Finset.Icc 1 n).filter fun t =>
      (y n t : ℝ) ≤ Real.log (n : ℝ) ^ (2 * D) ∧
      ∃ z w : ℕ, z ≤ w ∧ n = a n ^ 4 + y n t ^ 2 + z ^ 2 + w ^ 2
  let exceptions (A D X : ℕ) : Finset ℕ :=
    (Finset.Icc 3 X).filter fun n =>
      ¬ (16 ∣ n) ∧ ((heads D n).card : ℝ) < Real.log (n : ℝ) ^ (D - A - 6)
  exact ∀ A : ℕ, 1 ≤ A → ∃ D0 : ℕ, A + 6 < D0 ∧
    ∀ D : ℕ, D0 ≤ D → ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, 3 ≤ X0 ∧
      ∀ X : ℕ, X0 ≤ X →
        ((exceptions A D X).card : ℝ) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A) := by
  classical
  intro _ _ _ _ A _
  refine ⟨40*(3*A+30)+A+10, by omega, ?_⟩
  intro D hd
  obtain ⟨X₀,hx⟩ := Filter.eventually_atTop.1 (Heads.parameters A D hd)
  refine ⟨100000000000000000, by norm_num, max 3 X₀, le_max_left _ _, ?_⟩
  intro X hX
  obtain ⟨H,k,T,U,Z,h⟩ := hx X ((le_max_right _ _).trans hX)
  exact Heads.conclusion h
