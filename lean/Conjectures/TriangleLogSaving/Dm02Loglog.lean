import Mathlib
import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02MertensUpper

theorem Conjectures.TriangleLogSaving.Dm02Loglog : (∀ c : ℝ, Real.exp (-Real.eulerMascheroniConstant) / 4 < c →
  ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
    ∃ A B : Finset ℕ,
      (A ⊆ Finset.Icc 0 (D ^ 3) ∧ B ⊆ Finset.Icc 0 (D ^ 3) ∧
       A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
       ∀ d ∈ Finset.Icc 1 D, ∀ j ∈ Finset.range d,
         (A.filter fun m => m % d = j).card =
         (B.filter fun m => m % d = j).card) ∧
      A.card = B.card ∧
      (A.card : ℝ) ≤ c * (D : ℝ) ^ 2 / Real.log (Real.log (D : ℝ))) := by
  intro c hc
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (DM02.upper_mertens_div hc)
  refine ⟨max 3 n, le_max_left _ _, fun D hD => ?_⟩
  exact hn D ((le_max_right _ _).trans hD)
