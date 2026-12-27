import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests

theorem Conjectures.Bsd.ClosureHwMixedPolyAggregation : (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ), (Conjectures.Bsd.SeedTests.Window.MixedPoly S θ → Conjectures.Bsd.SeedTests.Window.polyBound (Conjectures.Bsd.SeedTests.Window.K S θ) ∧ ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ d : ℝ, 0 ≤ d → |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ C * (1 + d) ^ n ∧ ∀ a b : ℝ, |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ C * (1 + d) ^ n) ∧ (∀ (d B B' : ℝ), Conjectures.Bsd.SeedTests.Window.MixedBound S θ d B → B ≤ B' → Conjectures.Bsd.SeedTests.Window.MixedBound S θ d B') ∧ (∀ (d B : ℝ), Conjectures.Bsd.SeedTests.Window.MixedBound S θ d B → 0 ≤ B) ∧ (∀ (d B : ℝ), |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ B → (∀ a b : ℝ, |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ B) → Conjectures.Bsd.SeedTests.Window.MixedBound S θ d B) ∧ (∀ (C : ℝ) (n : ℕ), 0 < C → (∀ d : ℝ, 0 ≤ d → Conjectures.Bsd.SeedTests.Window.MixedBound S θ d (C * (1 + d) ^ n)) → Conjectures.Bsd.SeedTests.Window.MixedPoly S θ) ∧ (Conjectures.Bsd.SeedTests.Window.MixedPoly S θ → ∀ r : ℕ, (∀ c : ℝ, c < r → ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), σ * Conjectures.Bsd.SeedTests.Window.lap (Conjectures.Bsd.SeedTests.Window.K S θ) σ ≤ -(Conjectures.Bsd.SeedTests.Window.width ^ 2) * c) → Conjectures.Bsd.SeedTests.Window.RadialScores S θ r)) := by
  intro S θ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨C,n,hC,h⟩
    exact ⟨⟨C,n,hC,fun d hd => (h d hd).1⟩,C,n,hC,h⟩
  · intro d B B' h hle
    exact ⟨h.1.trans hle,fun a b => (h.2 a b).trans hle⟩
  · intro d B h
    exact (abs_nonneg _).trans h.1
  · exact fun _ _ h k => ⟨h,k⟩
  · exact fun C n hC h => ⟨C,n,hC,h⟩
  · rintro ⟨C,n,hC,h⟩ r hr
    exact ⟨⟨C,n,hC,fun d hd => (h d hd).1⟩,hr⟩
