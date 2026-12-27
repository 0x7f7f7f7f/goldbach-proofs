import Mathlib
import Conjectures.Bsd.ClosureHwMixedboundMassFifth

noncomputable section

theorem Conjectures.Bsd.ClosureHwMassDenominatorNecessity : ∀ (S : Set Nat.Primes) (d : ℝ), 0 < Conjectures.Bsd.SeedTests.Window.mass S d → (∀ denom : ℝ, 0 < denom → Conjectures.Bsd.SeedTests.Window.mass S d ≤ (Conjectures.Bsd.SeedTests.Window.mass S d / denom) * denom) ∧ (∀ (denom C : ℝ), 0 < denom → Conjectures.Bsd.SeedTests.Window.mass S d ≤ C * denom → Conjectures.Bsd.SeedTests.Window.mass S d / denom ≤ C) ∧ (∀ C : ℝ, ∃ denom : ℝ, 0 < denom ∧ ¬ Conjectures.Bsd.SeedTests.Window.mass S d ≤ C * denom) ∧ (∀ n : ℕ, ∃ denom : ℝ, 0 < denom ∧ ∀ C : ℝ, Conjectures.Bsd.SeedTests.Window.mass S d ≤ C * denom → (n : ℝ) ≤ C) ∧ ¬ ∃ C : ℝ, ∀ denom : ℝ, 0 < denom → Conjectures.Bsd.SeedTests.Window.mass S d ≤ C * denom := by
  intro S d hm
  have hsharp : ∀ denom : ℝ, 0 < denom → Conjectures.Bsd.SeedTests.Window.mass S d ≤ (Conjectures.Bsd.SeedTests.Window.mass S d / denom) * denom := by
    intro denom hden
    rw [div_mul_cancel₀ _ (ne_of_gt hden)]
  have hlower : ∀ (denom C : ℝ), 0 < denom → Conjectures.Bsd.SeedTests.Window.mass S d ≤ C * denom →
      Conjectures.Bsd.SeedTests.Window.mass S d / denom ≤ C := by
    intro denom C hden hle
    rw [div_le_iff₀ hden]
    linarith only [hle]
  have hfail : ∀ C : ℝ, ∃ denom : ℝ, 0 < denom ∧ ¬ Conjectures.Bsd.SeedTests.Window.mass S d ≤ C * denom := by
    intro C
    refine ⟨Conjectures.Bsd.SeedTests.Window.mass S d / (|C| + 1), div_pos hm (by positivity), ?_⟩
    intro hle
    have hpos : (0 : ℝ) < |C| + 1 := by positivity
    have h1 : C * (Conjectures.Bsd.SeedTests.Window.mass S d / (|C| + 1)) ≤ |C| * (Conjectures.Bsd.SeedTests.Window.mass S d / (|C| + 1)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (div_pos hm hpos).le
    have h2 : |C| * (Conjectures.Bsd.SeedTests.Window.mass S d / (|C| + 1)) < Conjectures.Bsd.SeedTests.Window.mass S d := by
      rw [← mul_div_assoc, div_lt_iff₀ hpos]
      have heq : Conjectures.Bsd.SeedTests.Window.mass S d * (|C| + 1) = |C| * Conjectures.Bsd.SeedTests.Window.mass S d + Conjectures.Bsd.SeedTests.Window.mass S d := by ring
      linarith only [hm, heq]
    linarith only [hle, h1, h2]
  have hblow : ∀ n : ℕ, ∃ denom : ℝ, 0 < denom ∧
      ∀ C : ℝ, Conjectures.Bsd.SeedTests.Window.mass S d ≤ C * denom → (n : ℝ) ≤ C := by
    intro n
    refine ⟨Conjectures.Bsd.SeedTests.Window.mass S d / ((n : ℝ) + 1), div_pos hm (by positivity), ?_⟩
    intro C hle
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h := hlower _ C (div_pos hm hpos) hle
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (ne_of_gt hm)] at h
    linarith only [h]
  refine ⟨hsharp, hlower, hfail, hblow, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨denom, hden, hnot⟩ := hfail C
  exact hnot (hC denom hden)
