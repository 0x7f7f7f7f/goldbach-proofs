import Mathlib
import Conjectures.Bsd.ClosureHwClipcovMixedMassBound

noncomputable section

theorem Conjectures.Bsd.ClosureHwUnitMixedMassBound : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d : ℝ), 0 ≤ Conjectures.Bsd.SeedTests.Window.mass S d ∧ (∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 10 ∧ |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 ∧ |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5) ∧ (∃ B : ℝ, 0 ≤ B ∧ |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ B ∧ ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ B) ∧ (∀ (C : ℝ) (n : ℕ), 0 < C → Conjectures.Bsd.SeedTests.Window.mass S d ≤ C * (1 + d) ^ n → ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ (C / 5) * (1 + d) ^ n ∧ |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ (C / 5) * (1 + d) ^ n) := by
  intro S θ d
  have h2 := fun a b => Conjectures.Bsd.ClosureHwClipcovMixedMassBound S θ d a b
  have hmass : 0 ≤ Conjectures.Bsd.SeedTests.Window.mass S d := (h2 0 0).2.2.1
  have hK : |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 := (h2 0 0).2.2.2.2.1
  have hunit : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 10 := by
    intro a b ha hb
    have hab : |a| * |b| ≤ 1 := by
      calc |a| * |b| ≤ 1 * 1 :=
            mul_le_mul ha hb (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hw : Conjectures.Bsd.SeedTests.Window.width = 1 / 10 := rfl
    calc |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b|
        ≤ Conjectures.Bsd.SeedTests.Window.width * (|a| * |b|) * Conjectures.Bsd.SeedTests.Window.mass S d := (h2 a b).2.2.2.1
      _ ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 10 := by
          rw [hw]
          nlinarith only [hab, hmass, abs_nonneg a, abs_nonneg b,
            mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  refine ⟨hmass, fun a b ha hb =>
    ⟨hunit a b ha hb, (hunit a b ha hb).trans (by linarith only [hmass]), hK⟩,
    ⟨Conjectures.Bsd.SeedTests.Window.mass S d / 5, by linarith only [hmass], hK,
      fun a b ha hb => (hunit a b ha hb).trans (by linarith only [hmass])⟩,
    ?_⟩
  intro C n hC hmassC a b ha hb
  constructor
  · calc |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 :=
          (hunit a b ha hb).trans (by linarith only [hmass])
      _ ≤ (C * (1 + d) ^ n) / 5 := by linarith only [hmassC]
      _ = (C / 5) * (1 + d) ^ n := by ring
  · calc |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ Conjectures.Bsd.SeedTests.Window.mass S d / 5 := hK
      _ ≤ (C * (1 + d) ^ n) / 5 := by linarith only [hmassC]
      _ = (C / 5) * (1 + d) ^ n := by ring
