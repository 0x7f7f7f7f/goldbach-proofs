import Mathlib
import Conjectures.Bsd.ClosureHwMixedboundMassFifth
import Conjectures.Bsd.ClosureHwMixedPolyAggregation

noncomputable section

theorem Conjectures.Bsd.ClosureHwMassDenominatorBudget : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d r1 r2 cover charge debit N cost error C : ℝ), 0 ≤ C → 0 ≤ cost + error * cover → Conjectures.Bsd.SeedTests.Window.mass S d ≤ C * (cost + error * cover) → r1 - cover ≤ charge * (1 + 30 / N) - debit + Conjectures.Bsd.SeedTests.Window.mass S d / 5 → r2 - cover ≤ charge * (1 + 30 / N) - debit + Conjectures.Bsd.SeedTests.Window.mass S d / 5 → ∃ K : ℝ, 1 ≤ K ∧ K ≤ max 1 (C / 5) ∧ Conjectures.Bsd.SeedTests.Window.MixedBound S θ d ((C / 5) * (cost + error * cover)) ∧ |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ (C / 5) * (cost + error * cover) ∧ (∀ a b : ℝ, |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ (C / 5) * (cost + error * cover)) ∧ Conjectures.Bsd.SeedTests.Window.mass S d / 5 ≤ (C / 5) * (cost + error * cover) ∧ r1 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover) ∧ ∀ K' : ℝ, K ≤ K' → r1 - cover ≤ charge * (1 + 30 / N) - debit + K' * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + K' * (cost + error * cover) := by
  intro S θ d r1 r2 cover charge debit N cost error C hC hden hmass h1 h2
  have hf := Conjectures.Bsd.ClosureHwMixedboundMassFifth S θ d
  have hmono := (Conjectures.Bsd.ClosureHwMixedPolyAggregation S θ).2.1
  have hle : Conjectures.Bsd.SeedTests.Window.mass S d / 5 ≤ (C / 5) * (cost + error * cover) := by
    linarith only [hmass]
  have hmb : Conjectures.Bsd.SeedTests.Window.MixedBound S θ d ((C / 5) * (cost + error * cover)) :=
    hmono d (Conjectures.Bsd.SeedTests.Window.mass S d / 5) ((C / 5) * (cost + error * cover)) hf.1 hle
  have hK : |Conjectures.Bsd.SeedTests.Window.K S θ d| ≤ (C / 5) * (cost + error * cover) := hf.2.1.trans hle
  have hmixed : ∀ a b : ℝ, |Conjectures.Bsd.SeedTests.Window.mixed S θ d a b| ≤ (C / 5) * (cost + error * cover) :=
    fun a b => (hf.2.2.1 a b).trans hle
  have hm := mul_le_mul_of_nonneg_right (le_max_right 1 (C / 5)) hden
  refine ⟨max 1 (C / 5), le_max_left _ _, le_refl _, hmb, hK, hmixed, hle,
    by linarith only [h1, hle, hm], by linarith only [h2, hle, hm], ?_⟩
  intro K' hK'
  have hm' := mul_le_mul_of_nonneg_right hK' hden
  exact ⟨by linarith only [h1, hle, hm, hm'],
    by linarith only [h2, hle, hm, hm']⟩
