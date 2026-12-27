import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureHwLayoutboundMono
import Conjectures.Bsd.ClosureHwUntwistedFlipClear

/- Cell test monotonicity and color congruence API for the HW cell pillars.
CellBound is monotone when the span shrinks, the budget grows and the debit
shrinks; CellLong is downward monotone in the rank parameter; CellShort,
CellLong and CellTests transport along an equality of colors; and for an
untwisted environment the clear short and long tests give the flip tests at
the environment rank. This is a reduction API only: no cell pillar, no
uniform Budgets and no cross-layout uniformity is proved here. -/

noncomputable section

open Conjectures.Bsd.SeedTests.Window

theorem Conjectures.Bsd.ClosureHwCellMonoApi :
    ((∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (spin : Bool) (P : Conjectures.Bsd.SeedTests.Window.Palette) (X U U' D D' c c' ζ : ℝ), U' ≤ U → D ≤ D' → c' ≤ c → Conjectures.Bsd.SeedTests.Window.CellBound S θ χ spin P X U D c ζ → Conjectures.Bsd.SeedTests.Window.CellBound S θ χ spin P X U' D' c' ζ) ∧ (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (r r' : ℕ), r' ≤ r → Conjectures.Bsd.SeedTests.Window.CellLong S θ χ r → Conjectures.Bsd.SeedTests.Window.CellLong S θ χ r') ∧ (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ χ' : Conjectures.Bsd.SeedTests.Window.Color), χ = χ' → Conjectures.Bsd.SeedTests.Window.CellShort S θ χ → Conjectures.Bsd.SeedTests.Window.CellShort S θ χ') ∧ (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ χ' : Conjectures.Bsd.SeedTests.Window.Color) (r : ℕ), χ = χ' → Conjectures.Bsd.SeedTests.Window.CellLong S θ χ r → Conjectures.Bsd.SeedTests.Window.CellLong S θ χ' r) ∧ (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ χ' : Conjectures.Bsd.SeedTests.Window.Color) (r : ℕ), χ = χ' → Conjectures.Bsd.SeedTests.Window.CellTests S θ χ r → Conjectures.Bsd.SeedTests.Window.CellTests S θ χ' r) ∧ (∀ (e : Conjectures.Bsd.SeedEc.Env) (S : Set Nat.Primes), e.Untwisted → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ Conjectures.Bsd.SeedTests.Window.clear → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ e.flip) ∧ (∀ (e : Conjectures.Bsd.SeedEc.Env) (S : Set Nat.Primes), e.Untwisted → Conjectures.Bsd.SeedTests.Window.CellLong S e.θ Conjectures.Bsd.SeedTests.Window.clear e.r → Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip e.r)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S θ χ spin P X U U' D D' c c' ζ hU hD hc h
    obtain ⟨T, δ, hδ, hlay⟩ := h
    exact ⟨T, δ, hδ, fun p hp hT k hk hcos =>
      Conjectures.Bsd.ClosureHwLayoutboundMono S θ χ spin P X U U' D D' c c' ζ
        (2 * k * logp p) hU hD hc (hlay p hp hT k hk hcos)⟩
  · intro S θ χ r r' hr' h c hc
    exact h c (lt_of_lt_of_le hc (by exact_mod_cast hr'))
  · intro S θ χ χ' hχ h
    subst hχ
    exact h
  · intro S θ χ χ' r hχ h
    subst hχ
    exact h
  · intro S θ χ χ' r hχ h
    subst hχ
    exact h
  · intro e S hu h
    rw [Conjectures.Bsd.ClosureHwUntwistedFlipClear e hu]
    exact h
  · intro e S hu h
    rw [Conjectures.Bsd.ClosureHwUntwistedFlipClear e hu]
    exact h
