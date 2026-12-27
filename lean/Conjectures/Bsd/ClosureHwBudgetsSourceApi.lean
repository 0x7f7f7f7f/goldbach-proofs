import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwBudgetsDivert
import Conjectures.Bsd.ClosureHwAirbudgetsPillars
import Conjectures.Bsd.ClosureHwUntwistedFlipClear


open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window

theorem Conjectures.Bsd.ClosureHwBudgetsSourceApi : (((∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ χ' : Conjectures.Bsd.SeedTests.Window.Color) (r : ℝ), χ = χ' → OAI.NumberTheory.RankCircuits.Assembly.Budgets S θ χ r → OAI.NumberTheory.RankCircuits.Assembly.Budgets S θ χ' r) ∧ (∀ (S T : Set Nat.Primes) (h : S ⊆ T) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (r : ℝ) (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (R : Conjectures.Bsd.SeedTests.Window.Tracks T θ) (K : ℝ) {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → L.Legal T ∧ L.reward (⟨fun p hp => R.rail p (h hp)⟩ : Conjectures.Bsd.SeedTests.Window.Tracks S θ) χ = L.reward R χ ∧ (L.Bound G R χ K → L.Bound G (⟨fun p hp => R.rail p (h hp)⟩ : Conjectures.Bsd.SeedTests.Window.Tracks S θ) χ K)) ∧ (∀ (e : Conjectures.Bsd.SeedEc.Env) (T : Set Nat.Primes), (e.bad : Set Nat.Primes)ᶜ ⊆ T → OAI.NumberTheory.RankCircuits.Assembly.Budgets T e.θ e.flip (e.r : ℝ) → (∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ Conjectures.Bsd.SeedTests.Window.clear) ∧ (∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ e.flip) ∧ (∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip 0) ∧ (e.Untwisted → ∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip e.r) ∧ ∀ (r : ℕ), (r = 0 ∨ r = e.r ∧ e.Untwisted) → ∀ T : Set Nat.Primes, Tᶜ.Finite → ∃ S ⊆ T, Sᶜ.Finite ∧ Conjectures.Bsd.SeedTests.Window.CellTests S e.θ e.flip r) ∧ (∀ (e : Conjectures.Bsd.SeedEc.Env), e.Untwisted → OAI.NumberTheory.RankCircuits.Assembly.Budgets (e.bad : Set Nat.Primes)ᶜ e.θ Conjectures.Bsd.SeedTests.Window.clear (e.r : ℝ) → (∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ Conjectures.Bsd.SeedTests.Window.clear) ∧ (∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellShort S e.θ e.flip) ∧ (∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip 0) ∧ (e.Untwisted → ∀ (S : Set Nat.Primes), (∀ (p : Nat.Primes), p ∈ S → p ∉ e.bad) → Sᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellLong S e.θ e.flip e.r) ∧ ∀ (r : ℕ), (r = 0 ∨ r = e.r ∧ e.Untwisted) → ∀ T : Set Nat.Primes, Tᶜ.Finite → ∃ S ⊆ T, Sᶜ.Finite ∧ Conjectures.Bsd.SeedTests.Window.CellTests S e.θ e.flip r))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S θ χ χ' r he h
    exact he ▸ h
  · intro S T h θ χ r G R K I E _ _ L hL
    -- Adapted from ClosureHwBudgetsDivert.
    have hT : L.Legal T :=
      ⟨h hL.prime, hL.pairs, hL.rank, hL.separate, hL.span,
        fun a => ⟨h (hL.edges a).1, (hL.edges a).2⟩, hL.injective, hL.route⟩
    have hr : L.reward (⟨fun p hp => R.rail p (h hp)⟩ : Tracks S θ) χ =
        L.reward R χ := by
      unfold Layout.reward
      refine Finset.sum_congr rfl ?_
      intro a _
      simp only [Strip.reward, Tracks.strip, dif_pos (hL.edges a).1, dif_pos (hT.edges a).1]
    refine ⟨hT, hr, ?_⟩
    unfold Layout.Bound
    rw [hr]
    exact fun a => a
  · intro e T h hb
    exact Conjectures.Bsd.ClosureHwAirbudgetsPillars e (Conjectures.Bsd.ClosureHwBudgetsDivert.2 h hb)
  · intro e hu hb
    apply Conjectures.Bsd.ClosureHwAirbudgetsPillars e
    rw [Conjectures.Bsd.ClosureHwUntwistedFlipClear e hu]
    exact hb
