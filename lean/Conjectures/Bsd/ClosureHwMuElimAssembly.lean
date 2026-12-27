import Mathlib
import Conjectures.Bsd.ClosureHwMuFloorSource
import Conjectures.Bsd.ClosureHwKbElimAssembly

/- Mu elimination assembly.  The per layout
positive minimum of slot products feeds the
K B elimination assembly, so mu is not an
independent hypothesis.  No uniform mu, eps, C
or P and no finiteness of S is proved and
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwMuElimAssembly :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → ∃ μ : ℝ, 0 < μ ∧ (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) ∧ ∀ ε C P : ℝ, 0 < ε → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → (L.ret.p.val : ℝ) ≤ P → L.cost ≤ C * (L.d.N : ℝ) → 0 ≤ C ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ))))) / 1000 ∧ (L.slot j).b ≤ C * (L.d.N : ℝ) ^ 2 / (ε * μ)) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / ε) * (Real.sqrt (C / (ε * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / (ε * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / ε ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL hpos
  classical
  obtain ⟨μ, hμ, hfloor, -, -⟩ :=
    Conjectures.Bsd.ClosureHwMuFloorSource L hL hpos
  obtain ⟨-, -, -, -, hkbfun⟩ :=
    Conjectures.Bsd.ClosureHwKbElimAssembly L hL
  refine ⟨μ, hμ, hfloor,
    fun ε C P hε hall hfalse hslot hS hP hcost => ?_⟩
  exact hkbfun ε C μ P hε hμ hall hfalse hfloor
    hslot hS hP hcost
