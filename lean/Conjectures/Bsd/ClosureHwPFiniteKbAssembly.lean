import Mathlib
import Conjectures.Bsd.ClosureHwPFiniteSource
import Conjectures.Bsd.ClosureHwKbElimAssembly

/- P finite KB assembly.  The prime cap from
finiteness of S feeds the K B elimination
assembly, so P, K and B are not independent
hypotheses.  No finiteness of S and no uniform
eps, C or mu is proved and uniform Budgets is
not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwPFiniteKbAssembly :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → S.Finite → ∃ P : ℝ, 2 ≤ P ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ p ∈ S, (p.val : ℝ) ≤ P) ∧ ∀ ε C μ : ℝ, 0 < ε → 0 < μ → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → L.cost ≤ C * (L.d.N : ℝ) → 0 ≤ C ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt (C / (ε * Real.log (200 * (L.d.N : ℝ))))) / 1000 ∧ (L.slot j).b ≤ C * (L.d.N : ℝ) ^ 2 / (ε * μ)) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / ε) * (Real.sqrt (C / (ε * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / (ε * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / ε ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL hS
  classical
  obtain ⟨P, hP2, hretP, hcapP, -⟩ :=
    Conjectures.Bsd.ClosureHwPFiniteSource L hL hS
  obtain ⟨-, -, -, -, hkbfun⟩ :=
    Conjectures.Bsd.ClosureHwKbElimAssembly L hL
  refine ⟨P, hP2, hretP, hcapP,
    fun ε C μ hε hμ hall hfalse hfloor hslot
      hcost => ?_⟩
  exact hkbfun ε C μ P hε hμ hall hfalse hfloor
    hslot hS hretP hcost
