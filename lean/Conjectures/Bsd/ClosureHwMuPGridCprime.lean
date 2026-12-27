import Mathlib
import Conjectures.Bsd.ClosureHwMuFloorSource
import Conjectures.Bsd.ClosureHwPFiniteSource
import Conjectures.Bsd.ClosureHwTaxlogGridCprime

/- Mu P grid C prime.  The per layout mu floor
and prime cap feed the grid taxlog C prime
assembly, so delta grid and structural
conditions are all that remain.  No grid
quantization in real layouts and no uniform
bounds is proved and uniform Budgets is
not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwMuPGridCprime :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → ∃ μ : ℝ, 0 < μ ∧ (∀ j : I × Bool, μ ≤ (L.slot j).b * (L.slot j).m) ∧ ∃ P : ℝ, 2 ≤ P ∧ (L.ret.p.val : ℝ) ≤ P ∧ (∀ p ∈ S, (p.val : ℝ) ≤ P) ∧ ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ δ : ℝ, 0 < δ → (∀ j : I × Bool, ∃ n : ℕ, (L.slot j).ℓ = (n : ℝ) * δ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) ∧ (∀ j : I × Bool, 0 ≤ (L.slot j).taxLog L.d ∧ (L.slot j).taxLog L.d ≤ Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ)) ∧ 0 ≤ Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) ∧ ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ (∀ j : I × Bool, (L.slot j).b ≤ B) ∧ 0 ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ∧ L.cost ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ∧ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) ≤ ((2 * Real.log P) / δ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))))) / 1000 ∧ (L.slot j).b ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) * (L.d.N : ℝ) ^ 2 / (δ * μ)) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / δ) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * (Real.sqrt ((((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ (((Finset.univ : Finset (I × Bool)).card : ℝ) * (K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ))) / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / δ) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL hpos hS
  classical
  obtain ⟨μ, hμ, hfloor, -, -⟩ :=
    Conjectures.Bsd.ClosureHwMuFloorSource L hL hpos
  obtain ⟨P, hP2, hretP, hcapP, -⟩ :=
    Conjectures.Bsd.ClosureHwPFiniteSource L hL hS
  obtain ⟨k, hk5, hketa, hfun⟩ :=
    Conjectures.Bsd.ClosureHwTaxlogGridCprime L hL
  refine ⟨μ, hμ, hfloor, P, hP2, hretP, hcapP, k,
    hk5, hketa, fun δ hδ hgrid hslot => ?_⟩
  exact hfun δ P μ hδ hgrid hμ hfloor hslot hS hretP
